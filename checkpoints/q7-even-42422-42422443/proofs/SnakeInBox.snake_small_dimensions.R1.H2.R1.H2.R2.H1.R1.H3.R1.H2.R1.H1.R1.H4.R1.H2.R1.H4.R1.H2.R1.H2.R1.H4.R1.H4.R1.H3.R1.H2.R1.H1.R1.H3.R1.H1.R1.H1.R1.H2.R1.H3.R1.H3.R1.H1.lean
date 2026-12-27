import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s27154 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963877532305375248) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 1134992876326420508) (lf 1466531) (lf 1466531)) (node (lf 8929206034056095482002) (lf 15571083368) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 491558) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 92368641532036) (lf 1008913530458210348) (lf 92368641532036) (lf 92368641532036)) (node (lf 130854635823274) (lf 9150368781461153497132) (lf 130854635823274) (lf 130854635823274)) (node (lf 68725987057749) (lf 1044909887320277000) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105000063196) (lf 14764900444) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10805715081) (lf 1117012567442522202) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 116560715481146) (lf 16644513974) (lf 16644513974)) (node (lf 7047258149) (lf 120955675049996) (lf 7047258149) (lf 7047258149)) (lf 3408153)) (node (node (lf 51129505521677) (lf 954857684640038936) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217785703672605851654) (lf 945860934504169484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722712109) (lf 8707773011286746021908) (lf 62129722712109) (lf 62129722712109)) (lf 3359063))) (node (node (node (lf 1335435) (lf 1335320) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 6715389554328785485864) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832803989) (lf 14966227004) (lf 14832803989) (lf 14832803989)) (node (lf 66528440393833) (lf 127554758180906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944059559947) (lf 1008913531129298998) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852204083) (lf 113261241024556) (lf 7852204083) (lf 7852204083)) (node (lf 139103053717661) (lf 7231952413996934955016) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056383) (lf 7453367412465659838520) (lf 2056383) (lf 2056383))) (node (node (lf 5704425491) (lf 8855193839290336739344) (lf 5704425491) (lf 5704425491)) (node (lf 9224227823600260169882) (lf 1080987063388209224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 9932406804) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 121506572181645) (lf 589848) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 1004410478975811604) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399416036) (lf 11945787428) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309923))) (node (node (node (lf 10000343173) (lf 837759151358033948) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 819747495990444072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16711868629) (lf 6272523563778688778248) (lf 16711868629) (lf 16711868629)) (node (lf 2056315) (lf 115461069619256) (lf 2056315) (lf 2056315))) (node (node (lf 774698310208405636) (lf 116561319460936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363716799950966112276) (lf 9298122878036193493036) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1585337444088922204) (lf 666609713080860684) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056881) (lf 7748524331441874059332) (lf 1056881) (lf 1056881))) (node (node (lf 5838659603) (lf 1116971880478736400) (lf 5838659603) (lf 5838659603)) (node (lf 4094009373) (lf 123159664394326) (lf 4094009373) (lf 4094009373)) (node (lf 108807751456828358694338600) (lf 108861583835156) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425)) (node (node (lf 1319055) (lf 1008922871206674456) (lf 1319055) (lf 1319055)) (node (lf 16040714443) (lf 14965768228) (lf 16040714443) (lf 16040714443)) (node (lf 16040943791) (lf 1044932977064558628) (lf 16040943791) (lf 16040943791)) (lf 3506545))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 116559507521576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 138003542139083) (lf 666607519426314248) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 127556503011396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 16912769148) (lf 13892706439) (lf 13892706439)) (node (lf 8120639543) (lf 138550143057966) (lf 8120639543) (lf 8120639543)) (node (lf 1876163) (lf 1044912086343516172) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 8560280157574954451026) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 1008892084880637976) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 9298240000213807661152) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 828743703081713684) (lf 1925227) (lf 1925227)) (lf 3457353)) (node (node (lf 6509830173) (lf 6715389547731715719196) (lf 6509830173) (lf 6509830173)) (node (lf 50033618231379) (lf 12819185706) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952553) (lf 107759924707364) (lf 17248952553) (lf 17248952553)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 1135014318145765392) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 119857237147676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995624981) (lf 105015306321970) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 101159096746022) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 107214061240366) (lf 5033517067) (lf 5033517067)) (node (lf 3959873587) (lf 100067101294636) (lf 3959873587) (lf 3959873587)) (node (lf 12839492374438441861204) (lf 97865662087176) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007735) (lf 828760191998033970) (lf 1007735) (lf 1007735))) (node (node (lf 5570224147) (lf 1135030264486920288) (lf 5570224147) (lf 5570224147)) (node (lf 32439015923739) (lf 13825065032) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 828739301277106188) (lf 7852564549) (lf 7852564549)) (lf 3391773)) (node (node (lf 51131384569869) (lf 1135001672419213336) (lf 51131384569869) (lf 51131384569869)) (node (lf 127007486173319) (lf 122604942688268) (lf 127007486173319) (lf 127007486173319)) (node (lf 110016824881924623630630956) (lf 945837293393559572) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3277149))) (node (node (node (lf 7158066364012550996100) (lf 116561319460888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15570763945) (lf 7600833269868454576168) (lf 15570763945) (lf 15570763945)) (node (lf 1761367) (lf 1004413780866187334) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 990885382684377130) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887652997286160605194) (lf 12483584058) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3422855189) (lf 123156845821996) (lf 3422855189) (lf 3422855189)) (node (lf 1135028616763703452) (lf 828737106011947016) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958111) (lf 882806689819557944) (lf 1958111) (lf 1958111))) (node (node (lf 5704491029) (lf 94567664025616) (lf 5704491029) (lf 5704491029)) (node (lf 8389107771) (lf 1135043453861691464) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 891794094777729044) (lf 16577781959) (lf 16577781959)) (lf 3326251)) (node (node (lf 990879889489084556) (lf 136347495497752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12175328519691862294538) (lf 1004418175557320724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135037413930598572) (lf 13288128548) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 954870333855924252) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 9150404808059149271080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034138836) (lf 7231754255613330292744) (lf 15034138836) (lf 15034138836)) (node (lf 8389615675) (lf 12348981304) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 131954482479176) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 9298239971626505338924) (lf 65424633258023) (lf 65424633258023)) (node (lf 17248821469) (lf 666609714691473420) (lf 17248821469) (lf 17248821469)) (node (lf 17249050849) (lf 8707809066472044118084) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159239) (lf 123154966773776) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 132506789404841) (lf 127553281785876) (lf 132506789404841) (lf 132506789404841)) (lf 3506497)) (node (node (lf 1269903) (lf 1008926169741606936) (lf 1269903) (lf 1269903)) (node (lf 16040714383) (lf 122610311200804) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 101162854842404) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 981877088682983464) (lf 40133852274697) (lf 40133852274697)) (node (lf 129753983303820) (lf 131952670539816) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956933029675210) (lf 801715503818375176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 120959567364166) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9346855575561) (lf 1080977173353726030) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136281) (lf 9150539919346505515054) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 828739301008523276) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 12550643867) (lf 92363808899096) (lf 12550643867) (lf 12550643867)) (node (lf 11953868501719538221060) (lf 12818907144) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181262891) (lf 7305793440084505690132) (lf 7181262891) (lf 7181262891)) (lf 3293515)) (node (node (lf 270353) (lf 7822194192156302082076) (lf 270353) (lf 270353)) (node (lf 102158438002440724053245970) (lf 12819251250) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 990902974870536228) (lf 7852679219) (lf 7852679219)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 94568939094040) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 138548935098396) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045637) (lf 105015306780722) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 1044942872669356070) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 963877534318641198) (lf 13624254603) (lf 13624254603)) (node (lf 133603213598867) (lf 9297978762848117375020) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103322218715) (lf 108860778528776) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 891810590539431986) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 774698303697911824) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 15033172040) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 828739305035202572) (lf 15638241477) (lf 15638241477)) (lf 3440927)) (node (node (lf 85837127663780156267462668) (lf 954858784151683096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035945575395639430) (lf 122605478920212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314358828) (lf 1062930883705405460) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 123158389325848) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 9150359772062875484200) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 122609103437898) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 107764085456946) (lf 16712130793) (lf 16712130793))) (node (node (lf 95117487743115) (lf 1116994973108994106) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852236857) (lf 7822347323339725979692) (lf 7852236857) (lf 7852236857)) (node (lf 778331) (lf 74774575808520) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 891820483057057852) (lf 8658067577) (lf 8658067577))) (node (node (lf 954848892909928580) (lf 9297933711458680799248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860077) (lf 131955220676686) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500755017) (lf 1044916484390027284) (lf 66527500755017) (lf 66527500755017)) (lf 3457327)) (node (node (lf 270359) (lf 14362001432) (lf 270359) (lf 270359)) (node (lf 1053962173196812426) (lf 12818104356) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 15570108452) (lf 7584210991) (lf 7584210991)) (lf 3309933))) (node (node (node (lf 4764917767) (lf 1134996726765027356) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964965) (lf 927833887450136616) (lf 59926403964965) (lf 59926403964965)) (node (lf 16644833492) (lf 6567707497755597504520) (lf 16644833492) (lf 16644833492)) (node (lf 16980599019) (lf 14093533244) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 14228676692) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 11677532206) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 8707529812508821061644) (lf 876645) (lf 876645)) (node (lf 1157563659344281824) (lf 1044942873474957380) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 84626873552489231146975240) (lf 9298239956233342550032) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 175930450870328) (lf 136355548954736) (lf 175930450870328) (lf 175930450870328)) (node (lf 136904835899561) (lf 7305712375291212873748) (lf 136904835899561) (lf 136904835899561)) (lf 3195205)) (node (node (lf 1564823) (lf 1135039055815114776) (lf 1564823) (lf 1564823)) (node (lf 16174932113) (lf 14966226980) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723052) (lf 127550328635428) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539321))) (node (node (node (lf 79791760605869319544422404) (lf 1134999476013858856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 9298113868637915480104) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 891787497707962376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 115462277578826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1224996691971784716) (lf 1117009268907638868) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825541145) (lf 963870381587365942) (lf 3825541145) (lf 3825541145)) (node (lf 1925283) (lf 765688906493804556) (lf 1925283) (lf 1925283)) (lf 3293453)) (node (node (lf 12550627467) (lf 1008898681950502936) (lf 12550627467) (lf 12550627467)) (node (lf 125908377182341) (lf 860268902083624972) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726059) (lf 882786898610257940) (lf 15906726059) (lf 15906726059)) (lf 3457359)) (node (node (lf 15100813469) (lf 100066027552796) (lf 15100813469) (lf 15100813469)) (node (lf 133605361361107) (lf 13154902084) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 1044950569250865188) (lf 16846315699) (lf 16846315699)) (lf 878287698908119056)))) (node (node (node (node (lf 1204359) (lf 107214597963800) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 8855392004271011168284) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832804051) (lf 105015709433912) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 1044956066809085990) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 107214598111286) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376418857106) (lf 954857684640268332) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103053766813) (lf 127552476479496) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 882806686598266936) (lf 2105535) (lf 2105535))) (node (node (lf 12013756563) (lf 7822122127965194256400) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 1080980466318344264) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449944167) (lf 945832895347048460) (lf 7449944167) (lf 7449944167)) (lf 3195173)) (node (node (lf 121506572230797) (lf 12214255640) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 1004400583371014164) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 129749620146212) (lf 139104396091621) (lf 139104396091621)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 756694358065217564) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 95668786282536) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430036119) (lf 127556167565416) (lf 14430036119) (lf 14430036119)) (node (lf 141303956185273) (lf 12348522552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 95118293082253) (lf 1335368) (lf 95118293082253) (lf 95118293082253)) (node (lf 4093943829) (lf 8265096202707324796972) (lf 4093943829) (lf 4093943829)) (node (lf 1827035) (lf 8117513223126915891208) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 120954064437308) (lf 8658034801) (lf 8658034801))) (node (node (lf 116558702747780) (lf 954842291477479440) (lf 116558702747780) (lf 116558702747780)) (node (lf 1024061) (lf 131955623329876) (lf 1024061) (lf 1024061)) (node (lf 62129453998121) (lf 97866467393556) (lf 62129453998121) (lf 62129453998121)) (lf 3473719)) (node (node (lf 188431) (lf 16643981336) (lf 188431) (lf 188431)) (node (lf 43435743043599) (lf 1826852) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 97860561813540) (lf 16175194343) (lf 16175194343)) (lf 3408241))) (node (node (node (lf 13355786375) (lf 819747502097350696) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 1080956277062434856) (lf 33538124849165) (lf 33538124849165)) (node (lf 67626206978123) (lf 7305577260705321746440) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 950332) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (node (lf 1107989974220161174) (lf 113261375242286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 882782497342259212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 945864781184254022) (lf 3227907) (lf 3227907))) (node (node (lf 10330428900450345598984) (lf 85766739034136) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 8855401042256591503444) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 828743699323617300) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342661)) (node (node (lf 1318945) (lf 6862945485923151052828) (lf 1318945) (lf 1318945)) (node (lf 16107815056) (lf 122609103093798) (lf 16107815056) (lf 16107815056)) (node (lf 16175194345) (lf 945863679390810148) (lf 16175194345) (lf 16175194345)) (lf 3391869))) (node (node (node (lf 79174032212100) (lf 11544059948) (lf 79174032212100) (lf 79174032212100)) (node (lf 1360147563759878158) (lf 783720897994670124) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 53332555816989) (lf 74774575611912) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910172) (lf 129756465823826) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 9731956873) (lf 1117010368419266646) (lf 9731956873) (lf 9731956873)) (node (lf 8120639513) (lf 131953610063926) (lf 8120639513) (lf 8120639513)) (node (lf 1876069) (lf 9395732492) (lf 1876069) (lf 1876069)) (lf 3457297)) (node (node (lf 1286173) (lf 819749693805658136) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 14966423564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250155) (lf 8707754996888236507156) (lf 16846250155) (lf 16846250155)) (lf 3227987)) (node (node (lf 319523) (lf 9297996768450533867548) (lf 319523) (lf 319523)) (node (lf 8929206034056162730178) (lf 14966931530) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 1062977062656868388) (lf 68727597867093) (lf 68727597867093)) (lf 107212047974416))))) (node (node (node (node (node (lf 155653) (lf 981891930814890000) (lf 155653) (lf 155653)) (node (lf 3020234789) (lf 113260167282716) (lf 3020234789) (lf 3020234789)) (node (lf 1744981) (lf 15839256684) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 14764703782) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 1080958479508570156) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 9297942734051098345516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555767837) (lf 1062924286098194440) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754468831452) (lf 129757942218856) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 720655664502898824) (lf 1135026965952036954) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136351858475176) (lf 123157785346106) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852630117) (lf 127552744914956) (lf 7852630117) (lf 7852630117)) (lf 3424537)) (node (node (lf 33537050976269) (lf 963864884028997656) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 1004418175020449804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930661) (lf 909808496374530068) (lf 68727060930661) (lf 68727060930661)) (lf 3424599))) (node (node (node (lf 1597579) (lf 548888) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378424328) (lf 6862963506918730334248) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14295802005) (lf 1004423676336767044) (lf 14295802005) (lf 14295802005)) (node (lf 70926621122665) (lf 129753781469226) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 24740957921293) (lf 1135007172595253302) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094058533) (lf 116559775957036) (lf 4094058533) (lf 4094058533)) (node (lf 1135030266232520916) (lf 7305739390291907379208) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023663) (lf 7748515317645549535288) (lf 2023663) (lf 2023663))) (node (node (lf 1946361877) (lf 9297915697060171284496) (lf 1946361877) (lf 1946361877)) (node (lf 499771) (lf 1117015860944044104) (lf 499771) (lf 499771)) (node (lf 16577798375) (lf 801722100888141844) (lf 16577798375) (lf 16577798375)) (lf 3326247)) (node (node (lf 720662262378037388) (lf 116553870278680) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328519692063694914) (lf 1004411578487455764) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9298240007368016167084) (lf 12348489764) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342691))) (node (node (node (lf 13221568645) (lf 107212853280796) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 100066832859176) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16711950551) (lf 76974940848136) (lf 16711950551) (lf 16711950551)) (node (lf 8389615731) (lf 120958627840056) (lf 8389615731) (lf 8389615731))) (node (node (lf 774704907479523466) (lf 117660831105096) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 8855446056262632734764) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 81373255860236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056865) (lf 8117459212916736180292) (lf 1056865) (lf 1056865))) (node (node (lf 5838921751) (lf 1134986279256653840) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 131955757547606) (lf 8389107757) (lf 8389107757)) (node (lf 108807751488355205487591464) (lf 111060607123476) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3408193)) (node (node (lf 1564833) (lf 1080980466318344216) (lf 1564833) (lf 1564833)) (node (lf 13893197967) (lf 107764957872164) (lf 13893197967) (lf 13893197967)) (node (lf 16040911055) (lf 1062947375842476068) (lf 16040911055) (lf 16040911055)) (lf 3539313))) (node (node (node (lf 40133315338247) (lf 13087604776) (lf 40133315338247) (lf 40133315338247)) (node (lf 130303739125901) (lf 117659019165736) (lf 130303739125901) (lf 130303739125901)) (node (lf 138003542139035) (lf 74769341120520) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 129755526299716) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 16913031292) (lf 13892968591) (lf 13892968591)) (node (lf 3825655849) (lf 7896161322331974303790) (lf 3825655849) (lf 3825655849)) (node (lf 1876131) (lf 1062926485121433612) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 990907374527807570) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 1134992876326060056) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1044916484390223892) (lf 7315742795) (lf 7315742795)) (lf 3162443)) (node (node (lf 2214797329) (lf 6862963500321660567580) (lf 2214797329) (lf 2214797329)) (node (lf 63228026183699) (lf 860288695306485802) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153054011731837160) (lf 1044943972181000228) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666875928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 123155772080156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158341) (lf 122607492366386) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 882806686598234150) (lf 16712130803) (lf 16712130803))) (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (node (lf 7717969971) (lf 7896026213243641315372) (lf 7717969971) (lf 7717969971)) (node (lf 12839366271999406669852) (lf 101164197019656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007727) (lf 828760195756130354) (lf 1007727) (lf 1007727))) (node (node (lf 5570256915) (lf 1117024662070427760) (lf 5570256915) (lf 5570256915)) (node (lf 67623924949035) (lf 14227767368) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 7231952416195958210572) (lf 7852564517) (lf 7852564517)) (lf 3490077)) (node (node (lf 85835946946058649289785356) (lf 95662343831576) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035945575865442498) (lf 105013292859412) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429734148749317144620) (lf 8560280123490093989908) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293533))) (node (node (node (lf 1089541) (lf 117658683621400) (lf 1089541) (lf 1089541)) (node (lf 15570641032) (lf 7822194198753371848744) (lf 15570641032) (lf 15570641032)) (node (lf 12618104422856248672326) (lf 1004418179181199434) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 1062942977796046890) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887652997285959254020) (lf 13087752250) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7852154917) (lf 131952938975276) (lf 7852154917) (lf 7852154917)) (node (lf 1135030266232471708) (lf 882780298319200264) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1958079) (lf 7748524324844804292664) (lf 1958079) (lf 1958079))) (node (node (lf 117108525670547) (lf 7600833256674315042832) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124077) (lf 116562057658446) (lf 4094124077) (lf 4094124077)) (node (lf 1108016365787996358) (lf 909808493555646484) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3391789)) (node (node (lf 990878240020267148) (lf 138546787188760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173398212802) (lf 1004423673115541524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399366828) (lf 13556596772) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342697))) (node (node (node (lf 1105927) (lf 1008913529384468508) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8264979106917989695528) (lf 1417261) (lf 1417261)) (node (lf 136354475983060) (lf 8559919828922833928200) (lf 136354475983060) (lf 136354475983060)) (node (lf 8255266907) (lf 13153894460) (lf 8255266907) (lf 8255266907))) (node (node (lf 1140973575) (lf 138551552344136) (lf 1140973575) (lf 1140973575)) (node (lf 11437512781245968695318) (lf 9298276000423524368428) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2105569) (lf 7453151215494289850380) (lf 2105569) (lf 2105569)) (node (lf 17249018097) (lf 945863681672626244) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429642887) (lf 138548129792016) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 131956428636256) (lf 1564855) (lf 1564855)) (node (lf 136904835915945) (lf 129752305074196) (lf 136904835915945) (lf 136904835915945)) (lf 3522881)) (node (node (lf 1564827) (lf 1135026961187029016) (lf 1564827) (lf 1564827)) (node (lf 8781650092016033906830) (lf 127556167467044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 108856349261860) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 40134926016521) (lf 1008913530189774888) (lf 40134926016521) (lf 40134926016521)) (node (lf 129753983303820) (lf 136350717116456) (lf 129753983303820) (lf 129753983303820)) (node (lf 8191345281055680184474) (lf 828737101985251336) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 127556637229126) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143082815497) (lf 963886881576763476) (lf 18143082815497) (lf 18143082815497)) (node (lf 466985) (lf 9298167915131978907694) (lf 466985) (lf 466985)) (node (lf 1892515) (lf 1044912086343532556) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 14698127515) (lf 11274616856) (lf 14698127515) (lf 14698127515)) (node (lf 11953940559313576148996) (lf 122604673794056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 7748515297854340235284) (lf 16040960235) (lf 16040960235)) (lf 3342667)) (node (node (lf 6509830161) (lf 8264916049926136627228) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020455122562727954) (lf 12819300408) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 1062960569982205988) (lf 16577880275) (lf 16577880275)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 107213926793240) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 7822347314543632957468) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995510293) (lf 122607492825138) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 1044943972181000230) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 1008913530592428078) (lf 11476787339) (lf 11476787339)) (node (lf 837769598262853778) (lf 102266124582956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709890977949) (lf 111059801817096) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 909824989048946738) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 9663873040) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 16107044936) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 990868890009960460) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 85837127663781805736230924) (lf 963865983540641816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259987013) (lf 12819005460) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091627) (lf 311332) (lf 139104396091627) (lf 139104396091627)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 131954482479128) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 9297933724652820332584) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134471) (lf 1062972121699680338) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 120958225186866) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95118293049483) (lf 1135009371618508858) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825508373) (lf 8265069181109560524844) (lf 3825508373) (lf 3825508373)) (node (lf 778327) (lf 7748515291257270468616) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 1044942872669356092) (lf 8658067569) (lf 8658067569))) (node (node (lf 116558702747794) (lf 9297978747454954586128) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723570860061) (lf 117661971955796) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454227497) (lf 1062930883167944724) (lf 62129454227497) (lf 62129454227497)) (lf 3424565)) (node (node (lf 270351) (lf 14630469656) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 122606955348004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 15838576676) (lf 7449960527) (lf 7449960527)) (lf 3342701))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898317) (lf 954855485617012776) (lf 33538124898317) (lf 33538124898317)) (node (lf 1794139) (lf 6789068426640514777096) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 14764703804) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956875) (lf 14362894422) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974287311026) (lf 954858784151896110) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 876647) (lf 666609718449569804) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 1062957271984472132) (lf 3162371) (lf 3162371))) (node (node (lf 10330320810210796666888) (lf 9298275985030361579536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1441222253529727008) (lf 138554572243056) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 136905372803241) (lf 7748434233061047418900) (lf 136905372803241) (lf 136905372803241)) (lf 3227973)) (node (node (lf 1564815) (lf 1135043453861691416) (lf 1564815) (lf 1564815)) (node (lf 16175079569) (lf 1826854) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723048) (lf 129749620326436) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 819749701120606252) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841409253391) (lf 8855446054063609479208) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810525) (lf 990866690986508296) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 127556905664586) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1224996691971784712) (lf 981902379597906006) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120639513) (lf 1135007169977581622) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 8117333081340843999244) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 14698111115) (lf 1116985074618007576) (lf 14698111115) (lf 14698111115)) (node (lf 125358554259650) (lf 122604942032908) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943819) (lf 7748524305053594992660) (lf 16040943819) (lf 16040943819)) (lf 3490127)) (node (node (lf 15100813457) (lf 102265050841116) (lf 15100813457) (lf 15100813457)) (node (lf 120410819158163) (lf 14966882372) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 115456506216484) (lf 16309182643) (lf 16309182643)) (lf 878294295977984016)))) (node (node (node (node (lf 1335431) (lf 107214866432024) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 9298113862040845713436) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295916741) (lf 122607895478328) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 101166478721066) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 1008900880974020652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218709) (lf 129751499767816) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 990893079265771576) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 6346436645261274316816) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 1135023662652096584) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 990868891620835340) (lf 7047274567) (lf 7047274567)) (lf 3227941)) (node (node (lf 88521223348365) (lf 954863182198259736) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477220814650114056) (lf 860288693830090772) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507057823917) (lf 7784939556) (lf 132507057823917) (lf 132507057823917)) (lf 3539297))) (node (node (node (lf 2483200005) (lf 774708756574732316) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 7600842277067709333544) (lf 96218878664843) (lf 96218878664843)) (node (lf 16577650839) (lf 5460866824533992112136) (lf 16577650839) (lf 16577650839)) (node (lf 17249018041) (lf 107764488110136) (lf 17249018041) (lf 17249018041))) (node (node (lf 95118293049477) (lf 589891) (lf 95118293049477) (lf 95118293049477)) (node (lf 7852236837) (lf 8855392013067104190508) (lf 7852236837) (lf 7852236837)) (node (lf 1827031) (lf 945830696323792904) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 127551134302268) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 963849490866438160) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 136353669906516) (lf 4094009373) (lf 4094009373)) (node (lf 66527500509225) (lf 101165002326036) (lf 66527500509225) (lf 66527500509225)) (lf 3522871)) (node (node (lf 10551960966120767406094) (lf 16912449560) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12322920488879339945998) (lf 122607492284452) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 882803388063301668) (lf 16175194319) (lf 16175194319)) (lf 3441009))) (node (node (node (lf 13355835527) (lf 878301994170105896) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 1116985074618269736) (lf 59927477723173) (lf 59927477723173)) (node (lf 104576584825608357357895706) (lf 7748299118475156291592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 108864805060676) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 116559910174766) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 909804095509135372) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 990900777458040902) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345582600) (lf 10469212184) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581699) (lf 9298239993616737894484) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 7231952420594004721684) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162439)) (node (node (lf 2214830105) (lf 756690504137375772) (lf 2214830105) (lf 2214830105)) (node (lf 131956429406352) (lf 122610311200806) (lf 131956429406352) (lf 131956429406352)) (node (lf 141303419347177) (lf 990899676335603748) (lf 141303419347177) (lf 141303419347177)) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 13087637548) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1360147563759845390) (lf 95669054717996) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 68725718605909) (lf 9127116808) (lf 68725718605909) (lf 68725718605909)) (node (lf 140754468946156) (lf 14093811794) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 88520417976457) (lf 1135024766928781398) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614297257) (lf 9298276005921082507318) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315726437) (lf 107761535320076) (lf 7315726437) (lf 7315726437)) (lf 3490065)) (node (node (lf 15944730714125) (lf 94562832187416) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 860288693293219852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 891794097865015316) (lf 15772246187) (lf 15772246187)) (lf 3277139)) (node (node (lf 352291) (lf 10469572636) (lf 352291) (lf 352291)) (node (lf 8043744303020015894674) (lf 14966997074) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 127551134302244) (lf 8389599349) (lf 8389599349)) (lf 10939924496))))) (node (node (node (node (node (lf 90119) (lf 1008913528579162128) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 116558702215196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132995625029) (lf 1564788) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 15570108454) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885787659) (lf 1135001675037114412) (lf 2885787659) (lf 2885787659)) (node (lf 130854635823246) (lf 6863008545114027376684) (lf 130854635823246) (lf 130854635823246)) (node (lf 68725987057693) (lf 93467615510536) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 15570206824) (lf 1056887) (lf 1056887))) (node (node (lf 1204243) (lf 1080987068958376032) (lf 1204243) (lf 1204243)) (node (lf 136351858475176) (lf 138550948364346) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693637) (lf 129751768203276) (lf 7315693637) (lf 7315693637)) (lf 3473689)) (node (node (lf 51129237020685) (lf 1008900880973791256) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 1062972117002059788) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 8117513229723985657876) (lf 68727060930605) (lf 68727060930605)) (lf 3490135))) (node (node (node (lf 1335443) (lf 1597464) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 774711499716657192) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330671253) (lf 1044942878508122180) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 7231952432688632627242) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887580933094851559428) (lf 1135014320695902262) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094058517) (lf 117659287601196) (lf 4094058517) (lf 4094058517)) (node (lf 1008927827197329564) (lf 7748461248061741924360) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023647) (lf 8560172056890246201400) (lf 2023647) (lf 2023647))) (node (node (lf 46731190542357) (lf 6420241635954756255760) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 1135030259721961544) (lf 4094124077) (lf 4094124077)) (node (lf 15638257863) (lf 81367887282196) (lf 15638257863) (lf 15638257863)) (lf 3424553)) (node (node (lf 8117288054694580748428) (lf 123151745351704) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175256455500754599946) (lf 1004413777510744084) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080994218402152620) (lf 491556) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 7822239234749645635624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16711950549) (lf 6789032397843495747592) (lf 16711950549) (lf 16711950549)) (node (lf 8389615723) (lf 127555697705016) (lf 8389615723) (lf 8389615723))) (node (node (lf 774704907278172292) (lf 119859854393416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796967) (lf 9150593961442522431532) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922144) (lf 6567707499954620760076) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050873) (lf 891820486144081988) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159251) (lf 116557896908816) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 138552827412566) (lf 8389107741) (lf 8389107741)) (node (lf 108807751488355205353373736) (lf 115458653700116) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440961)) (node (node (lf 1826977) (lf 1117009263874179096) (lf 1826977) (lf 1826977)) (node (lf 16040714439) (lf 122609103093796) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 97864319909924) (lf 16040911023) (lf 16040911023)) (lf 3277173))) (node (node (node (lf 40133315338245) (lf 927848736896958504) (lf 40133315338245) (lf 40133315338245)) (node (lf 11611226252) (lf 119858042454056) (lf 11611226252) (lf 11611226252)) (node (lf 138003407855819) (lf 765686706262540296) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558109) (lf 13154287684) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 7600842263877932630150) (lf 954876383787122766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655833) (lf 8265096203806836424750) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 76973598867468) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 1044950570056351826) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 774711497837576216) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 860268901815189512) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 1062930883168141332) (lf 7315742763) (lf 7315742763)) (lf 3244363)) (node (node (lf 270361) (lf 774704902646890524) (lf 270361) (lf 270361)) (node (lf 102158438020456222141603906) (lf 1062972119015325738) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 108859436351524) (lf 1990771) (lf 1990771)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 107212852920344) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 131951865233436) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 1004413779524010034) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 891813885987192870) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 13087653934) (lf 10403029131) (lf 10403029131)) (node (lf 102816619585683) (lf 8264961094718503436332) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492372788973043740) (lf 9127297032) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974959) (lf 97864319991858) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 1135043458626453624) (lf 10134659219) (lf 10134659219)) (node (lf 11585104750433446281242) (lf 14362001480) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6778560549) (lf 8117396131735627300876) (lf 6778560549) (lf 6778560549)) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 11677319192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 963883583311200390) (lf 122605478903828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314407980) (lf 990873289667346452) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3318163))) (node (node (node (lf 872488965) (lf 117660831105048) (lf 872488965) (lf 872488965)) (node (lf 127555698237576) (lf 7895981175048344272936) (lf 127555698237576) (lf 127555698237576)) (node (lf 12617996332616565440534) (lf 1004423676739420234) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 101167015591986) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887652997286160605188) (lf 1008913531397734458) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7852154901) (lf 136350985551916) (lf 7852154901) (lf 7852154901)) (node (lf 1826911) (lf 891787497708158984) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 8560181064089500958776) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 117108525670533) (lf 8264916043329066860560) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 119860592590926) (lf 4094124061) (lf 4094124061)) (node (lf 1908841) (lf 945837291111481364) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 990879889489035404) (lf 13825064984) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981897982089117834) (lf 105013293514772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 14093533220) (lf 1957999) (lf 1957999)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 1116982328255512604) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898341) (lf 9297996775047603634216) (lf 33538124898341) (lf 33538124898341)) (node (lf 16644751572) (lf 666607514057605128) (lf 16644751572) (lf 16644751572)) (node (lf 8255135803) (lf 13288128572) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 13826023502) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968597014) (lf 100067235512366) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843361) (lf 7748299120674179547148) (lf 1843361) (lf 1843361)) (node (lf 17249018081) (lf 8560280149878373056580) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429905047) (lf 9298113855443775946768) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 136354475212896) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 9933062164) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 1826971) (lf 1080987063388209176) (lf 1826971) (lf 1826971)) (node (lf 16175079631) (lf 129757338239012) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242088) (lf 115454224334884) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 1080956280485314600) (lf 40134926082057) (lf 40134926082057)) (node (lf 129753983303820) (lf 138549740404776) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956933029675162) (lf 74770817515528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 129755660517446) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035172900632860393480) (lf 1008922877850550356) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 466969) (lf 9298276001523035996206) (lf 466969) (lf 466969)) (node (lf 1990891) (lf 93467883945996) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 12550627475) (lf 927833887449874456) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 1004413776705437704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 8117450179329202356244) (lf 16846266603) (lf 16846266603)) (lf 3359055)) (node (node (lf 794657) (lf 95667980976156) (lf 794657) (lf 794657)) (node (lf 120410953392339) (lf 1564732) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 111058459639844) (lf 16577880243) (lf 16577880243)) (lf 89619861536784)))) (node (node (node (node (lf 1597573) (lf 107214061027352) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 7896134290838605381660) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045589) (lf 105015708975160) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 108859436351526) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 837769597188259894) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322978) (lf 7822257251347178405932) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103053766869) (lf 115457848393736) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105583) (lf 945853786067976242) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 1134986279256260624) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 16643981384) (lf 138001260109979) (lf 138001260109979)) (node (lf 129757943210180) (lf 1062926485121630220) (lf 129757943210180) (lf 129757943210180)) (lf 3522847)) (node (node (lf 86322065875085) (lf 1135002771930857496) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 14966489108) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 4026843172) (lf 132507057873069) (lf 132507057873069)) (lf 3473761))) (node (node (node (lf 1409392645) (lf 136352529055768) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 6715398561528040243240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134423) (lf 122609640308818) (lf 14430134423) (lf 14430134423)) (node (lf 16712130745) (lf 127555295051826) (lf 16712130745) (lf 16712130745))) (node (node (lf 86321394720901) (lf 1135014320964337722) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852204069) (lf 9150512896649229615148) (lf 7852204069) (lf 7852204069)) (node (lf 778319) (lf 8117450172732132589576) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 1044943972181000252) (lf 8658067553) (lf 8658067553))) (node (node (lf 116558232961156) (lf 7822257235954015617040) (lf 116558232961156) (lf 116558232961156)) (node (lf 499757) (lf 119860995244116) (lf 499757) (lf 499757)) (node (lf 66528037642313) (lf 81371645378580) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 221207) (lf 15033171992) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 1564708) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 950308) (lf 7449731119) (lf 7449731119)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 774711505823563816) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 963862685005971496) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133398278219) (lf 666607515668217864) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 15570108476) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 14630469667) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 1008901980485648430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 9395535884) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 7748542346939895201862) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598996) (lf 756690501989793816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 175930450870304) (lf 8265105228598277226574) (lf 175930450870304) (lf 175930450870304)) (node (lf 1117024664621465828) (lf 8560090972305744085012) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260741)) (node (node (lf 1826959) (lf 6346436651858344083484) (lf 1826959) (lf 1826959)) (node (lf 16107962574) (lf 105015306240038) (lf 16107962574) (lf 16107962574)) (node (lf 132507192107241) (lf 7785119780) (lf 132507192107241) (lf 132507192107241)) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 837764099630121004) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049810471) (lf 9150593959243499175976) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555817045) (lf 1044909887320260616) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 13556940874) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 79724190736521) (lf 1008923977362178134) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 116560447045686) (lf 3825541145) (lf 3825541145)) (node (lf 1990819) (lf 97865930522636) (lf 1990819) (lf 1990819)) (lf 3375377)) (node (node (lf 14698373275) (lf 1134999473395925016) (lf 14698373275) (lf 14698373275)) (node (lf 116561454579844) (lf 1004396184787566604) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943787) (lf 8117459186528457113620) (lf 16040943787) (lf 16040943787)) (lf 3539279)) (node (node (lf 123156108116112) (lf 8264979100320919928860) (lf 123156108116112) (lf 123156108116112)) (node (lf 133605092909203) (lf 13289119814) (lf 133605092909203) (lf 133605092909203)) (node (lf 1126035163082014898) (lf 1044956066809085988) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 774708755769425936)))) (node (node (node (node (lf 1597575) (lf 13086818328) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 9298239962830412316700) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295916693) (lf 122608834625596) (lf 14295916693) (lf 14295916693)) (node (lf 9150697582724241866934) (lf 11408998442) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 954870335600754742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107699) (lf 1116987273641525292) (lf 4094107699) (lf 4094107699)) (node (lf 123709890928797) (lf 9127755784) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056431) (lf 101162854875192) (lf 2056431) (lf 2056431))) (node (node (lf 14161436819) (lf 756683907067609104) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998078618) (lf 1135024762163740744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 8707908114877520871436) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 121506840682645) (lf 1116992771199516696) (lf 121506840682645) (lf 121506840682645)) (node (lf 1477237857281687560) (lf 122605479100436) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 139104396091565) (lf 11408850980) (lf 139104396091565) (lf 139104396091565)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 819744752848519196) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 7895990182247599030312) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798001593970114710) (lf 630578717038575624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712016057) (lf 108863999754296) (lf 16712016057) (lf 16712016057))) (node (node (lf 6346382602072256233604) (lf 1597512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7852236821) (lf 9298113870836938735660) (lf 7852236821) (lf 7852236821)) (node (lf 1827023) (lf 8560280116893024223240) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 129750157590588) (lf 1056889) (lf 1056889))) (node (node (lf 3691192343) (lf 981863889644355600) (lf 3691192343) (lf 3691192343)) (node (lf 8389107757) (lf 138552693194836) (lf 8389107757) (lf 8389107757)) (node (lf 108807751488355205487820840) (lf 9932603412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359035)) (node (node (lf 1319067) (lf 954876376337989656) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 122607894986788) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 891810587452260388) (lf 16175194287) (lf 16175194287)) (lf 3457393))) (node (node (node (lf 13355901063) (lf 837761900606865448) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1134999473396187176) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733439179) (lf 8117233999950018412552) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 115461874925636) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 16107724912) (lf 13892706443) (lf 13892706443)) (node (lf 466999) (lf 123156980039726) (lf 466999) (lf 466999)) (node (lf 1925349) (lf 945832893064970252) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 945866980207509578) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 954848888546885656) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 9298276023513268551766) (lf 614467) (lf 614467)) (node (lf 1117024664621465768) (lf 7748461254658811691028) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342663)) (node (node (lf 2214830097) (lf 92369446043676) (lf 2214830097) (lf 2214830097)) (node (lf 16107962512) (lf 12818743334) (lf 16107962512) (lf 16107962512)) (node (lf 16175177961) (lf 1044942872669356068) (lf 16175177961) (lf 16175177961)) (lf 3441021))) (node (node (node (lf 92368171745412) (lf 981879287706239020) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403384971407) (lf 7600842279266732589100) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398294557) (lf 828737101985267720) (lf 51133398294557) (lf 51133398294557)) (node (lf 140754468946140) (lf 127558113624156) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 9731940489) (lf 1008926176385433690) (lf 9731940489) (lf 9731940489)) (node (lf 12416630952) (lf 12482838586) (lf 12416630952) (lf 12416630952)) (node (lf 7852597349) (lf 108861046964236) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 33537051025429) (lf 11543085080) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 122604942229516) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 7748542319452104507412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293523)) (node (node (lf 417827) (lf 954848888547246108) (lf 417827) (lf 417827)) (node (lf 8929188018558074372242) (lf 14967079004) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131093) (lf 129750157590564) (lf 8121131093) (lf 8121131093)) (lf 13087408144))))) (node (node (node (node (node (lf 155655) (lf 1080971122617221136) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 117658213859356) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045651) (lf 950367) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 97860561813542) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033271307) (lf 878301994572759086) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 819749695013699628) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 765686707470549000) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 15838642284) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 1117015865977405536) (lf 5570207763) (lf 5570207763)) (node (lf 16644513960) (lf 9298239979323086733370) (lf 16644513960) (lf 16644513960)) (node (lf 7315693605) (lf 9396191244) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 51131384569877) (lf 1116987273641295896) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 105012756643852) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 8560235087493820203028) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139))) (node (node (node (lf 1597587) (lf 113262784528408) (lf 1597587) (lf 1597587)) (node (lf 12349415560) (lf 94569274638376) (lf 12349415560) (lf 12349415560)) (node (lf 990909030104334484) (lf 107764958265412) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872528070710259515496) (lf 828755797709619242) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887652990688889487364) (lf 107214866546746) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852236851) (lf 119858310889516) (lf 7852236851) (lf 7852236851)) (node (lf 1135030266232520860) (lf 8560117987306438590472) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 8707746009480191049784) (lf 2023615) (lf 2023615))) (node (node (lf 5704458261) (lf 774698305577123856) (lf 5704458261) (lf 5704458261)) (node (lf 4094124061) (lf 1135039055815114824) (lf 4094124061) (lf 4094124061)) (node (lf 16040911047) (lf 882786895388770324) (lf 16040911047) (lf 16040911047)) (lf 3309867)) (node (node (lf 990879889489084564) (lf 131948912115736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175328513094792527882) (lf 945860935041040404) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399415980) (lf 13153894436) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 8264961092519480180776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136354475983060) (lf 630578718649188360) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615707) (lf 129754720993336) (lf 8389615707) (lf 8389615707))) (node (node (lf 774704907479523460) (lf 123158389325896) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 30239992635415) (lf 9298167914032467279916) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843421) (lf 6789068428839538032652) (lf 1843421) (lf 1843421)) (node (lf 17249050865) (lf 8560235113882099269700) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642899) (lf 119856431841296) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 123159932829786) (lf 68723570745373) (lf 68723570745373)) (node (lf 136905372803303) (lf 120956211920916) (lf 136905372803303) (lf 136905372803303)) (lf 3473729)) (node (node (lf 1269911) (lf 1135023662652096536) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 122609640030244) (lf 13893165199) (lf 13893165199)) (node (lf 16040714415) (lf 101159096746020) (lf 16040714415) (lf 16040714415)) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 963877533915988008) (lf 22541666230281) (lf 22541666230281)) (node (lf 15839109290) (lf 123156577386536) (lf 15839109290) (lf 15839109290)) (node (lf 138003407855771) (lf 9127100424) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 115462009143366) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 1008919579315667022) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 8855392014166615818286) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 9395552268) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 1044956067614490716) (lf 3227913) (lf 3227913))) (node (node (lf 10537361547) (lf 819747494782369816) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 122604673597448) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 81371645575188) (lf 7449960523) (lf 7449960523)) (lf 3260747)) (node (node (lf 6509830169) (lf 94568469331996) (lf 6509830169) (lf 6509830169)) (node (lf 102157552558725185994768402) (lf 122606955954218) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 945866977925742628) (lf 7852679251) (lf 7852679251)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 107213658325016) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 136349911810076) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135158293) (lf 1004418177570586674) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 891820483057057830) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 954870335063883822) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 9150404810258172526636) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492374438441811996) (lf 107761266884616) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14093889000144529899614) (lf 882803391284674610) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10403094675) (lf 702640708586242064) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446215706) (lf 14630469704) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15906709733) (lf 8560117989505461846028) (lf 15906709733) (lf 15906709733)) (lf 3359007)) (node (node (lf 85837127663781805736280076) (lf 927837185984806936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035941177349128326) (lf 105013292875796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788191944845590572) (lf 1044916485195890708) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 119859854393368) (lf 1409359877) (lf 1409359877)) (node (lf 127555698237576) (lf 8264916056523206393896) (lf 127555698237576) (lf 127555698237576)) (node (lf 12618104422856248672278) (lf 1062972121162809418) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 11945869362) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86321394720907) (lf 1080966176089964602) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094107685) (lf 138550008840236) (lf 4094107685) (lf 4094107685)) (node (lf 794719) (lf 1044909887320457224) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 945857084602859576) (lf 2105473) (lf 2105473))) (node (node (lf 85771907383428) (lf 9150359758868735950864) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389107771) (lf 123159127523406) (lf 8389107771) (lf 8389107771)) (node (lf 62129454243913) (lf 990873288056274964) (lf 62129454243913) (lf 62129454243913)) (lf 3440943)) (node (node (lf 270363) (lf 14227767320) (lf 270363) (lf 270363)) (node (lf 1053955576127045770) (lf 122605479559188) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 14764703780) (lf 7584211023) (lf 7584211023)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 1116999920441557020) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 11274879016) (lf 24741897609229) (lf 24741897609229)) (node (lf 16644833494) (lf 81372987424776) (lf 16644833494) (lf 16644833494)) (node (lf 16980599027) (lf 13556596796) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 14227767331) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 7822257252446690033710) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 8117234002149041668108) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 990899677946413124) (lf 17248952545) (lf 17248952545))) (node (node (lf 963870385950048390) (lf 9298122862643030704144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175925887434784) (lf 138553498501216) (lf 175925887434784) (lf 175925887434784)) (node (lf 132506789388457) (lf 7231925398996240449556) (lf 132506789388457) (lf 132506789388457)) (lf 3178821)) (node (node (lf 1237135) (lf 1135030259721961496) (lf 1237135) (lf 1237135)) (node (lf 15101190289) (lf 12818743332) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 120952453562404) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 1080971124227833896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15839109260) (lf 8265096200508301541416) (lf 15839109260) (lf 15839109260)) (node (lf 9224371956933029609626) (lf 882780298319003656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 13288505414) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10035172900632860393480) (lf 1080980471888609364) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 991289) (lf 12214403126) (lf 991289) (lf 991289)) (node (lf 1925315) (lf 6789167508031340363788) (lf 1925315) (lf 1925315)) (lf 3244301)) (node (node (lf 14698111123) (lf 954855485616750616) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 122604674252808) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 8560172037099036901396) (lf 15906726091) (lf 15906726091)) (lf 3440975)) (node (node (lf 10805813393) (lf 7822203199355556839452) (lf 10805813393) (lf 10805813393)) (node (lf 133605092925651) (lf 778300) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 990907372917112868) (lf 16846315731) (lf 16846315731)) (lf 107212047581200)))) (node (node (node (node (lf 1138823) (lf 100066497314840) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 8265096193911231774748) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135043605) (lf 122607895019576) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 111058459639846) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 878304194132918326) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 11543314476) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733455517) (lf 120955406614536) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 1044932977870307378) (lf 2105567) (lf 2105567))) (node (node (lf 14161207443) (lf 85771570872336) (lf 14161207443) (lf 14161207443)) (node (lf 138001260044443) (lf 16912449608) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 76973599064076) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 121506572230805) (lf 100060390408216) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 860285395295158292) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 120952453382180) (lf 139104127639725) (lf 139104127639725)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 138551552344088) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 783718698971414568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16577650887) (lf 122610311397468) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 129754318340146) (lf 17249018089) (lf 17249018089))) (node (node (lf 95117487743109) (lf 589859) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852204053) (lf 9298086849239174463532) (lf 7852204053) (lf 7852204053)) (node (lf 1843423) (lf 882780301540491272) (lf 1843423) (lf 1843423)) (node (lf 1056893) (lf 108859436351548) (lf 1056893) (lf 1056893))) (node (node (lf 954848892909928580) (lf 9664266256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499741) (lf 123159530176596) (lf 499741) (lf 499741)) (node (lf 66528037642281) (lf 6789167512429386874900) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 221199) (lf 16107044888) (lf 221199) (lf 221199)) (node (lf 61028197556295) (lf 778276) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 828760191729549348) (lf 16175194347) (lf 16175194347)) (lf 3375473))) (node (node (node (lf 10134560903) (lf 783718705078321192) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 1008898681950765096) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278171) (lf 7231790284410349322248) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 15838576700) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 14631329882) (lf 11745239183) (lf 11745239183)) (node (lf 1107989974287310998) (lf 1135002771931070510) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 942187) (lf 76969840771084) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 8117513257211776352326) (lf 3219847) (lf 3219847))) (node (node (lf 10330428896601853558792) (lf 774704900767711256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175930450837536) (lf 9298276019115222040654) (lf 175930450837536) (lf 175930450837536)) (node (lf 9150666052579048063144) (lf 801722105317441556) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 6715371533333206204444) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15034073232) (lf 14965768230) (lf 15034073232) (lf 15034073232)) (node (lf 16175194349) (lf 891820483057057828) (lf 16175194349) (lf 16175194349)) (lf 3375485))) (node (node (node (lf 756683911430455428) (lf 107213927022636) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1360112928808026126) (lf 9298167911833444024360) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 68725987057755) (lf 1062924286098178056) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653533) (lf 120960372670546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9731956877) (lf 1080981571400237142) (lf 9731956877) (lf 9731956877)) (node (lf 8120639529) (lf 123157516910646) (lf 8120639529) (lf 8120639529)) (node (lf 8929278100447367282850) (lf 101164465455116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440913)) (node (node (lf 8043618171440365453450) (lf 783720896249823256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 12818939916) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 8560181044298291658772) (lf 16846250187) (lf 16846250187)) (lf 3162451)) (node (node (lf 303139) (lf 8855274910680699322396) (lf 303139) (lf 303139)) (node (lf 133605361344659) (lf 13557555274) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867123) (lf 120954064437284) (lf 68727597867123) (lf 68727597867123)) (lf 837759150552727568)))) (node (node (node (node (lf 1204363) (lf 286744) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 6420241649148895789096) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832804037) (lf 120959097602108) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 107763548586026) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 981884785264377910) (lf 1155085) (lf 1155085)) (node (lf 3825623077) (lf 1135001672419442732) (lf 3825623077) (lf 3825623077)) (node (lf 139103322218653) (lf 801715508247674888) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 7305793459875714990136) (lf 2056415) (lf 2056415))) (node (node (lf 1220629) (lf 92368640737296) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1008926169741606984) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 1062926485658894348) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 121506840682637) (lf 12482723864) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663051) (lf 882810540257738772) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 990885382684229668) (lf 139104127590573) (lf 139104127590573)) (lf 3195235))) (node (node (node (lf 9463472261) (lf 878301993364799516) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 8264925063722461151272) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101255893) (lf 630578717172793352) (lf 15101255893) (lf 15101255893)) (node (lf 1153058410315186360) (lf 111063023042616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 702640716170477700) (lf 113262784528456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852040213) (lf 8265105209906579554348) (lf 7852040213) (lf 7852040213)) (node (lf 1843297) (lf 990866692597579784) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 7453376426261984362564) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838675991) (lf 1008885487811231760) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 119861129461846) (lf 8389107741) (lf 8389107741)) (node (lf 108807456308923179341512744) (lf 107762072190996) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935)) (node (node (lf 1319063) (lf 1135020364117164056) (lf 1319063) (lf 1319063)) (node (lf 13893198023) (lf 12818284580) (lf 13893198023) (lf 13893198023)) (node (lf 16040943823) (lf 909824986230177828) (lf 16040943823) (lf 16040943823)) (lf 3482023))) (node (node (node (lf 891795199122014343) (lf 107213658587176) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 59927477723149) (lf 113260972589096) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510733439131) (lf 8559955857719852957704) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 120959433146436) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 16644595832) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 131953073193006) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 990868890009763852) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 990902976481296458) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 981870486713761816) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 9150666047623862812768) (lf 680003) (lf 680003)) (node (lf 1117024664621449384) (lf 8117396136133673811988) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424585)) (node (node (lf 270365) (lf 9297915703657241051164) (lf 270365) (lf 270365)) (node (lf 1728595) (lf 14966226982) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 1062957271447273508) (lf 17248952557) (lf 17248952557)) (lf 3539325))) (node (node (node (lf 92368641532038) (lf 1008900885470511148) (lf 92368641532038) (lf 92368641532038)) (node (lf 104465350082702) (lf 8264925065921484406828) (lf 104465350082702) (lf 104465350082702)) (node (lf 68725718605853) (lf 990866690986524680) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 129757136912476) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10805715085) (lf 1080983770423492698) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475176) (lf 1135009369000837178) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258181) (lf 115458116829196) (lf 7047258181) (lf 7047258181)) (lf 3375385)) (node (node (lf 51129237069837) (lf 927836086473162776) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834058006599) (lf 1004413776973873164) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 8117477200926966628372) (lf 1941613) (lf 1941613)) (lf 3342675)) (node (node (lf 1400995) (lf 1008892084880998428) (lf 1400995) (lf 1400995)) (node (lf 8929206032956583854226) (lf 15570821224) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566549) (lf 12348489766) (lf 8389566549) (lf 8389566549)) (lf 954870333050617872))))))
set_option maxRecDepth 524288 in
private def p27154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4638a81ba8e1f1c440dd46e18e1e06ea005c6e100151b7636e800a8db31b6400546d38da6002a215c4b3085510be259842e885b12cc2164431896610c21dec4b507790e961ae83a487530d741d443a386ba0e8a1f5c35f07d53f5625784c2898312bc260437b86c20dea7e9c1ed1f793ec61a48fb086f30d841bc4139897204e2524c1ff14913e561a48f949f3f0d9c7cf4f4d8d863d327b1c3651ec53d9e2f98f669ea70d947a94f2b84023caa7adc3651eb50dde1b083769e470d347914fd1808e3c2a788c5111e213c761a48f1c9e0712647814f1780923c5a140c34d05010f2e25e83ca848307fc120424583fe0912121c1ff048511a625c846886eb0d841ba437386c20dca1d9c36507650eb61b283ac87570d941d54efd84023bf2169c34b05a50b5e1a582d685b30d2c16c432186920c8218dc34906350c661a48318848f07fc123429384020a4a14bc201052d10061b3840087f70d9c1fd439186c60e4221ec4bb08790b561a582d48537080414d429584020a5214cc201053109260ff8248871f0d8c1c7438b86c60e2a1c6c36307190ebe1b283ae87630d941d843ff86ce0ffa238c4b908e111b625c846c88d712e4235446f897211ba6dbc3651b6d0fe61b383f89f1b07fc7c641ad840206b27e7c0470ed13f366da84171b4d3f2e3c987038f9a1c0a7e4cdb50cce36ba392c7cd0e491e163cc87848e6f1f3439b4fc78b7a178a7e2c06719153f0e0b481a29f831084099437b8a260dea7dfc5930b3213da06dc0df01b600a21b6c35906d93ef625786c309853eee6a38e53030634023d4c7a912d20b9452047a985ea1ea27dcc653093219f21fec36707f93ede19d84831f413ed61a680d71e453ece20b840f1d8d1c363a6870c9f4307b47d04fb18caa0c6a262c4af09890de602183789f5f16e42db84f69f5b1e4c3e5c7cd0f953eae17b896785f20b9c4b34fa99b1a3b3c2068ee2933b1a4c34d867887fb17cc1fe4973933a25ca7d3c1670166068a7d2c6c70b3a19ea7d1ce651a9a103473d43fd823a0ff27d0c4af0d86130c7a8835494930d942bd84f6863b0d2418e47298e7e1ca24cec2f505ca29224b9c99d05c625ca7cfc11307fd3e7600a801d00ed3e6e25d84b708950fe625c84bb07f13e6612f8cd49f2f0d9c08983fc9f2b195418e4f498d8e3d224cbc36707f91ea617189968dd31ea43c686e89f270d8c292838e863f0d2418f4f918692195418f4f8f82d206a27c6c57b0136091a7c5c49f07b93e2635885fb0ce10a161a682849f0f13fc2a045c5850217142e084f686d30d641b44f8583f6021411b4f83926e27ec0518a969f030e6427f836c9eff14141b747578f1a1d5a7beccb9197e102c65a4f7b89ca139c3304f79825206327bbc5b1019a09e23dcc7d90fb61ee27bac6b503da3dce19e83549ee316c42c285d09edf1adc1a94f6d8a0619a42c74f6b818e1b143564f698c6618e43564ed3955216145a74ddf9bbe142c2838ed29bbf377c2818de09ecf047420046e58dca1d427b2c03306d53d8e04883ac9ec312ec2d5802902ca075a7afc7410e5b1f8c3964f5d8f221c263ed8708818f194432784f68187030c00780c69eb702441d74f598aee0ebc1d580210cae13da7abc1b701e13d562d885d29ea702441d84f518e921e5e3cc87969e9f0b8c7a6c1ed06ad3d2e1a4865d1e9316dc3564f4789720d2432f86ac86ef01241bb41ad8be6047414b41ab835606f40d647d5812e13ac27484e5049205b401446e58faa1b927a2c6550d593d0e36386789e831ebc38d4f3f8f021f8c37f4f3d843e081279dc4e109b60e3a79cc5630b153cde2b282570b153cd605e81950336075a3a9c7530f5f1f1c3d747638ec61f4c3a74f338b960f62798c7630fa61c5a797c017001e3cb607e80789e5717c432f82989e531d8c3e986ec9e4f05643168f258e0e1e643e74f238b7a0a1209cc65308d904ce09c80110265020604780bc80ff0204006807e9e3f15542c8c6310c6e1ab22c6c3651e3d13462c884d10b193c863bd812e9e3f15ec04d83ae9e3b197418d4f1b89a614fa3bdc10f021a075a391c5410e431dec3904283869a0a0a341c4bd0b8e0f2a340c6810d221a0a371c6e30e453c6634785d30fc21f8c3db475b8fa61d8a36ac6d50eb51dee3e987a48db71b6c3bd47a78a360e0236bc6d70f4d3c5e1b0842306e93c562c78f138ec61f4c3d6476986c214441bb427f869a09fa36fc6df0ed13c462118f0f86c20de2786c7d30e413c2e1b083769e1314742a04f078f2a1be63df86f88b57051c0a580288b4f16ac26e85a69e0b05240a280289e07194c0b5846c9e0303340794eff8e7a1f8c3eb4efd82220a5a77dc07300ea00a277cc2ef05ba0bb44ce4ef799da09747114ef599aa36cc779c2571b39375612e8d069b7306fc0e381a89b6f059c0b583b0853f07040e481a8840b07dc102429d853a3a246dc8dd5053e3a3214ecdb705620a741578dc49ddf3bbc15882af1b693bc646b83e111a536e615082b51b713a2e6d282ab1c5d3a266db8e889b93044401484f3053136de6e482a7057636da6e4cdc905463a2a777cda305763922744cdc71d120aac74e4eed85da0bbc41a4c3b808a04da017c02f187600b40188cc0987700bc6268037187500be0178035007630f212ac25f04aa33b2775c25504b63672774c1ed06a5) (ReplayFast.packedGroup 6 0x44162d885d0a2070ce47b751018c921e7a808c1e9202140ae815820487eb139c1c783f4a1ff07fc14043f587ea10f287ec6cb0aa6178a2f6c5f10bd943ee26383d6a1f3181431350f78ae2168287ac6930d46178a879c605027e10c21b4c04d006601c43728368a1e305d432f846c9f031ad47c050ef81a603540144ff39fe60d5a876c61905b143ae36190e983d61312166c60902860b32735ce6b072a3982873c21b1b6143966458e45043e368a871c08f0189435e17490d6a1c3340c12e8db0a1bf33dc12e8da29da73b4c5a54a738a6a29ca86ec14d0879258e23b8962a1b7079c0ac50d98c0a18a2545c13d027e2a2a86bc13d2199046e0b281a2822f046c08b81d6a1ab0fb422750d3808601f2868c3cb07a9433e007801700f9433635d902f83ce40ba865c00d002e0312864c1e506721adc1768352a18f0d240b481d6a18b05a418f506780d2419a861c24f176943066d28cf9049e38720bfc14302fd42fe851829ca17b023c85d5089a1120daa85dc5710489116e326845aa17305a47ca50b7893e07c47c750b583d23ddc360872d0e820d5a2afc16108fa3de22aec55d09b6157a7abc1dd0df61c2c7ab50b383d640a681480f2a16312bc09f878f8f1e1312857c04d041542b61ec90998b8e4262855c1cf05b142a603481588ce7191c33950a785563272852c04100f11dc63b88794a143050c85050a382220a4a7c0cfd51f0219c2850c4b30c120a24165873b0d1d427e2008426a13b036c142509b86ce0d94235509981c60a120bfc609059503be37c817f01dd425e00c812ea06b17fc0948d8c8eeb40d43b747118e221dd2386c16f03ad063e386818e8e1f1c0c38746dd809a147436e4081808a020284ac70d0ce1424e140827f0d46073c16b5091840e0b7c6ff508f84723f660718fd8a11b029c845c6f30eb142262a090878dae1d42842c0610a5a08b2841c04706f542063bd8134a0ab0d2482a507f80823d64014507d80860dd283dc70320f31d141ab507782d6124c0d45075822204d2146c23d051941ce3c18792a0e30d540c7870b0e910a361468028a0df05940b38efaa0db131c64b506b816a3d82187c15f061d41a60b2816700510c3e199830ea0cf04f40ac4f998a7201ac7cc46f78dee03ca832c1691f21418e0b2812b034d3f2e2628fcb02b5418637987b2a0bf1b2432a867ea0bb044c20e8134a0b71db41dd50598466387282bc6130d59415632c831d0bdb17b435650538b6a09e2828c6d70e31413e01c80aaa09b016403c504b8cba0c7a824c33f0d6e0d52823c0cd01e1411634e831e861f192418750438ae2090a820c1ed0d86131281fc6b706aa40f6339903b8f8a1d0a81cc7610f2940de119830ea06b1e0c218503380d203ca141c0c9036e0a0a818c1eb00d240be2628fcb02b140b60238374a01b1b0480645c184fe0a142e082468def1c0c37b502b8e3e1d62814cf070989409e1a98fe302b1409678282d6a04703441de50218cbe11c280fc59b09ed407605b80b10051406e1bf86092033050c2185017819e0ef41cb85d2a02b03348085013808a02fa808c3551fe603c2807c5b1201b3fe4805cfe70ba11c3638687dea013058c326830e88b7058c22d4f579eae063a803c51306e5401609f8158a00705ac23750018b5e0eea7ffc06b01e53f867a0858e8fcb3f942e847b78c921f942d882330f6e1cb439e8fe104f13ff6092818c85070c3c11882829ff707847ea4ff983be3fd27f7cfef1fef1d243cb84c49feb1b041aa4ff38df61d227f8c0d705053fbe36183549fb7035c7ed4fed8f7a174a7f5c09101893fa62d7837f07793f9e3a587c29fcb3f7c2624fe38e0e1d227f0c1b7061d3f7e3cb87c09fbb1bf40794fdb8b7a0a0a7ecc5c705053f5e2da827a9f5714441b94f9981e61bf42e94f818f8a1e427bfc2191b613dc63a487971fa53d9609f81548f1f1b843c74f5980aa015c0eb46dd8dba1c4a7a7c1bb0f451bf637e87c29e93033c0794f358d6a12147ea4f01881634fa6e4cc4d081e31e24b9c5bd05011fae08e85f305311fa60068019026d1f9e0228f348b8b0d342e244c38d76130a3f2c6b31ee11f8e1008dc88fb700cc7c047d98ca23d223e9c25b1f311f367d589728f8f0d647bf47bf86b23d923d3c35b0f4d1e663618f4e8f1b0d947ac47878d8a19f211bc1fb046d08d60fd82348e9b07a4780438386b60e0a105c1f9041508260fc8208874f0d741d3436b86b20daa1b7c35906dd0fa61af83e887030d6c1c043e586be0f921f3c35f07cd116e258845a877712d41dd47118e9a1c423a5c74d0e951cee3a6873a8dfb1d3437e41bb8f3206ea385c7990e151dce3cc87728e7f1e643c346fb8f321bea383c7990e0d002e39f800a8e3f1cfc38f46f38e7e1bca375c73f0dd51b763c686dc8f171e343c546f18f1a1bc23bec78d0ef91ef63df87bc8ee31efc3b847618f7e1d82398c7bf0e611cce3e687328f071f343c1475f8f9a1d7a3e2c7db0fb11cae3ed872a8f3f1f8c3cf46e18fc61b823c0c7e30f011db63f1876c8e7b1f8c39e47358fc61cd23dac7b50f891e263da87888ecb1f1c3b246ef8f8e1bba3cec7d30f391b4e3e986d28eef1f4c3bb468f8fd61a3a3f0c7e50d1d1e8e3f4868e8f431f9c347479f8fc21a3a26cc79f09b11e763ce84d88e2b1e8c26c47138f4213620ddc7130375)) (q (ReplayFast.packedGroup 6 0x3322669c053041133260248043189d32c62ee85a098d3021c8b74c5198a20aac1568c4c98a3314415f8c6898ab135c1f548cf80863272005c00b06e51e2e32984688a63115459a43e38ae216921b8c56f075d00ae2bd83b08017011c02180490056003c28983710a22002c1f1840f0a6232c46e44531801e00ac1f18531081e366a298c00f00560f8c20785311b691dfe26383d48a63003c01583e30a62103c7434531801e00ac1f1840f1d76087c27c825d040a1c5c38e86d50eb61bc4207840909ba14c41d783b51b9645e473745319d0214c407390fb1cea0ed46e145319cea0fa604380a687c70f8c6b143e788a2114c36586ac87c70fa426e84f919860f8c1f384dd09f234842988d428dbf128c0b584aa8b17128c255816b08e114c61d7821f04ba081438b86d5076a372c1df8d4088a71144307844887cf34cc6c083e7075e1c5c1da86d51b960efc6bc43e387c6114a1f3c21f07cd0f8e6908563010e087c12e82050e2e1c7438d875b0de21ebc6e180a71e66162a005c02b001e00346e8800b07d20f8c6608cd3057633221f1c3e308a7364469982bb1ac90f9e10282591ac90f8e26e84f909b60d7c1f18d350bce3adc694838f072245e41da84291a56158c6e18b0b119e1d9c36f87b50db61c4c1f2853108a611543008b3b1a5e198c22184a287c7087c12e82050e2e1b543bf83e31b060ebc1df83b51b9635ea1f1c21f04ba081438d87af0e3a1bc438b875b03ee0d7c043856307ce1e2c1f183a88eff087c12e82050e361ebc38b81f706be179c3bf8d430f17158c3ce858b0a5e2c2a3bfc5e7043e0974102871d0f161c5c3bb86d507620ebc22983b507d60f940038429072245ec22484bf098e35d4333848887d3313463082bb18a9002e008800d00160fa43bcc2bf0dc70af463643e99c2e1b8c15f85e7020e1dfc15684db07d21de43b28dbe9b97146c1cb804f070136fe26d8b0b072e36f41c79179076a36fc6e1c0870ac60e9a1f4c3e908520e4475b8dbc8eff0ab46e146e3857e1b8c15e82191b291b8e26d82bf0bce041c26f82bd052e1b8c3bf83e908520e4475b8dca8dc70b0c3718e931b293af62b282571f093ade1cb8b0a9d2714748574e17857e0af466b4e158dc61c52005c00b1b3537b628d83970a81366e67282b91a2d002e0058dfd05723af2005c00b18f232c615c8cb087cf021c36980a700c62c2a005c4df09ba13e426d802b001a0f9c00544d588521122005c10706be2c2c46783971bca0e3c1df83b51bda021c2b183a70ed6002c0268d9a87cf041c015800f001a07dc12e821f040a1c5c3ad877705520ae426a8005009a013c70a838f07220ed421483e907ce135c22983b1074e385a26ac7771e1a1b540158011001e00341af86d3010e3a4c14b82c316160e5c75b839108520fa41f384d508a6082c1d88e169d27003c0068e9307620ebc22983b507ce10a41c88e9122f70e5c3d34dd19ac6374475dcdfb05723aea6e8c2bf057a37426b1cd8f1a620aec6b150dd8c3643728bcc4dd09b60efc1c78017075d3c5604385631e2a0e9a624c037006231228bbc23d02e20c628bac045026e007c0625163979e18a2838c7c90c5930e600f80c0972f2ed43ed8b969823007c1244bad83be41c25cbcbad172e0afc6084bad85560aa45d6458f8aca163a613c6bd0c520d5c5e7c74b0fa12efe35e835697171d541b747db8fb60d241a590a3179e2e2c15e8bbe8fb72d943ed8b93184e0afc61c4c27a2c60afc31e8c26a2c7454c15f8c26a26b005c0605123807e44d27c3c011003e02fa613c2b318312e9e1b787530b152e7e31e830496e3143c8b14b6586920d2c85147db86920d2c8518b9f2246309c5d38b710fb6102c5d647db86b22e3c28e8213069645d45b2804d07321f6c3a787511e1a1b5c1058f8705c2187c1808b9aa2eb0d241a5829300323cb601f8f2ca2e700fc07e904c984f0afc6024b9f86920d2c8518c27057e2e7a8b8c25d040945be22a83a8a2db0e4c5fa4f419e82162a8b5c06f0dd214fa88fd11f040945a628d853e8f631ec4378914a8e4f1c9c378911aa2cf0d241a691648dcb00cc1b686e500dd459613782650ae209228b1c5dd0aa9309627285a8979700cc375875906d52f0e5e5850109fe2f0a5e5cc250a1a2f2a8b0c4e50b41457e1a4834b02220a6a8aec0fd2149456e09f90d922b33c940aa51578ade3d6a8aac34b05f9454e1a58300a2a3003400c8134a20f0d2c883514f8492099a8a6c08f0491452e04280a6a293131c1ee51478dae14fa8a2c2050e3a1d5c1b5514386920d348a0c57b0136092289fc569074d3c3e0088f0ea27b13941d7513b896a03440dd4f33876a039c79951398e2e1b543d351378ade3d4a89ac0792267005c05f4425809210941ba513184ce0312897c0870e3a1bc4055512d877e1632895c433225301641c85127810e02aa892c4c70891448e1a4834b023a17cc14d51218a224422788c0491e2116263d78588a23f2f54053511d86920d348894bb186920d348214b8f971e2ec288dc0850155446626384aa97bb007c09a4bd58dde1c6a5c7cb8f17aa0aac5ee51178c7a0c0288ac1a11875444e0478240a2230e5c28d804f0705443e2198f96a21b14941c8510b822604d25c7c3490696428c5c782bf17b9441e88382fea213010c78551078d320d2c35382fd0c7d) (ReplayFast.packedGroup 6 0x2db25b7c60705952db61f68b6b82d611b25b3c04300f12d5615982b718f12cfe351869d0bea3eba596c4e909c2155250ac05d07190fd600c814707e9272e293838e921f016c0eb482d80c24394415c22121cd1f8e0f780d503ad1e8620884171b151e3e3c782ab055235ea3c7cd51057e3a423bec77d1d2e0afc6aa477d85560aa46c7476387320e54709475d971e08445b44759839a072c3aac5ed05311d4625e80d903ad1c4e0f281548e2320ac41684f68e1b077c0f481e5121d1bae1f0847d1b091b9e14482c08dcb16bc06787490e8e1bec3b987bd202e03ca325c5bf09ed18962c286b30ba1188604782468c031a5434e86788bcb12e4386456783c206320fbc6bb21b1075615f82ad1775012e22a8c5518d1000e60080030a3a2f7c3728bb8800730045dc8501172a04447ef80070d52075425c804b171230d4022913718622f7c109812f026a06842018c3708aa000c1318624800730847ef8c3506be07dc34f81cd17ce0c7c2b4824d053217943ce87130e2e1df4102800307d5012e6008bb90a022e54088869f0d2e07343108601008a04bc0d0867d0c96098c0598567063e1f8c851829900960b0c27684df0b42172c29f87a51e1a082c372c2bb17ad192e5ca86010c96044434f8697039a011409781a1063e19f414c866589da137c2d4464b800e42f45bc4625850a42f2311c08f0489188635481d5050918060038b788acf084c5e945318dd61d7226bc4050a61122e201844688af00f41b5442b834212dc25c83f9884212921efcb7507662dfa1d2c2ed074305541c0cfe306a50da67ef8bfa841330bc22a8c3283fb199c300418184ba093c5f24007800e358c3548697096e12f42f183d4828304440974007800e2e54210917e8217421c1b64105a11602aa075c75b1b8503a62808f3c814f140410240518ae2091a004c1ed0d863dc41ab40079802001c5d58ba500122ebc5d58ba1013e07140e681a500a2029c5d78bab1742104425c83df084e2cd2053c4bb09722ea41b38f6700e32e641558b8c80a3029c20884fd00720dbc3aa87b50e9e1b541ae84bb095a12e422a845917520d9c7b38b9903fa17a403886210c461e742b383a10f461e14074842b085e0e4c028838081d312dc25d84bd16aa11e450a40a78a3a2e42038c5e90c0219ac5ce4009897612e425e83f9175211540048ba3167e2cb41bf8b0e801312ec25e8d9a800f001c211917e800f029c6008d9117e60d6427f8039000e00246158c31080a179c1b7874f00e21e740fb8bc480e314745ec4009980213fc0048039080a31a43b1836e800f001c004cd9117f5001e26b80a717e600e460084ff095a10141b7874f0eb21ddc3798071186204145b6839902820fac00480070212042c3d085b301d6060407486e5043e2f120c0c711077503ae01c818101d602920a0c399007213fc202836f0ea21b5c3a78f0d09a612b4325845717b2013410c8e9304120da42a086e50a7e181c2d8813d0c4603a40758f4e820b01c461880a717e600e460084ff080a0dbc3aa87b509ae12dc25d810522de30a41c9814108ee3c3a0a0c4b71621041601c84ff080a0dbc3aa87890f6a1d64379874f0eee12e425e83eb00120414596804100c212dc25d8d65091501c60538bf30072300427f840506de1d3c3bb84d709a6027c0e281cd010e11541f283eb000e04140a08bd100e22dbc02081a9025d01c63a886d70eb21bac01c84ff0732087c332853f0dce01c435c82f322b5050626b80a717e6101401c8c0109fe0dbc3a7877708aa0fac1f28141020a1d6c04383a50ea21b5c3aa87890f6a1d6437984d30f1e18946ba86010cd62dac332c4ff0732087c2a04625810e12dc25c80610082122c3128b47219a26ca245c6010cca04bc0bc80a50916033c859478f89ae029c5f984050072300427f836f0e9e1ddc22a83eb02160f940a081050eb6021c1d287550f121ed43ac86f3095a272c0208d750c0219940978179014a122c06781eb0f1d272e0538bf31802115425c8b6707322c3a373c18101d61b9c05240a7a2fe300461b91850846308c27e840306de1d4436b87590de6272c30f8c2d010e2f6c25b84bd07ae0f5407385cb014e14f41018bc8a30b00e42118c22a30701241bd4bdb8a3a2f6a8c0c11105311e8625c84bd16591d963e587a08dcf1b9c03746d98db21d946e1517f896e12ec224517d9f5a18b27cdc4211f3545ee0aa87030f261312787cd650c01364620e8d908747158c22a83a287f3106c25c84bb07f60fe426f8f0ea2df12ec25e8d2a984b136c61250fb8a263f42857c51320a7107c1b943ab897612e425e83ad0756007c2768400876712e425e809b0af60eca7f6c7cb0c593f7e25d84b91af13e1601e902b06dd273e16c8300939712dc25d844e939311dc4dd495f92be273c4e484851395273e23c847f139d2d1606890528ddf12ec25c8b3f08ee2d12373c6ef0dcd3d1636085af03d23cce6e583569d773f7c2e94eb78d820d426e5cfed0e8d37260f686c30c8e11dc19c91031b7f40ec3384d9b871a0e2c00684db1e15364625d84b91b07044c1fd4d7986ce3d9a6bac4b70976359630f844e9ac712e425e8d338ade0eaa695c05907192e9e32f8175063d258e2b18505174d257e4af896312c133263638f44919f421c29f46e3808601244678cc90dc63132664c8cf057e))) (q (q (ReplayFast.packedGroup 6 0x15d412451c58a224712903c1ef0172040a902c52707153a5e0df8e96a4070354900c14900bd47de26d91f6a3ff0bbc17689b895e304fc09e8af093f30c8c19b833913f10e8609f83a0a3fb07fc13451fb8a1e47128fcc6ab0d3a1aa434a8b75238a47de26e85c8a3eb0e542828bcaa3e70cdc19189f6a3e315cc1d74ecf9d9e3b9c1c98edaa3df03641ea51ed811a022c0eb51eb801a003c07251e980b60e3a8cac60506fe465421851bf811a46fa8f3c575048934a60f08d28a39718148e551e5832a03127adc5731eb547668ec86fea3c704ec16c4f898bf61aec7c451e19aaa18aa8adc7850e911dbe19d812508fa456a054c2e901511d7e23984268abf0cdc2af442d8d8645ea1cdc7730e91054e1bf813f20461dbc381875f0f06054c1cd840d08591dc61bf87710989477e29085588ee31dc481151dd80360e3a7e5c69d0d2a175c7e551db83be0cdc1a951d982c21b828ebc4e709da17228eac123066e456e0ed83530e8a1d24381870b22b5411e09e8607208d458e0aa82a516dd278e19b832313c52a161948a8493c3469c4f04fd582e209127d6c6b502463f526e0c2f9219217ec8b140a983ce37047d686bb0151473635881e123993f562428fd4a3a7011409751d184020b4a8e7c5750c4547361a291cc9fab076c7ea87930f221c0c384915ba2b605528e6c4850bf63e267c48fd4a397440432483330fae19c28e4c38f21b9471e2638d5ea38b14842aa464b8b86192a888c1e32221405e80b8748a3871ac42fc8628a3330bb41d0495792ae46621d0c1e502460cdc1d051c185f608b2054d0d7210a02a2409c811102613da440c87f110213da8dfc199018941c624f867c9bc7378c1ca8ddc92af18143c090708efb07fc6a8462f8efa260409489568c5718bc342862aa37b18143164f898f261e443e587c50c521a247c451bb812609123bac0d102861dd28dcc33d1d2546be3e587c50bf646ba3bac37f0c121dd28dbc41908e10fb622783ed08a138463b18e10a36b1ad481751b386723a4a8d8c41b0879456619f89ea87db0fb486e44998932400a888c0692351411e8ac86289ebb16ec1eb4dc18d7613125ccc01f003203922b3c123068a2e6424287930f221c0c3848153036a159a694c3451eb927a6298878f072e064a217c143085d1df609189e88a631df46948dc11bf501be02791110a6201ba0c9c193208d46be33786890c51370615682bf1b811dd63ba83bca35b04f48bf51ab83de1d428d4c13f23323cfe79f8158a34f121419f8b94a34b0b9c0545199827e46628d1c1c705b1468609e8b6ea33f11bc234816f132d467619a8e92a3373f8c389519986fe18142184d318d7e1312694c77d1a611e3e3c78d28a32f1244237519583720ef26ebc399072e375a8c9c03d06dd464602786e922d1463e3bd814ea31b1aac35486a305b20c440eb518b80c208aa8c4c60705d218b28c3c52d0451173635f85cd09891c3e3878154a30b1adc6f2517f8d8640ba1c0c1e502460cdc1c08156a2fb04640eb4f278c0e04f479351718d7e40ba86ad0d508a145be0ba816d07fd452e00c8078a28b00f48a245898b121c6a669c51f19a5405e3b983bc993f077c19f8f6e98a3405c0814bd588861572339c0370ce6452a000c037000219ce5ea8204875318f428a418f82c2063c33941af824605420c9cc5118c20aa464f41919e620ea20adc191035e064a01dc03b0409055e0ad81b102ad456e0da818ca21f11140994f5d890a2e647ae8192a1cf0e3c06f827ea17b268417c8b14a167114422784190879409e0b68efa9bcb07948134dbd883e0dd2694cde51a520ab46de50b181220302845c0570879421e59c8585167941de2c28b16a0cf05d419050498b0a29b2390c7210a7d411e6288c78a073017421c8390a06b079c303813d0d7613143c987030e6e1f2c5b78155055a18a23d0cd6f0f42363a80bc1f307a9405635885fb0c51403e02b82d89fdb1aec0f384c4951f0bbc16e8a8e9fd704f48174fcb898e19e27b8c41f20593d9e2e383d89893003c6244f3d8836437279ad0390989362e35d8d8a9e1f0d4c7f687449e070dfc218418b82aa06d40c54e9383da3a4a774c4a101853a5e0e78102972b3f4c7a88b949d271b0c7fb8b948dd31ba40374e91888a0f6a709c01f0179364608b84009b1745f42624d7b829a0b5a4f4c12713d135d61e0858c815b1bc41f440a98c0e18b2000c0ad000202a25e5c0331795359602c8f9297972f2c0374d639f5a13126aac7cb0f75354606b827e8b9b1e543de85cc999318f42ae4c6994660ca45114c55811e0302624c01700f130de0de81c9020530ce557832f152530be08a8296985b03f401f80c0985707bc0d14c2987823d6a611c059071d233e467836a9803035c5f9c1ef02052f9e00b824497cb079c7e54bdf83ce42c20fec50303f92f6e8708e8297b3078c83347b78d82403a198c3310f6d2f5e0f4901497a7121c81a475982321d625e4c03722e12eee1a48cc8898707a482344af895e130a22bc50d08ad2ee619d8ff881d300c40744bab84323a4a5d4c03d18912e9620e910e9747077c8244ba183e241da5ccc1e11e692e563618ee89723098c85e4b7f89723c0a459cb7f11660c9c4284b7f86520cfc42045c1808e3faa120c5c1048104de3bd813696f3010409a4b758a42148c3564b6d892e) (ReplayFast.packedGroup 6 0x15342a384f69873004461c4c759a4e0afc1558d4e98e331c46eb8de298e331d4637839318e1349e69382ad1b754b4e27284dd0ab517be2f682948bd717bc2f586ac9bb3101c6ec52d1881637ba967c5131e153bfe29291e91e450c3e3588649061e3bfc33852cd934224dc0338a4e979f07a435e8bcf06ad4b2e0f48f729fff07a47ff4fd781a23f5a964c50f0aa94b1e3608ff6a58b183430584f68dfb1b043a686fd1ea94b0e1ab81b90e8a1c0c85452c183d20b9483d8bd8a57f167487e522b8b2e48aa95ec6cb1f7e182c31f4ff383d23fca794c3e91e52370a7f9cff301e53f967f28f54a153078c8544fe39fc6490295dc6bf21d14ae63628678a56f1a342e952b585f23d32959c1a51f33027c5cb4e0585da0e0252dc5b1019a3e6210eca5b042f381410e82171b254ac61c59205255f14a43564b7596ea1552956c2270ab92bfe19c8afea5570e5473250ff9c86391c3338e48a13b0a142e392049f6710142088ee49b1f43fc84e47a19b1e3ecc3d052a983d249928f0c53523c2491252aca5514b943e60f483549aab14d42d88d5521f12bfe1918afea48b1ae492252a788f60f8477152a18b5e1ae429a85d30f761f043c192a0a54b3fcc07852a39ae63b5c2098ec0a5431dcc8ca4a95866a0c8c54a529f8a6a18b26c7cd8f1da1477627591dca53b0cd419c8a9ea4e3139c8f45231a4e2397c74084171a8d3bde26d84e50b45296e7228ef71b45295652a8a5b246224726aacd550ba54a6e23d85f91f514a6672f8399192d45b65f8916d17fd4a5e72f8e77081a351a94ac04906e94a4e2b685a2a52316bc2e9528f89421a02946c69d0d22178a75dc6b91d753fde0f68ff6a51715342a380c6a51315242a780c6a0171b048058350a50f14942ac5285830a062469e52838a26168250ec32914394a06681824f1c4149fe3358db4a4ab15fc92a51978ca6465a8fdc5d523f5468617491a0a04716d481143f58c260fd25e4c5071791126632984989af7186c6bd4c298ae630a293ece451c760e4c71e508b80b2422a702ce05041e36c293dca6124ae2c2a92cc3c51395435e2ea92589def084c6ff49c585ea0bdc4e24d5b9ab60bdc17a89b89a2b004400c807c84ab095468a4ef59dea435c77b824f1a0949e629085110ab13bce0218dbc99e303f413748ff91ee23fc1f088ee84ab09547798cd704a233c2779c25d1de549de009801b00f949d602c89caa4e7143c2d2525f8a2644227d1c159159f3f8c1a749ef959e0c9c4f74d8f9dca10346c74f01a4be3c047d1526fa4de3952938d2711a9a104469f5271882a104c732526f9b4a084c7004e1983be312a6b0c0d7020531fe63f8d61043e084470c4fe794b60be44b44c4b9fce490261fcc4b042e30fa936c96b05ca290a4b3c96714d549ae4b282f91461435e77a82511ded320e5108a2f12ca435c5184c818012299a63bce83190231dc1098c829903087c64052698a4e0f142e45267944a0cec4ed52659fce3fd292ece451c760e64645513f80da05621b7c41106dd3f9e7f385d09b33022489f4c41849a310265ec411080a32ea63fcc7f18e6084c65e4c6584a631926b0cdf50432365a6aec5091bf5258e01989629ab725ac1798a6a9903366410c8df898fb356c6b0840b1ab931ee10d8c7a98c720b463e8c7518c6085c6354c7d98fa08741078c8098fb329c1098c7c9d5f497420b840d1d5d4976754840f1d45318692e8c5718b6102c630525da4ba105c2068cbaa4bb32dc2078cb29eff3dfc64c925d18cd3dfe9328f7f1b25499610f82111c09498e64c821d18cd497e92f8fa2a4c3350c6a38d3f09ae351292fc40f082e397292ec21f042631ea92dcc9b18ce094464252598a42143c2ac4e6b9c4239541268db09cb743742274c919cb632646488393191d396e73583970732396a92bc53b0a722d42914c20124513f8612e8fe0a4ab14146ef52539c7638f41ca8c8aa4a3398c7368395193549361728af89c47388c926524f9b6238841288e829dd710cc2244e239dd6388c1268db2a49b387472b82511b49492e3608dcb1ff146c623c8b34a08f11448d8844e9c570ba48234d159a2a38ac1278dd2a4931aac354811707f5008600980210189491e1198b449d7734c429a8ebaa48b14d42e952439b0a102c6b652418d820d5a8a2c50d2289174636085d09e033c046a24ff79fee3d323f2c6bf0fc93fbe0f686c31fdd48fe7f38ff48ce7093c3394fd59f623f547ca496183da07940ef896087e30fc42554d638d76358c0fb52198d561aa42ba82492432024c0eb41b596de06d41864f818bf212047c0523d8b3a09ba91dcc49045548e60ff8264a46f014c1054ffd890e3ff2801c49b0cf91ce624990028e631cc439c5235807e02fa919c069098e3172918c5fb0d6207a41779103179f2f3c86c522f8f924052916c56b0b4148ae2cf84f6a45345f401452279f0e474a912d14d04cd488e24886789e1f181c1738f0ea44300fc03c4387870e017a0c5c1db0246062a90fc013004202fa899c00d226548760d4842103451e3e1c9878ea2fb1aac354811522f9486e11e809ca04f05c48135219812e482290bc14d089d3cd679a839ca42b080408c8efaa427053418052118d7a0d4a907d20f14220ca44f9520fa34e0c9c5824f0f8d7a3c3a906c0d500bd0fde1fb85f4a4171aac3548f20a413)) (q (ReplayFast.packedGroup 6 0x16c42da8833079a209a260d36f202a1f3c3cb86b1239a20349b5882f08ee13023e8c8871dda0ce486487450e0623c43e8884e91e343243a287cb0d6e17ec86c903a910f3bb435b875e9037191c40d41b19dda06c441a86b711f11f469b588f11202241c23b8b9483631ac42fd8887267246cc30290d91b821f3c3e888270f0a1d2c88181b11e0626828d9c4f309c213bc274903b0e2210fc8d98830a0770ce42fd86b106c20d8c1b38dc103ca180c344903b08e6109c08f83a5027610f446948878d6220546e086050c0e221a47cd0c90e8a1d2438187970ebe213c478936b120e240423b8fd28ebf009c1b0801506ce05e48ea812f0ebd23c6201836106ce23c4213843f023e23e409f8712a6df13cc27084ef09d20d8c1b386050c0e1c4486e8818a6db386c6d1824f19ed1dc62da8770a6d7125c472533d86c60d9c302860726794da625984b111e54d6606780cd26b1206e1b28367103522961cb83991d8122461b18367027e04f445241f78d760d8c1b3862903ee181c452488786c60d9c44390dd11214d9e2d79264a6cb368c8a28e3aa6c703641e553618d6e3fca9afc37f20454d7636085d2a6b716bc2d8935991ce4ce44495237819e033491b48f191e212744275357908e12844715355804e00740118015260d06360ef816103194d4e0518baca6a30734356534f8c220b4a9a6c16906313e162868f84a6973cac23453498b960ed41ed486590ce0dfc43253478bba16929a2c50d04094d0e2d885af246f223499c88cc91f7147c91b48a5914a437447d5341804613bc832816925c609121dcc3b90e1d1246248878a9ef30d047bc481b905e408440d48a786ca0d9c453902111894cfe1b18367027a04fc99ec8a121ba23d2719d0dd1135311e35d84c09217311c48386bf1215311e35c86bb120931066238c41187932d67198e81055636ba3c5c36506ce1e2a424c849196a210a99dc49311c94ce62e3836306ca038c1e552ef838e06fc0d34cb5901a00741b080150fe201e40348c5b197232d42068c5c997310242028c5698b70d841b38c5b1972104c65952a386c20d8c1b38ec31d8210246b451a786c20d8c1b388d7119a234c1f0837f254523960b5909a911f0d8c1b280cd019e223a44ec36306ce04f409f889c8d07038c341489d913a4374475488f91ca1a0c4474fcb8d8a3f2c2f14f8189b6139c2a392ee9b8b40b494a81a49a6b469c5334d2386523e02152c2a50576355a152c2a51a6a0a9c69142a5854a0af46e249cba132272c14253378cee19d43565335877e0dc2999c5eb07fd4cc699881a2a65b4cb416b533182d245928d3c9dd234e29b2997c433084d4cb6294861b2251486e0b8921aa2c34c4417e51478a52183c8944e8f94c229b45e989dc88cb11942134c7598ea3a3a86dc56b0ada1ab2815c13d05d2436a583c48114d9287626d916086db14341b649f7943a27dc19f8b06943b0c9c50e5019a13247c48154f3f8c1204fc79f9018a0571634140436d807a0db2269c71909a6451a1b6d02b06d94cae84c858ca653186c181436b80720daa993c61105b14c762b8931ca64b036406983aea64713fc28e88cea64309bc0478266a63f1674133531d80a2090c04982849fcb04fc79f90f29d7b035c142400b80160dd2682c57104c6188248dc6bf1fc91ee63638fc68b9f1ee42e747d38fa636cc12c8d0492233af498e891b00da244298ec06b00d2259275eca25124e019c4bd4e8f9d1e3782393c7271d794c6e32e8320a63315dc23083b0a2f300ac7ec83aca27b139c26f85549d1b45e41df8f0b001a003c89e838e9acf14448294d579aae0aa415c8e8c9aaf359c1518d56a53f181494f531785ca312a0c7c47f031d32c62878cb0a0af12ec82b5315880604cc918531389be1682988c14d0c360b621f9c16f07e611aa95bc6b90e8a1d1c3e587bd256e18b2987c1c706394c3635b816108fe2eb2197c2ad1b6906d619781b4a6170bdc7a64eaf841e08446454c7b98f637fa63eceaf18f94c2618382d6a60f20944108028a60b055c981c1e520f54c062b783b0a5ff152c2a884f6a31f463c0eb52fd89e2138c2d452fb89d6138c2aa52f998660cf41928b049d1f31d474782a91ae1357627f8d5c8aaf139426e8556a5ef13c427185a0a5eb139426e8554a5e7184416a52f1a0d2068a977cfaf0bc500d601a818301553d062838f41179102b65e48037015a1c72976c01f001e04ba975c51d0a7d4a161df8d64a45f1dec5bc51af862a1d623bac5b50ee942369428cc3030e33e2369ca05167a121459b41fb83f6021436947bfa11a1efa74ac6b705de3dbc3a291af0e85354e74a8d570816354a74ac417081a3a526f6c501043e03a48288dec836b0b8414486070c9248bc39a873d03694ba6337868b0b9d4aee95d8f5124814b9e0b581f10926069a972d0b902d23e3c0d3804520e947668ec8154a5c707bc05c81a8a5c314941c552d9892204e2908c17325b140ee338903b24214b7e0ba92dd8cbe0c7296dc5252251425624390951ff94b660b78028a07b40f41a9502182ea408296bc6570cb613da04cc09907614b56009802502614136021904ca307011c04880bea0e713942d2501f8342031278ac5ff1e29378e0d08fc09baf108c8c14d319a6241cc2184dbb869618443564d4f8b2a407a52dc6c114b500ae04d802a9a4f) (ReplayFast.packedGroup 6 0x18b41b0836306ce3aac7518395194918b6176882489b301f464843b98ff207a436184c507721e5445f86f926721d3444444b1836211140138015240e04c4263881b25450d566e5835489531b2c2a9863e8773033c814430f9d5e31ea179c69d0cf907de0b1815f118a210c9b5933b08910776783874c83b7184416b41b1836207dc42341b183ba22ac01381b126aa00540bc813105e6079c46f86bb03b60d841b1836506ce408446884a5024a120c6c28d6d0896102c86e8e2b11350bce0ed88d885d317f41778bce8597032444741f783ee077445590b903b606c4279802706c60d9c25441db804e00740118015260e0c3c1b1836705e643740fb81dd11be06c445588d1104e226c32a83b90962181c09e82e9108e076c092816102aa1c3c37f873505960a1c7d8831d038e10f43518835119a034444682390d7a1dbc43d430f86c60d9c17990dd03ee237c0d8830f093e2344413889b0ffa12bc42384b1027a0ba491b812523b10c3e45e801d002a01e418781f703ba06c40138361115623443fe83b900d204c422c8cb9024a317225ac47d00d2317222cc027002a04c4424430f85e60d8c1b390dd03ee077446f81b1004e0074011801511562344413889b260e04f417483b9108e0c3c23e880d0f090ee632a83b78d9241c2187c8270962007400a802700464c1c0d888d106c60d941b38847026205840ed81251afa0ee46b942f391be06c41b0836705e60c3c46888cd11a64ce41e6888d11ba2cb445e86b90a6a35547638411098e3b82179c2f3061f06c43d188d085e722f4179837f11a50bce0fb849126d2237c1b1836506ce3b542638ed7104e11643b241f791c607dc3f8847b104d07de19c830f0fe2237c2fc81f70c5a0bcc26c83b70d6212d41b183670ce21f5c39d879e89b30d8c2638eda83ef1fc446f85f90d6207dc0ee836506ce22b499e902111fa191c33887dd0f960bbc8e1430f8c8e209a0fbc36306ce07dc86e84bf061d0b9e322864309b107de46f87f103ee120462387930f96226c30382e7238507de3f087f103ba237c1b28367116a40844818475188e1e4c3e582ef03ed1f8646f87e10fe1209e0ee836506ce22ac81088d685e70bcc45e87f103ba237c1b0836306ca0d9c45588e3119a40842fc83cd11ae2cb423d84c71d9d1e8e3d18ef090370d8c1b3881b0822102c76b481b86c60d9c76c84051db51f862fc88e28f4707741b28367204222aa316c365098e3b7a254c4a9052d132632a8fa48953437422343338d3619f2187c1b1088d077646f830f03620d8c1b3833303ba4cec46888d70bf212a486e88d3098e4a9a0eec1dd108d0cce0d888df061e234419988d88953237c18781b511350cce32481ed1a4507760bc81b10f46237c0138361002a0d9c0ee84a9061e235c468813125350c3e3d188e283bb1e8c0ee864911c50776179836506ce0c3c0ee869b098e11a2187c36506ce1a44264846883bb1e8c46f81b106c60d941b38827213611c4239869d03ba20d419388e311a2233435885f9096a0c3c33882310f8a3fc444685b510361f8486e862c83bb057c0d887a311be009c00e8023002a238c46887fd0d620ccc2fc81dd212a4c1a413c1b10f46237c41388e311a2121c2fc8e80904f0d8c1b381c7087a072c25c847308c61ab42d6881b8f46237c0d888e311a2234c35885f90966472a3d1c7a309220bca3d1c8df05e6235c258864d10361d963b288268f0b22f43fe88d102f2009c00e8023002a01e49838131024a48ca3b2c027003a008c00a836306ce0f4c46e88bd0d724d0c3d185350f0a1dcc8ca88d321ba226c98386070eca4622413c8df004e007401180150ffa48dc45e82ef0d7a3fcc03493069037235c32684b105e6237c1b18367119a4ce41e6888d11ba22f42d886b90a6a1cec78c480d879e23323f8c1b111a11e8e35c836306ce4d0c3d1873b8c0a181c71988d2885f0f84217462d8c0e226a179c4510363237c17981b106c60d9c31690dd26aa226c17490348c5b113c179c2f3087e234a0d8c2f303620d8c1b3933d11ea4374450883105d2209c3f8890b120a4d6c39d884b101a1c1c3e7862d0a6a231a406c83103b60d8c1b390dd114204f409181548e77228440d88fd09624cf42798027052e42e4456864d05121a3c39d91a08fe307941e888e705d204f440d88fd09621fc47da889301a21b840b08163109622b425093408fe31bfc0aa880d115a048c19187f0901b2034091884a901b1284406482790620d8c1b390dd11420ba409e881b11fa20140f188270dfe2f644634827900a4d6425887350dc2209c5b78163050e42e4456484f872e10c241fc1ed05de358a41ac36306ca4d8a413c84b100a05849ac86e0903712543c5462983de02e46b042f3a6aa04fc179860503621af40f283a10fe218a483c480d8d8e195433e462985e61c0c3e58155057a18a23f8c1e50d7a0bcc1b0836706a60e943a4811f0f2e109c23984a109363f4c42547d189e6009c14b883f2172225a3afc3931a7d12be0ed81e30fe106c60d8890d106e0bcc448836106ce1af43af81e510a612bc213811f20f61c4a257c1e505e62244239849d12122e5425787930e061f2c0aa82bd03ed130670d8da304a2391a0d8c1b109e6138427784e91dda1f4441a936f0d6240543e484c1106210fc38884b3101a1e7c880881a901b)))) (q (q (q (ReplayFast.packedGroup 6 0x1af47f944af8d6e0d42248c37f0eda1e041de868d1e0507760ee90ea88b316bc077442fa2ba03f4797805700aa1f9a1c0cb2513fe11fc58f43678a1a35721b2c60d0a550d8e35b8dbf06a10d8619c8a1086433a2c72c42cb802a196432e8d2684ab42347dd41f7840207fc32f83208363487c91c415586720cdc50d41318e1a0d3a077c6c11e6502f628785a0804f009c65583971d65009e1ca8393195d008e3729240803b07947f18712802b005400e87631061007600a80ef026218b41b083670d82467419a81e526b64cfc1d292652332047c093858511da4d5c21340158362110c3168027003a00542228135070201e426381f7004605541b187ff113a01a485482cb03c61bda011c4e1002a03bc12581310b9613cc013802309de0d941b3902108d223943c58299048e4a4c05e825483ef06c42228381098e110c0fb933b08b10e061e78015004e06c422281350886131c45e849109c204c42e580ef049613bc2d2801509e6009c011836506ce40844728299048e031412ac2a504a903be0d8838108861114263842f08b20e0426380ef0362007400a8079085e0f3c2228027026a110c248d1a711a110be09881b10d82110c31684f3004e0d941b3902108d2426c14c869b0c82071c16c934311a622ac850889a81df0e0443d81b1088a131c22180ef26761164258842e88b30054013813506c20d9c461881d1182231409383e11ad636142088d88885f0054013813502aa23441b1c361024e0d8c217806910020f84401442f997231721b1c36106c60d9c62d8d73072a35aa0aac1b109e61384277836109d20d8c1b388290e2220bc1f0864718b618f445287a081df00540d88445004e04d4263844309e6138427784e906ce135422c81f701de20a438881290dd620bc2488bd3106d03be0d884430c5a12bc091842f11d622743ff84b302aa01a4165870518ba03bc387442f824606c4221842f09221c0447984b510011c061b386eb11ad10be1b0836718c22f4c21741f78362111422c8015004e04d4221862d06ce230c40e88c1027e12bc09186eb02aa23144538701092207dc19687091ffa232a26ac4c7117a06c422284b191a20f3c00a81b1088a009c09a84430c5a0d841b391a72136072463e8c610c7a1e841cb84b0870313cc27084ef09d21d8c44088c7070218b40d8836106c6324431e925287030e044768831267e04c4316801d002a018403c810101fa1b048cc8de510960c8c90e816911590e0620188c7026206c4013801506c60d9c26a88f521ba183c4508831026a10f409e81c7037e073c1c0872f100a1b04960472f8262481c360919910950e0641881310c5a007400a806100f203f436083810346212a26ac40309a905f61cb8e9e8263237400e8131002a05f2342cc750f1e14c2098c131036213662a9822a885f01a440443b983de48720bec07907a623649aa806102fa18b43618e931fd62f94091876506461f42166c6cb1f8d04c621781310ede1a1400e817d03620d8400a836309b20b3403d83b8859b0f447da83d3059a1d8c45042cd8e5e081c166472f8ec6224a166c763112618b40d8836306ce239c7eb872f0e061cdc16688f50c1e10f4418813b03ca056226cc62d036222643fc83d11f6a22fc44480d10b6a081c13d872f0e5a1cdc3a082cd0f32230c22188c6885f13842748559119200741b0801506c61362098c0e70d0a00740be81b106c200541b1807b026222641dcc7ef0c5a322a098c68502fa1e1400a801d01ce01ec31681b1004e0d841b383b903d2231c2218445103a230c4608af102b2182463086ff02621e0499d842f11891e1600a801d01ce01ec3b787e1002a0074073807b0f451dbe342817d10de216c3b787f310be18b40d8880f027a078c3c2886b08860f3443388651e7d1dbe1e9880f027a18b48bf886a8ec718b4206468582fa1dbc3b186851f6a1f5c3f8862d06c20d8c70683951c151f5e7da885f1132424444447638ede22f40d8863d02fa0d841b187d71f6a1d8c3f8c86300da205410388188ec738443b183971c1d1f5e419806d10dd1dbe3eb880f0ede20720bec1b102fa0bec00a801d00fa1fc40d8817d05f618f47bf885e8fe306c40be836305f6005400e807d06c21fbe31e8c908fc306c431e8f7e8faf1f5c3fc806710bd1f5e03680690fe510363618ff682fb10340be868590de20cc316801d09c20d84274801506c6232403e855900da1cec650417d881a05f4342476f80d61fba342cf9d0c5a0d841b1925319161fe442f8067103905f620686850362076c1b183d106ce437409d81cf07a63ed400a801d00fa18b43b7920712c21e8c40e88bf1186231c44488430d863a4c8bd80d102fa2f7a3d1c62d06c20d8c929476f8c5a0d841b1925310ed1a1620683630c5a00741b0801500fa494c316885f0406368a206c76f10660d8c1b390dd081a089c47b813f03ca18b40d8836306ca0d9c030815911921bfc3c08785120a11141e788e906fe3c0c755868511fe3794810933b092227da3c2c62d22fd10363b7801d002a201c03c876f10660d8c1b390dd11ee04fc316840d120a1b0c81888c8881b20cc1b1836721ba18b40d8802706c2005422288c911de191c03488ff19424cec20684050262471a3b7c1b10c2212a23b2c62d22fe3a4c19c88908e77328c1c98ca68d630e541cc8eac8c8f) (ReplayFast.packedGroup 6 0x214e4e489b290a312dc25c847985522d3c5a3847f14150aa61548a1108ee2822154c479090a2d220eacaa708ee2aba038c1d500e22eba0eac1d518260aa45e8484da1f6109a425c84b090646c2425ca0908ea2812424c4ed09be1692423c4b7097a0f52422c00d2269182e306860b0d461e6487e4843869212dc36486550fe911961ba8373001a3cea230c46108c919c62ff84870ce121060f286bd1e4d20fe114807e907b106c7d5483b84f21a2c81b48398dda446a41bd311060120d666a8cf50556341a419c13d0abd20c61008e88905f319c8538c889053353469c82ab1a41209e2fd883e904b16c4077481d8396070c959481b80ba243a35fc6bf1ff520660519010902f1f5c0d24815813615ec122481381e21a1c82d86f4901f0384014480d83720562405d0cb0205202605d80b30b55201e275852500be00a2402c54d05961fbc0bb48038fde0c5c0bb48018ca619ea3ffc08d23c91ff62f187fb8d461a5431f47f9824e0bb409f919b069d1fde0f180690a8b3f7492245438af213da267c545099e150a3fac527255d005600a922a8fe700547c047f1802a4bfa3f7c01525ad1fb600a92108fcf005497847e1802a363a3efc01520d51f5e00a90688fa3005494447b7802a4a2a3d1c01525791e8600a92c48f3f00548124799802a353a3c7c01524510a3600a828c8f1700548134785802a41ba3c0c0152429192e00a864a8efb005459f476f802a43ba3b2c01520fd1d8e00a901c8ebb00547df470f802a3eba2e2c0150b891bde00a8f6a8dc300547b040c7802a031a35cc0151e0916ae00a85aa8ba3005477d4029802a00a227bc01509ed159e33384d0865f0cbc6d042df85be0bc440b455f83ca3e8a27ac1cb26a112be19e84ae89e316c49ae44ef867e4c3226ac6b9253d12d60f692ba896707a452d43a1819e3ffa13ac6bd04e9083e1f7820e861700f49a243098eba2ed2164c1e92481036e00a82710c5a036a0a9c5b502a50b1e0f0856684eb0be41d0427385da4752136c3451f59083e27391c880df0e5c03741b183be157a0c7c6bd234901ee1878d931b46085463340258a0a161a010c62d03fe00941399059004201ec0ff931f10f100860d881ff031e008426a84e309e2169471141b18042063c26a8878831f07fc0c782650ff6027c0d886c111b506c6316802517ad063e012820f031e09cc316820103fe1fd444180cd0b6207a43608ff51c3a38045f7874106120c2c37082c70f3e04ec3b18872831f09cc012862d03fe4162012c025040207fc03d8fb1064a22a2012c879004a13540104025864608040ff807b1f62009425a833510e901de676824d19a9009610081ff00f63ec403b83230c5a1fdc457885d03d216c416480250a5a03ba03bc07b040207fc7d8862d06461fdc45781e90b620cd443a818f24820bbc16e826c804b006c00980771efd008601080250362083a012c021004a34f20d8c02105523692010c20103fe01ec7d8802106462102010c02104ea06c2012c025002604ba13ac02104ea12d491c84e309d603f4323855484eb09d401084b500f608040ff8fb10c5a09c4133857f0966008491c84e181fa08aa13ac021066e09d2261c4e309d6156213ac4b5041a138c2758274804321e403d8021040207fc7d886f709dd12d625a807a86c74c442274273840207fc03d8fb1115101ee03d824b03fe4bf4711426d912a0ca4458418f8e8e1ef43a486fb0c5a07fc2e8826d098501ee10081ff00f622140c7870f067e0c640b4883a831f0d8c72c407b80f609cc11481ff04ce13ac0c78b7084e7238419c923904e605e435b82db03fe099c2bf836309c2192433787df0e9613d47b744e189c222a21b1c2011d1509ce16d833904e607fc13382011d16327c3a187c50d6e15fc1b1866e84e70ce4107827305f620f41448765108109ce139884c8ecb138442244f583d207943f680b910150d8e10081ff0c82192418d88a88653080417d934e84e717ec72c420f840238ba0c7c4e309e208a42a985a080f7063c27881ff10c201ec107923904ce02e44598cb124dd083e430818f09ea138c27884eb110a21d438786b71c022fbc6d2820f06a21d243a0827303ca204a03dc861031e0ca400d80131c023694108807b191909d62ac926e84e718b410081ff1c023874717820704ea09cc1848873220206ec30191e28653238419488a8831f063c4388765114608040ff831902d221443168207066e38020c7c339031d07de01c911a831f18b40fb8363040e063c42a41f7840207fc18c8169063619043b281f710e6227c41e81df08fe1dba1b1cd950402381c0ff831902d20c6c320876503ee0d8c0c782df05fa38220c7c20103fe0c640b481f710d220e435b81df031d1dbe986826d207d0d8e42a887d10760b8c23f82ab06c51d9610081ff06360c6434d91a284db15fc04f826c85930bac191885c858f0c2c16382c91e9d1d8e30182d88e5f1adc9654711819e3fca387c32910e91c060f282f501dd008e0f486c100451bde37b883b064e21d237bc32506762102375c445060d19760f493668c8f138c27585590c7a089a316c88b09e71df484c81ff12e60f62277c1ff2181063e0ff826704ca15fc04f818e89d308040ff8fb089c308040ff934c89ab02e491c44b583fe4c7a0fbc17503ed12ce42b886d10ba20e419387b68963)) (q (ReplayFast.packedGroup 6 0x186c22744138826215a480c857082e3ea247fc56d11fb196427b44cfa0ae185c27b410b8216133a47cc4ed048d23de1cc83971d823b142038ec291eb17d408b83ef029d239e26684c7087e239a479c5eb084d23c61548b9491df17ac43bc117132d186630c8d6f18be0e546bb46198c320e641c98c588c33315c1cb8d688c2b186430a84f68f031fbc3f6846e8aef15dc1a145318f0221da0c9cc7503260e6429848eda63a0a02475c57109ed23a600f814e91cf075c2268755029e239608b842691c7025c02848e18c6a18ec1a148dfa19e091230ec13d233103162f080f701fe0d0c062861d0b5612ea3eacd7b089d1dbe1c68c2308721f540eb409d8ba21dbc04e48dd8d321aac2f148db833e07c4227932f08a123662d58a1491af16a432784f691531e8431f4027804e22a475848d38a56031a468c77b0eca16a2467cc37185523363fd90fc9197184431f48c9894e12ac3f791b6918f1b1433d48c5839207040d348c38d361a4431f48c1867a0cec50048bf833e06640eb48bd8bda3d1c25148b5867a0cec50d48b3872e4642458c059139522be19d833d13bd22b628793469157053c0eb48a99d6a0e6465648a782222012452c5130b51228e2aa88a18f4210aa44ecf93113a0a8a44fc04718a922760b490ca913710e41c6489989fe233a44bcc4918592256026851d22d5224e839855491231a94060488f8aa608a2446c4bb0189222e088802890fb199c3368e58865f21f419748899112338c27d8ce0911314042838d1c910f16bc92542b785660adc6da477592f225dc4bd897f0eea260a442cdb51baa3a1a441c7ef08d11e0604b878091031a84237487d857e355a43dc507000121e686f8e4690ef04540eb43e9806e0fa20c8c5630321201625e82968037006400d80170a8e2012233c46709e921d65608a9f156e2a0c3ba8a9090e31fbc237486f862e0922165c34905960d0a436c4e700ae006417e834b21da1a5c2568315053121ae15c82bb1a9905c60b8816d005121a632690ca90cf1b2c2a98fc682e7007c0b98f2b08e121967f68f512569218e287928690c30d0c001925890bf14348c9485d89fa3c2242dc0410755215e42b885b1b1210446b5485b880a101c6b84857a4863632429c2a90011214635d91891e4a40aa426c09703ad06be0ef82ed035d211e54b9077162520ae6da8e85043e32721d6c3af075a15dc236481b83ae1f5c1d547f59d06398c1cc8393193649d473647e38bc20d0a001c00310351f6600187f4885f000c21745ef800617ba3bdc00321b51dde00193328ecb000c99b47558006463a37bc0032101164600185908ddf000c91746ad80061d52354c00316e91a9600191ec8bd7000c2f5469f80064ac234bc0031b7504de00181368c9b000c3f145ed80062eea1f3c00307cd12f600185ec8977000c86341178006045a25cc0030ec912de0019054895b000c7ac447580061f62216c0031ed110ae00186f687bf000c7a543b380063c7a1d5c0031e410da6001877a8687000c35641d78006075a158c82b24c50abe00185eb1b210a9e00181951e410a8e001881b071d075627384df0ab106ee38c86d722d1001e12e914480070a8c5e88c21057206ec6098baf022207540018bfd084244547cd8b890c7a001a151c1d500062ff425b84bb054e2f0415f8b9d05462f0415f8b9d00062ff40038de316f90a9e0018bfd05760af45c682a7000e10ac5b942a785760af45c681d500062ff425b84bb054718f4210844a83ab075460d8c1705762ef20ddc1bb05460a9c5e841bb850e06ea141c00d212d06ee0dd8bc0841310845bc41d583aa0ad41578c2083ab2f441588bc080971d6c3bb804a839b0bac1768968838b010409741bb837630841518c1283770aac15d8c0a82c718f418340038006058c34f869708e619fc2ce884682c7058c23981c5039a12e415486ef034e047c42981e7027e10b425c885b02c7075425b816309722d1c239869f0d2e12f442886791a6606ea0eac4b702c612e45a38473038a073425e81a91ec606ee1048bfa830307944da41639fbe12dc0c08b0308e61a7c34b81630cfa2d3a0b1c323096e12e45a381630c9a12f459784bb16821aa425689b5027e079486487490e8206ec89d873d05062b720c0c69f039a0c72038c2dd15ed000e25c84bb00e235e400184b703aa2d1c55484bd03023d8c1b4820988aa2fe2038c003096e12e40ea8b47155211cc34f8697097a19e423a820900e23d8c0c0420980061a5c34f84730cf211d41d5807083030f7c10483b303022f3412b8bb28413082412e834287bf2e145b98b8304a211541ef4343978a11545e34003897212f4699885708ea000c038c4b7097207540388b468007211c0ea84b7097212f4699885710a211d442e8a6715522d3c1a18c25097611cc0e281cd1af2000c42681a4800712dc25e8b2f09762d04227811f097612f42a9800307160dfc60e40718d4a01c420e885f08aa30c41558c0c90bf30d41558c0e90bb12dc25c81d5168e2aa410186a5978a11545e38fdf083a01c20eac4b903aa1a9442dc2ed10a51a960ea91ff08e6075416d88470d3e1a5c35286790bba18fa0eac4b910ae46740ea485788e61a7c34b867c88ef252c23b894690ab29b423b8a6488eb12dc25c8475168e2d3c23d8b3688eb215424084751691215659e84771669) (ReplayFast.packedGroup 6 0x4cc34281ad052e051c21e42c792fa2aa455782c713cd21d643a8775236a315c8c24c6197f243f497e8c25184601d403987d7243a18d487e92fd00ea01cc2248c1d0fce0824086811308792a1e4bd8a87235a2a6a623d05106152fe603082db042e01bc4b28a21027a0f4c8bf8a2e861f0c3c6d1461998e2186415c802692f3103454d486d815e02d40144771889e114420e90dc88eb279c19f8aae842f083410b83d317f225e210bc979042e0f441e9806f1f6a18f46bd8771152d085e365821708ea4a3433d447592f2085c308834b08ea1b2c106859907a2175c48187650bda194c01088c311423dfc1a590cf1a2a040407e80f910da30740bb888d06c9085e1e9806f042e311c937497987a601bc4bc8c5f881a2aa24bcc2f505c625e24f2c33713c931762068ac48ee31dc417a81e500da103453f8ab3157e03445fd4c5b917a3e3a3b8c771130931662068984950b04ec09e84bb150a2a42623c40d188d315e8ac8ac6988f0ce45634c358d7a1adc5654bfb827e2fea3b8c1ed0d86260c4bb897b0ee225fa5fdc15909221bfa3d8c7b11e6d2dce7498ac486a31af41a849a99fde2aa2457c6150a550bde17b82f5130d225650a8894914b3a4c54d4895a1da0e2a3fcc1e50ff1090617a82f7135103167058219194101be12085dd112a2294120806f018a22bc5b98fda915f43ec5c88e6b17f60936457824d11bf387c1cc8c84915f369c1cc8c66912b09042ee806f048243ec45285cb01ce395417f8da5191a140401888951c01229607e806f8482092c03b85d7263a0904452859911be17741e980770ae2175c01080c50bda19543d0861500dd229619a824b11be090403b8571114a17741e983d1046203146d28c8d1caa0bfc10f8fb5115d237e12080770ae203141258fb511bd30c614782fc9843297452b848513b5307601081a9035601043eb4c1b8fda11aa440c1cb1101305e1278c8684a7337c1298d9e982709641268cf2981f0c9419d89f288c3118489b431f863e05b4402831a981b38a4689824f1b9d302e1a586b90052075c08c82d897fb1fb404c426d93b625a452e826d14ad2fee7bf8a4e885310a473e4bdf92e20b945234a4585ca2912455c4ad1155081e1038fd69097212c5a38b3708fa282a214cc97072e39a2037c3050d8e03143e6824101ce322c8728e451b4600c45f5844f085201bc71e84370bae0d0a30bc6170a5511be23784710832265a5e8c78f0052045c3be4bbd9b4e39941558e3094a30d240eb496799f6369c1278e1e8e4314743908baa913300f428e8213113122be5288a3714ae22bc52e489584322252457cb451ebe3dd2310c40d14ad090612086cb04962e343108fc70bc6473c71146218c42388a44dce391b46096c7234621849609045c685d90c621b2c0ff911d059616442bc8620911b000c44d81d6905b2ddc601825d1769186e5888b1713f612147d08b1087bf0e6464d42ff9caa32341cc8e4a84832ef4120925b17a20f4c0628bf905fe1304416896684832f445c68bbd018a092c2e580e7111a2f7c183824b111a023c0ff80f701fe03142e580e707be0ac430d824117f622bc05a86b909752fee87a86c70bda3f1c8f34241811e092c1204bdf85fe0f7c158896687bf368c7238c8b1c7a3914872850707bd2f465c683d3018a2f7c5e88bf9889e0c1c6bd4bdf818a4b4c1258fb50c45223604781ff01ee03fc1e88fb5111a091400684e5071d2f666d28e55043e32325e9cbe1180609445da4bd18f9a0c142604bbd81fa2e325ddcbf116d20e645ff488d811e444c46c888c91831b1c33d489d9a0633ec1c98cfc818b2eec26c80c5113922ce69e82bf1cb122765dd822a8c37369472a8c8d1c9a14041efc031116503162ee824b1f6a388c1e88bbd0c4615e427691cf07a6444c047911d0a922eec073820d01fe3f3c2f0889d07be2f4c5e8861b0bc2008412580c5016a19ec4604bd39c02395c6468e4b1c9a01348fa4bd1a4a2096c5e6cc671b520e546d34bbd97762e0c5c64bbb81fa2ef403a807304962e3403b8b750ae22eec17d8fb5237642ec821801f012e0f4c36581010bae497c0eb814f0c1e110445e81351f1e095498a8a04978f36c46d483931b4d2f166d282b51cb12f065f0824d176901de860807704b2094c6ce4bbd80420f4c07e810101f22e342eb85df16ea2ef42279311029a075c3c5875896eb092c5d88b74977b0c045ddc0fd171a2ece2ee8228975f38e467b82591b452e762c98599018e242a5c6c7d31b4a33e412e8e5697131a145a44b858c1e053a156ce491a760ab4716475f9a921d7c6a0438185520e025c1c5dd04552df6699809c96eb2f848618b7696e73ed45c84b49881a2c42596c0fb16592d068ff8878967f4ca42274b35a1563c8a597c61505b10fc61f884a69413143c5044b2d81ea0da42e84b1f8a12143492a8dfc960702441e547ff808a1ffa578c50f11252b0697a862291fb0d241a183df11f929962278d7b1df1296e14190a493931b1c4e4834294371e140d24a098ef6168a500c11708011f7e05787de93ef1ae418049df8cbe419a4e5c6c70bc523a600b88e893931f641c886130eb91ff636587fc83a7070c0e9810292e7000c1c8490f83de0692486c0ff01ee075a485c615068524264b5812313b9241e25584a708324082482d21703ad240e36286968c37))) (q (q (ReplayFast.packedGroup 6 0x2c405c859d0992453489842df858a01bc0ad80210f6e3e92162c15b00de0aa62ce928d1f4908460ad923d00dd056e26c815b0f9906d608c81d682b7184c0da806f1f9e02dc05880b9013e0f4426c85d901fe03dc10885470d9618c42a6802111fa27e40ad8591171e1f6c60482c51485056e350870709061e343508bdf12c21b2c0aa87ef05be0aa415784491f7a109c3c8811f0e12056c38242118c2606d42ec86ff09b21b2c1e8806f0a9a151c05c87350c6208442c842df888216ac0a3843c84231e3416f87ef02aa084417a895e8e6b2e3c10a8b688e0f151c36592e11f260a8c307801b09e91c164aa82e513ad136637f8613013a0c3c26c806e8dff03f4309c06f0c2609ba342ca4512dd0b8e17189988c5f0bd4171899a8c2717740da453d82da24320dac1b501fa01bc05c809f013a318c533890914da34a44ee44d9817234d20dac06f04de008426c809d0bbe175c037859b0b2a06d41328349089e1064189829c89070b7442c44638d9618fa0dac09d00de14f423180b90c261f3463184830369184e07e84638a2e01bc2ca84630a7a0274631861313f2099490386290c3b034c12446138f9a3a4c0da446380de3ed423145b7890a2c5a29ec06f0d9613642f18fc70b6e489428bc26f00dd1366037859b0b2a1b2c04e84d918c622a442c82dd1061136604e806f0b36165436592771151118e8679164813b445c17e84e101390fd619b832313e90276037923d01390ea62ec83d125c210dc3f1409da22e027407e83a8836b291c53b8a75036a292a04ec3d3013a0fd45a78af7136a282c35b861c87eb01bc13782fd060218d436581ef013a0b6c2bf83f503a630dc2eb81a911c211cc32089b5169e079419c846287eb01bc2cd81ef07a2008403980750f0a09947da87e7243a13645bc844907ea1c3a0aac8c902aa13d2231c6b720790d4e3c58216858f1a0440084a4854b1fbc2fa409d80de02742ce82fd06024afc34e88c0813b0c0404e835305f9055623184a6813b01bc137830100de166c17e80210aa60f442eb809d03a623840aa851711fe0b1c1528283026611041c68364854b099418982a48a2f05544fc82c682ab175c04e8c370c6a1b2c03784bf0c5207bc903921d18b6034c8b2409d8bae0f4431a82fd0aa61b2c037859b004212fc16d807300ea497c07c810104ca3ed426c8517088212ac04e853d0ede045c04b81548a7b307c1a489f882ab110404e84bf095604cc16d81d7086a3a4c94b81548a2f1b2c69583651d2623f44fc44d980de16540108785185606a490e8c5b18220822267c021047a0c7414885d08907483c74943ef8fda00a425388e486a703f426c411780ea17442d5811708790b1e16d8e92842f025c1244211992e380c1088dae813b12fc04e418f862609920a3c1170eed0276369848109062842037c06f099e0d4c29e809d058e051a04ec53d0a5a133c04e821700de259451886bd031e28841e88a29144a255c6bd8a2c831f01bc10b8965099e28c40f2853d0a5a04f40c78f0f0f9e1f24383873522c50e762cc86c70eba031c82b42898c260fbc0e8843c828f0f4c0a384cf013a1f520a3c4cf051214b404e821700de25f45138147044d02a60548a88828f2a3c030810101f230d40f28147073a2b144208a8c873b145c749435392fa0be45564289899e02741e987d506a60274144822d01f2040407e84cf07a623740378a8f073a2aa21a9c09d045215fc267821700de25945198a3103ca0d4a301c10101f2075a267c4cf0a7b027411482888a2f2a1481744cf8aa60a2222ec9e511491066267834283cf1b2c3f9409d813a10640f382c78bba00843e888c083cf0f4c20c809d0aa6153c2a4852d05b601bc2f085d9058e25f455481e71d2600846c5860311fa30ca197c11f065d10660b1809c875308ac17e409d813a01bc10b822b144d0276080806105b601bc04e834b07a20f4c07c828905f625f4206887f158a2a6c55981e50d7a46a47028abf13d605343c281d6873b0b1c35e897d00ea01cc03090cd17ca04ec08f81d700421f9c3c587ed186623c21a9c3391d290b1e565833916e50a2610b806f144d027604e830082af45f41494147828e04f454689e11521051e0ac87030e8a30d48bf8c5706a502767da86cb013a1a742eb867b0bae01bc16d806117f20f4c07c80fd07a200840a3907d08821dd420f8f171516286c43a414780de0084355806100ea01cc1d48bd1003e0b1c01086ab00ea01cc3eb88ab08822de4615409d80de0b6c0308fb517f20f4c54386cb0c3e03e407e83d121fa497c0a385990b261a143d085ed2086055c4b0809d088234ac3ba852b15161d7406381590cfa1bfc381847308321cd43c985f51f7a0a1c546817f157d027687e85930b3201bc16d80610d0a1e842f686cb1f6a410c03a8449073a0a24295875d1142031c1fa81cb03a219f404e843d08ba1292144c1330892308c21984e7052a145c5f88d5315120a245494517826623443178856873b2ae454a8e9282af01d4039821700de1f5c6158157094204ac20e813916f9055e08f806105b6172c2248b79021a0da41fa811317862fc43ae843d0a2e0df44be81570e0a1d841ce853d0f561c7c408c30b17691a164398811235a21fa0a3cbf921fa01bc16d8061150e30943328c2318c218d40a384410eea2a2c43a41478892) (ReplayFast.packedGroup 6 0x28042134709a4820d5c35e8b5e8c5f0c8c19c8b048b4713b42d145e5962e0cfc4fd45b994e629d22acc0091621083e107839082a707940a944598ef602f21b0c60111a50b4e19c8b3c855b04a4093895a84d70cdc1b0420f9ef61f620e2c1c70e1101f603f80fd00f906d63088c0a835b22ac6904115822a06d20bac5b90a55051e94b8857082a083a08ed09907a901f6867811d008234540e2817500fe051c07c810100fa015c25d81db217d05d60a387350aba356c0aac78d1c89051e08e80411a2a04d410481c500fe03e4080807d00ae12ec02c92770e6a0c1c17e86eb0c2218ec80787c90eb246040b5869d09da137c3c387f30b4209a477a8c331351047648282db028e23fc83e841f088a18d431d82fd028e434c02b88ff2212137c68a92770086497c03f810101f20d2c807811d095a0a645c684bb062a05d433d825510a627aa0a3c26b00c2051c0aa82d31e0206b416282ac85a718bc69d8e4915ea26bc15e883282ab0bf40a3c15504d623fc03f89050e6a0b6c0a383cf098e48c45308b39165626bc585853908b1051e31d82db0c220d2c08080f90e6a11240a6860311423c0491881470dbe084634e867a82ab24140aa82fc828f119c0a3415591fe18441a5873502aa191c31b855921ae49cc2c8821105a505561a5826b00fe17947809231098e11240a681552621179613587351616298446c8b3882ab0554301426b8bca191c482411d820203e41a58611023a180c14c831104d517962f282fd1209179647f84450bca242448245e580fe23fc1a584450e6a0f5468a84410202016492c839109ce20a42f282cf0532238418a875092130b6c5a488c99ba20b541c988c88bcb1cd4030932d043a04ec533896b14d20bb48b8416586961ae42f281d702ca129a08cc119022a294414a4905856e0f4a47fc7350aba37443c6c78d24ae29a429a8a6a91e315cc1d848e59b4a0db472548dd8d8a18fa2bbc9a3024627f22b9c5730aed236629c8dd08f930d2c3e448c99a82232473742b7856e3484466c2b51a99232615f8da8916736ac15f8d4291570af46da48a583de3f0a450cb37258e2ce243fcf0107fa20a23e4c7c905b121d687b826490e7008421547c980821f240a0485991663692178ca2705e225f22abc55724e5210634b82fc90530cbc4144831a1321dfa40cc3ed060904e686a813890070d2c48547e3a0321f8a2acc4e509ba15623f9c3d50056426490483ca8fd705a410b47e780b249623f1c02b25be450222cc1e508b11f56556897d10ca2aa23e7ce591a7a105c7254685932e3c02317c62f0d090de6289842306f11f260f784b88f7f070c0d147ab95b62ce457a85db135d1e7e287855909ca49ca2d1c4df0b451e4632a91648f1b293c58a8537162509061208fe68eef136c83947758c2a0b7a3b0c4ed26251d7635182d88e6b006c03f47118d6e1c42393c4bd07a11c260df81a285971b2c165470786762062382c2f9108119c61a286708bb707942ed46ff80421f9a323c22502c511d619a84748c27477446c44138d82104a2e2c4f30b8917ce01987be8bb716c498b43a583ca0e922eac01b07a9153600d8c508a87191c97d451786764d4a270c2570e4d120e12e8f40882714e494843d39a76368c15f8e4887a3166c01087990e1e14aa1d4cda71cc6097467d42f79a42352c12e8cc285c70bdc93542d59cca369c15f8d3e84eb25ac5358a6304ea277200dc3d300350b16936818f85ea0b8a08ed00f18150276010806f8d720b6200dc2c5013a063c308801b023a01bc1e882d3264e05340a4814505aa3a5c010876285ab285403e90d300820b6c5c442c58bba063c04e8611003601bc28b80b7016218f40b9428d85da0bac4b8417385aa474435c401b858a05cc0c786cb013a0d2c308806f017203dc0588201016e1ae407f81d702321d8c00d85e31f8e0a34904826680371b2c2ec801b06850b160b98516851b0c44133420f8812104c765418f813a083c3ea4173813a0d2c0378595051a1b2c0b980b1040202dc35c859b0c2a063a146c06f02e602740588201016e1ae42cd85950c2a0474984418f8bae24348d7834282e70f44037809d02e617742ca8201031e166c30a84628423345413283130d59063e1088173813a083c3658fb500de16542ce834b0bae12f434b8543031e1fac330817322c9083e183811d87a2027416282fb023a0d8a0aac5f322de1faa08ec09d058a01bc10780b701720bec0aa80fd0162008435c834b089e0a342a4854f04ce047486e8f930032243440183a8823b10cc08e92030ec50a36270820e82ab01bc2cd809d0042165430a820f21f6455c2ce80b1016e02e416282fb069611441b18141051a08ac2a485d50bb61e640aa88f2851b03ec07a80731815083e241807500e60b1404e82fb1f6a01bc2279311040209941469165003e0f44107829889072e0c241454386e234cc00f8f2a8993459406992068907027416282fb069601bc8fe848321ea13240398075020203e41348c0b012e241226cc037223d1326241822a841f113c1078450890701bc8fe809d058a0bec1a585490a9e176413485e106c60b4425e854306850b165d982c485bf47443cf42c58422154c46642118faa02720adcfcf045d02760ad809d044e03f4037826f0bba056c04e822882b70b1416f92d302b608447da806f016e)) (q (ReplayFast.packedGroup 6 0x47ec9648525079600ac86a90f086db07441a48b870caa143c33b836c83a30f740e88629017213220e8cb8703a2122c6528ca78c72152c56b4ca587aa0f7407b80b701622e1c8fd92c90a4a0f2c89b81390d53071c0b7880689172e1c1ea863d23f64b242928c9e86db18f435441d1970e0f7428786750cee329405b80b1013e083412580f70c7a143c96486a90a4a148c0e88bf1172e2ed4403811306da10f42454ca583a6099435483d505f610b42e39209001e007c149812f1051327e84c826522ca327c651d32b2281328601583ca993f024c1e540db81b609fa644c5970042167c2278a432166234a643c76511a5320e2ff8a5c98f7131c0a34417882e34f263ac2c3060131c625d8248986b09941188c3498c307c462dc1a91f1e085a62bc1331051314e72e8e65080e397a628c1f1034d311684c8ebd07b130fe09a810f035130d649b8b13216a2b42619c2650d92131c266867d147619548b2914101260f2c08183d8983f08ac18347e992321fa21f7c0ff07de2432608d1d317cf2f9c9134c099b5e2fe615d836d1cc92f9e0878be5821a24325efcda51caa323472680e9009e44e2438cf971b06139c4384bdd9b6a451473245c59fb21714938827e97a3005406385f4978b234c33a85f5002a192c1b2406fa2ee01ba5c4c4a103552e1e7bf822b149d28566d791451cbd025604a8370912b24d409a86b902220b6218ac34b0716225434f8a15071a139c02d831496c30b3c1688aeb862a13d40eb434593ba0d145364a59862a0b62407ca5915d616c45b040dd81ba203a5c0c77b24d20d0a5bec02125c604b43eb4a3b8d2a0bca1fac40d07e90cce3498332870b0e1430b49ef8b6216bc51d432793de47cc2d8832696e7110c1834919833a065c0eb4327864e0cdc48c4935801e2f7248cca1903d2312a193c919064e24d2593cb8108162e1a579c9fb064e2bf256bc0210b3e2b1e063867c957f428c77e85f12189234e010859f11a50c560eb831510652a3e14a882891a719f434e88d2950f0d9c28585011da1176e56b8b2715e6176c4d54a59881a2a3a520cabf150e2b1a51bc21f152925a6520896914b2176c51b4b079efa2afc10f8ab2960b0a4c2f78295022a0f248eb4b038b62386257bc5eb1f2d2bd68ad90f2958b3ecc5624ac79bb23782562cec7080e3b4255fcdf725a2376a559cee71d9a102c7704a95997a32cc2038cb6952707942d88c4a827b04f400e4a9182d611aa547cc4b16c12a366dc8a8b05b129be2068a6e951706ac7c79180950f10442028df294871a6c35186a7083102662b780988233046414b491d9b9e34940c28cd68c37179430d489183362242426ca67160e298225bc9490146282a11fc91d1449088625b823f04411e8e72f8c97072a39a2151c00303ae0a8c06e80288e0b024c4264221896e0882358c0111c250b2e08886ac8153008405486cf05961c1435885950b3622a452146b18e0a1ac416580a90042290c1e685d7045a2a1c3d18365151314a41624a8785961c1411680a9079a1b3c52184430d6230941c5863f0c2232443d44a43859608b45214a75858a14a46484705859608b4382473b88860e32382c0a9079a1c1435882cb0d9e178c39d8c909487356c358473ba40a14a422187cc8e0b0b2c11681cd0d630b2c631822d24ba293a0bec17d0d621cea012c4110cce0092165c7050c62290c2ec8553058a0d2c9a781db028a0b2a521c7050aa602a4221801b079a4b84645925325991c161138a750a5a006c03d891f14d625ac527844d00d235ec3828a42950b1c145444a778fa23d0a53ad1ff01520f3403d82270036247c535896b149e297c21f911114c529ce3658a218036275e7ae85e28153288405486cb1196288411685cb058a391471d8c8b1bfe439492e89d694a30e142244a47881a2b1a330c3130cc1291696f84a2946310345174a2d93ba028c48f4a21815228841a5934f0c22076c0a285d905971b2c01082cb0d592886054855314420b145f54a2181521b2c01086310bb20b2c2f7829c9437396472b86671ca515ce2b98f52861f052c1874a1188664812500c44111e6427a4b1cd030732310a054ca6501511f8e0458b02804b00943e340a9815249743f148518036247a3f1c0a9045a439452740a98bba02a2260c09b0fc502a6054822d21ca0e1e92e86208153089c054430f81c20e1a054c0a908a2100c125801b0b960c3c1eb9253077e38ec6458e4712c638fa187c44f1af614b400d885081530c3c43c84c1089e35ec05444c180362444645430f844e006c969844f061e35ec50084c10c46426477f92530c4102a65568aa9015225f2496c40d125905f6752817d194121469668aef162a26844288b109403244464149f5884212aa4f0c52b11f9276e0958195000600a24ebc033264500963a9802493371a9405f497399520afc629423f847e13da3f0c5bd0fc125c6006839092df01a40ee45898b1208124afca050146251248ec91d0146276a330c5790cc1255e0d080c29217045414b4909872242745f348ff80360f5a455c52512e51fce7778bc50fe50b5e30a82d68a5335ec1c58a150a520b5a110d04b09ed08564558c3f0442085467548d99936319c12e8c429157343c622821919d1228608a829a90af079492048538b621f92419c11505311fce7778e388f9341245344735894e) (ReplayFast.packedGroup 6 0xbce3508602844336bc7c28e5e82db0d2414941579f0a398208ec13900b201e4020801500c228741ee8c4522560e44263843f0886051c4d78b0b128a2b6c59d8b3903c603342d8854481f7287489440f58bca239200ac13900fa05b417d80fb01ea005434e811d07aa171c07c810101fa1aac34e86950d46165c2cf802104ca192c1a984cf0ea248240ab88e9086a2f120b6c0fb002a1a5419740fb81ea04e403e807324b2005600a8635027201f407a807301f60f3c39d86c5098e234a07dc0fb0b3e005431a81390bde072c29580f50d8a03f411083d481f704e403e80f5002a0bec07e816d01f50a6e4408bf1089204cc425843312021eaa0b6c6a1064e1e1a07dc0fd00fa3af417d88e101f619548b2843911d100560b6831d002905b607a801502720db403e401581ea1144227816d0c2e0054100883682db03d48a98139089e10e4219843708a201f403980750b2e167c0b6842716fa0c040a082d881f703f42cb860300420d4c13240f581ea13241ee40f5827201f407a80210b2e167c1ee80fb0f420bec221829b22da17ba14dc059225201e427388430022010414d882881f70f7436481390042276c3648c4900b2488407d8c4505131e4433e40fb8b2e167c21640f5851203d407d869d023b131c3c340fb851204e403e820d0c3e0bcc2cf824b0c6a18ca07ac4b5027201f4039807505121b1417986390d3a047405c80b101f603d433e8fc10f1e20a208ec11d051204e417984b500fa0bec45c86390b3e165c3d086c51172165c2cf83d50c9603e408086ab0d3a01cc03a826506a6133c3019209160a007c41488f5026918e62cf85971172083431c44b5851204e401086c505e601f410684b5215a1a1434e86ef20e2448a377c2db18691a162cf85970c731e8430f824b0c670e542f744b585b624dc58884b5162517be1b288728a631bbc0d1428985121a54179832f86020cbc264c4c714750cbe227814d19110a2614482f3063b1b2401089da85130bcc228844f0c2e0f740108015863a0a2400a431d82720f5407e810101f20f2c03e807300ea165c5fe8c9f04ca195411e831d0a621742179c32f02720bcc02c84c909d30f3c39d44c9865e04e417980590886111403c912900220104273868516150cbe09c805924b204e403e813905e6451c362861f00c2092c16d820d05f60e541a18655162226842f786c3065e4c121cacb8f17e22ffc5da8c05188e2172193c34922ce007c149820910510bce09c82f300fa0e5409c805922a6496403a8ebd064d0e5609c87e7072910b68b3816c872b04e402c82db188a488461a42f382720bcc03e416d804205b2179c3dd05e604e21b6c0751d7a454c193c1f300b20f3c07e80f90ede0992179c05924b23af407e8597004209941a991530c0605de21c844e82db19d433b84190fb244a209cc16d02ee143c09c836d143a16849168395259215b42164139864e04e40f981770d920db426382f31d7a30cc05880b701ee143c2a1863d0aaa148c274439597e22da41ca8bf487eb39bc9558c9c827305dc264817707ea18f409c436d86da05da1fac1770a1e0c9c74b83d501b20fd431e855523f6113c29183cb087a099404d90d526010fd60bb85250c664b220bbc32702da324460f863b17760fd40f983cf08861cec1c5869f002e006406a8003143a210c329920702ed0fd60b68bbb183e18ec31a8c91064e0b6c31c82630172171417f822b1efe2e041fa8d34912b258c67d4639864e05b417f863907aa03645f9826a8d53241c4fc4639864e074c0b68c1f19220b6c1ea80d9078a2fcc47082ff07eb19541fa453d869214f2319c6330c72008428783270a4a031c354809f04c602e46a88b81172e1f6c8e9811317a11aa6319863903a609942168b810b8e09f42a644e989d20c0209cc32701ee143c05b80b10aaa14948fd81d1226e1aa48a9850f0aaa148c8fd8765027118a6187844e86db149431e92c8862b0c5417e4327864e18f4314836d064d18a6193863d07b20f7436483270a1e15548fd84e70a4a148c44a84c70c5219f47c386550ca60a6489b83cb039e273a193d0ad07ba05b41158c91099a132c1938b73060e18d417e834b062a2e041e38a1d0ec240e452c432787ba05b4856822b0996131c2668c9105fe15fc16d83d9078e0c1c22282fd15ae0d2c2738843064e20cc876814525de36e405d8134864f4c541934b87987e06aa4edc3010b2e167c1a58615190d17167ec85c481bf427406f80e30719201e94c8e7c8b8b171426d90e682db2e1c31e836d02da2e1c28786c9100e127c31e82f30aaa14942918629112a02e41ec4895804207c424f86c91f7218a489b80bb0796072406e81a7025622541804807970e18f440389db02da1b245c3850f0aaa149426380f703e619f43508c0b022a0da44144c0b80421d8c901830093b72e1c31e8807170e05b4287855523f6139c2928f870d920f64263867d0ca644dc1e5808b202648c4585843f213d228e4018300900f2e1c0b6850f0c7a15548fd85250c53311461944e9a402302a0b6cb8702da132605e863d25e9122e0cd89da86db4bd405e42218042088464f41d181ee43420b6c16d19922e1a0b6c3dd170e07441b684e90692165c2878263016202dc7c88d51038e07240b68763100e483493488a286db07445c383dd04ca0f5406c836d194e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d429e80b90d0202dc05883ef08a114f607f80f70456006c7e780f504ce02dc05892f5227a00841e783010d72243410b853d06221d8c98888eb2405085e10b88330eba3af24f2c63d0455278e3468d8a87df006c1ea8fcf25f6113c07b83ee93b7144c07a414f80ba053a4ecc00d259d27560f9801b01ea43ec96790071ac20994007857104924a0c32a85c2939f119421f8d9a91f30b3c47c499da622053447cc8f903ad18a6263923087df16ac18783ee82cb02c407f80f7060205943b1801b0c520f52483cc91161521f621a88768cd719ac43e8e868cd339fc3348e808cc312f433083428dd3241c69f43618cf226741b0420b8a3a082a2a0c6e90a8116e685c8a44885b10b42dc862084231a5410849638a0e3f845e44947908e395a471c6550d9219ea437cb8d11c601da3ecc7d9072113d65278a6b14d2298c9508a5e812f025c27a857910dd16e621685b8925703642ea462b8a6a18aa26bce511ca6392c26b8e4e92332aa42748b9486832c7c6ef432d86820cb44ea4869955a1af4434490ba3ee477a063c021018e1e1a47cc097062223e4419443d881e10f2483cd490732313a480c33513c91e8e92887a30cce0fd247ac22b21322b02475d2e10455239e7f78ed291a740e41e548cd84d62aac4f38887154114ee00d853a919322e46fc85031bf522e628084fd09f637f232dd0f11f1a091c32d8468885b103421648af8a6a4ada445c5a70eee2b1a29dd1ef020510b629d888b085914ee29d8537164122963b18e968b7310342dc4891954a2ab454b8aab25422a82445c5391645220647e82ca90e7125c0d54401855e2e642004325864a0cf4526487180122522434c009175a27aa42ed2811b61212e2648076908716642c988af0d6120165e08bec8ef3313c3bc8c9c8dbf0cf481f458b987204d20b6c16d100911be25186df0b1610cc23748318186011444843ad875a11aa416c411080a39ea407c0cd01a224aa1a0c341065627621adc35906b63afa1d7c935075d1216242894a826b011409a45f58bea0f4223bc47712910fc61a1852b0fdd0a9625383f10549043609a910b02191f9e73b840b1d010dae3d08462820b04141b547ab958a2aca358c34b0d611e464348844854f072c153478fa17e24122e1c6c920050e162e183848edf1adc7b9473b81722292275cb751059079e27581e684fb15d413e42018402222a377c1ff11d51b4622288e68d631b1c5ce42a7837a0a9a104c20909be3e5a342c90502820a7221bc9051dfa0a72129c43704a63032325c5450312061c663463998ca31b2319c40d1585185e2068a7e865b0cb451145ef8fae06a20b3c93502ce48722edc12d025600a22e3c6b123a515166ac8e9b030a3422279c337066a27aa086c10d087913a660789e2899f29045838a37158913262b88fd5208512d62b890432376242c7ea4471a656205213ec27d237510de6098c0c885b10345af44179f4e4cc2207c6931485041601c810485670acc46643c9952a3df21cac455128d0c9e289837717110a56193829486db15b41a48f1d063e0c9e1a582d10ef50c4e28982d5888a0dca144c0f50512144c16a837285130c4c97a80bd01ea144c785800f23f60dcc87d83dd188a126c364828886270c1c07a925f04550b6680380f4853739dc6a3840f1d0104e609c8e7c8413360c0b5887083b315a47274139992e36bc6f68e6881f728ec91640f58272191c00ac139002a01f206dc41d1cb5005606d8139002a03e408080fd00e601d460e86ff01ea007c10440f580420a6c2e840db8272005407e80db004209942b8835300ea03f408080f901ea03ec13280211052076400f9167022907662e8823d052503ee1a58603059e20a207ac12f0756007c8b3401581ea0db400a40f582720c7407a80db01f6010409a81d905ab11141ee41d9a14a015402b831d008204d462483010696107486e844f03e212b425d82a722c9005607a80db0272083400a824b0afe076430f82fb072a176c18e82d9063a083402090a5026a015c02a840311ca24645fc927f18110766180834b0afe036c09c831d01ea005412581d910520b3c168832f064e05a418982d507b10c4e0b4834306260f7413281f1095a48820ecc34b18920c7416d8021041a010485281350d720154201891911ca302457f8bf9097636d40ec81f10cd6103440742d985b220a207ac0f50272296c1b6c0fb11910b561e4836d03ad03d609c8a5b041a005412580f505a90db626683dc865f132c36840f58bca0cbc07a4367a4320f2a197c4171cb10b663b0829681b704e416c803f04c6036c6a8831c864f1d8414c42d9906204e41328239213213cc1a680150ec2311416c83d904fa004400c8101106630749058828863b00448a542d98b8e0b641ec823b0ba10bce54383671bc213f46ee42d99aa23d9a14dd16706d10476260826481f704e43f3811d0272016407d84e901f604e402c8015143a0e44220838f207244ac97b807d05f6451c31d811d1d7a039c106824b0afe03f41df82d9053605e43c2860317861eac5f88b270002290214dc139143a44ac81c8059071e0efc16c80fd25ee01f475e857f05360994301877b06a50b6625186df05e611c207dc139023a005407d83cf143a308a07dc139002a047407d8439086e04e402c8a1d0ec20e3c06c810106021b441a58aeb05b1) (ReplayFast.packedGroup 6 0x20c485b47518d92127c51d867d0d421954377c2cb053919ce2ee8af08cb31a8433e45d58ffe04d45f2858a8b9b230c33c43a5955a2a941d2897c8b7f127c3404037806e44bc3d54031806e00c462144c9a23641842c743a5827e1af41d244b5896a23e4264457b8f0a01f2286cb61023113ae34b8b8487ab23fc1ea4491915e0b2221ac2f508190fde17a835687d3079430282f9184d0f0606685b10fed0d5609f913e86a7078c03486bd05f24b0c7f9432f819e3d2424886f4836b03dc153890c83030cbc1a1411d883a04ca08bc0f50b4d031e92f80f4815b0bac176896a800301f403a80c70aa23c2c0c0811701fa02b4296801b036a00044e6811d06a633c44c2400185da0002148d23f09e106d61fb8181022e000408080f900fa031c03980750a5a0d5419481b505da03f400d8291134e0fa408e898b06a6354411d897a85231b0c07e806105220fa408e835307823cd41bf843509b342644c643c193260f044c14435931e25fc1e0c23b1aa10d5600d80ad0a5a00040c083d521320d5448d83c087ef000403e80ad044a14b46bd84d9213201c41aa83c107d313c43e0879720810f0600d924d136d0d5656682e513190d4e36087d306a906060568180822f02b408b818183da0602148c01b136d045e08b80010a5a0bb400d89b70afe173408ec5ad0b623af44c64117800202b4041c2ed1369000608b807d044a031c2a884eb01fa08340738001010604746d1411789b219cc08b86ab22864d8a08bc07d041a175411280c70a961544275807500e603f426c867307823e140ff9099020203e405682910b7e0d4c3a886a30806112408b8435126a31f21e0c0e71a1600dc14883c11d420fa4378871d0a1a0812148c1ff26c6026c2bd8a49194600ac01487a10cb20a441fb46738baa07fc26c807d21320ed411280c70a96154427580fd00e6006c0739259228e4a143778bf11a163a8421580371e5219cc75346efa50a031c8a3807d00e6496407e854b044a0834185871d0de21bbc5bd86372072025c30146ef81ce0fa471f46738ec21bba2eac07d044a368a26cc0ad0ba90476286867309b233ba000c0e700fa083407e8775020203e46d1850d0ce62f8c6778e2706d2000408e85d102f2100c96a46738ce633da3bacda30efe143433987748a1b142c2868ea88eff389c15f8d368eeb344415f8cc689d703f400d824b26da0f8c43c43e19c763e146d1411d9f0a142c71286731a15031e00d92fb227a4bd4056807d00ea089406380fd01f204041ea83e10a1e4b248fd8525023a4d8a1f0ccf1018d047608e826501361dd408c40c780fa006c05680fd25ea49cc11287d514ca21e2056c01b018e4bd41f0927301590f8600d80c700fa092c1e79121044a08343bf91ff044338ec6d18e431c92054e2088f84818f0f3c03e801b0a96154436680c702a61dfc678857115ae16820a9c07d044a03e407e807502a613ac0f984450dee24120a9c0c7003601f42a883cf1aca152c221858d03fe448403980750efe11143c08a9715422a8c5528aa706fe18a41f08d831ccd031e030807d01fa0f3c2a585511aa21114221815300361dfc132801b018e169a0a9cef504d22a5c4be8a7b15422a8c0a98aa4815b006c2ae822501fa2d0407e801b0aba0894890820d01ce217c110844d1af63be47238e3f19ee02b46d1422180361574106840311220f3c3bf82211126199c4344893a3fe38fc67b8da30ac6258a448ce631f0a36ca434ce651f0a36d242fc01b0aba0894296806101fa0f3c2c6826900362244556897d1af62a12405c6cb13ad1f2600d8f5c880b101442f47ab806e08123b1c57103fe16ec20c8763217646ec00b89c907951d8e06f86828ebb131c47f877e829f10e40a7467b8b3a03d2326c05921490e761c2839c8c730e143f746339a92087c6274579839e0f642d387771476234a291c077122220ba12ccc410c72096460b43c9879223dc3d544f380d20f2222ec7c9144d0f7e06a880a8623399464e83991d0901be4f2806e842f0f7c731406f80de006c1158f11042e01bc11583111e223a5c61b852303de19345f98d610ea2034c22e853b003613cc97a8f93048a3bd45518aad152e17f41fa452380de08ac188813325da11742798b8d0fa913ce00d81f3079e358497a82451dea006c21f889088bb0c4413743ef8b624782197c57904890c5e24d868086230084037804501ee03fc60882a703ae02bc4fb42178a1e03d4449406f845618f4037416582da20a2037c22b00360594578822b02ca01bc74b801b13aa03d45b885230a4a411a0b2c06f02ca2e3413787d482cb08ac037826f171a233c296801b079e2334058c4c70d0101be180822b00364bd4037927307de0cbc239913d013e0b6c07b80ff0eba0f5484c88f51c4620a4167890d097605744b0845d0c2e18cc62e88690b623aec279406f87de0cbc115801b25ea44f47e780b1004202dc18086b9003603d413380f701fe05944868217062e0c4433d869300dd0fbe197801b079e1dfa197c22b00364bd41f792730d0244f407b80ff065e0f5447a8e2306021d7441482cf097611d44d4432f81fe03dc115801b25ea0fbc89e83cf06021d74197862311f23af434e930f23190cbe00d913d25ea49cc18080ff01ee1a046a891f910520cbc5b0475d81fe03dc29ec83310510fbe115801b1f9e)) (q (ReplayFast.packedGroup 6 0xebe2cc85930d8e1674295820e874b34ac115434180421e84254432b85da26820e0c59d03820d0400d80c3094243ec40e41c18bae070400d859d0186128401388450bba00840d387d7007e08aa0e0d0fb0b3a006c01380c3094230e436381c11f7228020e0c01b0b3a030c0e080210b26166436390fb004e0264227841908c2236c1e583d6859f07240e081a4841f00843bf40dd8aa61142046c1ab13cd009e2fa832b011a022c00b80452162037421187f3004e083c21f84cd0da2023c2fa808d0d4a0b3c18c811f0186026497c83a4841f1fcc195804521620374107844e804f011485880dd0656009c22787f3041f030c2fa819b24261a92013c5f50fe60cac046808b008a42c42108021083a005c60d808f01ba10bc211843f0996133436886a5059e0c641d780c301324be4107857d004e177471143af85b6030c04c8b17162a17ec1d7457d8b4e388a195c04501810376220844501ba17d4418884507ba0f540e7910d0bb20f2a06ec441088a17d421780450b8e066c06e88310182211462a83dd07aa073c47485bb07961844115839108c63dfc61282db0f6e419451883210656196206ec4210b8e066c83184230042011428a881b0d561fec4618c550fb615f406e866a8d5717d4355881b0846145420e85c7088a0114060819b004217d43db83dd07aa1df41e5481b8b8e066c0ca8441088a17d4001839103ce0f723edc0210ff6230c1e5857d0cd70dac7484669943619ac33446ab839e20c2198c33115b51a9e7e88c908d33068434045f5813e3c5c3ed8bb5180a0aac5f44309841a01f4184434180361a8435586990d4e01141a085e310362d9411590a500b2211482e85f490370d048838f1709e602a21a0c341069616247888b9f01510d0640d911d041a006c022885517a63f3c5f88bb506820c2c38d80c10f5e024441648558a92154c5b8481b8a92154c1068b7104963f3c5f88bb506820c2c38d87af103620b62e58bf71e72300a40dd14304cd20266d78d0104ba39fa3ffc42320f91c8e10c872317551f4e2878ef70fa615523fbc85514cd1f9e19c8b168fa718dc3188a088fa301bc183417180de08ba08ac021022a0a6428681712089143625e850c8f7f05c47c84325864a31a2349c69305a205b23dbc6a5011e0b3c55f478f866e0c8c4f9477f8eea19f42d447758ada235a3a8c00109e5195e054855c876714940898ba508660fec26f865725c20f141d941bb8a0206ec01d46ef8c2223722c4c00100fd0a9e1418055001a0a9c0cd84ac835b216443581ac833f1bbc05c8015033e02642c483dc8ddf005413746b180362ce232cc40d149500562ce8659033e066400a82288cb301f42ce809907ba02640f780b90a75067e0cf826f251e40b22eac211139516fe947809908a1066604c819903de02e4000853a833f067c80341998332165e04c83dc864f072c3df419fa1f60c9a0ccc01b01320f5c2ce826f1f4a16fc2cb84a11f56027c5cb819f033202cc2dd859d0042195432893190baa075c1e5880911551756071914e8b7f165c0d0923c8b2f1674340458984221b1c010857b0bc61f447d2457b803601fc0544579804215be3db928c8a7b273c054452380d2247a24fc5070b110ede1b9837509b625c21d7c937161a2f3c58a438986462c02150d20106010966631822f149d04d622291fe821b0bb44d740998132133424f81a70392072c0b484cd0d9219f4327853c81f7043404c84cd0d92127c1e680210356069c0e4825901761f5c2cf80fb0269096604c84cd093e069c0b481cb03920f34424853c821b0264266849f0ade36dc0d34099821a02642df856f04b20f3c1d74259821a16fc2b78db7099a127c12c9157035109662df86c9093e0f3412c84e715ae212212cc10d078609648af8be9180a0a843e98bea84b304342df856f1b6e026426681d710fa2dfc49a83b084a721f40eb412b98a620b43f34099821a127c20e8b7f0256133424f8681013206a2095d1370d010436364849f04a6008412c80b9008a02cc2df859d07b2043409585db01ba28ec09acad707120f2a086c253004209642df859f0b2e167405c83d9076e1334364849f0cb2011409a8369089a0f1c207810c85af0c745bc425984a609bc129859f0b2e127c6dc90b704b2008416b878e89e708a403e43b7899a111424f92e504a609643648a3b0cfa1a843774259893e3c5c33d868084a71d44129825900420edc24cc045015e0c041a586b903690ede01083cf099a127c0d4829f0af6153212cc253099a1b2424f844522a219f435085d50352307461b41d383a601ba129c49f04a60964222858b1b71096612981cf038e127c3a887d3004213342df8673035201142c580c1087e23a42bc8a3b079a22344214253893e1a041db84450eea1d4412984e7230243b41804253876e1114339812b025a10fc26684030ea21dfc3ba849f1e2e1f4c01082db097e198c0bc849910920f648c080dd1036005c0288a3b07960df48948253152e25f44948aa5155a078c0348fe484a70bcc12c8253091e2ef43c48033171512662eb86b106010ede3a89151214a24d43bf8775093e3c5c3e984990d920edc34e86510c9e0b2c1238f9f0a463bd454b897d125213cc55145238ca222b411585228fa70d2c8aa8301088a18f48a88781a14a08aa3bfc58b10621a842e147758692) (ReplayFast.packedGroup 6 0x2141d54369810a0da21a1c0850685075e04281d68c9702144774253810a094a2bdc63d0af517d64cb808523ae17aa2f9c0850e0a09222c8c1e320650396042915101ca1bda2c0c0850b2115062f9807c8a3f0214325451d9d7614d44f144ff803608b222bc28726210ee615681331a790e0e1138367800208a21aec08511c10b7616e899886b31d741dc42dfa442099211dd09304760b7a1a6c55d18c50ab60bc8123055a26ba0fdc1fb10710b8674b81da811b2e3412a808c85170f540e183ca84a345041b34213841a01f47bf41438426147c029803d03f214141ac8457113213fc8a2874f0b02094436a8f0d0f3a1e9c1c18cd311f62d14170828b02861cc45b74349810a196211cc0d7047209fa193c1e31fc642a2184c95f1545097e28e872283974c8491a826e8303021413e818083871f241ee41a3a6061c4a055c35d010e1b62042c5411e2e02145f88349069a2fb45f0914117ee02ac821911d0486300c5bb85610a0a097c1848bb5006e0cfc4b140ab869a0d248a08bf717e2092c0d185f516ee00e404386a502f202ac378871d17e20c2440841a397da0d243c78f99064d021604282310386072c5cb8805013e068c13286a113cd02161188bf10bea0c244028bb516ee0c2c042871d0de2413c0bc86a48d431a845c945419726301415f8bb489ff13fc844404d809a00cc27f851d07321502157c1c902d60aba370c6c123b51b4610686d0877302e41dc890e8da34b34035806d12251b1e4288920806b097c2b180871eda418401a46c38732086499146ab83be2efa352c3490f1e2fb2350c18317d91a4e1188ba686632c0459e8b3906622a8a335c4031e0218a4775465981fa083a325cbe7187518e607e861d854e42922f9c5f5165917be5b288a68ba300843df41918a0e0642153c5f5054d171e2828f3887ef07941fb45a38bea20c2207c6c9081d168635186928b3f0bec03e45458b36276a1adc35d06b5007e00d801e896b0b44393448b9e9a1c221b6c56b06d911be022848a885f00842f7429589da0a52216c5f51821103e329922287c702e41bd43b98f0a30da1bdc01b04de007c13242858aa616747e5424596da24f20ffc6c71441074e9468f42838b28b451340bd80de0bf200fc01f0ae207140f981d303fe098c6b080c7017a13ca0ffc5a703a7007c06ad0990eba03520e2c11b003d054e2168e44823742641ea401f8236169c2b8801f0236054c94180f5098e27d44824153823615c405e811b0ae22e440e9928300fa3a5c0e2801f03fe076c00f811b038a074c2b89283058a0874125815283ff08741258d5b02a70d1474d8e991d3a054c6e341d3838a007c2b88245038a007c1a481d301f2040442d890483a7046c2b880bd045d071608d85710297276c2d0411b972215c40a581ff0b3e046c3f981d301ea3c2c00782490caa071208dc11b03fd091612492ed120907fe1f1824509be07fc2b891bb1762040425a42458ea207fa11ec64b0a8a34340c18d5e83ff052c2b88245003e4bb448290430caa2ec403781c58f0e0c1a0a5c01f1f8206b208dc0c70ea1034e207842e803f15c40f7801f002a034c5c887eb048a410c6158f8f084224d2069c01f002a2ec4069811b0942035c04c81ef133a1122069c0d30237035c00f8a3b0509035651d8ebc81a7035c00f8015176202640f7857103fe128493980d302e201d403987850892075c3ef86e102ce0712069c01f002a212406b8bb101a6341405a88bf237e30bc7ca40d380fa300200fc01f0b4e035c1a681ef03fe098c903823b00fa17441b4811a803f07bc2b88b910fd6034c00f8c5b034616843b085a713b6481c99284c7094618742dc90211dfa04446bd899681a715c43f58b910771007e5c881ef0ae2007c2638c5a803f052c1bd8001172207bc2b88451089203542e385f3003e034c04d823d048603d462d88c30ff61d841ea846f079508f604d8349047a12ec81085a310f917ce0ff814b0fae01f45c881ef0ae2174412486ff02224b720a5c571001e010485d873b049103560f7801701aa052c63845c7972207bc2b884a318b5155e31e85568afb15ac2e441af83ca0cdc56781ae8a5743ec07a44a98d7a1b0c591447f8d821adc5a941dd94f60774554422d907e08b2230c3bf0eb903ee2d383d907ba03ec0614005873213fc00244198b4e0f641ee80fb1f050ebe222855c8323021c5e481910ac6097401b847f12c5029e280876b0eb61c7c3d680a70a723ce2002cbcb000a17ca1d2c5050f610e76106807c86cb17743cf434b870a110c1ea4341818633e218fc6390831083e910912300aa015c45f41c1838216648848b828383083c0e085930b320d0424d86750bae1084363802110063be42278419182a306415e8b9a8383175c10784a1093619d423981c10b32164c363859d0036008440183d721320d2c1a4831f102a1d8a1a5d04305b601dc48c420f976607042cc85930d8e16742ee801b0042175c1d283d7213248ec1a590bb20ca083c0d58db909ce46042ed822b21da01641b2830086972ecc1ce834b0d421e1c180439d8bba175c00d83a507ae0ebc010839c875f177436385d700360e941eb83af078e19f432981f5055e109c52d822a875f17742eb83a50b32164c01083af085f1e8422743a58bba175c5d985990b2600841e6843f074a210c1d787a10601))) (q (q (ReplayFast.packedGroup 6 0x10dc0cc81ad036a10ec0d481cf0b46073c03b829f175e024c33b80512172044418c816c887706540b4886e835306b40cc81b5035201140cd80270d4106a616581ad02ce10dc5d781a9037e0da6162831983b6356a0d4c09903520da40eb921d0cea19dc356843b22a213ac2254167859610dc0cc81ad036a02642b58a3b12ae12840ce807704fa059c8f38f2324e60c62165c2cb036a02640e142cb886e06640d682fd060e184436289030d5a1954165834b02ca0a7c791884a8a1b195416544378fe60c1c34081b50042231c2b78f8a8553351c6d782bf1d0106660cc82a90697165c0dac50d069603dc05c81ef0036007c42490650e9e20a405780b501fa06d401086b9017a10da286c6810696128405a8021015e03dc3e48754869707bc04c834b0a75114e4be8aa907e30bb4206434b86960084250807d01f214c21a5c34b17e60264495434b83de01f40398c1c8633169c22988dd08a10c5658885b713f506de592893f13fe2a6c35b8707036e145a100c7e307a905960b2801b0402030402281ac8403006c2ee8165112e08ac00d81650bae177442290fb112e02a404581c90c6a0b6c0618c390d96084c1008315099a1434414431587aa1f8c3358391088229ba100c4db0696309438480991f721d8422441c9804e162a0b2c01b0042166c2ca86cb0bae177445481c907aa1114100831d0b3e0b5c0b242018d96166c2ca80210bba22a40e483d508861d741008445099a43ec2eb859d04960c5410686a7063204ac58d833911c90c663b283fd0c96231462b43158d96166c2ca80210bba22a40e483d508861d741008445099a455c2eb90fb05fa12d418a8c570412231432543158d4e098e0958b0a84030f54266917311d60c520e4c01b0b36165436580210bba22a42eb90fb039245cc11583c70426293c0d686b10336489a0e4c263076a006c2cd85dd0bae16743f183f103920384910824b0d4e2f7c57f85e5035a0c6405d820087e3175c2cd85950d9600842ee87a107960fc42b946b1804214340c980450d42489c059846e8d0b10cc22642a380ba0064022819503360a8a341c0452215124e04c8132834b124c0b581f10349196631e82ae8b8f140c12e8f1481d30974074445f88be094a170cc07176e0aec5f742b19b863c4c2e3418f858a4bcc6ad417385b6063c1068d5b0c22474403e82e1016a02bc15886b902e607bc00d80f703aa18b625d874e85c308346ad818f00fa0b6c17043c3a1f603d405b80b90d090eb623583c3075918ae34e8c290e7117369248b9907f51456001838b0cb205a47bd44cb83d24a92128c68304a112be36785e28007000c1c6427f80d2078c3c987950e061be40ac81b90b21088e07a826e840720347f9418b803609fc0c5899115ce079417a88570d821d143a487030e4a1f2c3cb8ad30a7201b4820835504462b945718443260a2ba415f862a8317426406a820300fa09fc06b854d013e481c358818b134625744de8539066e221a0c5c6c105ea0fdc3a287490e8e1c0c38587bd095e0cdc0c5436184fe006c1b083cf167226bc36083f70e8e1ef45958413161512be4fe841314250d8610180d701aa01f4903813309561b4c1b08d471382048c50b43618da626bc13f82f5001109fe06a8a60840703541018a60847316bc806420380362ce413f823905d6080a11cc1ed03ca2702101c9af161649043a28725047201b429c820284ff08e406a82eb079e09fc26581e503be0d844ae87c301321d2c25789c689972c2c92087470f7a104c59543619346104c4de427f8036270c58c81e504fe1d14381836106aa2d621b0c01b1386079413f87450e4a2c64036844324f6080e101822284ff0d3c3b7833b16b6026450c42398036035455d8a2b13021b041fb87490e8e1e5c3de8a990826410455883cf157104363df926081ab08e456d862d021a046c1e780d501ae006c265806f000241f44588ebd04fe1a5400f8b0b0a2a1fd45519087098e0d82265c3cf00362c2c26384cb15462ce400d8eb7115e17342d78b2a8b9b3adc3a387bd0d82402c2e98b3b0afe421c29685cc8a6307bc3c280fd0a610f8e037822681ab035419a833915790e2619b833513cd08e656d83e304720e223e4c5ab22490f8e1f181331a7a1efe1568a0482071a84020804502050abe00d800100de157214dc29b055e35142038d4c8f6f37bc0c28d2c861b057c1864409991639141cb8e3c855f0a6c20484151cf5021604282ae817b021405e4115810a04523d8c08511410c7e042831e8f2302148d54137810a04da0b8c08502e11e3e04287d28f0f02143e8420f810a083a1d9c085076506d604281b480df0214037477f810a1f62286c0850a19198604286608efb02144404401810a10021f8c08507e11dee042899a8a630214298446f810a11ba3b2c08515ed1d8e04287e8859702141654761810a28022b9c0850ae51d5604288be854702141514459810a116239ac0850e691d3e04288328e7702144784731810a21da25ac0850969180e04286028e4f02144464723810a23ca389c08512191c2604288d08e0b02143c846ff810a218237bc08510b5000e04280028db302143bd46ad810a1d92352c0850ea91a8604286f68d3f021435645eb810a17aa32cc0850d3d0f9e04283e6897b021425e44b9810a12e2256c085095910ae042842a8757) (ReplayFast.packedGroup 6 0x51e35987bb0fba4ba2086c01f1fe1040e03e8c9881ab00e4282871d0e361bc43ab87af03ee1f1c243858e8183015402b87628107000400d8083055e4ab2041c0c107aa00041e2863d01aa030404192531691020e06080831dde3fba06bc13303de040a06ac001003649e40378f111209030600d820f01820f3c290801b01aa043406b838b17aa00041f1410d80360f0a06bc4c70c020004086806f01ad043606080d5016e03dc05c83cf0036157448584450219035e26380c101aa02dc07b80b904960f3c3518001041a035c11d810d088a3be49299364821b09c40f981370c520d8206bc01b016e3d6c05c81f30d3a475c8fc8445088604dc398919f0219035606081f3079e1484000801b1ac215f42e4857504d1030600d80010cb24ab41458147003603040f983cf0002150c26384450886180406b80d501ee09f477a40d58c0207cc1e7869d003615347ad82cd01aa09c48eb91cf0e62467c19890c5116a135a166c629025608248ba40d780360754485827101ae0d84398812a8517006c1074147803603041e78001098e083c0a3828b152d051e00d80c10c0207cc2908001071e0e2c8f4872714220f7c21f854d032a051c3348abc851718043d18aae841f471428882d481831a5435186d924e5016e02d80c11e5a022a060c16500b6009400d8019226643f42dd8f5b00a20a8c060805700aa0f541078445099a18ac145907d097606a2145c4450c560fea0d4c62f09ad030602d808b804a08aa02ec33914b9016e02e81650036016c10992270d96178c2dd89d70eba11147e58e8e80b70594365805d0bc616ec02d862b07a9016e045807d02ca017415180bb01661b2c2f185bb059a016c00d89d7088a133481680e50b9a31ec483408b8036016c44b81a90c7a022c060844503923244314821314a503060b281a9003618f4405408b808e40b485880c1088a022c14541a98036016c36582d10632011c81680c1088a06a431f43198036225c05442d18036225c7e780a885471b2c00d844313ad091e012822e8403006c2ce833280b7006c365805b1e2e187410082470336065437f869d01520594365863d0bc5091e168805a840300843068201054644ca02dc05b02ca1b2c00d84450386178c87e805d9f9e15ea02dd02d22e6016c31e80a880b71b2c02d925902ca178a02dc01b02ca017402d91330eaa091a0dac0590369091e02c86cb0d02091c22181b4848f112426683cd25ce1452100c69b0c1e1dfa0d4c6a3040106760e0866481bb01541e540db95aa067449f409b804a13fa042c3430fde1cea012c0dd0bba036c0128daf1cfe096c72940258a9217742a7808501b600942f085d90136092c00d8021035220a44828c390b4223f434f41a98036072204dc885057e0aac17b809b1c6e097441a409b804217bc0d4877c804b036c12585dd0042037418c80850a9e15242e58c671b6636d401980250ac2158c2b284f71b56367440a85bd013617842f5865b22f1036e2e585dd010a0c6406d834b18ce36cc6da80330ace1d4c123434b81b603746d740db8696083418c830b0e361ebc38e875701b602142a985cb072a3e142b39145080a100c1fa86851cf50e5606e8e810b96083418c830b0e361ebc1a58f850bfe13421a5c5dd01ba39fc106831906161c743ab803d048e1774743433380a2030a18cc31901b6369a18cc0db061f399415d8e4a81bb037421081ac81bb131c06e42e180961bb489342059a963a1c15f8db281b73c442a785dd0a92083400d80210ed23f3c41e8d6714ee0b843718205061e036c4a58e7b0cce39e206dc01b00420d2c06d888306660e5418c8deb057e36021a5c2691dea24a2199cd4d110a06141998e8681b7006c010858d00560f343f780da866721ec6da430f841a17740428f110ed23f3c17086e3040a17642f080211ace29dc017854f0a920c3c1a58d1e861f0c3c1998ce286df333466e82bf1a310d2e2ee802114ee3f3c683833380360c66333894a861f0afc17b830e840b0b847e78f11010a00bc2ee820d0632353417b8d210b96142c102871b0f5e159c6a5430f8042172c6688667093e0aac2b0830f19890c6617085d90bc217740108d6714ee3f3c788854f0a92083418c8db51a0e00842e58e8709061584187882886330afc6d98667162e01a44dd42e19ace3c4415440db88ee2dac48b8485129102160429121044a154c2ee820d00360b8422784c7112e036a170c01b063a17642f082250aa635ec0b68ef9044a3a22042c5dd04de17642f091210aa6006c01f83492442015c15382e1089e113426684270ef6021425642e18036488415382250aa635ec77c82e0861f12f427b42e1844a0f4a168c01b244d0b2e8459220853f0c542ac42478a120dba0dac30f07a906a61688226821b051c086419d819a132a0ccc3c50715054e6ad815282cf34846a5825b1a790446170868e80a301443f940dba3fe21e41104051835a014434c826f00a21a6404c80db251e231c49a86550ca2091c77a845281b716fc028cdd70cf6044402880db0d8a0bec0b386d9033222b4115419980a206d404c90a522a207041ee40db836a375c028867b0ce608ac3268099063a0c0406d8b78832f015c85241678666183c250819d032e45443524111836a014404c834b0bba0f5c070878080a3066402882f10132317a028c1670596)) (q (ReplayFast.packedGroup 6 0x1d400d85a700a203a407581f301f20eaa075c01b1092169c074882900fa01cc00f80750d9207cc07c811481d3006c2d3805110921d4407c81010dee03a42cf8119105103a600d85a701f204043a88849003e0c0403e807300ea17443a7836281571bbc2d340a783d2033c4099010814b4b34368852312d5023627284dd0631021e28883770359012e137808c808f18f40128306805f00bc07e82f900963f3c017925f00b6006c44b90f51fa2137483e841b1de61ffc023831d05961f8422782670fd63142025c02f01fa00bc7e884dd20fa106c779925f0ffe3f3c005889716ce015402b8267009607c497384bb1ea6017e12883d8805f3c5c0178fcf010e08bc052803500a2318c02f902d087e29544b5891f00d20aca052c02f1f9e021c631822f006a40b421f8274810f3dc402f8fcf21f640b420d8087014a4a341ee40a588d22dac8c1408780163f3c017805f21f63f4426e8f5307ba1ff487a81c307aa0f2c0e7904680bf002c7e7802f010e056c631805f0812188202fc087005e056c7e78fd109be40b420d8f7100160f5402f90f10122230c23681c702de063a048c3ed0f99017e7e884dd1ea64d8c3fd805e810f00bc7e78c6302e200d41e7801b205a10fc27a405f82e2356a017c02f00be00d43c3405f9ee2021c017805f0ca643ec95c878680bf021c023802f1f9e002c0528f171fa240b407b84df09c6106c04881c700be1fb2048d0f101ee03fc023806f0e2611ac04885c104261ae418187b1014e27a461040a78c3e092c09c40a5805e02e487d806f00363f3c78b821308ba0812043c02f00de021c01a8306810f43ec017806f00363f3c0058f171fa23dc426e8f5303a2180415482130fed012e13388c507ba4a340e183d516d63282017cfcf045600ba01ac445205900be81686eb21f63dc478b8fcf00160be497783dd21ea275c36590468017002c87d8086801700bc01a804b083e002c8038e7880973c5c05280a710d63c5c05280a7035634f415f804b1a2d029e0d580a7123a0562053c0a7198206240ac40a58356029466f8dcf1a5e060c0ac40a7830e0562043cf17005e0812025c18502b100d6219841b076d00be017910909c64134779805900861ffc2bf9173069605641aa802f2212138c03e907d209a0d1c21c86030f1604042bf84dd09b601641c7843f088245cc3ea8269213217ca017c04b205a0dcc1ba800b1f56136c0068391086633fc94a902d005e002c01a8465076a021c0538e8d1ce1029e12e8dc30b8e2c2c05382bf1b0d021e6f98ee51a3232ec0748e8d0e2e03ac76e403599ba37cc6968dcd1d1a00d46f3404b810e36d4025841f010e36ba025ce8d00963f4420d80871b5a13e4201837d07860ed40848daa810f108c0438d4d05723962052c0871a9a0ae475c408785760afc69e404b843e108c0178331083e106c2018e8d07860ed41a081e103fa3534083818502b22a4473a808708aa0b8402588d5161e097437680ab18f2018c05241fd88060df42818109116507862bf837d1112078466d810919c90786683857f11120df408482bf0729042633385e70ac611541d187670eb61ed436d87890f5a07f41f583e5091212342c38605021207846984341805e0d046678d1b057e337a1a0c35f0afe0d044648df51a5e31cc6fb8de9020e179c2b180871b2e07e436e4341868232fc76f8ee71b863cc40744341868231fc5e443418e2e1d6c6e18360843f107c211841b043e361477182bf1bdd087e20d8423043e3a346f38edd057e35f210fc4030836108c20f833106820dbc04385630afe22e4017821f1be61edc33383c3076a0e9c3b587670eb61bcc3c487ad014a123c07384bf07ba172c2c343c3939e0f5210fc191043e32521cace8d19950d861b082bf1d1a35fa1b0ce8d1bd10d5617b88851012061470b434b83de205a1a3d10909b644a21a0cdf11b0e0afc77243318a2214943b48319001a11048864299a40605160a288a4831f0a640c7432f80a2169a18cc55b004a155217cc047018602fc87d9320806f141c12e803685ab06ac0ac42d18bfe3532166c2cd00363e0c1a042cd8b4e251a01ec039006600f461e42b3859a0acc4b942cd98d62d546264129824e04a44ac423d847a0562145c2db046608a413ec2db1ab608cc16282718c22118a119c025015904b60f79063004221b40d5812d085d057e0af8233107508ee33185cb0b4e25f42c28159068e395a0f1c13f03c601a419741598476006c48b89fb02b20d4c4ad423b82b2256c17c86bd03ca0d5c4fd88af1419083e2ae806d020505664ad83f1141e282c0ac895b0036245c4fd806903c6110c503813f0036245c1e6832f140505fe3d086ac82b3283c5058a0d02b21b044ad83f70e8a1c0c17a81e513f60d541074159941e282c4ad8a0d13ba08ec4fd815905b60bec42b89f10e8a1e0c2218a07203609f20acc20f02fe0a1c4fd8a0d12b609c40ac934f13e1056609f81e505ca182442b87450e061e0c427815884e305fc143895b141a07949a789f105ca03bc2d685b104e109f61e78a0282ff256c1768a0d12b6079442b87450e8e1c0c3de817f13e2110c503813f02b2018413e852d238109f607784f10b5a09c675e89ec82ff256c42b87450e6e05fc107423b9416283c506891713f6256c2218a07027e0bb4193420f8886281a0fbc5850dbd) (ReplayFast.packedGroup 6 0x1cb416d89b90e9a3ddc03182fb00ca13840fd899902421b9a07cc0f100ea42b2071c0f100ea26dc48983d912d612cc26c40a181e201d448983d90196028c4d7801513760cfc24380f1136e2e8c3a48f5701421d0c3e286b30ce200544dd8ba30e821cb419f80f1136e092c40f88230d1619243228643201a492c4cf85830a5e423c38a898d0e5208dc7bb4075879e028c4d78015137603c44db89ad0b5e04a40ac833f01c6492c4b5852d045607cc03a80f920fa04dc3144129814626bc06589ad025220841ac9295001a442c3ae812a825303c44db85af002a26ec4b5833901c714e4209924b0f8605643a581731d6d032e00a89bb01e226dc4be8585014626bc359823b067a032c4dc85f90a6a051c3e586270d121a342e7866e819725f40658913079e26b400a89bb067a03c44db85850b5e189493287c103661dcc7f4813081971b340f88015137625f419e80f1136e16142d380a3135e1acc0f4872f0cba4aa43a189ad0d1616b42d887c503ee19bc4c6847308f6104420380e31366110c0b5864b1b8a3b22051c135088a028a031c06301963fca051c0a3122603c44db84911371028e07889b7079e26b422289b9254208d204ac015067226ea00ac01512fa03c44db819f013205645dc87450f9602544d08445087e26e44d891ff09a9025600a897d135e04a44d7801512fa03c44db809902b20cec04a847d1366103c2bf8239135a0f3c07889b7002a25f40ac833b047226b45dc87470f7a1d0c39586c11226077488282311fb2263204ac01512fa03c44db809902b22ee43a4833b012a244c0518f56812b02640ac801501e207cc0d8815d02c226cc207919725b221241e7809504a506c600a897d01e226dc04c815917721d2438581df1ef226ba094c9b51f6e04a20cfc01512fa0cd47f789b4802b268407889b7036200546ad8307033e056437087450f96077c12a89b90a3a13544da8235887e26c200ac1b101e226dc0568235002a0a1412a844504f909560ac813304a908d60d880ad12d603c44db89a10a721b1412586c1118e1a04400865508e626cc4cf83231d6e1d243a087470e7e1cf43de845b2012104c0448d990ad21dac3948f55046906c607889b70362067c0ac83371ff2098c48981df0d82268437289ad09b209fe3a387bd0e921bec3608f55210a1d3213ed2c71369098e07889b70362067c0ac8263066e3fe43a4879704a241044da8445088626bc099887e84c747fc13e89b5137206c40cf815903be03c413189b684fb06c40cf89b902b2077c07889b7079e26b44d085af0a6a47fc07741b181e226dc16d827d0132056437087470f7a06c44dc827f079e26b44d085af248909fe0d88301122606c44dc80f1136e0b6c13e809902b21b843a28733066e09fc4d782ad0bfa0ba4160845713610a1610f867a84ff09f404c815901e2126c19b81b1060226e44db82db0dc21d0439e87450f961b24144867911c619044cf830d050e4c444d884d5134106c613e844505b603c44db809902b21b843a4870b135e0b640d8840f136509f64da82db0819098e28e89a084670ee40ac40f181e226d4145840c81e3006c48981e901e226e4119896b1ab62efc3a486fb04fd08ce131801b1226033c07889b90d7a022c03091ff1fe503c600d83cd135a09f411980f11226033c4d0896b014a0e847f986f50d0e1db41de837f026103c600d8913079a26b406789a104fa07a417d899901e226ec88187450f06406c098c443136103c600d891303d202640ac833702621d2437d80f101460a144be4233879a268413e823304a2110c14c8d2b24f90a6629e817c84fb09f416d888e84670a644da823308190a6614c8025003601fc222863d1f5602a214cc0251ab6006c48981e913722efc3a486fb12d6006c489827f93420e84131c3cd1359077619d80a304c104560ee811484ab0ab469d42519e2e24120b6c16d13d1087e28990531bae00bc102c25505a907f617682ef13a5078607e9122823b006c197410185da0b72024d31b13be0ec2006c045001a09ba009cc8f1f0a319a007cdb51d0e3994683882b000d003600687f30082012407a808b060d00363f980410092003c0f0867b0c7a00347e08133023a11140098311100e32440e38479266a0aac080882f177a0e6471a401385b60a7a006c7f303c2012407a863d0082004c007800d0bb607f422183cd06e20e3464891250026003c00685db0092082413141fd8026003c00685db0082011402487f303c203d408d85950a8a1e84365867b22ca022c00d81fd0b7222f4618870e83fb02946478c9d191a325c20882d283c3011413741d18a521f320e7c2b50621071e6d38c67073236c20c7c6cd119506263088551085505d6000802500fd00f6306854702e900b601e8ba918de00b466c41858d960f344eb4183870232d20b8c13303de1a820b7c29903b5007609f801c82b70f6409cc09b00f904a6028815882331ad409482ed023104a617692c70229046613f90e8822b2aac00d8928821342bc0d54107922a01b44a140dd80b20372080c3f32695030621080c081d7037c8dd890881d304a42bb40d780a24a72039c0fd01d22e34229807301d202c2039c07301d203f45c689e703e603e437b847501d501ce07e80f900e6035c26381aa80e701f4039849d025903ae69e812312f903a603e836700fa)))) (q (q (q (ReplayFast.packedGroup 6 0x18d45464033802607c42638307088a05945c3800d035500b6016859d00fa004c1098345060e0c4c019402d80fa004c367801f0186175c18382fd00be1a5c08e80b08027004c00f83dc8027007c0bf8213032e004c2eb8181023201f402e85df0b9630941ea90990312137428983070c3e05940858403088200b4238809301d60f2a085c84d100e042c74041978c6a2cfa0c4c013184a175c2ef80210b521dd436c835d167d060601085930b32080402880d3038a17b41968cf880bb11cc0bf82db00fa3dfc6404013843e05fc109801f04961674009818100fe05fc16d8189100e0172009c07f109a100c052801283132e544038a568303177c00f83d5038616542a2817f004206040c48497032b0c7c22441898a8a007c010859505fa18542ce85df03860c1c0b282650cc2128c21088288303007c03f859d02fe0b6c136834505fd05fe023801f0512155a00fc01b003e03d610f80f482e7113c0058f3c823b13a432a8474803f006c08e8365003e0b6c2bf8d51042629a403b817e823b04740b9417f92ca2a4c50f4173803e0b6c2bf855702e62aac4f38d5104262c0c50f41738aae43ec00f8e6b00fa084c0b980b1149d05ce12692668183177c1ea9119094a16642c980c1063e111a0b8c443088a401c44a9129113905ae328864f0fe2230a060c5990b2605fa03acb0b02e62ce40b889450d82018c034807502b205ac16d8ff3037203020b5c06300ea0bb412a407582d6026459e8171128a05cc59c82ed00e905c60c5816b079e2cac0c080d102e10606169816b01320cdc0ac417182d60f3c595806303ca062c0b98b391fea0a443a485350ee62cec7f4817082d7018c176816a82e7018c176801b128a018c1a98b3b02e605aa0bac539104905ae2068b3682bb29840ae8b37086a018a0aecb0b02ba2984031816b128a006c0c58b390b6214e4380416b82d62ce40b9c3cd1656078c0b8c443166505ae17a84b300462b6c84c8b2a82bb298459d816b00362514585806b02e22cdc1e68b2b019e057425841718036251435d81eb098a1e6c3a5930a82d749ec5308063041e2c2a019c5cb191a395472580331c0104c617f82cc80bf240402f40bf862a00240db40b1991a395417f83970016393202fccf917b208fa000c0250001010696d8226800304c4000804100be131c058405f800201041374001808204c4000803f112e312405f81f1244212b402b805900aa05a41338ca300bd0106000807d00820894482410b9906294a016c02d12ce2174179810b10ba22540e3824f11bd0466517896514660464512416183ca2bd45df415d938a29820adc4ed051e09220a5d04d208d04ee00d8a690afe007c2e2837d00c6079409d83cf13de14a41628c4a8277018c09d81e5147e16c41468c4a82770794820886510a610343f2879314d60b943468783146a076c6bd813b086228f20a3c54b031104b68438aa281f7195446340e187aa1e4425540b3829602cc070805b0899038607080f701c202cc022817081c307240a58146817b02cc0a59083017a03d408e80fa817b059422640b3829602cc05e805b089d02f605e83dc8167066c0d090630042065405e8027016612e40a584450dd6038404583d8817b00840d08195017204b405785410e0a052405e414b8042052c0ad84410932009a0adc021008a41d40ad80af0a824c4405e415b8b16052e0a58045087e41d42218836829702cc010814b088211bc3b88300829702e430e804520ea114431e822b22c1051e30e80b300420f64070863d008a0f7401080b30c3a0f64070844520ea14ac34c802f0342099c11586690426130453882090255038622685db08de03841504137a18a4be209ac01b06650236023808c81631a045c68134811b18f4339863d055e4524058863d011a051c3118b8d026d051e31e82af215902c60a380b104220a020a3ce2305b6051c564840d1586131c33441479c4618f429682db028e2b2c359814b150216c42e987c30e96215c4c3414b9aa242644978f451569051e711863d028e354484c814b07b5051e711863d028e052e26382db055e19a454f84911261051e16d8617148e25e42fd83ee8163388c16d852d0c7a01444f380b10dc2077c95b80ef0b622a02058c2db081a02c456141378c7a0abc340866913122a0c4988a9f15960f0456441358cd22aba06ac25701a904c600083dc8127024c0c040cb8296169a026c219009900ce01986c2807300e4065411d81720472094c5270331048636083f6822f139c15241158042222a07cc5eb0801038e12b84c88197095c1d240c185da06ba051c57106d901060308021008201f482e8a5b00a242940cb80590182032c2ca859b014610f422783cd02b5032e03e8061045201f40308a5b00a2429406082a70a1e21d2060c229004a1e3a030c07d06f2191c852801700ae016402a80c10c3a010482e82830196014400c8b79022e06742e58f2300c207c47c78a8b25f20c82030d0bb00ee018408a40cb8042088c2a282650b2a3c8c21e8c610492113c069863b0bae2782051c5950b3605d41b540a180de0c1204ac13f034501d6034936100cb06e41934063802a26d404a8fee802b268407889b7002a26ec3598823014626bc065824b00ea244c0f480a101c603e44c685b1067217fc87c829117ae4aa43a287490e8209fc29a87330df6) (ReplayFast.packedGroup 6 0x2c348008fd7168a081c09f825f011244ec062821502a205ec082400580be092c01a8019009a2b441e78b090b6a018c0f2801b1626014c073820d04a20cac0778e3b19ee0014645405f806a00640268ad1079e2c242da805f00362c4c54b8847013205645dc87410e5a2d14118832b26d9017e00d8b1300c607941958c4a8033014c037801880bb006c0318a4f15a22c4c2d8870080330c1c366804d079e006c2638443088a006478b8375002217d414d807480330c1c2228443098e1b3400182db009a00d40f983cf00a6006c340806308fe017408f805f0032044c2fa4019888a01d400186810c7a110c366910f00320f2202fc0951619017601a8204809b00d40f980531ac100d601a805d003633240298035009a01cc02f807700c2018a03bc0030036026405c884718ed01860ac805f00a60134039803500ba1bac28f8b0b024a18cc690405f80a60134039805d149d013601a82db00ba0f3c00d821314d2013405c806112aa25b402f86e080c30f3c02e801b042629a401a82db10ae297c02fc7470f7a1d243b9805d06fa084c00d8a69149e16bc811924514d6111402680b9205a147c335818a809b0f3c10980350006017407b81f30036013404c80b5015e117430984bb064a395a026c3cf006a01748658b73071900d602f80610a5a00d430f805d079e014c0738077191638ec0268dfe80ef2a240e68073805e3242030c05d079e014c0308e45039a094453a406180be017407b81f30036075404384c708861114398812b02b9017e00d805d0aba0f3c029802f00be09040aa405f9922074492e405d87c6014e07e837b00e5013e09181588093000c114403d824e0b42019c2f904dd00b600683aa803f3c0403a401782c2401402786b7237a43cc1f4860509fa45a428d85f70f4a1b5c36a879d05ce1e9c2d9811080270e6c1a740038006004c00f802d0359000e001801f0036211400b4003803e006c009800300c2022a001c003003e00f41ea81f10eba175c2ef85950a8a0084019816525de069c18081690eb22cba019c003007a0f543ae82cf006500f600f83cd05b62d24001803d017a06b201ec003007a375c084403d803e177c00b83cd0b76000c2ca854500a2006c010803d00924294132887301a619844144049803e005c0108013004a32441e383bf0162000c01e80510c5e486c2ed86e9057a0c4201ec01f000616542a285df002600941e685bb002e0144010803d035636e4006905d126a1f5c22480d3087a4cd4528846b11fa06a201ec195094500b600d90a50115005e00f80170116004a00ccba10a29005e00b801f0042004c012805500ae01647918019005a15142ca8615165e0f440ad8264805b004c00c82fb0586276402a801f00b2015c00b802d07da4c04024402d80060144332801f1e4642ec0098025041a0f340f88371097618b41ad92f9005a076470e401980aa007c00d8061003200cc0098059003e005c0108301007a182c365854500a6175c0424053803e01262eb80528067007c791800303e2105a00cc01f0036018402a805700060144332801903e212ec54740198032000c0288665052e005c02a801f1e4642ec00d8061006605a4024831b0d3a014e06e83d480670a4c4144003803e00cc2ce854500260094001837700a6003400d81f507560f541e3812f0226043c09992ed0282296c21083ad1922060a029c01f006615142ca8003001a0084099844502824bb418086150139000e00f80330b2a1514009802500ba177c2eb8053088a10fc00180df060212d403f4053803e175c2ef805d006616742a2801b0042004c01283d500a6182c17d81f500be497c18e807721320f440a78059078e075c04b82de80bf0b6c5a48033003e0f542eb85df00ba16742a2801b0042004c01280530c1611041ae81f5012601dc02f865f0e6a129c23c83c70851017e00f80330b3a004c012805e8127007c009805305f6175c2ef8025259e002c008816c80ff008430a8b348007007c2eb85df006616542a280211146014c266805d087e131c00f83cd0bbe175c00d869b00fe002c001842708ce03e203fc69b00ba014c2638033003e175c2ef8013004a0f44045925f0e45014e00f801300a600cc00f83d50bbe16742eb805d0b2a15140108013004a034c2278077070a1e6203bc3430be2045c391405f93f20bfa02ec075003e00cc2ce900722324c52019c01f0066004c0e08075003e008401980130382401c2eb8133004a18a406093148067007c009803300a7497c0454033803e11d4009802500660f346128e4b1caa04c4166839318463932019c01f003611d4009802505b602fc0588a5b0359007e019801f07b900ce009806f018e01ca016ce4d1c0238bc72a8e5900a6146c0fc820b0bd213f470a401f8066137406580990a8a00b436484c70cfa047400f8232805b00cc2a2802d002500ce07a85a50b4e026436480a3052a13a4190402d80e601ba00fc5c30caa15b424d8a3b08060a2404c86c90026083406181150a26047447682431b4a392c03b8f848027007c0168289060e004c22280130066026400f8133200e030c03f802d0886131c02e805f0c522c2a02fc7770f3e05c202ed0070f3e10640e28309099e0ff40c940338066004c1838445005a0b62019c5a7005b011c016803300260264332801303e2131c18382fd02ca)) (q (ReplayFast.packedGroup 6 0x17e0c88e72809700148a44033802e2c4a00dc04b026a014400c801b0066011c0e580a88097018402583cd0eb9012e01d804b009f016c183404b80fa00640548f431f9e4a3201ecc5d125a0d4c62c402d805a2c4401e82db002e0f34027805f009e0f3400280670e1a00f416d801700ee020c1a787490df602940254083803203ec5794077802e0c1c01e4067802e00b403b8a57000a24fc4d28067007a0b6c0288b2526c20ce40dc855e80ef005c01e82db079a0264027805f800a02945848711162d013e002893680973d24584403d800a24dc09c801701e2293c17a8fc4805b005c0e6840c802f0064016804b009a1b3c30d8019005a0134367804b002e42f403b8017162a0064016804d0d9e1a4400b90bd003600f402780c91e45013e00c802d009a1abc00b90bd03d20d5c3a486fb004a462c079403d927e198c2fd8827009e3724122893a8077009400c81d2805b083400c801b00be092c137803d00760be44728403005900ee00c803d004a3954041805f1b4a395c00b90bd1c72099c137824b041a172c0598d3d037600ec726871b225a1ebc79c8e4e807b006402f826f004a4a3400b90bd0036021404485e5017605a401e8c1f048d00f604f8079095a07c4254803c8113009400c85d4810b022c57f405f81120064049805f1c45020e28084fb1ba5017e00d8017217a02543a1872b0126009472a8085013e08c402f826109f624dc118801b002e42f404a87410e5a1d2437d80251caa027c10685cb03d22b4406680ed010609da02fc017217a017c049409586a20d3c0f489408127021404f80170036249c54e8a790d7a2f5a044d29d00a22402042c08501ae006c00c80891dea249c0f48017217a2a745df87410e5a29e40668025041a172c72a8da50a0233e43d587190dae14fc975851904f5021600c80891dea24046d280251202395410685cb0a0233e43d58719010a1b5c78d80928113009410685cb0112240472a8da50a0233e40428bc909a6024e2e5848281170064460408982f2014494e8da5253a20541068cf9010a00dc72740858032395a041cc750e4101de2068b24807b103406d4017804a006400d86cb002e275a016c13301d234f200bc017004a00647e540178032005c02d826e802f0f3401685cb003624dc58b8a9701e22c24066872f067a005c2da87411f060564396873d02be13bc13c8afd0d262c3a01ac01921e900b600c886715a1005e58980250032006c00b86cb13ae005c2228b0b067a1fe42218b0c802f00b410690bd03ca1dbc3a287cb0f061c0c3a588b711762c5457780170c0e2c348e18b0b087e2d22016c1e5162600d43b787410e5a198c00c802d0d9e0f340268b09248e2b4201acb13010642f43318019003622dc45d893715fa2c5403b8169161a053401686cf079a07c421f804d03ae2c2c8f580350079020e589802505f609c203fc00507b901de0f28bbf0e8a1f2c3c187030e964014033801680e73a0c74286671cf901c6022901e80df09040c787a880db05cc228400b8a0a1dac3d9800a80c300640ff405f8032226a02ec01914e50006000858880a700642d3404f928224fc4a18939067207b42408f88809b00947e3404b803200943dc4035926a0392016cb110fce3fba00cc01900fa009400d800304590066001821f0151002e0028dc326923ce2004c00325590016002837b00690016002803501ee02e407f802d002234f2002c035017209ac00491ff0009002600282db001218448e88019120605ac01a8053009e0da2004c101000b00140058008800b012c00280510016006c0318b4b02b2215c19b87490e160134340404b80a601bc002805112c2006c5a58a6700960f52027c14902890136239806302b20954091818d092a2d1a01ac04d006a002c027800980ba0022027c0350016013c02ec4730d01013e01a805100c6006c0028b4b0d8209cc0ac404d806a002c00282db00a247fc3408473009a3e84038828d06521bbc00c8146809b0474463403580c60bb40028035066a317a01ac00b006a395a005c00b00060e0a005c04d0006002c029801b0cae130c431805d009e05bc162405d809a006c3cf404f809a006c431800b00a6000c929804d0106043400d88630986002c02980030cae15fc0b7807b12d101360018053045e0874026804f149d013602f804d016e014c001822f043a02e407b80ff0756002c0e6813b0c31013600180531d2e01341b4804d00b9013e109804e80bf000c029822f0006001400d805d02a602ac162405d80a6000c02e800b000a0e1a02ec0030439013e001800b00a604ec0be404d8006014c117404b962205d484c8adc806b001400d88e68033020c3fd4011809e018a005c251000a014c005845102e60282005c2510c76014c0378f17001600bc001800507aa036417e8019083e00440de81bf03de0b1c07040198006012a008cdbd20a6107c00884df0892437422f83fe800b00640298227015a001400c804d079e006c03181e5006a29a456f8b3100da03445fd8b4300ba1cb43a08bbf08862d4202ec2071af62be201ac1e510ae1d243a387730f7a00d452f8a3926be13c453184430f1900d60ba841315b1001600c804d006a0f3c029801b00c62b445848b1301a2079402f824b000a293c02e81cd024214dc29685330f1a1d143a487410886094438187730e5a) (ReplayFast.packedGroup 6 0xc5c07780510026008416d89610712122c3a48797004a2e5405c40258026279c55586bf155100866838cf905763352007c00f002e1a0418b805107f2241200bc00301ae0394364849b01c1003e24a86530b86035c340400b802601fa004c013001203bc06f4007800e1ffc078864700b2000c00c800b04ba0ea48708cfd01e6339a005c007073a1ffc1878f8508060322003c00301e2002c15d8cf91e2e003c109800b001e006415d82ff0576001c725400f8016005c15a800f19160084106826f016900860098f111c760f849b2840b24a6036c720400f84de0232005c0170032341c78b800f00263274005820d04363324724400b80263c5c7328bc910d2001c38f83f501b604ac2638461001639d200bc019110a0ad400b90de8037004c02540199b663a1c15d8e56802f2e3405980450496438c7114013804a004c00b8307003203a436580130c7a039c07685bb005a0e2c6484019802e3c5c0528778802700a401282510026008400c85cb07aa0ed400d8c8f1936324c62188d9056100a60128017079a00a40528c8a8053018c0e68d5b05ea110c52f80ab03c6298a009c025007200d400985bb01da00e401280210052005c00c86cb04de00ca01cc0130b76011c01c86cb01d900e60098039079a005c03683048073004c02383bf004a3244016403385c600ca01ac0870151004e00980250052005c01a858d00320084134403585e200ce05a8c8a8027011c075803500a2005c00c858d004209a416d8029073e172c01985ad0b7a084c09b80c3143e28a40f480bd00260eea01ac01700321634010826900520e7c2e580470426030c51480c7006900ce00b83070d9600ca01ac389014d00ce42083068053008400c8ef500521634015912d0042006443c824b011a0f3400b8019019a2062014c58d04963e34015865f079a35d48968029002e0242014c0190b020332012c01700f9008600b807d0042005c0274021805e02a200dc0a5002f026c012822b0066032c01f801901e2009405883490176034c46292ef0fc200d4019801700b6114200bc033002e00fc00d80b100521f8402a8057004a00640f080d3004200d603081f109764822010c0190066005c00d80b101a6078401f802900b6009407583d5018a113c06e8b6d0055006e05d8017806600bc019801b004a008400b8c9105fe118426386a90066016c012801707aa32441e381770ea9008612382db0042009400c8035079a005c10b880705fe018c336840d007100d6012801707aa3244030843f025100ce019804d023500ce0198247027200ce16d801700ba017c01d803d0086018c8dc80350065017601d802500b9017e00c826e80770064137801900e63bd402f8aaf098e00ea02fc01900e63bd40428663004a0f3403c801900e63bd405e809b05b6005c03085ad004207a4033809d00be4d841ab8397202d027616d80bd0139019e4bf806900cd01e600b83cd003201e4039809b1dea0b6c53e80a312ee033c04ec06926c101e600b83cd0032026c16d80731dea29f405189771506033c2c8805101de1be44f38a810e8e1aaa039c02500c2479c058822a80cf4d842588ab701de2ad202fc6b71311010e03180f900723fbc19d815900a201dc4b78ae0807302745a780ef006b0d4c5a64033810a46e404e40218042172c019809b05b6009464c803900a2018c0348077006a00640394039804a00e40ac805f1cfa3c5c021405f807200942128dd0808735240c38e548073009401080fb0b9600cc04d82db041a018c64c8c911cc201a401a88070086225401c8e211b6244b402f4043803603dc03b403588e6131c05f4021804a083400c80eb006a03f41ea80c5019a113c1f384030086008401f8bdb02ae36c2010c44f008602c40628079004206d406e908b21664354015924f00ce034e1338c2c808702c4021802101a503f601280fb0b9600cc1068061079a49d426380b123e239f46d88e851ce6064468182bf0c7200bc3af40fb804a006474140f994f62aa44b7808481ef19b472a40f5825601d2026c6cf009903be02880ef088a04cc0d640ef81ae231c077807e81e70e4c0a140df8c6e037a078c0b3085903be00c857881db00642f1404d80320132075c019251903a600c81e6801f0c4400740e780320a8a06dc41d076501ee03d8019143a2dc4024805300f6035c06d824b0006131c10f8d5b0441036e03d80190006083403e834c80f7035c36680df0006063c10f80db213200642bf84f3045601ec162925d12d10396001829c81c3241451d850d0cf9016602c80ae81bf0064318845881b7006404440d9888a454206bc01900fd032e05680030195035602880ac800b0014774403d800a00f2069c005029503460028106819b00140c240cb800a072a064c00505ad031e00281c4818b00140e140c3800a1b1a060c0050da1009e0028026817f001443840bd800a203a05dc005063902e600284b68103001404040a5800a029205bc005113d02d600289108163001462440af800a4292010c0210b5502b600280c280f3001403c4029804200a2055c005123d028e00289248143001448a409f800a253204ec0051291025e0028922812b00144994093800a254a045c00512a1022600283d8810b00144944083800a253a03bc0051295019e73e8e611b623a0c7108d0301aa0c2a030c019095d))) (q (q (ReplayFast.packedGroup 4 0x92c00289050006092c00282f704960352002c051000a04ca00bc00b002b014400a801d0042024c00b8b290d8201a4011801701262ca403482db05ea0b945358afb004a2d5c84c8aed230e1bf2012c09303c635ec5ae402383ca0d5c3a2870304050086028807700a200741a98b16803b014400a81fd00a200944d580a1002a12444e9401580a200544d58445163600ec00e84431639007609382ed003900562228051005600544e38069013d0056015802100a2005416d82fb00c601a40168095024e04f200ac02b0042014400a802300d200b40f288570886131c3a280831c861c0c7b284151c91008e01280a10592008c13f89bf2132265200ac2ed002900ae031803900560bb4645402b807200841068445000600640158075193a323c208906c805705e48168c671886141c018803701c6324c642802b252a069201cc44520fa01d431480d9015d0086028807d007e008401c803d05d6322a01cc05114d9008601f805105b6008401c8975012e1b0403480651fe50086028803f007a058c0818539004100fe0288b16807b01ac0684013887e010400983ae8077004c5894039802629a201ac013025900ce00980da805b004c045402980260222012c01313a100860098b52802f004c5b1400f993a199c64b4005801e005c340800508e6) (ReplayFast.packedGroup 3 0x347888033002603d2006c001099a00647888009000e02347e4800d162e00541d58bcd05060f1c7c940118016002626380090022417c00b86c90cfe1944912800904de004200bd0990051004604c8681000602b400882b704790026004900701324c5403a40118926002618b8445087e004402480010011004604c8d5b060e01f464580c104e90016125800500a600440d68b8d0496009a008cb8d1c46023c125801d002201c43348016803b008400e801e8043388c5c6824b004602dc01040238d062e32010c019000a092c01a816700321f3c12d8fcc803b00bc5c6401184962e340408e22800b00140288010800b)) (q (ReplayFast.packedGroup 2 0x8bc00d8da304a2071c005806f01ad000e00080090006006c0038f17001700647e481c700222c5a004c0030032006c0038fc9000201643ff8681178e2c5a000c01b0002035c004807a8003002c00080191e2200240068013002a2c5c87f800f1f92086c0028bdd0cce285200acf11179a0fd415a92528027) (ReplayFast.packedGroup 1 0xd68001000613cc00380010006318c00d800504a208840e7800100060962003c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27154 : (runProg 6 (evenMask 217) (s27154,get4 s27154 0) p27154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h83 h88 h90 h94 h96 h100 h102 h104 h108 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27154 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4028,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5156 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2135,(R (R Z6392 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2986,(R (R (R (R Z7309 u24 24) u83 83) u88 88) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4300,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5325,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2360,(R Z6776 u83 83),Z2360,Z2360⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R (R Z7563 u24 24) u88 88) u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u104 Z397 104),Z4704,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5673 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3433⟩,⟨⟨Z686,(R Z4945 u76 76),Z686,Z686⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨Z2757,Z7150,Z2757,Z2757⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,Z5195,Z990,Z990⟩,⟨(R u108 Z2175 108),(R (R Z6532 u94 94) u122 122),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3073,(R (R Z7408 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z249,Z4456,Z249,Z249⟩,⟨(R u26 Z1292 26),(R (R Z5382 u38 38) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2393,Z6819,Z2393,Z2393⟩,⟨(R u127 Z3256 127),Z7644,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4781,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1499,(R Z5783 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2621 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨Z715,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z715,Z715⟩,⟨Z1885,Z6132,Z1885,Z1885⟩,⟨(R Z2800 u102 102),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z5237 u100 100),Z1070,Z1070⟩,⟨(R u108 Z2271 108),Z6716,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3124,(R (R Z7506 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z296 u102 102),(R Z4564 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1311 26),Z5407,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6884 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7735,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4866 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1517 26),(R (R Z5803 u38 38) u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2671,(R (R Z7086 u24 24) u88 88),Z2671,Z2671⟩,Z3614⟩,⟨⟨(R u79 Z744 79),(R Z5038 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2006 104),(R (R Z6192 u82 82) u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2847 127),(R Z7224 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3831⟩⟩,⟨⟨⟨Z141,(R (R Z4218 u38 38) u102 102),Z141,Z141⟩,⟨(R Z1100 u24 24),(R (R Z5278 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2329,(R Z6747 u122 122),Z2329,Z2329⟩,⟨Z3175,(R (R Z7528 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4618 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1398 26),(R (R Z5480 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2528 113),(R Z6914 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z7837,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),(R Z4917 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5870,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z7117 u122 122),Z2700,Z2700⟩,Z3656⟩,⟨⟨(R u15 Z762 15),Z5075,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2084,(R (R Z6294 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u104 Z2902 104),(R (R Z7256 u82 82) u122 122),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4048,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R Z5160 u38 38) u102 102),Z940,Z940⟩,⟨Z2143,(R Z6406 u94 94),Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R (R Z7332 u83 83) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4332 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1236 26),(R (R Z5343 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2369 u38 38),(R (R Z6793 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3237 63),(R Z7567 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4720,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1464,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2549 49),(R Z6971 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3452⟩,⟨⟨Z691,(R Z4951 u76 76),Z691,Z691⟩,⟨Z1810,(R Z6100 u122 122),Z1810,Z1810⟩,⟨Z2775,(R Z7162 u122 122),Z2775,Z2775⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4096 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),Z5200,(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R Z7440 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4478 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1296 26),(R (R Z5386 u38 38) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2399 u102 102),(R Z6828 u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3260 127),(R Z7651 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4790 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u32 Z1504 32),(R Z5788 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2634 113),(R Z7044 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3525⟩,⟨⟨(R Z721 u94 94),(R (R Z5019 u76 76) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1896 u38 38),Z6148,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2804 u102 102),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4164,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,Z5245,Z1075,Z1075⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6721,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,(R Z4580 u100 100),Z300,Z300⟩,⟨Z1356,Z5416,Z1356,Z1356⟩,⟨(R u108 Z2492 108),(R Z6890 u94 94),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3293 127),Z7757,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4872 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5810 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2680,(R (R Z7092 u24 24) u88 88),Z2680,Z2680⟩,Z3618⟩,⟨⟨(R u79 Z748 79),(R Z5047 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2013 104),(R Z6220 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2855,(R (R Z7237 u82 82) u122 122),Z2855,Z2855⟩,Z3858⟩⟩,⟨⟨⟨Z159,Z4234,Z159,Z159⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5282 u38 38) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2342,(R Z6751 u82 82),Z2342,Z2342⟩,⟨Z3195,(R (R Z7535 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z354,Z4640,Z354,Z354⟩,⟨Z1404,Z5492,Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z6920 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3357⟩,⟨⟨(R u79 Z647 79),(R (R Z4927 u76 76) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1734 u38 38),(R (R Z5974 u24 24) u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2719 49),Z7128,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3668⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5081,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2107,(R (R Z6350 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z7268 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R (R Z5164 u38 38) u102 102),Z973,Z973⟩,⟨Z2153,(R Z6446 u122 122),Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z7359 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4348,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1280,Z5351,Z1280,Z1280⟩,⟨Z2377,(R (R Z6797 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R Z7604 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4735 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2570 113),(R Z6981 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3463⟩,⟨⟨Z696,(R Z4959 u76 76),Z696,Z696⟩,⟨(R Z1815 u100 100),(R Z6108 u83 83),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2779 u38 38),(R Z7172 u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4108 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5206,Z1023,Z1023⟩,⟨(R Z2214 u44 44),(R Z6628 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),(R (R Z7491 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z276,Z4506,Z276,Z276⟩,⟨(R u26 Z1301 26),Z5390,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6838 u94 94) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7688 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4798,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1509,(R (R Z5793 u38 38) u102 102),Z1509,Z1509⟩,⟨Z2655,(R Z7050 u82 82),Z2655,Z2655⟩,Z3540⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1922 u102 102),(R (R Z6170 u82 82) u83 83),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4186,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1083,(R Z5269 u100 100),Z1083,Z1083⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6735,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4596 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1371,Z1371⟩,⟨(R u49 Z2510 49),Z6899,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3316 u96 96),(R Z7767 u122 122),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z586,Z4902,Z586,Z586⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z5814 u38 38) u102 102),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨Z2688,Z7098,Z2688,Z2688⟩,Z3633⟩,⟨⟨(R u79 Z752 79),(R Z5055 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2066 104),(R (R Z6232 u82 82) u122 122),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7245 u82 82) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3864⟩⟩,⟨⟨⟨Z165,Z4250,Z165,Z165⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨Z2347,(R Z6755 u82 82),Z2347,Z2347⟩,⟨Z3200,(R (R Z7540 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4668,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1408 26),(R Z5611 u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2536 113),(R Z6935 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3378⟩,⟨⟨(R u79 Z658 79),(R Z4933 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1758,Z6030,Z1758,Z1758⟩,⟨(R u113 Z2733 113),(R Z7136 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3684⟩,⟨⟨(R u79 Z788 79),(R (R Z5118 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2115,(R (R Z6362 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u113 Z2956 113),(R Z7280 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4072 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z5175,Z980,Z980⟩,⟨(R u108 Z2163 108),(R Z6490 u122 122),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),(R Z7392 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4432 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),(R Z5375 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2384,(R (R Z6803 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3252 127),(R Z7633 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4761,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1494 u94 94),(R Z5771 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2595 49),(R Z7026 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3489⟩,⟨⟨Z706,(R (R (R Z4982 u38 38) u76 76) u102 102),Z706,Z706⟩,⟨Z1834,Z6120,Z1834,Z1834⟩,⟨Z2790,(R (R Z7186 u82 82) u83 83),Z2790,Z2790⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4122,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R Z5213 u38 38) u102 102),Z1051,Z1051⟩,⟨(R u108 Z2224 108),(R Z6706 u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3115,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3115,Z3115⟩⟩,⟨⟨Z287,(R (R (R Z4554 u38 38) u100 100) u102 102),Z287,Z287⟩,⟨(R u26 Z1305 26),Z5399,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7729 u94 94) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4861 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z5799 u38 38) u102 102),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2666,(R (R Z7082 u24 24) u88 88),Z2666,Z2666⟩,Z3577⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1990,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R (R Z7216 u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4202,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1093,(R Z5274 u100 100),Z1093,Z1093⟩,⟨Z2303,Z6739,Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4608 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1393 u83 83),(R (R Z5473 u38 38) u102 102),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u49 Z2524 49),(R Z6907 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z7786 u122 122),Z3321,Z3321⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4911 u76 76) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5840,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u100 100),(R Z7107 u94 94),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3641⟩,⟨⟨Z758,Z5061,Z758,Z758⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6264 u83 83),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u104 Z2891 104),(R Z7251 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4278 u38 38) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5317 u100 100),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2352,(R (R Z6763 u82 82) u122 122),Z2352,Z2352⟩,⟨(R Z3224 u122 122),(R (R Z7555 u24 24) u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u104 Z386 104),Z4688,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 Z1413 32),(R (R Z5622 u38 38) u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2541,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2541,Z2541⟩,Z3395⟩,⟨⟨Z671,(R Z4939 u76 76),Z671,Z671⟩,⟨(R Z1762 u100 100),(R (R Z6048 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2744 113),Z7143,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5137,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2130,(R (R Z6372 u24 24) u88 88),Z2130,Z2130⟩,⟨Z2977,(R Z7290 u82 82),Z2977,Z2977⟩,(R Z4012 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z875 26),(R (R Z5157 u38 38) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2136,(R (R Z6394 u24 24) u88 88),Z2136,Z2136⟩,⟨Z3018,(R (R (R Z7316 u24 24) u83 83) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z194,Z4302,Z194,Z194⟩,⟨(R Z1179 u88 88),Z5326,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2361,(R Z6777 u83 83),Z2361,Z2361⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z7564 u24 24) u88 88),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R Z400 u88 88),Z4708,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5676 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3434⟩,⟨⟨Z688,(R Z4946 u76 76),Z688,Z688⟩,⟨Z1789,Z6080,Z1789,Z1789⟩,⟨Z2764,(R Z7151 u122 122),Z2764,Z2764⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z996 u24 24),Z5196,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u108 Z2177 108),Z6556,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3082,(R (R Z7409 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z261,Z4466,Z261,Z261⟩,⟨(R u26 Z1293 26),(R (R Z5383 u38 38) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2395 u102 102),Z6820,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3257 127),Z7646,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4783,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5784 u100 100),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2622 113),(R Z7040 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3506⟩,⟨⟨(R Z718 u94 94),(R (R Z5014 u76 76) u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1892 u38 38),Z6136,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2801,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2801,Z2801⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4152 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1071,(R (R Z5238 u38 38) u102 102),Z1071,Z1071⟩,⟨(R u108 Z2274 108),(R (R Z6717 u24 24) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3125 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4568 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1341,Z5412,Z1341,Z1341⟩,⟨(R Z2477 u44 44),(R (R Z6887 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7737,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4867 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1518 26),(R (R Z5804 u38 38) u102 102),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2672,(R (R Z7087 u24 24) u88 88),Z2672,Z2672⟩,Z3615⟩,⟨⟨(R u79 Z745 79),(R Z5039 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2007 104),(R Z6194 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2849 127),(R Z7225 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩⟩,⟨⟨⟨Z148,(R (R Z4220 u38 38) u102 102),Z148,Z148⟩,⟨Z1112,(R (R Z5279 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2331,(R (R Z6748 u82 82) u83 83),Z2331,Z2331⟩,⟨Z3177,(R (R Z7529 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4620 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1399 32),Z5488,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2529 113),(R Z6915 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z7839 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),(R Z4920 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7125 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩,⟨⟨(R u15 Z763 15),Z5076,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2102,Z6302,Z2102,Z2102⟩,⟨(R Z2907 u88 88),(R Z7262 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4050 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z5161 u38 38) u102 102),Z941,Z941⟩,⟨Z2144,(R Z6408 u94 94),Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R Z7333 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4334 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1239 26),Z5346,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2370 u38 38),(R (R Z6794 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3238 63),(R Z7577 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4724,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1465,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2550 49),Z6972,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3456⟩,⟨⟨Z692,(R (R Z4956 u76 76) u100 100),Z692,Z692⟩,⟨(R Z1812 u100 100),(R Z6102 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2776 u38 38),Z7167,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3747⟩⟩,⟨⟨⟨Z35,(R Z4098 u76 76),Z35,Z35⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),Z5201,(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨(R Z2210 u44 44),Z6608,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),(R Z7442 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4480 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1297 26),(R (R Z5387 u38 38) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2400 u102 102),(R Z6829 u94 94),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3261 127),Z7654,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z492,Z4791,Z492,Z492⟩,⟨(R u26 Z1505 26),(R (R Z5789 u38 38) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2645 u83 83),(R Z7045 u82 82),(R Z2645 u83 83),(R Z2645 u83 83)⟩,Z3528⟩,⟨⟨(R Z722 u94 94),(R (R Z5020 u76 76) u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1918 u102 102),Z6156,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2805 u102 102),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3800⟩⟩,⟨⟨⟨Z88,Z4176,Z88,Z88⟩,⟨Z1076,Z5254,Z1076,Z1076⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6728,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u63 Z3138 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4588 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1364 u31 31),Z5417,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6893,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3295 127),(R Z7758 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4875 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5811 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2682,(R (R Z7093 u24 24) u88 88),Z2682,Z2682⟩,Z3619⟩,⟨⟨(R u79 Z749 79),(R Z5050 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2029,(R Z6222 u82 82),Z2029,Z2029⟩,⟨Z2859,(R (R Z7239 u82 82) u94 94),Z2859,Z2859⟩,Z3860⟩⟩,⟨⟨⟨Z160,Z4240,Z160,Z160⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5283 u38 38) u102 102),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2343,(R Z6752 u82 82),Z2343,Z2343⟩,⟨Z3196,(R (R Z7536 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z364,Z4652,Z364,Z364⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5505,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u113 Z2533 113),(R Z6929 u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3359⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1735 u38 38),(R Z5988 u94 94),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2727 113),Z7131,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3670⟩,⟨⟨(R u15 Z767 15),Z5084,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2108,(R (R Z6354 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R Z7270 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4060 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z5165,Z974,Z974⟩,⟨Z2154,(R Z6448 u122 122),Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z7367 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4356,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),(R (R Z5354 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2378,(R (R Z6798 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R Z7611 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2573 113),(R Z6988 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3465⟩,⟨⟨Z697,(R Z4960 u76 76),Z697,Z697⟩,⟨Z1821,(R (R Z6114 u24 24) u88 88),Z1821,Z1821⟩,⟨Z2781,(R (R (R (R Z7174 u24 24) u82 82) u83 83) u88 88),Z2781,Z2781⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4112 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z5207,Z1025,Z1025⟩,⟨(R u108 Z2217 108),Z6668,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,(R (R Z7497 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z281,Z4510,Z281,Z281⟩,⟨(R u26 Z1302 26),Z5393,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6842,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7694 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4837,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1510,(R (R Z5796 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2660,(R Z7051 u82 82),Z2660,Z2660⟩,Z3566⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R Z6176 u82 82),Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1084,(R Z5270 u100 100),Z1084,Z1084⟩,⟨Z2295,Z6736,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4600 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1389 u83 83),(R Z5466 u100 100),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u49 Z2514 49),(R Z6900 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7768 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R Z587 u44 44),Z4903,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5815 u38 38) u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2691,Z7101,Z2691,Z2691⟩,Z3635⟩,⟨⟨(R u79 Z754 79),(R Z5056 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2076 104),(R (R (R Z6240 u24 24) u83 83) u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7246 u82 82) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3866⟩⟩,⟨⟨⟨Z173,Z4262,Z173,Z173⟩,⟨Z1141,Z5307,Z1141,Z1141⟩,⟨Z2348,(R Z6760 u82 82),Z2348,Z2348⟩,⟨Z3201,(R (R Z7543 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4676,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1410 26),(R Z5616 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2537 113),Z6942,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3380⟩,⟨⟨(R u79 Z659 79),(R Z4935 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6036 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),Z7139,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3686⟩,⟨⟨(R u79 Z793 79),(R (R Z5129 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2116,(R (R Z6364 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u113 Z2958 113),(R (R Z7282 u82 82) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4076 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,Z5177,Z984,Z984⟩,⟨(R u108 Z2164 108),(R Z6492 u122 122),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4436 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R Z5378 u100 100),Z1287,Z1287⟩,⟨Z2386,(R (R Z6804 u24 24) u88 88),Z2386,Z2386⟩,⟨(R u127 Z3253 127),(R Z7639 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4768,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u94 94),(R Z5773 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),(R Z7033 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3491⟩,⟨⟨Z708,(R Z4984 u76 76),Z708,Z708⟩,⟨(R (R Z1840 u40 40) u44 44),Z6122,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2792,(R (R (R Z7187 u82 82) u83 83) u122 122),Z2792,Z2792⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1052,Z5214,Z1052,Z1052⟩,⟨(R u108 Z2225 108),Z6713,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3116 108),(R (R Z7502 u24 24) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z290,(R (R (R Z4555 u38 38) u100 100) u102 102),Z290,Z290⟩,⟨(R u26 Z1306 26),Z5400,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6873 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7731 u94 94) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,(R Z4862 u100 100),Z512,Z512⟩,⟨(R u32 Z1514 32),(R (R Z5800 u38 38) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2667,(R (R Z7083 u24 24) u88 88),Z2667,Z2667⟩,Z3579⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z5028 u38 38) u76 76) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z2001 u40 40),(R Z6184 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),(R Z7217 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1094,(R Z5275 u100 100),Z1094,Z1094⟩,⟨Z2319,Z6742,Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4610 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z5474 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z6909 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z7793 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5851,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),Z7108,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3642⟩,⟨⟨(R u15 Z759 15),(R Z5063 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6280 u83 83),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2896,(R Z7253 u82 82),Z2896,Z2896⟩,Z3875⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4280 u38 38) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5318 u38 38) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2354,(R (R (R Z6765 u24 24) u83 83) u88 88),Z2354,Z2354⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R (R Z7556 u24 24) u88 88) u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z390,Z4692,Z390,Z390⟩,⟨Z1429,Z5652,Z1429,Z1429⟩,⟨(R u49 Z2542 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3397⟩,⟨⟨Z676,(R (R Z4942 u76 76) u100 100),Z676,Z676⟩,⟨(R Z1763 u102 102),Z6054,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2745 113),(R Z7144 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2131,(R (R Z6380 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u26 Z2978 26),(R (R Z7291 u82 82) u122 122),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4036,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z887,(R (R Z5158 u38 38) u102 102),Z887,Z887⟩,⟨Z2141,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R (R (R Z7317 u24 24) u83 83) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4310,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1180 u83 83) u88 88),Z5340,(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2364,(R (R Z6779 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z406,Z4712,Z406,Z406⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5679 u38 38) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2547 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3436⟩,⟨⟨Z689,(R Z4948 u76 76),Z689,Z689⟩,⟨Z1808,Z6096,Z1808,Z1808⟩,⟨Z2768,Z7159,Z2768,Z2768⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,(R Z5198 u100 100),Z1016,Z1016⟩,⟨Z2180,Z6558,Z2180,Z2180⟩,⟨Z3086,Z7424,Z3086,Z3086⟩⟩,⟨⟨(R Z269 u38 38),Z4468,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1294 26),(R (R Z5384 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2396 u102 102),Z6823,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3258 127),Z7649,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z472,Z4784,Z472,Z472⟩,⟨(R u32 Z1502 32),(R Z5785 u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2623 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3510⟩,⟨⟨Z719,(R (R Z5017 u76 76) u100 100),Z719,Z719⟩,⟨(R Z1893 u38 38),Z6140,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2802 u102 102),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4154 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,Z5240,Z1072,Z1072⟩,⟨(R u108 Z2280 108),Z6719,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3126 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4572 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1343,Z5413,Z1343,Z1343⟩,⟨(R (R Z2479 u40 40) u44 44),Z6888,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),(R Z7740 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4869 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1519 26),(R (R Z5806 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2673,(R (R Z7089 u24 24) u88 88),Z2673,Z2673⟩,Z3616⟩,⟨⟨(R u79 Z746 79),(R Z5040 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),(R Z6204 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2850 127),(R (R Z7226 u82 82) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩⟩,⟨⟨⟨Z154,Z4224,Z154,Z154⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5280 u38 38) u102 102),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2338,(R Z6749 u82 82),Z2338,Z2338⟩,⟨Z3189,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3189,Z3189⟩⟩,⟨⟨Z349,Z4624,Z349,Z349⟩,⟨(R u32 Z1400 32),Z5490,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2530 113),(R (R Z6916 u82 82) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7841 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z645 79),(R Z4921 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z7126 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5078 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2104,Z6344,Z2104,Z2104⟩,⟨Z2912,(R (R Z7264 u82 82) u122 122),Z2912,Z2912⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R (R Z5162 u38 38) u102 102),Z970,Z970⟩,⟨Z2145,Z6420,Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R Z7334 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4336 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1273,Z5348,Z1273,Z1273⟩,⟨(R Z2373 u38 38),(R (R (R Z6795 u24 24) u88 88) u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3241 63),(R (R Z7587 u94 94) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4732,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1470 u31 31),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2551 49),Z6978,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3458⟩,⟨⟨Z694,(R (R (R Z4957 u38 38) u76 76) u102 102),Z694,Z694⟩,⟨(R Z1813 u100 100),(R Z6104 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2777 u38 38),(R Z7169 u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4100 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1021 u83 83) u88 88),Z5202,(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R Z2211 u44 44),Z6616,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),(R (R Z7489 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z273 u38 38),Z4500,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1298 26),(R (R Z5388 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2401,(R Z6830 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7657,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z503,Z4795,Z503,Z503⟩,⟨(R u26 Z1506 26),(R (R Z5791 u38 38) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2647,(R Z7047 u82 82),Z2647,Z2647⟩,Z3536⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1919 u102 102),(R Z6166 u122 122),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2806,Z2806⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4182,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1081,Z5257,Z1081,Z1081⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6731 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4592 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1366 u31 31),(R (R Z5434 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6895,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3296 127),Z7763,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4888,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5812 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R (R (R Z7094 u24 24) u88 88) u122 122),Z2684,Z2684⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R Z5051 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2064 104),(R Z6228 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2880 u40 40),(R (R Z7242 u82 82) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3861⟩⟩,⟨⟨⟨Z161,Z4242,Z161,Z161⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5284 u38 38) u102 102),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2344,(R (R Z6753 u82 82) u94 94),Z2344,Z2344⟩,⟨Z3197,(R (R Z7537 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z374 u24 24),Z4660,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5508,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u113 Z2534 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3372⟩,⟨⟨(R u79 Z656 79),(R Z4929 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1736,Z6000,Z1736,Z1736⟩,⟨(R u113 Z2731 113),Z7133,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3680⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5093 u38 38) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2110,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R (R Z7271 u82 82) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z5166,Z978,Z978⟩,⟨Z2155,(R Z6450 u94 94),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R (R Z7369 u83 83) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1283 u90 90),Z5356,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2380,(R (R Z6800 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u127 Z3250 127),(R Z7622 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4750 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,(R (R (R Z5759 u38 38) u100 100) u102 102),Z1492,Z1492⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6990 u94 94),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3467⟩,⟨⟨Z702,(R Z4965 u76 76),Z702,Z702⟩,⟨Z1822,(R (R Z6116 u24 24) u88 88),Z1822,Z1822⟩,⟨Z2783,(R (R (R Z7177 u82 82) u83 83) u94 94),Z2783,Z2783⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4116 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5209,Z1046,Z1046⟩,⟨(R u108 Z2219 108),(R Z6672 u122 122),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3107 108),(R (R Z7498 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z284,Z4512,Z284,Z284⟩,⟨(R u26 Z1303 26),Z5395,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6844,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7702 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4842,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z5797 u38 38) u102 102),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2664,(R (R Z7052 u82 82) u122 122),Z2664,Z2664⟩,Z3572⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4190,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1085,(R Z5271 u100 100),Z1085,Z1085⟩,⟨Z2300,(R Z6737 u94 94),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4601 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,(R Z5469 u100 100),Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z7770,Z3318,Z3318⟩⟩,⟨⟨(R Z588 u44 44),(R Z4904 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5824,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R Z2694 u100 100),Z7104,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3637⟩,⟨⟨(R u79 Z755 79),Z5057,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6242 u83 83),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2886,(R (R (R Z7247 u82 82) u94 94) u122 122),Z2886,Z2886⟩,Z3868⟩⟩,⟨⟨⟨Z179,Z4266,Z179,Z179⟩,⟨Z1142,Z5308,Z1142,Z1142⟩,⟨Z2349,(R Z6761 u82 82),Z2349,Z2349⟩,⟨Z3211,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z380,Z4680,Z380,Z380⟩,⟨(R u32 Z1411 32),(R (R Z5618 u38 38) u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2538 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3392⟩,⟨⟨(R u79 Z660 79),(R Z4936 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6044,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),Z7141,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3688⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5134,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2125,(R (R Z6366 u24 24) u88 88),Z2125,Z2125⟩,⟨(R Z2961 u122 122),(R Z7287 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4084 u76 76) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z5191,Z985,Z985⟩,⟨(R u108 Z2166 108),(R Z6500 u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3068,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3068,Z3068⟩⟩,⟨⟨Z244,Z4444,Z244,Z244⟩,⟨(R u26 Z1289 26),(R Z5380 u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2387,(R (R (R Z6805 u24 24) u88 88) u122 122),Z2387,Z2387⟩,⟨(R u127 Z3254 127),(R (R Z7642 u94 94) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4774 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1496 u94 94),(R Z5778 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),Z7034,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3495⟩,⟨⟨Z710,(R Z4989 u76 76),Z710,Z710⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6128 u94 94),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2794,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2794,Z2794⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4138,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1057,Z5216,Z1057,Z1057⟩,⟨Z2241,(R Z6714 u82 82),Z2241,Z2241⟩,⟨(R u108 Z3117 108),(R (R Z7503 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z294,(R (R (R Z4556 u38 38) u100 100) u102 102),Z294,Z294⟩,⟨(R u26 Z1307 26),Z5402,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6878,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7732 u94 94) u122 122),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4863 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1515 32),(R (R Z5801 u38 38) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2669,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2669,Z2669⟩,Z3589⟩,⟨⟨(R u79 Z742 79),(R Z5029 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),(R Z6188 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),(R Z7218 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4206,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R Z5276 u100 100),Z1095,Z1095⟩,⟨Z2326,Z6744,Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4612 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R Z5477 u38 38) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u113 Z2526 113),(R Z6911 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z7807 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z4914 u76 76),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5862,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u100 100),Z7112,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3651⟩,⟨⟨(R u15 Z760 15),(R (R Z5064 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z6290 u83 83) u122 122),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u104 Z2897 104),(R Z7254 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4294,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1171,Z5319,Z1171,Z1171⟩,⟨Z2355,(R Z6767 u83 83),Z2355,Z2355⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R Z7561 u24 24) u88 88),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u104 Z392 104),Z4696,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5663 u38 38) u100 100) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3399⟩,⟨⟨Z677,(R (R (R Z4943 u38 38) u76 76) u102 102),Z677,Z677⟩,⟨Z1765,(R Z6060 u94 94),Z1765,Z1765⟩,⟨Z2750,Z7146,Z2750,Z2750⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5150 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2133,(R (R Z6388 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u26 Z2981 26),(R (R Z7292 u82 82) u122 122),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4040,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R (R Z5159 u38 38) u102 102),Z922,Z922⟩,⟨Z2142,(R (R (R Z6399 u24 24) u88 88) u122 122),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R (R Z7321 u83 83) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4320,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z5342 u100 100),Z1235,Z1235⟩,⟨Z2367,(R Z6782 u94 94),Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4716,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5706,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2548 49),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3437⟩,⟨⟨Z690,(R Z4950 u76 76),Z690,Z690⟩,⟨Z1809,(R Z6098 u122 122),Z1809,Z1809⟩,⟨(R Z2774 u38 38),Z7160,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R Z5199 u38 38) u102 102),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R Z2187 u122 122),(R Z6566 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3092 u44 44),(R Z7433 u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4476 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1295 26),(R (R Z5385 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2398 u102 102),Z6826,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3259 127),Z7650,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4789 u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u32 Z1503 32),(R Z5787 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2632 113),(R Z7043 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3524⟩,⟨⟨(R Z720 u94 94),(R (R Z5018 u76 76) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1894 u38 38),Z6146,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2803 u102 102),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4156 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,Z5243,Z1074,Z1074⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6720 u94 94),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4576 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1355,Z5414,Z1355,Z1355⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6889,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3292 127),Z7756,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4871 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,(R (R Z5807 u38 38) u102 102),Z1520,Z1520⟩,⟨Z2678,(R (R Z7091 u24 24) u88 88),Z2678,Z2678⟩,Z3617⟩,⟨⟨(R u79 Z747 79),(R Z5041 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),(R Z6212 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2852 127),(R (R Z7227 u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3854⟩⟩,⟨⟨⟨Z158,Z4232,Z158,Z158⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5281 u38 38) u102 102),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2340,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2340,Z2340⟩,⟨Z3194,(R (R Z7533 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z353,Z4636,Z353,Z353⟩,⟨(R u32 Z1401 32),Z5491,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2531 113),(R (R (R Z6918 u24 24) u83 83) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R Z7850 u122 122),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z646 79),(R Z4924 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5964 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),(R (R Z7127 u94 94) u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3666⟩,⟨⟨(R u15 Z765 15),(R (R Z5079 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2105,(R Z6348 u122 122),Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R Z7266 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4056 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,(R (R Z5163 u38 38) u102 102),Z972,Z972⟩,⟨Z2146,Z6428,Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R Z7353 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4344,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,Z5350,Z1274,Z1274⟩,⟨(R Z2374 u38 38),(R (R Z6796 u24 24) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7596 u122 122),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4733 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1471 u31 31),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2568 113),Z6979,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3460⟩,⟨⟨Z695,(R Z4958 u76 76),Z695,Z695⟩,⟨(R Z1814 u100 100),(R Z6106 u83 83),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2778 u38 38),(R Z7171 u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4104 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5204,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2212 u44 44),Z6624,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z275,Z4502,Z275,Z275⟩,⟨(R u26 Z1299 26),(R (R Z5389 u38 38) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6836 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z7677 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4797,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1507 26),(R (R Z5792 u38 38) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2653,(R Z7049 u82 82),Z2653,Z2653⟩,Z3539⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1920 u102 102),(R Z6168 u122 122),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4184,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1082,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1082,Z1082⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z6734 u24 24) u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4593 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,Z5447,Z1370,Z1370⟩,⟨(R u49 Z2509 49),Z6897,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z7765 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4893,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z5813 u38 38) u102 102),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨Z2686,Z7097,Z2686,Z2686⟩,Z3632⟩,⟨⟨(R u79 Z751 79),(R Z5053 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2065 104),(R (R Z6230 u82 82) u122 122),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2881 u24 24),(R (R Z7244 u82 82) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3863⟩⟩,⟨⟨⟨Z164,Z4244,Z164,Z164⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5294,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2345,(R Z6754 u82 82),Z2345,Z2345⟩,⟨Z3199,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3199,Z3199⟩⟩,⟨⟨(R Z375 u40 40),Z4664,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u113 Z2535 113),Z6934,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3375⟩,⟨⟨(R u79 Z657 79),(R Z4930 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1737 u38 38),(R Z6028 u122 122),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),Z7134,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3683⟩,⟨⟨(R u79 Z786 79),Z5095,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2112,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R Z7279 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4070 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z5174,Z979,Z979⟩,⟨Z2156,(R Z6452 u94 94),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R (R Z7376 u83 83) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4424,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5373 u38 38) u100 100) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2381,(R (R Z6802 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u127 Z3251 127),(R Z7631 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4759 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1493,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1493,Z1493⟩,⟨Z2594,(R (R Z6991 u94 94) u122 122),Z2594,Z2594⟩,Z3488⟩,⟨⟨Z704,(R (R Z4981 u76 76) u100 100),Z704,Z704⟩,⟨Z1828,Z6118,Z1828,Z1828⟩,⟨Z2788,(R (R Z7184 u82 82) u83 83),Z2788,Z2788⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4120 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1048,(R Z5212 u100 100),Z1048,Z1048⟩,⟨(R u108 Z2223 108),(R Z6700 u122 122),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),(R (R Z7499 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z285,(R (R (R Z4553 u38 38) u100 100) u102 102),Z285,Z285⟩,⟨(R u26 Z1304 26),Z5396,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6847 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7704 u94 94) u122 122),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4859 u38 38) u100 100) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R Z5798 u38 38) u102 102),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2665,Z7070,Z2665,Z2665⟩,Z3575⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1989,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z7215 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4194,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1086,(R Z5273 u100 100),Z1086,Z1086⟩,⟨Z2302,Z6738,Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4604 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1392 u83 83),(R Z5472 u100 100),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u49 Z2518 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7783,Z3320,Z3320⟩⟩,⟨⟨(R Z589 u44 44),(R Z4905 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5837,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨Z2695,(R Z7106 u122 122),Z2695,Z2695⟩,Z3639⟩,⟨⟨(R u79 Z757 79),Z5060,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z6252 u83 83) u94 94),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u104 Z2888 104),(R Z7248 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3873⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4276 u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5309,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2351,(R Z6762 u82 82),Z2351,Z2351⟩,⟨Z3217,(R (R Z7553 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u104 Z383 104),Z4684,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1412 32),(R (R Z5621 u38 38) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2540 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3394⟩,⟨⟨Z669,(R Z4937 u76 76),Z669,Z669⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6046 u24 24) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z7142,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5135,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2128,(R (R Z6370 u24 24) u88 88),Z2128,Z2128⟩,⟨Z2966,(R (R Z7289 u82 82) u122 122),Z2966,Z2966⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z5193,Z986,Z986⟩,⟨(R u108 Z2173 108),(R Z6518 u94 94),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3071,(R (R Z7401 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z247,Z4450,Z247,Z247⟩,⟨(R u26 Z1290 26),(R Z5381 u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2390,(R Z6817 u122 122),Z2390,Z2390⟩,⟨(R u127 Z3255 127),Z7643,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z459,(R (R Z4775 u38 38) u102 102),Z459,Z459⟩,⟨(R Z1497 u94 94),(R Z5779 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),(R Z7036 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨Z712,(R (R (R Z4993 u38 38) u76 76) u102 102),Z712,Z712⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨Z2797,(R Z7198 u82 82),Z2797,Z2797⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4140,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z5218,Z1058,Z1058⟩,⟨(R u108 Z2269 108),(R Z6715 u83 83),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3119 u122 122),(R (R Z7504 u24 24) u88 88),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4560 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1308 26),Z5404,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2454,(R Z6880 u122 122),Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z7733,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4864 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1516 32),(R (R Z5802 u38 38) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2670,(R (R Z7085 u24 24) u88 88),Z2670,Z2670⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R Z5035 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2004 104),(R (R Z6190 u82 82) u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2846 127),(R Z7219 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4216 u100 100),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1096,(R (R Z5277 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2328,Z6745,Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4616 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1396 26),(R (R Z5478 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2527 113),(R Z6913 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7814 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z4916 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5869,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2699 u100 100),Z7114,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3654⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5072,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2083,(R (R Z6292 u83 83) u122 122),Z2083,Z2083⟩,⟨(R u104 Z2899 104),(R Z7255 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4298,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1176 u83 83) u88 88),Z5323,(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2358,(R Z6775 u83 83),Z2358,Z2358⟩,⟨(R Z3227 u94 94),(R (R Z7562 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u104 Z394 104),Z4700,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5671 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3432⟩,⟨⟨Z680,(R Z4944 u76 76),Z680,Z680⟩,⟨Z1770,Z6072,Z1770,Z1770⟩,⟨Z2753,Z7148,Z2753,Z2753⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5153 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2134,(R (R Z6390 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u26 Z2984 26),(R (R (R Z7308 u24 24) u83 83) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27154 ok27154)
