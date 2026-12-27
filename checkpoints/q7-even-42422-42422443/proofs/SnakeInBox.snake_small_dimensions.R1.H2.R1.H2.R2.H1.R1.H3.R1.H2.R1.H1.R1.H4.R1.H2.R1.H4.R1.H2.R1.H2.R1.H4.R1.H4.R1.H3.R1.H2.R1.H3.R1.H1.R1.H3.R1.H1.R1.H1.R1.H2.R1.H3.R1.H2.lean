import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 7969903274725300846660) (lf 57349)) (node (lf 8191210140627507527822) (lf 8265069172313467502620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611403) (lf 16375341092) (lf 15906611403) (lf 15906611403)) (node (lf 17248952553) (lf 990868890010124300) (lf 17248952553) (lf 17248952553))) (node (node (lf 2885787659) (lf 12080021539) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 119861129461846) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120901719) (lf 118760074313788) (lf 8120901719) (lf 8120901719)) (node (lf 68726792364093) (lf 93463857414180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1204243) (lf 8043483056850111528976) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 8043744292016778559552) (lf 65424633258023) (lf 65424633258023)) (node (lf 106390194929471084095537232) (lf 134154914881624) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293443) (lf 8707691956389057855526) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 819754091852234776) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 860288693293219852) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621361844068098148) (lf 7748515291257270468616) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522871) (lf 1099008063396741170) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3375481) (lf 972888576092667978) (lf 1335431)) (node (lf 15101075617) (lf 105564793733166) (lf 15101075617) (lf 15101075617)) (node (lf 13893197967) (lf 1062954526560845862) (lf 13893197967) (lf 13893197967)) (node (lf 139104664576181) (lf 990873288056274964) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944059559947) (lf 15033720928) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174817455) (lf 6863008546213539004462) (lf 16174817455) (lf 16174817455)) (node (lf 104575551798932480008470554) (lf 945863686705791044) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609204256988) (lf 1044936275599491108) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14161436819) (lf 7084360451406527102992) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1008919574282502222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 630578719991365640) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 1098976177022189610) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 1135012667535654936) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 860285395295158292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 1098997065461727240) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 8117477220718175928376) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 1062970465587003472) (lf 10000343173)) (node (lf 30239724199943) (lf 12080578612) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361377491) (lf 1062954526829281322) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 828743700665794580) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246853) (lf 864793393975787578) (lf 10537246853) (lf 10537246853)) (node (lf 102816485367955) (lf 9298023803242437673012) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057755) (lf 972888583004946506) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 990899676335603748) (lf 2056415) (lf 2056415))) (node (node (lf 98966516703364) (lf 9298086833846011674640) (lf 98966516703364) (lf 98966516703364)) (node (lf 105565532897460) (lf 9298240000213807661152) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 7969876238833885413418) (lf 3473695) (lf 3473695))) (node (node (lf 121506840682645) (lf 113260167282716) (lf 121506840682645) (lf 121506840682645)) (node (lf 1695879) (lf 1062972117538930708) (lf 1695879) (lf 1695879)) (node (lf 16980517101) (lf 1062926485121433612) (lf 16980517101) (lf 16980517101)) (node (lf 3178833) (lf 909834881834975292) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 286744) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380318601250) (lf 131953878499386) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5973254165) (lf 134155385323570) (lf 5973254165) (lf 5973254165)) (node (lf 8389615675) (lf 990873288056635412) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706439) (lf 131952335061104) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 837769594302578742) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980386013) (lf 16375341136) (lf 16980386013) (lf 16980386013)) (node (lf 8657969249) (lf 990910671452045348) (lf 8657969249) (lf 8657969249))) (node (node (lf 48929945346069) (lf 1008892084880637976) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001260109995) (lf 1004413776705437704) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 828737103596027912) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 972875381952970802) (lf 3244331) (lf 3244331))) (node (node (lf 778263) (lf 9297969746852769595420) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 111063492804644) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 8560117989505461846028) (lf 16040943823) (lf 16040943823)) (node (lf 3440987) (lf 127550328799292) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548869) (lf 3178861) (lf 1044942872669454404) (lf 548869)) (node (lf 4362346525) (lf 8265105201110486532124) (lf 4362346525) (lf 4362346525)) (node (lf 15906414733) (lf 860288695038050342) (lf 15906414733) (lf 15906414733)) (node (lf 8255332403) (lf 1098993767195230220) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 12215148598) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 138552827412566) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882073) (lf 129755190755388) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672121417788) (lf 97860561813540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 98965710602256) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1008911877701107776) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471083827036192) (lf 134155183317084) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178761) (lf 1044926379994873894) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 981883680853491736) (lf 6107389979) (lf 6107389979)) (node (lf 11658900734477227950108) (lf 76972189941772) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925227) (lf 7969903241739952013320) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 972878680487854136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3506553) (lf 134153975234634) (lf 1089541)) (node (lf 319523) (lf 123156980039726) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 860285396771553322) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554908754100) (lf 747678907372978196) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1206973497100812292) (lf 16107044931) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131954281660560) (lf 7084369478396991160372) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139091) (lf 990899682979577924) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 111055640952868) (lf 1007727) (lf 1007727))) (node (node (lf 1946361877) (lf 8264952072126085890064) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136309) (lf 8265123247394833252438) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 666607515668217864) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 828755795293700138) (lf 3375385) (lf 3375385))) (node (node (lf 33537319477269) (lf 113257751363608) (lf 33537319477269) (lf 33537319477269)) (node (lf 17248559289) (lf 105013293056020) (lf 17248559289) (lf 17248559289)) (node (lf 15772246187) (lf 7231790286609372577804) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 1044936275599687736) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 134156257165392) (lf 13221666949)) (node (lf 100617059360903) (lf 113261912113206) (lf 100617059360903) (lf 100617059360903)) (node (lf 119861130453138) (lf 105015306321970) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577650871) (lf 1098979474080727060) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 1080966176089964602) (lf 1171471) (lf 1171471)) (node (lf 8929061901273753084066) (lf 8855364995867386429492) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718605853) (lf 134153976143946) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 111056043720740) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 8855419019271705673744) (lf 3691192343) (lf 3691192343)) (node (lf 12886417588) (lf 107764958093380) (lf 12886417588) (lf 12886417588)) (node (lf 6778560549) (lf 7453250292487068925960) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 972870983906623530) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489084564) (lf 131951865233436) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 126458200178822) (lf 105014500835364) (lf 126458200178822) (lf 126458200178822)) (node (lf 1941733) (lf 7969741114352389636108) (lf 1941733) (lf 1941733)) (node (lf 3227987) (lf 990899676335603772) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13745036271623) (lf 131952334995480) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452171) (lf 117660629778496) (lf 11745452171) (lf 11745452171)) (node (lf 1531274456746983444) (lf 909832140437930040) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16980599019) (lf 1098993767732101140) (lf 16980599019) (lf 16980599019))) (node (node (lf 9346855575561) (lf 810727101253746704) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 8043744286519220420662) (lf 101716973740181) (lf 101716973740181)) (node (lf 1135030266232520860) (lf 1044957723190165586) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 134155988697124) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759285257) (lf 11677319192) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 1004421473286946824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1958119) (lf 8560117987306438590472) (lf 1958119) (lf 1958119)) (node (lf 3359023) (lf 882803388868755506) (lf 3359023) (lf 3359023))) (node (node (lf 1319055) (lf 7084387479601361141788) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 6375997476) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 945832893065166860) (lf 16040714415) (lf 16040714415)) (node (lf 3318163) (lf 134154512121916) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3342701) (lf 1098993770953326660) (lf 548875)) (node (lf 6509830169) (lf 8855446047466539712540) (lf 6509830169) (lf 6509830169)) (node (lf 129755929673868) (lf 909832139229970470) (lf 129755929673868) (lf 129755929673868)) (node (lf 16443662547) (lf 8707908114877520871436) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 12482797626) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 16376389692) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224719085) (lf 134152364376100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659219) (lf 113259361976336) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 8043744299713359953998) (lf 135802102669479) (lf 135802102669479)) (node (lf 1013431976714764448) (lf 134156257845356) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326217) (lf 1098986072358551590) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 1135006070465789976) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 134153237528588) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 990866690986868744) (lf 7315742763) (lf 7315742763)) (node (lf 3244349) (lf 134152767111224) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 1044950569250865232) (lf 4630585349)) (node (lf 1400995) (lf 100067638165556) (lf 1400995) (lf 1400995)) (node (lf 1513262256791076880) (lf 122606955495466) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023543) (lf 765693305882492948) (lf 2023543) (lf 2023543))) (node (node (lf 9731940491) (lf 16912449571) (lf 9731940491) (lf 9731940491)) (node (lf 63225878437907) (lf 8855274923874838855732) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855819) (lf 1062972120760156228) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 120952453562404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83417800140907063963435012) (lf 819734305072136208) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 8855446079352376918102) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 828737101985251336) (lf 1990887) (lf 1990887)) (node (lf 3277083) (lf 8707691958588081111082) (lf 3277083) (lf 3277083))) (node (node (lf 51131384569869) (lf 1080987063388209176) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 1004413777510744084) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 801717702841630732) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244363) (lf 8707809059874974351416) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1543577607) (lf 1335363) (lf 8707854113463434182744) (lf 1543577607)) (node (lf 1035927981531652258) (lf 131953610063926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241853523) (lf 945860937054306354) (lf 6241853523) (lf 6241853523)) (node (lf 13872528070710259417176) (lf 1044916484390223892) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3154239495) (lf 1008911880586788928) (lf 3154239495) (lf 3154239495)) (node (lf 1482805) (lf 9298122882434240004148) (lf 1482805) (lf 1482805)) (node (lf 8389369885) (lf 118753162035263) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 118753162035236) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 1080943083460100112) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 122604673597448) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443613413) (lf 7231925392399170682888) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 1098997067743428650) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 6715425576528734748700) (lf 270359) (lf 270359)) (node (lf 1908953) (lf 105015306240036) (lf 1908953) (lf 1908953)) (node (lf 7584211023) (lf 7231925394598193938444) (lf 7584211023) (lf 7584211023)) (node (lf 3359063) (lf 111056043720764) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188963496839159814) (lf 837759151358033948) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15771984011) (lf 12885884992) (lf 15771984011) (lf 15771984011)) (node (lf 12618104422856315822102) (lf 1004421476508172344) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16846315707) (lf 1099005862360186900) (lf 16846315707) (lf 16846315707))) (node (node (lf 44532435656713) (lf 1008885487810838544) (lf 44532435656713) (lf 44532435656713)) (node (lf 101167217918100) (lf 864793391090106426) (lf 101167217918100) (lf 101167217918100)) (node (lf 778327) (lf 134154512228434) (lf 778327) (lf 778327)) (node (lf 17248821441) (lf 7453250308979743342630) (lf 17248821441) (lf 17248821441))) (node (node (lf 84628054144109948558278664) (lf 12885426200) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738222026781) (lf 134155384979464) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892519) (lf 74772159889416) (lf 1892519) (lf 1892519)) (node (lf 3162419) (lf 972875381953134642) (lf 3162419) (lf 3162419))) (node (node (lf 1269903) (lf 9297996768450533867548) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 118760074313764) (lf 15772377291) (lf 15772377291)) (node (lf 62129856946257) (lf 882782498147827724) (lf 62129856946257) (lf 62129856946257)) (node (lf 3473761) (lf 134154914824252) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 8707908145663846449220) (lf 1204357)) (node (lf 10805813393) (lf 1134992876326813724) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 1004421475300212774) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 882786895388770324) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 14362632278) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 16107110512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 107757508788287) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975724) (lf 101160438923300) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013723795) (lf 131951059927056) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8265123242996786741326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 630578717038575624) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 1044926379995037734) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 864793387331960856) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 122605478903828) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 8117513223126915891208) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 8560172056890246201400) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 1044953867785797712) (lf 2483200005)) (node (lf 1315106069256880132) (lf 117659824472116) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107619411) (lf 945860936517435434) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 1098976175545794580) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940485) (lf 1080962877555081268) (lf 9731940485) (lf 9731940485)) (node (lf 92487031319405306755432466) (lf 8043645206227906461748) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029609626) (lf 111057050402890) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 909834881834975268) (lf 2105567) (lf 2105567))) (node (node (lf 85771907383428) (lf 864770301345923088) (lf 85771907383428) (lf 85771907383428)) (node (lf 11511056563710617616408) (lf 1008926171352268890) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1990819) (lf 74772159692808) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 1044928579018129450) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280076) (lf 98966515908636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613957) (lf 972882532805312532) (lf 1613957) (lf 1613957)) (node (lf 1639378441399517284) (lf 909804095509135372) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408207) (lf 8707836081472738623544) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 113262180548666) (lf 1400875) (lf 1400875)) (node (lf 6241804309) (lf 1004423675128807474) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445145505848) (lf 7969876226739257507860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892722831) (lf 1008919577168183374) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834789) (lf 9298167918430513791028) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709890977949) (lf 120952655151184) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 16375218212) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 819740897712504856) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 860288693024784392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 1098976174740488200) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 7969822200036403380274) (lf 3309863) (lf 3309863))) (node (node (lf 221199) (lf 7896017197248293535772) (lf 221199) (lf 221199)) (node (lf 14564237449) (lf 12818284580) (lf 14564237449) (lf 14564237449)) (node (lf 16175194347) (lf 7231952416195958210572) (lf 16175194347) (lf 16175194347)) (node (lf 3539287) (lf 1044946171204288572) (lf 3539287) (lf 3539287)))) (node (node (node (lf 79174032212100) (lf 1008895937198424092) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906201741) (lf 123159127523406) (lf 15906201741) (lf 15906201741)) (node (lf 16577650899) (lf 122608700391484) (lf 16577650899) (lf 16577650899)) (node (lf 9298289549712696230074) (lf 91264834125860) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956873) (lf 6641530507245635469328) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 1135009369001230394) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 1044957723592818776) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 828753594928267302) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107194376) (lf 15033171992) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570860061) (lf 860278797688422412) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044900) (lf 1044909887320457224) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424565) (lf 134152364621874) (lf 3424565) (lf 3424565))) (node (node (lf 1564823) (lf 864776898415689756) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212746) (lf 127556167467044) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13577380161132323209296) (lf 1098986070613721100) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3162467) (lf 134155988697148) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 945863679390908484) (lf 90117)) (node (lf 1318945) (lf 8855364982673246896156) (lf 1318945) (lf 1318945)) (node (lf 14832722061) (lf 16376389668) (lf 14832722061) (lf 14832722061)) (node (lf 1153054011731837160) (lf 1044912086343876620) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5033271307) (lf 12080930868) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 123159664394326) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973401625) (lf 122610042732604) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227553884) (lf 972870983906312228) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1543675923) (lf 8264843985735028801552) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 8265105220901695832128) (lf 65424633258007) (lf 65424633258007)) (node (lf 106389051217826615441096736) (lf 134155385634904) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3318163) (lf 882796790993616934) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 864790088797028376) (lf 6107144219) (lf 6107144219)) (node (lf 11658630518499585720348) (lf 105012756185100) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16175145191) (lf 8560172030501967134728) (lf 16175145191) (lf 16175145191)) (node (lf 3211577) (lf 882806686598266936) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3408249) (lf 990902974870585418) (lf 1204363)) (node (lf 1008911880453062800) (lf 113261375242286) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 16040714383) (lf 1062972118746890278) (lf 16040714383) (lf 16040714383)) (node (lf 139104664461493) (lf 134150350995476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944059559941) (lf 15033172035) (lf 15944059559941) (lf 15944059559941)) (node (lf 1581201) (lf 7084387489496965791790) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357961242) (lf 945863680263340100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 1062950674377408548) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 7600869285471334072336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9298167932724164952142) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 7969624018563054534664) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 828755793951522858) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025429) (lf 963883575726948376) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601568) (lf 828743699524943892) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943787) (lf 666609713080860684) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 945857082321141816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 134155183292496) (lf 13221568645)) (node (lf 56628540203047) (lf 138550545711156) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410953375891) (lf 1062972119015325738) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 8117396136133673811988) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246853) (lf 927843788759089210) (lf 10537246853) (lf 10537246853)) (node (lf 133603213615283) (lf 7896134304032744914996) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555816989) (lf 1004421477716131914) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 1044942872669356068) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 8265105194513416765456) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 1135030259722158176) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047258149) (lf 6789167505832317108232) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 909820588586516522) (lf 3490079) (lf 3490079))) (node (node (lf 121506572181645) (lf 117658213859356) (lf 121506572181645) (lf 121506572181645)) (node (lf 1892567) (lf 134153237594132) (lf 1892567) (lf 1892567)) (node (lf 16980517101) (lf 134149814124556) (lf 16980517101) (lf 16980517101)) (node (lf 3244369) (lf 107757508788284) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 1335320) (lf 1237127) (lf 1237127)) (node (lf 10994736874783047434250) (lf 12483231802) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241689621) (lf 105015708975160) (lf 6241689621) (lf 6241689621)) (node (lf 8255332411) (lf 1044916484390387732) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892968591) (lf 1135039058432458864) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 9297996782744185028662) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101304989) (lf 16376389712) (lf 15101304989) (lf 15101304989)) (node (lf 8657969217) (lf 134154914824228) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759301641) (lf 1080949679992307736) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260044443) (lf 74773166686216) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577798375) (lf 7748461248061741924360) (lf 16577798375) (lf 16577798375)) (node (lf 3260715) (lf 1062947375842558002) (lf 3260715) (lf 3260715))) (node (node (lf 86441664369572614215221262) (lf 6863008536317934354460) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 122609103093796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 8707691942095406694412) (lf 16040943791) (lf 16040943791)) (node (lf 3490139) (lf 129749620490300) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 90119) (lf 3195245) (lf 1062957271447371844) (lf 90119)) (node (lf 6509830173) (lf 8265123215508996046876) (lf 6509830173) (lf 6509830173)) (node (lf 15906611341) (lf 105014501015590) (lf 15906611341) (lf 15906611341)) (node (lf 7718199347) (lf 8117540246923703418892) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 123159932829786) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967257) (lf 129757338239036) (lf 8120967257) (lf 8120967257)) (node (lf 139105067245805) (lf 882803388063301668) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570224147) (lf 100065222246416) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 9298167925027583557696) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345474265) (lf 134155385667676) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 1062940778772791334) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957988797898440714) (lf 1008905279020367896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 972882532268441612) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 8117477194329896861704) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 990893079265771576) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3539321) (lf 1098997069890912330) (lf 872488965)) (node (lf 352291) (lf 131953073193006) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 828755794152849450) (lf 62127843434513) (lf 62127843434513)) (node (lf 134706416615604) (lf 1098969578475929620) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1206980094371930122) (lf 983075) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466419) (lf 819754096281436212) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1004423676336767044) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 5369200676) (lf 1007711) (lf 1007711))) (node (node (lf 1677893637) (lf 8855247882485865283600) (lf 1677893637) (lf 1677893637)) (node (lf 35737953558553) (lf 8855419057754612645974) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 666607517010395144) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 7969822195638356869162) (lf 3424537) (lf 3424537))) (node (node (lf 33537050976269) (lf 981902372551442456) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 122605479100436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224444023324234301610) (lf 666609716033650700) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 1062950674377605176) (lf 3293509) (lf 3293509)))) (node (node (node (lf 882786900221427845) (lf 3539327) (lf 1098997070427783250) (lf 882786900221427845)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (node (lf 133055269986450) (lf 122607492366386) (lf 133055269986450) (lf 133055269986450)) (node (lf 1112522164304265398) (lf 882786895388966932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3154255887) (lf 102265521111098) (lf 3154255887) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 9298086853637220974644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389402717) (lf 134153975357514) (lf 8389402717) (lf 8389402717)) (node (lf 1958111) (lf 972888576092618788) (lf 1958111) (lf 1958111))) (node (node (lf 5838675991) (lf 9298140877041540218896) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 120959097626716) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 7969759126551875895304) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 990885382684540970) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084556) (lf 10469965852) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1777861) (lf 122606686879780) (lf 1777861) (lf 1777861)) (node (lf 2072813) (lf 7231889365801174908940) (lf 2072813) (lf 2072813)) (node (lf 3391829) (lf 1044942872669356092) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13745036271621) (lf 10469269532) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772016811) (lf 119859653066816) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856315822162) (lf 101161445752888) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16980599003) (lf 8117540251321749930004) (lf 16980599003) (lf 16980599003))) (node (node (lf 44531361898509) (lf 819734300642705424) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 8855401025763917086774) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826911) (lf 1062964973599031378) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 134156257165348) (lf 17249050817) (lf 17249050817))) (node (node (lf 48929945329673) (lf 12080021528) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004372998013082) (lf 1004423672310235144) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 7969876243231931924530) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 8264979100320919928860) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 14965932068) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 972854491232043020) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375457) (lf 990910671452045372) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8117540277710028996676) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 1008892086491807772) (lf 4362346513) (lf 4362346513)) (node (lf 129757137682572) (lf 1004413778718703654) (lf 129757137682572) (lf 129757137682572)) (node (lf 16443662515) (lf 801722100888141844) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 131956428636256) (lf 11745419407) (lf 11745419407)) (node (lf 12691900407449987498008) (lf 909834889686761540) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141304224719069) (lf 101159096746020) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10403094675) (lf 117657408552976) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 8265105228598277226574) (lf 135802102669463) (lf 135802102669463)) (node (lf 9445746397716005191840) (lf 134156257165407) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 909818389563260966) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 837769590141796376) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 134149814607884) (lf 516143) (lf 516143)) (node (lf 7449960491) (lf 1044909887320621064) (lf 7449960491) (lf 7449960491)) (node (lf 3277117) (lf 882806687403638840) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1062964968028782672) (lf 1409392645)) (node (lf 1466531) (lf 102266661453876) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099088) (lf 882810541734133802) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147507) (lf 1098971777499217940) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940491) (lf 16912769148) (lf 9731940491) (lf 9731940491)) (node (lf 92484965266054652776169490) (lf 9297996781644673400884) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029675210) (lf 134153573490756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 127550328635428) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626131) (lf 7084387473004291375120) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 1008923972329013334) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892515) (lf 74770817515528) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 882798990016872490) (lf 3375389) (lf 3375389))) (node (node (lf 85835946946058649289785356) (lf 123153356161048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 81370236452884) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 828739301008506892) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293515) (lf 1098993770148020280) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617319431) (lf 105564055560256) (lf 1098999269853724760) (lf 2617319431)) (node (lf 1035923583015338118) (lf 12214796342) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973368901) (lf 972882534818578482) (lf 5973368901) (lf 5973368901)) (node (lf 13872528070710259417144) (lf 1062930883168141332) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301985295) (lf 1080969474624847936) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 8265123228703135580212) (lf 33538930286643) (lf 33538930286643)) (node (lf 12839492374438441861148) (lf 118760074313808) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067577) (lf 120952453726244) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 9298239956233342550032) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 860278797419986952) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676933) (lf 801715505831755784) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 828760191998033970) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 6862999529118679597084) (lf 270351) (lf 270351)) (node (lf 1777801) (lf 122607492284452) (lf 1777801) (lf 1777801)) (node (lf 7584210991) (lf 801717704855011340) (lf 7584210991) (lf 7584210991)) (node (lf 3408215) (lf 945866977925742652) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188963496839159812) (lf 864780749122306076) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 8633913991695749628042) (lf 138551351017536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564384979) (lf 1062954527768805432) (lf 14564384979) (lf 14564384979)) (node (lf 16846250203) (lf 1099008061383475220) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035172900632860393480) (lf 1080943082922508304) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 8265105217603160948794) (lf 134152768102578) (lf 134152768102578)) (node (lf 778319) (lf 134155385585746) (lf 778319) (lf 778319)) (node (lf 1157563658807279808) (lf 801731997163995174) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 84628054252200188107210772) (lf 13825064984) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311931) (lf 1004384090159480844) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 945830694041911304) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 990889780731052082) (lf 3227955) (lf 3227955))) (node (node (lf 1564827) (lf 7600923335263932383260) (lf 1564827) (lf 1564827)) (node (lf 14698504331) (lf 122610042732580) (lf 14698504331) (lf 14698504331)) (node (lf 62129722695761) (lf 7748515293456293724172) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490145) (lf 1044956066809086012) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1099005865581412420) (lf 1335429)) (node (lf 12953329821) (lf 98967723868206) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 990896932522786854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 81369229459476) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (node (lf 1581231) (lf 138554572243056) (lf 1581231) (lf 1581231)) (node (lf 51133398278219) (lf 107764957970500) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 945857082320945188) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161207443) (lf 9664659472) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 8855419053356566134862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 6789032397843495747592) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 1062940778772955174) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 1135009369000722456) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1004393986301149204) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 1098993766926794760) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 8707746009480191049784) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 1062968266563715152) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 119858847760436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7718264915) (lf 972882534281707562) (lf 7718264915) (lf 7718264915)) (node (lf 7986896951) (lf 828743699323617300) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537279629) (lf 864791194952532022) (lf 10537279629) (lf 10537279629)) (node (lf 102816619602099) (lf 8265006135112823734324) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956382669815962) (lf 122609103142986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 107757508788260) (lf 2105535) (lf 2105535))) (node (node (lf 98966516703378) (lf 9298023783451228373008) (lf 98966516703378) (lf 98966516703378)) (node (lf 11511308765289750364184) (lf 9298167939321234718810) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1089999768121016482) (lf 972852292208590856) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3522845) (lf 1062942977796046890) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 1004421474092253204) (lf 15369543813) (lf 15369543813)) (node (lf 1639378441600868452) (lf 76971182948364) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3457359) (lf 1098997068682952760) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122439) (lf 864780748316999696) (lf 1122439) (lf 1122439)) (node (lf 32438747488267) (lf 117660227125306) (lf 32438747488267) (lf 32438747488267)) (node (lf 5570600981) (lf 1062954527366152242) (lf 5570600981) (lf 5570600981)) (node (lf 13872528070709319761976) (lf 1098986071150592020) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 11745222795) (lf 1008923975214694486) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 9298239976024551850036) (lf 33538661834773) (lf 33538661834773)) (node (lf 16980353243) (lf 122610311200848) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 972892974139195428) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870385950048390) (lf 837755296490422296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 105012487749640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986815079) (lf 828737102253850632) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 1098979476093993010) (lf 3326247) (lf 3326247))) (node (node (lf 516123) (lf 8043591149838238384156) (lf 516123) (lf 516123)) (node (lf 15637979273) (lf 14965768228) (lf 15637979273) (lf 15637979273)) (node (lf 16175194343) (lf 828739302619283468) (lf 16175194343) (lf 16175194343)) (node (lf 3293529) (lf 115454224498748) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1138699) (lf 1080953531236483100) (lf 1138699) (lf 1138699)) (node (lf 1941645) (lf 131955220676686) (lf 1941645) (lf 1941645)) (node (lf 9076798002144061571222) (lf 12818448444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 828755793682972708) (lf 2072701) (lf 2072701))) (node (node (lf 9731940489) (lf 6862891436130552741904) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 7896134310629814681664) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 1062968272133914712) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 7231952430489609371686) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 16107044888) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 1004393985764278284) (lf 35738221977629) (lf 35738221977629)) (node (lf 1621357445551800420) (lf 1062924286098374664) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359031) (lf 1098997068280299570) (lf 3359031) (lf 3359031))) (node (node (lf 1826967) (lf 9298023790048298139676) (lf 1826967) (lf 1826967)) (node (lf 14832722117) (lf 129755190755364) (lf 14832722117) (lf 14832722117)) (node (lf 16175194349) (lf 909804095912099852) (lf 16175194349) (lf 16175194349)) (node (lf 3228003) (lf 134156257165372) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 972885277557784644) (lf 155653)) (node (lf 2214830105) (lf 927827293198991388) (lf 2214830105) (lf 2214830105)) (node (lf 15906611397) (lf 860280998456541222) (lf 15906611397) (lf 15906611397)) (node (lf 1990771) (lf 1062926485121794060) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 12080144436) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 131955757547606) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526963769431) (lf 120959097602108) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025499227553852) (lf 134151827439652) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1812111379) (lf 8855139796094808195088) (lf 1812111379) (lf 1812111379)) (node (lf 93694038668630720082395158) (lf 8265123235300205346880) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106390194929471084095537184) (lf 1062972122370768988) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 909818389160493094) (lf 3326211) (lf 3326211))) (node (node (lf 3959644179) (lf 927840484519739416) (lf 3959644179) (lf 3959644179)) (node (lf 11658900736126696767540) (lf 882810539720867852) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16175145189) (lf 1098986070345285640) (lf 16175145189) (lf 16175145189)) (node (lf 3277113) (lf 101160438956088) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1044946171204337738) (lf 1335443)) (node (lf 1335331) (lf 117659421818926) (lf 1335331) (lf 1335331)) (node (lf 1071978770998050958) (lf 134153237741606) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908754148) (lf 6789149498030877360148) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9887580933094851559428) (lf 16107044899) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974465) (lf 837765196256067630) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357895706) (lf 972885284470063172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 134152767078436) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 7896017190651223769104) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1080977168320561230) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 666607514057605128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 7231952432688632627242) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025421) (lf 981897974504865816) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705568800) (lf 860288693830090772) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 972878680488017976) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 1062977062656868432) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 102266795671606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605092909203) (lf 134153237774378) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 8560117993903508357140) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155205) (lf 981886984287633466) (lf 1155205) (lf 1155205)) (node (lf 133603213598867) (lf 8043708256622689763380) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 1004423676739420234) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 1062957271447273508) (lf 2023663) (lf 2023663))) (node (node (lf 1677910035) (lf 8855401004873196158992) (lf 1677910035) (lf 1677910035)) (node (lf 12416630964) (lf 1135039055815180400) (lf 12416630964) (lf 12416630964)) (node (lf 7315693637) (lf 765686707470549000) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 8560199070791429079082) (lf 3522847) (lf 3522847))) (node (node (lf 720662262378037388) (lf 119857237147676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1761415) (lf 134150351478804) (lf 1761415) (lf 1761415)) (node (lf 1974509) (lf 6789149493632830849036) (lf 1974509) (lf 1974509)) (node (lf 3293521) (lf 945863679390810172) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1368199) (lf 548888) (lf 1368199) (lf 1368199)) (node (lf 10994736881380117200906) (lf 138550948364346) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1531274456747098180) (lf 122607895019576) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 8255135803) (lf 1062930883168305172) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 702640708586242064) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 864791192066850870) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218653) (lf 972892981051457618) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 134155183292452) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945346057) (lf 85769960259608) (lf 48929945346057) (lf 48929945346057)) (node (lf 855786745484361882) (lf 122604673957896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908967) (lf 7969822176946659196936) (lf 1908967) (lf 1908967)) (node (lf 3309867) (lf 134152364458034) (lf 3309867) (lf 3309867))) (node (node (lf 1319067) (lf 7084369465202851627036) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 5369225252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 882782497342455820) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 16375218236) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155655) (lf 3244397) (lf 134153572581444) (lf 155655)) (node (lf 2214797329) (lf 8855419025868775440412) (lf 2214797329) (lf 2214797329)) (node (lf 129757137682628) (lf 882810541465698342) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577896691) (lf 8560262104693537964044) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 12482723875) (lf 10403029131) (lf 10403029131)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (node (lf 6510288921) (lf 16376127548) (lf 6510288921) (lf 6510288921)) (node (lf 139105067245789) (lf 97861903990820) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3422773267) (lf 102264245534736) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 9298239982621621616704) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890961569) (lf 134155988697183) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 882796791798988838) (lf 3227913) (lf 3227913))) (node (node (lf 10537361555) (lf 1080962874132037656) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 1004421473555382284) (lf 532543) (lf 532543)) (node (lf 8255283307) (lf 945830694042075144) (lf 8255283307) (lf 8255283307)) (node (lf 3522875) (lf 1044936275599523896) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 972892974139195472) (lf 1409359877)) (node (lf 417827) (lf 11677925422) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 860288695306485802) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135041812513980596) (lf 6789167512429386874900) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1206980094170578948) (lf 1335416) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 32439284441139) (lf 9297978767246163886132) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 1044942878508122180) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 115454224334884) (lf 974959) (lf 974959))) (node (node (lf 3556974613) (lf 9297969740255699828752) (lf 3556974613) (lf 3556974613)) (node (lf 66524816023607) (lf 981902374564741206) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 1098959682065825800) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 8117396148228301717546) (lf 3490073) (lf 3490073))) (node (node (lf 51129237020685) (lf 1008923970718318616) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 882810540257738772) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 1098959682334261260) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 134152767275064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 89619861889040) (lf 1098999269451071570) (lf 1105927)) (node (lf 127005338427527) (lf 119858981978166) (lf 127005338427527) (lf 127005338427527)) (node (lf 133055538421906) (lf 882810542271004722) (lf 133055538421906) (lf 133055538421906)) (node (lf 66528440295481) (lf 81369229656084) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5301739535) (lf 1135009371618508858) (lf 5301739535) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 8043744285419708792884) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510321693) (lf 115455096930384) (lf 6510321693) (lf 6510321693)) (node (lf 1958079) (lf 134153975185444) (lf 1958079) (lf 1958079))) (node (node (lf 3691175955) (lf 1008885489422041104) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 1004379691844468744) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 8117333079141820743688) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 1044928579018293290) (lf 3260709) (lf 3260709))) (node (node (lf 990878240020267148) (lf 138548935098396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1908933) (lf 105014769303588) (lf 1908933) (lf 1908933)) (node (lf 1957999) (lf 765688907835981836) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 1062957271447273532) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188959098322862084) (lf 10940022812) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550758539) (lf 123158187999296) (lf 12550758539) (lf 12550758539)) (node (lf 12617996333166656897046) (lf 945860937456959544) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16980598971) (lf 1098997066267033620) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143082815497) (lf 864770297587499024) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702322573461) (lf 8265006138411358617658) (lf 134702322573461) (lf 134702322573461)) (node (lf 794719) (lf 1062972121699680338) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 6789167522324991524902) (lf 17248952545) (lf 17248952545))) (node (node (lf 48932092846089) (lf 12214255640) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 1062972116733624328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023655) (lf 1098979473275420680) (lf 2023655) (lf 2023655)) (node (lf 3506479) (lf 1098986073163857970) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 8855274910680699322396) (lf 1826977) (lf 1826977)) (node (lf 15772278987) (lf 115461539381284) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 1044912086343712780) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 1044953867785797692) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1098997069488259140) (lf 1106053)) (node (lf 6509830161) (lf 9298167905236374257692) (lf 6509830161) (lf 6509830161)) (node (lf 1062970471896088716) (lf 105014501179430) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880275) (lf 828743699055018004) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 13825761358) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 15033368672) (lf 16040452263) (lf 16040452263)) (node (lf 15101272279) (lf 909834883244310596) (lf 15101272279) (lf 15101272279)) (node (lf 141304224653533) (lf 882806686598234148) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013707411) (lf 119856431841296) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 963883578008715342) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564941984) (lf 134156258107500) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195149) (lf 972868784883367974) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 864791188308672536) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 134155385012236) (lf 1581247) (lf 1581247)) (node (lf 8255266859) (lf 1062924286098538504) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 7748515317645549535288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 134154512121936) (lf 2483134469)) (node (lf 1315079680977813508) (lf 105565196386356) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1513271053890756624) (lf 1004410480452206634) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8121147495) (lf 6789203541226405904404) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246859) (lf 16912449603) (lf 10537246859) (lf 10537246859)) (node (lf 92487031319406406334308386) (lf 7600923348458071916596) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8191345281055680184474) (lf 134153572704324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 129749620326436) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626117) (lf 8264979093723850162192) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279119897) (lf 9298167937122211463254) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990891) (lf 882780298319003656) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 93463857561642) (lf 3391773) (lf 3391773))) (node (node (lf 85837127537679366701088780) (lf 131949449314328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221259480481796) (lf 122605479264276) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639371844329750628) (lf 76969840771084) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342667) (lf 8117540271112959230008) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 1099005867192025180) (lf 9597689991)) (node (lf 1035927981061849222) (lf 138550679928886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973368853) (lf 1004421476105519154) (lf 5973368853) (lf 5973368853)) (node (lf 13872528070710259286072) (lf 134150351192084) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9731956875) (lf 105564055994432) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 9298140896832749518900) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101305051) (lf 118753631862864) (lf 15101305051) (lf 15101305051)) (node (lf 8658067569) (lf 127550328799268) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 10469212184) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 1004393985495842824) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547845) (lf 7969795155348894924808) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 7231952437086679138354) (lf 3211559) (lf 3211559))) (node (node (lf 778273) (lf 7084360458003596869660) (lf 778273) (lf 778273)) (node (lf 1908873) (lf 105015708942372) (lf 1908873) (lf 1908873)) (node (lf 7449927727) (lf 1098976175008923660) (lf 7449927727) (lf 7449927727)) (node (lf 3424599) (lf 972888576092618812) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9731907719) (lf 927831143905607708) (lf 9731907719) (lf 9731907719)) (node (lf 1400973) (lf 117661569302606) (lf 1400973) (lf 1400973)) (node (lf 16577667287) (lf 1062972119954849848) (lf 16577667287) (lf 16577667287)) (node (lf 16846250171) (lf 828753594659684388) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035389081661512728588) (lf 79172890460176) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 134152566751380) (lf 9298167921729048674362) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843423) (lf 990910678095855704) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 7231925408891845099558) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252196339615170568) (lf 14362001432) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064504349) (lf 105012755988492) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642343) (lf 972852292208787464) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277107) (lf 1044932977064804402) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 8265006121918684200988) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 120959097602084) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084153425) (lf 7969876222341210996748) (lf 70926084153425) (lf 70926084153425)) (node (lf 3514795) (lf 134155183292476) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1099008064604700740) (lf 1138823)) (node (lf 15100813469) (lf 100067235512366) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879407095822) (lf 1004423674323501094) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16309182643) (lf 945837291111481364) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 14631067738) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433745) (lf 16912449656) (lf 1433745) (lf 1433745)) (node (lf 50033349713947) (lf 107758515519556) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 972878680487821348) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 981897976518230094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 630578718649188360) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 1098993768940060710) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 1008911876090232856) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 860280997248581652) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 8560262102494514708488) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 1098986073566511160) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 134154914824272) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 123157382692916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63228026183699) (lf 990896932791222314) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986798647) (lf 7231952420594004721684) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537279629) (lf 1008906383028650038) (lf 10537279629) (lf 10537279629)) (node (lf 100617462112403) (lf 8855301945472603127860) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810525) (lf 945866978798223434) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 945863679390810148) (lf 2056439) (lf 2056439))) (node (node (lf 98966046916740) (lf 7896134284241535614992) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308769138242387992) (lf 9298239996915272777818) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1876069) (lf 1044909887320260616) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 7453367404769078444074) (lf 3359007) (lf 3359007))) (node (node (lf 121506572230805) (lf 102265050841116) (lf 121506572230805) (lf 121506572230805)) (node (lf 1761487) (lf 1004423673115541524) (lf 1761487) (lf 1761487)) (node (lf 16980484331) (lf 972854491231846412) (lf 16980484331) (lf 16980484331)) (node (lf 3490127) (lf 1098999267706241080) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 1008895936393117712) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241853509) (lf 1062972119552196658) (lf 6241853509) (lf 6241853509)) (node (lf 2056315) (lf 909808493958610964) (lf 2056315) (lf 2056315))) (node (node (lf 13892706443) (lf 1008926174237950042) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 7084387493895012302902) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853149) (lf 127550328922192) (lf 14832853149) (lf 14832853149)) (node (lf 8658034785) (lf 990907372917112868) (lf 8658034785) (lf 8658034785))) (node (node (lf 13745439023113) (lf 864776894657298456) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124557991190806554) (lf 122604673794056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047274535) (lf 7231952413996934955016) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 882803388063383602) (lf 3162411) (lf 3162411))) (node (node (lf 778267) (lf 8264952078723155656732) (lf 778267) (lf 778267)) (node (lf 15638143113) (lf 107764957872164) (lf 15638143113) (lf 15638143113)) (node (lf 16175194319) (lf 7969822179145682452492) (lf 16175194319) (lf 16175194319)) (node (lf 3359067) (lf 118753162035260) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006739467) (lf 1134996726765027356) (lf 1006739467) (lf 1006739467)) (node (lf 15839084684) (lf 13825409102) (lf 15839084684) (lf 15839084684)) (node (lf 1777753) (lf 14965932092) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 93462515236900) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10805715081) (lf 7084252365015470014480) (lf 10805715081) (lf 10805715081)) (node (lf 65424767508531) (lf 8043708263219759530048) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843297) (lf 1062972122102333528) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 828753596270444582) (lf 3252619) (lf 3252619))) (node (node (lf 1946378259) (lf 983064) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311925) (lf 860285394758287372) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621361843598311524) (lf 134149545885704) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424567) (lf 1098999267303587890) (lf 3424567) (lf 3424567))) (node (node (lf 1564815) (lf 7896134290838605381660) (lf 1564815) (lf 1564815)) (node (lf 15906463941) (lf 129757338239012) (lf 15906463941) (lf 15906463941)) (node (lf 16175194345) (lf 945832893065330700) (lf 16175194345) (lf 16175194345)) (node (lf 3309923) (lf 909834882237677636) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 990899676335702084) (lf 286725)) (node (lf 2214830097) (lf 8043744272225569259548) (lf 2214830097) (lf 2214830097)) (node (lf 14832672909) (lf 860285396503117862) (lf 14832672909) (lf 14832672909)) (node (lf 7986896947) (lf 134149814485004) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567594852390) (lf 14362280022) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332287348761) (lf 127556167467068) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227422780) (lf 828760191729549348) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3422724115) (lf 95667175669776) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 8855446067257749012544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095471648) (lf 134155184103516) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 91264834306086) (lf 3350935) (lf 3350935))) (node (node (lf 6107127819) (lf 963869282075574296) (lf 6107127819) (lf 6107127819)) (node (lf 11658900736126696767516) (lf 882782499154460684) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 131957033582820) (lf 909801896888844296) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326265) (lf 945857082320977976) (lf 3326265) (lf 3326265)))) (node (node (node (lf 729663413244969092) (lf 3449251) (lf 1062960569982255178) (lf 729663413244969092)) (node (lf 303139) (lf 119858445107246) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 134155385225254) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135041812513980596) (lf 747678906030800916) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887580933094851559428) (lf 16107462768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974417) (lf 6863008549512073887796) (lf 1974417) (lf 1974417)) (node (lf 121510733439179) (lf 1004421477313478724) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 107756703416356) (lf 1007735) (lf 1007735))) (node (node (lf 29139004497941) (lf 8043591143241168617488) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 9298239990318203011150) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 6789068426640514777096) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 7453313361573549899818) (lf 3293461) (lf 3293461))) (node (node (lf 51129237069837) (lf 1080977167783411736) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526433) (lf 1004403881905946644) (lf 12953526433) (lf 12953526433)) (node (lf 16846250155) (lf 666609714691473420) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 990893079265935416) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 134155988697168) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 105565330604086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133055538446547) (lf 1004403883919212594) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577781943) (lf 8707691946493453205524) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286285) (lf 1008908582051905594) (lf 1286285) (lf 1286285)) (node (lf 6863008549520194945170) (lf 8265069185507607035956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241869853) (lf 1062972121162809418) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 134153572483108) (lf 2023647) (lf 2023647))) (node (node (lf 1677910023) (lf 8265123208911926280208) (lf 1677910023) (lf 1677910023)) (node (lf 12886417590) (lf 12818571300) (lf 12886417590) (lf 12886417590)) (node (lf 7315693605) (lf 7231889363602151653384) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 1098989371161919530) (lf 3178789) (lf 3178789))) (node (node (lf 8117288054694580748428) (lf 123155772080156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1892487) (lf 134155385077780) (lf 1892487) (lf 1892487)) (node (lf 16980484325) (lf 747674509326467084) (lf 16980484325) (lf 16980484325)) (node (lf 3342673) (lf 972885277557686332) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 105564055535640) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 113262583201856) (lf 12550791339) (lf 12550791339)) (node (lf 12544200349672228290580) (lf 882810542673657912) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16980599027) (lf 134150351355924) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187857) (lf 9663873040) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608782356) (lf 9298023804341949300790) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16980353181) (lf 1004423677276291154) (lf 16980353181) (lf 16980353181)) (node (lf 17249050865) (lf 1062977062656868388) (lf 17249050865) (lf 17249050865))) (node (node (lf 31338296188949) (lf 1134992876326060056) (lf 31338296188949) (lf 31338296188949)) (node (lf 1126004372998078634) (lf 1004418174752014344) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638257831) (lf 8117396129536604045320) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 7453367409167124955186) (lf 3326251) (lf 3326251))) (node (node (lf 1319063) (lf 819740902141902876) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 12818448420) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 76971183144972) (lf 16040911023) (lf 16040911023)) (node (lf 3342685) (lf 1044950569250865212) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 155659) (lf 3309933) (lf 7969939303522319876164) (lf 155659)) (node (lf 4362346521) (lf 9298140883638609985564) (lf 4362346521) (lf 4362346521)) (node (lf 120959836651660) (lf 1004410480183771174) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846332147) (lf 1098997065730162700) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 14630715482) (lf 11745452175) (lf 11745452175)) (node (lf 8120901657) (lf 16375341116) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180253) (lf 972875381952888868) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570453523) (lf 105562780467216) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 1135012667536113728) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564942040) (lf 134155989672040) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 7748515307749944885286) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 98964099989528) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 1004423672578670604) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 972852292208951304) (lf 7315742795) (lf 7315742795)) (node (lf 3178813) (lf 1062950674377441336) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 990907372917112912) (lf 2483101701)) (node (lf 1368227) (lf 138550143057966) (lf 1368227) (lf 1368227)) (node (lf 1513271053890756686) (lf 105014769451050) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 138554908639412) (lf 765693304540315668) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1206980094371930116) (lf 983107) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 63225878470707) (lf 8264979113515059462196) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139035) (lf 1062957277017636932) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 118753161871396) (lf 974943) (lf 974943))) (node (node (lf 3557007381) (lf 7084369458605781860368) (lf 3557007381) (lf 3557007381)) (node (lf 66524279136281) (lf 9298140915524447191126) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 765686706262540296) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 8560118005998136262698) (lf 3522841) (lf 3522841))) (node (node (lf 51131384569877) (lf 117655797940248) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 1004410478975811604) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 765688905285795852) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162443) (lf 8560235107285029503032) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1006706695) (lf 89620667195420) (lf 1099005866520936530) (lf 1006706695)) (node (lf 819750800901554310) (lf 123157516910646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089990970954113170) (lf 1004410480989077554) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66527500640313) (lf 972858889278554132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239499) (lf 963875884313002048) (lf 3154239499) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 8265105214304626065460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 122609640030288) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 115454224498724) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 9298167898639304491024) (lf 5838921751) (lf 5838921751)) (node (lf 33539064422427) (lf 1004384089891045384) (lf 33539064422427) (lf 33539064422427)) (node (lf 15638241477) (lf 6789203534629336137736) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 134151827750954) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489035404) (lf 6641611578635998052380) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613961) (lf 122606955348004) (lf 1613961) (lf 1613961)) (node (lf 7584211051) (lf 6789203536828359393292) (lf 7584211051) (lf 7584211051)) (node (lf 3490133) (lf 134153572483132) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1188963496369373188) (lf 10469531676) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15772115115) (lf 131954281152576) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215151126) (lf 972882535221231672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 1098999265290321940) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361882121) (lf 927820693310210064) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 8855301948771138011194) (lf 134702591025301) (lf 134702591025301)) (node (lf 778331) (lf 134154513014866) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 7231889380094826070054) (lf 17248952513) (lf 17248952513))) (node (node (lf 84626873552489231146975240) (lf 12482723864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026805) (lf 134149546172424) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781927) (lf 882780298319200264) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 909824986633027634) (lf 3522863) (lf 3522863))) (node (node (lf 1269911) (lf 837755300651417628) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 122609640030244) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946281) (lf 134149814321164) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440993) (lf 1062968266563715132) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1098999268511547460) (lf 1138821)) (node (lf 6510092321) (lf 9298239962830412316700) (lf 6510092321) (lf 6510092321)) (node (lf 129757137633420) (lf 1004418176765280294) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577880243) (lf 81367887282196) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 14362001443) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 138553498501216) (lf 96218744414351) (lf 96218744414351)) (node (lf 15034163414) (lf 1004413780731969604) (lf 15034163414) (lf 15034163414)) (node (lf 139104664527069) (lf 909828284765110308) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161191059) (lf 123154966773776) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 9298122896727891165262) (lf 135801968418967) (lf 135801968418967)) (node (lf 1153045214564909216) (lf 5460866824533992112136) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 990883183661285414) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 100063611633688) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 105013292859412) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 134149546049544) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 7969876246530466807864) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 990910671452045392) (lf 4630618117)) (node (lf 1315106070263537698) (lf 113261777895476) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1728595) (lf 909832139498405930) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7969795161945964691476) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 1008905283517022260) (lf 1155211) (lf 1155211)) (node (lf 92487031301390908245950482) (lf 7896071253637961613364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675162) (lf 134155385471044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 16375054372) (lf 2105583) (lf 2105583))) (node (node (lf 810733704834072708) (lf 8265006115321614434320) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023577) (lf 8855446081551400173658) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925283) (lf 909801896485879816) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 972870983906459690) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663781805736280084) (lf 95667980976156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1876165) (lf 1004418175557320724) (lf 1876165) (lf 1876165)) (node (lf 1639378441600868458) (lf 882782497342259212) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359055) (lf 8560262128882793775160) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 105565599039546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241804357) (lf 990896933328093234) (lf 6241804357) (lf 6241804357)) (node (lf 13872496543862660726840) (lf 882786896194338836) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9731956871) (lf 1135012670153392192) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 8855446060660679245876) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103322218715) (lf 122610042732624) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 129749620490276) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642887) (lf 810733698323546136) (lf 14429642887) (lf 14429642887)) (node (lf 67623924883483) (lf 1004400582565707784) (lf 67623924883483) (lf 67623924883483)) (node (lf 1099008067021611204) (lf 8117369107938839773192) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227943) (lf 828760193340211250) (lf 3227943) (lf 3227943))) (node (node (lf 221207) (lf 7600869292068403839004) (lf 221207) (lf 221207)) (node (lf 15638143173) (lf 122607894986788) (lf 15638143173) (lf 15638143173)) (node (lf 7449731119) (lf 828739301277106188) (lf 7449731119) (lf 7449731119)) (node (lf 3490135) (lf 990902974870536252) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9731907717) (lf 981874339434151964) (lf 9731907717) (lf 9731907717)) (node (lf 1941675) (lf 119860592590926) (lf 1941675) (lf 1941675)) (node (lf 14564384919) (lf 107764957872188) (lf 14564384919) (lf 14564384919)) (node (lf 16846119099) (lf 91263491948580) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035389081661512728584) (lf 85771570872336) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134152768102548) (lf 9298239979323086733370) (lf 134152768102548) (lf 134152768102548)) (node (lf 1827035) (lf 1004423677678944344) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 1098976176753754150) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107210760) (lf 14630469656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570860085) (lf 122604942032908) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 990866690986704904) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326259) (lf 1062947375842721842) (lf 3326259) (lf 3326259))) (node (node (lf 1237135) (lf 8855301932278463594524) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 122610311200804) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242064) (lf 8560172032700990390284) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3539297) (lf 1062977062656868412) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 945866977925791818) (lf 1204359)) (node (lf 15100813457) (lf 102266258800686) (lf 15100813457) (lf 15100813457)) (node (lf 16040714443) (lf 1044940128051331110) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 972858889278357524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (node (lf 1974447) (lf 7084360467899201519662) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961290) (lf 122608700489796) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054703836) (lf 990893079265738788) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161240211) (lf 6862999522521609830416) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9298140911126400680014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 801734196187250730) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 105561169854488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 1004396185324437524) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726059) (lf 8707836055084459556872) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 909828285167910968) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 1044956066809086032) (lf 9463472261)) (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 1004423674591936554) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 7453313349478921994260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 1080963977066709046) (lf 1187981) (lf 1187981)) (node (lf 133602945179827) (lf 864790092555223092) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510321755) (lf 1004418179181199434) (lf 6510321755) (lf 6510321755)) (node (lf 2056431) (lf 972885277557686308) (lf 2056431) (lf 2056431))) (node (node (lf 810733704834072708) (lf 927820696129224720) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 1080987063925211232) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315726437) (lf 134149545689096) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 882798990822244394) (lf 3440927) (lf 3440927))) (node (node (lf 88521223348365) (lf 105563585773596) (lf 88521223348365) (lf 88521223348365)) (node (lf 1892559) (lf 1062954525352886292) (lf 1892559) (lf 1892559)) (node (lf 1941739) (lf 1044912086343516172) (lf 1941739) (lf 1941739)) (node (lf 3539279) (lf 8707908139066776682552) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1171591) (lf 1080953530431176720) (lf 1171591) (lf 1171591)) (node (lf 10994520702000933650442) (lf 123157785346106) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241853461) (lf 134153237839922) (lf 6241853461) (lf 6241853461)) (node (lf 8389615707) (lf 972858889278717972) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222791) (lf 123156242038880) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286629) (lf 8855274924974350483510) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053766813) (lf 129749620613200) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 134154512121892) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759301653) (lf 927827290380009496) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 882810539452432392) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986798631) (lf 7453313342881852227592) (lf 7986798631) (lf 7986798631)) (node (lf 3195179) (lf 97861904072754) (lf 3195179) (lf 3195179))) (node (node (lf 188431) (lf 8855247889082935050268) (lf 188431) (lf 188431)) (node (lf 127557845942408) (lf 122608700391460) (lf 127557845942408) (lf 127557845942408)) (node (lf 16175194287) (lf 8117396131735627300876) (lf 16175194287) (lf 16175194287)) (node (lf 3391835) (lf 120952453726268) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1812045835) (lf 11678277678) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 138552290541646) (lf 1433647) (lf 1433647)) (node (lf 6510288983) (lf 115461539381308) (lf 6510288983) (lf 6510288983)) (node (lf 70926889492541) (lf 909820588183601188) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 720655664502898824) (lf 7600761199080276983824) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 30239992635415) (lf 8855365002464456196160) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555800657) (lf 134154915668056) (lf 53332555800657) (lf 53332555800657)) (node (lf 3285391) (lf 7969822193439333613606) (lf 3285391) (lf 3285391))) (node (node (lf 1946378251) (lf 16912449560) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311901) (lf 1004400582834143244) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621361844068098150) (lf 882780299124572168) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473719) (lf 1099005864373452850) (lf 3473719) (lf 3473719))) (node (node (lf 1826959) (lf 8043708243428550230044) (lf 1826959) (lf 1826959)) (node (lf 13624713357) (lf 16376127524) (lf 13624713357) (lf 13624713357)) (node (lf 16175177961) (lf 972854491232206860) (lf 16175177961) (lf 16175177961)) (node (lf 3342691) (lf 7748542345840383574084) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p29093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df6413877ca29b099c1b2514b832207128a4c0650ae20f228a3c0df01b6009a8a2c4ed0dca14128a0c6e5091a1334094912f219645028a1c371099a44728a0c20906e244fe0c081b6a27b066c06a8200a2771b74278913708721f743ef8841106a1fac3e990f503a211ba89cc6dd09161334897820b0fee06dc39dc7a30e75447610b911ca26f0624332843909453b0633683669c33387475e8e1908b23b02284c4ed0a1144d6247848b090226b2899c5db0bb214ea898c7ef104b209c412512f89da082c2668504a25b44b44b8832d12d944b619b832f148d44ae2b38586a2530164893c04100f1449672d901508aa4042891ce6f202e116c826512186e2298a88fc61d223d446688c897c9e3b063c05a81c49e231b9c2e186989c5738ac78e845b1e21447e090844a9bd337a46d3845b1bc9447627686e50a0a42f41d144a1830610e4250511b8b5214ea1b4c39706d11d9e3ca8766a23329c41958a529673419459c84391665445e08b844ca22b010409c9113803e01e2887d10f17ed444627c84f5092d443e5f7845117e5443627b84f9088d15be2b7856b0d9d0ade11682b69dbb045c2254e218cda0da270ecedd1c3a115c7104edd88c6116c76e50b58dce42d21d5c6eb07552016402870f8fd21c3a885c22f0ace0942884c0cb0515157e2af860706021c1e29282470e0e1ffa1b5c39706d5441e1cb866d06d544160c881ca957f1b4c34347618ec225e2555c5e70bc614ea4c0c22b0102099228bc6ed0a2d0c961928981131e2aa419b8aaa931f0cac1978abe93030c944c78981065a260a881c6d50d0d1ece1d785970f6643fa880c3970c1e184c1b350ff8456022413247ab8fd21eaa393c7e90e4d43f630085fd0d9d43ee29785310cf1265e2b88996a1f304bc0db50f78d861afc35e824b064207dc14c424d8d861afc1268298a1eb122c282442589ea036421250f3872a1bc411083aa8ff71bc428a4761853625a415188e7054a25ec1ca886510c213b43708215085a1c842838761032206744aa84c312ed1d8627682a311ce0854152897b085a1b844308865072a0a6c4b487210a0e1d8425e836b04ea09dc3b4897f099e255410d81ca8ed31bac34e47618cda19dc4bf84c112ed1c8621682150dc213b42e9839301960d2c3f587f11082206439e8769107e1c8440b90f1051603d407b85f70bf209642ae8053010200ac2c8853f04ca1d943b087e9103e1c043fd875700261494123814d0c76078c358817b0cba0daa878c5d30726032c14450ef8db20e82876c4ed0dc210b428350eb875a15141da50e98102424a873c5470b2208ac040823d04c61d743a350e589f613e41e450e18de24382871c08904c51dc64168770a1c313d41108516a1bf036407f501d9d8e151c80e50dd8242113a183c391060d436e38587a6a1770e3485d50d980620ed286bc05f01c60f22129c22f00ca0a5412950d58612265a869c79721a321043b450cf83d607f407f50cd89da141c0da90cb8fda1cd641a87348ccf19a4333853aa19316842f550c7845e094a4cbc22f132d43161ca83aaa18715342c350c183061292350c4fb01c61a8285fc4ed042e42ec28390bd8f3e1fce3fa87f2a177085c1d250b98cca06241ac50b7872e19d485ac5d90d9d073e306862a839b07340f281cea147149485185b88477150c11d50b3832a009a858c239215f01b4856c7490e1720bc38550ab8af6147c2da50a98b6e429e84a874aa14b1f444208728a12700ac07780a8901b424c7dd46fd8f5217cc37e880d0b69428e404882d0ff108de1138236847b089c01a823ca14317cc84fc58f0b69427608a8026a13716442da5099876a16e484bc7a9212b207c4065093a1263a742aa8f97007a14f411c47038f561c0c3a78238a1271d3c38187ab1d3a15547cb803d075a14f41da50918c92056418e508f8e8e08e2846c22704791ebe3d7882d0f49422e0e18138a11319240ac847aa10f082c0f185050e7a21043f550858e9a1c964098724a10706b405750818e5a1fd441441418cd612da09dc141003204ea2ddc4f50a2d16de2dd851b0b6d41fe2c785b8a0fb147c2bd47878226044410047538afa1e1c3a946a18bd2109234fc69f0d661a82831c23305da418a3adc4fb08491c1e383875a900720b43d747c9822a04f23c3c82d10011d76416875c800f001c001859104c51dd638387868df31be440146ff8dfe1dd23d8c7b1103e1f223d9c3e70f661d923aac82f0ea941ee08a813e8f671c0c3d950798eaa20bc3af50778db6195283ac82d0ea541ce3b99071903e1d82837c117027d41b63f8906b90321c820abc15302ae009a834c15502a2009a833c66b032612da4cbc06504a9265627b83eb084918be3c4884110610e8e1c683a28c5318bc2958628864b0c944cb8335065226524cbc32515ca0c9c4cf432586660c941988996a0cb12344d7c48b08fe26ba831c1150c260b2a830c1e703de072a82fc1e903e2072a82ec4571f6508e61138238a0b7416c82f905c9b47368c83082d305be3a32830cf5f05aa3aaa82fceb705aa3d9282dd05b05a60b7c748505d9f22416e75282d91eb541667c685f31f1d368e7ab8e9905b23e1259ccb39091612045944b39967211fc5964d25808a04fa68bd0591a2e00ac0178da29a2f416469280351a2d416601680330072346282bc2170741) (ReplayFast.packedGroup 6 0x141290bc3eb0d661adc25c921583e21d6a39bc0f70e6e06da909c73b0371465e0c08661232e06e2908c72b0e61483e39d8686a41b06141ac520b806e1e8c904c0a9240f1c6c3d6520584ca014c3808764a4071be43d352018d861a728ffc48d228946de10e91b6a20b031c88251fd808204f28fdc67504de0daa02ac05500f144268848504a30719ac8c151d38416123409491d3225d47e602091f78f0e04f28fac19309b2072a236c14b087211b28f9c5290a6a18aa8f8c54d0c5547be2708514a3db04a40da51eb8fbe1fb28f4c21d09c646da8f3c3a30372479639c879ea3c7033407a51e18f661292272c6e909c946e60c091b8a3bf06340c78026a3730de48dc51dd8326072a8edc6111db94766835873ea3af08fc18f51d58fbe1ee28e9d15302f1474635a86bd0d39473e38d8810a39b031c2e5910503961a740c7866904e609f28e5c6410d9d472630b86ce8baf175c14451c78afa471637c8748a3871e7c3f98508a383169c13951bf8cd6135c34e518b86fe462a8dec0cb01e946ee26786d70a0d46e6330835aa36f1bb428a51b58db20e8c34491b390261e628d8c66b235f064c8c15167842e459a8b0d1610bed4466370911921d946b61f0841aa3571ba42709162a3531d443d651a7a0d20c7a8d2c6770975468e0948172817302e40588026a34318fc0a78470a33f1fb48cec8130d0d466e2169166a3331f7439951978d121cee39d883ca32b06e439b80f4a3270624252519180b2431a8c7c5df0c0546362b390c6a3171b641d151898ba2106a8c3c1f101fd46160c184c90cbe12928c1c3eb097146062a3917fa2b645f685385b8a2d7082c8b5517b87de02728bcc3eb0d4145de10e84e30a2945d61f5819d0cee12e28b9c129036d45c6104916f8dc60e8a8afc7230f3d1396272915ea2db1b941d1516ba1da432c0dc51698fe61db28b3c6e5074642f428351658b9602fc20b481d8f4220728b1c21f0a29458640d8508a2bf087428a472d8e5a1e7a8a6c1830cbe44f621c84a2a277141c40dc7f310351cde8358736a26f197c25151198d12442640987eca1eb43b4877d06d01ed071e05e81c6a1c708742dd47678ece1d0a86cc41708220fac27440578e0a1faa02ac05500ae0802866c54b0b0d43060f187fca17f177430150b5819a03da858c78d0fed4266090861d05991c861cb8720876b14fc1da508789da421a841c3ad2131415e31b913a967344d459c455f8452157a425c20b2199212601790b0894313bc25048478dba43d2422c0332105210e1c690be90830e5c8a6483589ee44f2419c4ef226d20be33490b48f6702243d9482d87264422413d12d22311fee27a87fa903f0e348774819875a43623fac59721c51fa627790c08477089c11d42b3845a0aca11ac22704690e961c683a485130e4c144426184560982132c22b04c9098e11582628a0f13b428342478452091a122c22904890a2e1c9828a87cf0ebc1f3430587220c12143c393050d097e115825e857308b415c42b5845a0ad23f1c38d20ad0e861c683a0873f0e341cf47a3875a0ed221fc3b1087d129627784a4883713cc20d449f89de127a39ec7a30e791e863d187a08f1b1e8c3c647818f461e023b7c7a30edd1cbe3d1872e83c71fd40f147cf8fea1f3a39cc7f50e711ef63fa87bc8f2b1fd43f147238fea1c8a396c7f50e59004e3ca80128ea31e543a8471b8f2a1c6a388c7950e211dde3ca87768e031fa438047db8fd21f6a3e2c7e90f891c663f48718902f206440b47bb90321eea3b5c8190ed51f3641387cc8ef3209c3bc47d5904e1f52409c83510651f7e41a87de8f9720d43e5478b906a1e2a3a2c8410e891c1642087048fbb21043ee47d190821f423dbc8410f6d1e2642087888ef721043bd418b9026062a3c9c8130f251e1640987848f87207c3e14791903e1e4238bc81f0e2d1e0e41787828a4b20b429246f5905a1bd2358c8470d6120fe42586b08fff210c35847fd90921ac23fcc8450d611d1641f86b08a4b1fe429247438ffe14923a0c7fd0a49078e3a181e28e7f1d040f1473d8e8a078a398c73f03c51c1639e81e283171cc40c540138e0a004a380c70100251bee37d80128def1bdc00946f58dea004a8aec6610d0d0d761c7835c86b30e3c1ac435b871e0d6a251c4ef094511ae278846a88df13c4237446d89e211b2238c4f108e11076279841c87cb0ebc1f243e9875e0fa21f1c3af07c5141627685048a0313b4280450389da140a8a2c21722893b061cb8ec0828313dc0a0451789ea145a1d5c3950755446e118911a9c430e5c71050d58ae24352876c21521d942ee37290baa1ff165c87f424d81be093286ec61d21b9456e2a3823ca1730e3c85c506789be419a14cc39b053112ce27b84b286370e6418d431f87320c7a190c39906410db61cb836c86cf0e5c1b34365872e0d9212ac22f04a90946117825084af08bc12b42c784660b1a165c2330595093e117824e88f713e423d431987320c6218ec39906390b3e11982ce859308cc16442cd84660b32139c23104e5144e27a8512a2b317744ca44bb89ee12ea25bc4f7096d12d627b84b4897313dc25c451189ea1442287c4f50a1d145627a8514a11313e48445091873242428abc041222604da8aac17322a71fbc395c8270e5545462f98e9884a715c4129514f8a62189a3ebc7f50fad)) (q (ReplayFast.packedGroup 6 0x2f4433d8bd905e60d3456f8bcd17da2f9c305810f10121dc415b4773995209ec5e8898f05f62ffc5fd8adf17da182c0878457056e2fd43b981c3212a2fe45ec89e3069a32b65e68d0715c714a429a862493c70e5c1cc839515ba2b8c1bf89e297f30e5c1cc867b17b22f9c5e6834d13252f9e2a28d070b1216e256fcbfb0d861aec0f981170c22113456f8bf50972307c5e6869d072e0e645ec8681069a2b8a56fc611022e11345fd83970d9a1aec1cc8bd909b62f9c31285290a9a341c5fc8603179a17cc1a68ade99532f444c782fb06460e5c1cc8b9708b62fb45ff861117b20bc4553862b069a14a45d2cd0717991c7e939871f17ba2fb46548bff05da2e92654c39707320b243098bfe98db41d41224ba588b62e5a38fd27305561c7c29e85490a8e32849328cb3195e0bb43098bad08b24ab46544b9186fe295a38fcc0d0e3e2e445d2927324ea116c6364ba5974a2f0c1cb83990c260bac164471f97221c7c1558cad170a2eb496a827b195e31dc01c927319420aac84687470e9e1d2c3ae8727212a499465982eb18ce33bc0d78ca90806324c845928b84ea30ca845c5910b720de487f4cef821204c422a8169194a0f745af4b918732418c659839920c62e441cc811520c649cc6774d07872e0e6c94f4cef808a33bc22b908b1a0d1c7e1cb83990e3e00f496b928b24314b5e38f803d072e0e6496b8bc30c260b24945c2d125154b5e38f92d7007a4a2e945823aa5af1c7c939839707320b44164861308b633ba38fc2ab0e3e4b5616892648e3f08dc5c2839b072a1d2437c871f16be4b542f680fb05514b564c792d38aba15ea38fcb850e3e09ec65752d1872e0e6c2cf929e8e3f263c2ae874720ea014c1228247005e0aac38f52cf87360e54154471f8e921be43a7870f00da01bc2bd857d019608340a4832f0be618e407a83070efa1c7a966d0a70b694b2e03688050af54b26327857ca58f02fc15452c587360e54867860305514b0e3b2871924c14b061cd92bf872a433c15450ada15a492a95ec61108954a76340929ca57702040418c33183e324a5a9c77d0e61263e5a9898ea52f4a5c40352b9821e1bd295bc34705e14ad608a82cea567052c08f92b1a10205ca957c551255b1a5c31252ab87320e54413834717a94aa601c8169248d4a9e1cc8395064a0d0c63352a5a4b22f52951c2d317b14a8600f813ca4cb0e5c1cc8cb324ca313294fc08f04e54a6e04080a8a5271be42bd47038e061e8a610c7510471307e1cb839b183716a404d8272982b47142bd4c118b221492606c399072a209a605c59707cd30162a191c704752f26856823891d723ac19688ec96f31c043a74b5387320e6c2b88250931f4a4c6068bc9131e00bc1e78b52931f4a4c6068c1518363014610840907fa2de46088083131e1d3c38c80ad0362302a4c7d293181a2f244c782d107360e548468543183e17fc15483db219d30169498c0d1792263c1688c0516f20ffc608929b253b151c84690a720fd4a6e60a929b183530166028bc90a8e305460d898f05a2456c3a590950b724a6e3408c0aa53316d440892978ea208da60acc151792263c1689293181a10141fd8407184230445bc8547180a00d48ad8083252b1d1c3a7874b10061c6484a83e7015210ac2da52939792263c948c2d1251f152401e928da11a4a2e3a792898f561e8a943d1e5036d4a160b6806ea507020c940c74f0e3202b293fc5f30b6949f6044859707d149ee04180aca4f3071420381c8a4ef1844312527587320e541a35273872e0e6492fc1210c3a0b3a602c59124be3012938d0950b6549be9358234a4db000c002826520e60ae2935c74f24d31c640545267a2b61d2c84a85470b69499630982c895670dc45595263a39e02b2930c0810159497e1cb839b0b12163c139809b1821497633d862ca4af0d3492ac5911301309638b874a980f070c6924aad8c221a5c31649d393aa274c1b989e093a3045c09e498f931e3094603498f97920e641ca9255131e302c1cc839515520e5c55386c30d760d341b98371180a2ab44e8827709ce1a724c7c399072a0d044c74c098ea242324c7d257072a263c604525b8c22445a4c7c98f12d549661cc83950681495e6128c0707320e545e4925585aa0d046044c25872e0e6416486131849494e02c824ea4a3174c2fb5233891248ca927c38f0cc21d128e4c61b239149363308688a49700e411a441b842a033420d8508a49302f410c81caa48f01bc856908ca48b05cc39487d108e1490e0ce8677096d467e36b919ea483035406b8026a3df1ba48f7515fa2be0e9291fc1810cc20d6291ec4e124791fee11087faa47b1ba491dc5cb0d3948e63238320a46f1b5c2608506a46b087c2dd51e3842a10a48f15233829618dc23752318ea21d0a8cbc379232d047e31b86548237047c08d8200a45f197c2629102a45b06441b5495183260fc425c494d8996123488e493f927e2cfc4a88429164924fe49f842d08562c8249fc94d084e24fa8bdc0dd22f548ae168921920b548a6024813c8f171e2c3cc516d842e45b28c9c665232546c626d91b0a44f064471052258c2618aa911d06d01e947668ec80f480af13b4243814b00ae14220b7c7310e5605ba313c5510c4d48860298246a43f049c10281b6a43b054418c441b8836486e3dd87f0a4330454163519fa33e) (ReplayFast.packedGroup 6 0x42f48a2443da40e1e8a053cbb108fe2ce44a480a7175e10f42028bc0887b13ec27c914917360f3c5a7805300562fec5db822901060ebc667853f0b1e10f44008b91176910f637a843d0a49029e23f8bb1129213ec27c9149173608a404183af1672333c2a080370f461eac0538bc10b1e1d04302910d08762eda053c0370a821e8c3d386f90f5a1c6c27d84f9199e13d427b857d0af6323427481a1014e2ed4216842b01de2c4c5a7848107a62eea4a4c1ed03ea027c0e28ce9175e0f3c5a7809f16721b2c0ff86b903da13dc2028bb501fe2f0430180ef0be62522674cb390106150401b87a30f4a200c1f4858f178213d427b84e9191b1a5c5e3447f88fe32345e34ccf89f213ec2ae91491735323623f8c8d199e0f2c5fa8d0308a233ca609c4f909f615746094ccf88fe2fd46798c8d08fe115c65b4c13a292304a65fc4f909f615748a48c0e995b0a341274c1989f213ec8a48c18984f13e427d9149184d32a608a82cc991b11fc6854b6989f213ec2ae8943a292307223fc09f08fe103a480c09f081d11fe5f683cb191a2404673847f079e336c04f81ff09ea13e40f684f701fe2dac07789470872250a23fccdb19ee027c0ff84f903da11fc1e780ff16d603bc489490197da2da46678083013e07fc27c81ed09f645241e78c1701fe2d9c029802b01de01b4480870d098e1c5c0534b698936114466b8ca901de0f3c5b44ca9813e07fc0f68901079e03fa480c4f509ee24042668946991b32fc66184511989095e1468256920307b40fa84f703962402644c1b1175532162a1823c98ff0d3487f4c5f8c26045417682cc98b7194462bc8250ff131460a58211090e1b5c8aa850498931b748434c4180b6439261ec4f709f630e604d85a907f130de33d84e897f713dc88684f9089214c400f90e49673343c5fd84f509f213dc24b8b3919f11a168d98684985f13e427b90dc9853184c31645d781a6175a5ffc81b0a0d2fee5f68ce897f31b8421690ed1037206c2fc4acf89122b3a5fac4f909ee2f9a5f6c61122192f9e08b844896f745245bd4be18cee06741b5499986fe0de44cc4bd989da132c4238bd1a26219525e6d2030af52f0e0f29186977f020c2c79294974b1b143014ba1810602a21f3c0830b1e0f9a5cec66d0d312e5e2ae9220972317cc2bd4b838d7a1ad45bec6230d312dd61e4805b07bd2d1e01a802f1a3d2a96136819906c91bfe08782d905720ed4846451d8dfe147411b87470eba1dc455246ff856a49b437f874d04691d8e01c834d020e09943b1875d0dfe1d1c15c851d21192b9e176922495cb152401e823895c30bbc92c4aad8c22129c88b4aa5856a0acc291800f04c9264e37285068ee7152401e908c8c0f1b7c1d0878f0ca90ed63b88746875b08248f3418b83461c7c0c58c7717060eb413a8c2e875b2ea4646845b18fe18443038c89007a152462482dd211a1d2c84a874f0f560eb42c885b90cf618942a683b5190d181e5d4860708b6118c63f8c85155a3232313c6970c4d181e1cc8395256d062e0d1871f03162e145be81a9807a152416c928c8317068c38f899303161c7c62682d9072e09d43b98c3283172eb401c8c4d05b22d24178827b195e151c84687470e9e1d343a5875d0ee21c9c84a928b0f260c8c083898f07160d342c881a905720acc13082650cfe19f430382ff05060a0404387fd154a078c102818a8b6705ac03741a9820e263c1c5834d0b22098413282b9070a0e2415985b305060a0404386070c121b8c0d482ff2181264e948899295bf003c15c418b869a1e4c1c1820f0db20e943cf879703c61d1408680870cbe062a552c2d1072e0e545c881309543152401e87a29327264c5d08c5f08b6118c62b82e50a9200f4846874b212a2a84314867b0d2e316c551c5910b712a8662f8c510c2230a45708d0718b61624294862d0cf616e24c9c2d913262a8422d846315c2152401e8adf154a42343a5909515452b869688c45187230f4556c55115592a966888ceb188218445528d069547163c5514adf95be307c68391f319912b7e61e8403186d2a96294862a954716e433d82750c523112550c549007a2e749688d07177e16242948535211a1d2c84a85b924ba2f0a4c9c2d9072e1dca3c7c7a110551dce1a68a3283471c7c5ee8b750ee64a945ea81a3172e0bbc5ff41a385a22f645e881eb03e6049417a81a3034207243c7867b195a264c5fd854500760d342018be10ecb43fc94487648e870ae43bb874293271544312861108b62fb23c7c10713262fec96885510d2e2f34312834d0c0a0e2415c87710f1d264e4c985890b222e924c9c5450076420a0d1c03b17b2116c2308bed0c22068c5e692d11a0e2fec2c485290a8a189433d908283470e5c1a689bd069a263c1cb839907360e5409481a90346264c5508aa3154a0c0456ec6df154f195441587a10749264e5a3898f072e0e641408993131e0e2c17f81e30f3e0e5c1ca8a5714c6279636f83a48ee72dd43b98bd1131e0bec191839707320e545ec8aa705e227945f68ae115ca115c1b88bf50386279a553c2d3131e0bec1cb8399154e0d3413a8bcc93cb2f645e8839707320bc41798ae115be0d349688bcc8ee72f44951827b17a2263c17d8323072e0e641ca8ca90ee60cdc1928add17ce2b9c5ff8adf17da2f6422b837917ea070c4f24be797f6))) (q (q (ReplayFast.packedGroup 6 0x443e10991bca21b08548cd50e5898e4532250c4c70941211e2768846968f00f45a3508f86f248fa845c66d2479254626e8950a0cf08248c54e37843a47d268fc20b2375344626d918291af13748d747f584561fd23f1c6e50fc5233627b906690fb235c68888cd06e221f2688c37306fe21c246bc8c111ae0de44394d0f8a822062683c539078a009a67cc4bf23fd33be2b085630d9d33b630982eb0c5533ae267911897b3122c5ec43078c720c1a674c26717c11076283921b0839333e0c984b6998f08742884cbf8cde064c22084dd096d32ee2d083f8996316642a5853a995b13742264c9f80be080264bcc971c6e0b6470f4c9785ca0b6c7474c8d8432035c1004c8ba3920b32644c4fb01b2080263ec20f02e531e611785710ccd31d61048213041e2392608c48518212cce27684f11665317624684cd1cd5312e625812f0252260a625c95d025a2752623c36f06e227724d9d065136641942418b329887178429d4c3589aa0fac90b851503ca07a425c86bf0eb530c6065842d244643b2421c6e51085309e066842b0ba21072611c6130c49308633682bb06d207bc18c4c1d843202f486f49458436431249ec93d084e251260cc20b036d304636e811e981f1fdc3d090ba97df047c5f5c7d110412f3e171908c96f700fc5f749af935e13e427d91490ae6203c5fa8bcf014e2dec6088c0f08a62faa608c407183a0f2c2288c18935f26bc5f54b55805e25224d7cc1116aa05ac27a84f9135e25e260bcc152119304627d84f922920f3c60783d3183215cc6088461101d304627d84f922920f3c60783d318322fd42298bce95cf15545734bef80b22ed25b4c55d16d22fae8888c1897bf070c09d4b698aba309c5f68b69179e114c65f4b698aba15cc5f68bcf08aa11440538b69080e2dea5e7c4f909f6452460b4b5589f213ec8a48b5496f713e427d8b7a97930ba43e44bc1979201ba5ddd0750e112ede08a804502792ed607d8078975f2ebc16a82df18952ebe63282d9188d2dce0299246959f2dcc567898a96e712142488986901f029c59c8b731732203c5d78bc097630c241644baf8a8610245d78b9f807a1c0a407cbc7101e163c2c88bb1187a2e7a407c80f0b5a2e640538b7316721b2c35c84f509ee2edc5d78407177a0ffc5d8849b0c062ed42f98b3709fe0f2c5dd4bb78a8600f45da86fd8dfa1e8a59ec22b0a7e30423a1c1730e5a0e8239bcb3d142d04de087860b0e85029e59c84f709f6029c61e81370e6e10042ce83fd07f201ec6108bb7187e30d46218c310f5a1c6c5b04bb7976e13dc27d859d07f2007400b83fd16722f7c62187ad0e364a6c073807916a12ede1fe8401013e2ce40ff84f503da07d427d806701fe2edc38d87ad188632ac64f80ef18f2072c0d8890311fe17142138904976f13dc27d859d07f201ec200929b01de336c63e8b61836202b239bc737026e2e62407cbed176d1cde6118137014e2ce439b8bf5221e2ce461e8bcf0e6e2fdc5f78bdf0b2214fc5f5927f101e1c648748b6097df2fd422b8bee8e6f30f45e783fb0e6e2f7a61bc36b18bd1cde01b853f0f46164404080370e6d308e09b8bfc9827014c4244b3d967a130c5a04137814e30f409b8bfb813e09f25f1c2d1027504de01a8b390a8604dc3d687a317c504de27b80a709f616741fc802300f6005c200803516721c6c3a880ad190a0b440d0813719122ef25f1c4f7014e13ec2ce83f9004601ec00b83fd08022ce45d78cab17c61c643a78c8505a204f25f1c035015a06c463c4b6d982a08e25b0c3d916a120063b882b48e6f13d427b8c3688ff081c39b40a788fe029c4008b6d17c6163c0418bfb167214fc5fa809f0d961ae46118c1318ba19ec2dc880f0e322e845f58603082203bc1e78b6098bb11fc053880116da2ce429f8bfb17c6020c2c78c23182613d427b84e9034202b438d881121422faa611c4f509ee1d3c3a587191845313e02091130279304e5b68b390a7e2fec11c4be397f62ce45b6853f17c608e459c87490df2304c29f8b91197530de3d687a90e36308e84a80ad0b722d9e0d08c3696cb1574029824496c314fc27a84f916c22d9c5b280830b1e17cc8508809101e200c38c83e707d22e84214843916612fee01a802b006e2f7c1e78b5096db2db401a8bfc96db2ce45b687ad0ea225245fe4b6d989e2db46638bfb16722ff42a1908f1846020c1d782270a861bd4080813d00921e8c6584c4f998e01045fd92a116720104041807901ce02a438d87ad079e32c4621c5410f452fee04183af17ea33b459c82d117f60ba45fe8c5d044e00d4642810f0e8e1d3c37a8719009a308c5b6804100f2039c0544c2389f213ec029914918452fee1688bf519da2ce40fd86c718ea34541768c8b17fa0c7462e82270a8600d4642810f0c161bfc3a386f5069a1dc40268c43056e0bec6568c22900311fc0538405167220046108bfb0a822f7a610c03717bd2fee23f80a710022fec3d6871b180613d427b869709d20684056808317c52fee40084050f462f7a400c801080a2ce427a84f70a8600d45fd869709d2068461087ad0f46325c6278c7901060b640568c251909308601a854318412fee01a8b390a8610143818cb69003101459c88011806150c01a8bfb0e9e1eac3d18cb697f700d44a4c5430471200630982ed0c4d1d0610b86e5074a) (ReplayFast.packedGroup 6 0x4dbe22d8edea6db0c7c413536b833a38829b4ca6106e227229b3c025046604e417a53658d7e1adc34c81790c4244ca982c37126094d8e53689c706e2297a9b0c8a1112621b48a1888e97ff1b845ff50af80a642ba9afc0530a8e42be01790af2119432620f90c8a1b7206401890da925f1874497526f810249ba9aec54919114d6e2a2901ca35335ec7fb8eb51f9a00c468791a904754c8e311855692c3258499153598d7e1adc34e53578dc2206a982c18107592596197930492b325644b2499f841e0cdc9a8499d933e123c4ce5323a64e4c8a8b9c6df22e60e92365c6cd0d964d5608d844892b30cdc4ac4c198306130c60c53538a8632229a8c6e307492e7e2a48b9e933b122c4ce534f8dc617da9a6c11502714586370916098bb04a462e51ed840a47b2936c2170dca142485e916ca337102c07f50b1a65e187a614c01b004a08cc99f4c1183ce07dc07f446b8c6e11aa4b0d327041e08244b04af595ea0dcc1bf89ea95eb2bd41b88a1493cf02fc20846898cc20604344473b8cbe060c26484a28d131cec344496593ce0cac4b24af99a3e42c48dc49ef95f20dcc1bf89ee95f328641b88af89277154461448fb8ad249b23c6c6dd090a466c608478191f624ea183c38f0c720ca4156883f0f021e3418381d706b14d2e2708416a2e71e3c32b4aef86fa2bba499c6bf0d6e139c91d48fd89a245ca47dc8fb11fa0de44995349878614ea9a3c62105e927ee1ba837713f523ee1b9837f11f54d162a08b9ea6870b947335341841e081447e4f539c763d4c16e8e92a67f04e4178533d842e1422992c5cb0ed12bbe1bb8aeea63b171c29d493990261a0a498c6bf264a170c0bc9132925f048422648f585764c741b448eb91ea23ac19b832f125d23d649c88f5065624c299dc1e50a294ce635f86b70d314cde15f861ea66b04cc0e2495992ba0cb44ac5109899e4422999c2bb154909b6136809c87431b7c1d04b0b93ea2bb41bc8b0aa6633de416c8ed8a65f045c09c430582920c12996c56907914cae1de8496960f1b7436f8b06a65300bc857823495d718dc31c8aeaa64f085c105821112b92c362d1827293ef2c344fb837915dd4c963108f1093e30dbc1bd837d13e14c8e4ce820513e90236046808b04014c864b0812f13154c7e15d8e21263b07bc18e531b82b24b9c1905319804604e298ac32f26294c2e19b93188e534c2c3945319891e4c1a96dc6dd25b54bae0a58637091e0cd497553158da64c5298bc48f25d54c56102848f02524c1289cc12922714bd626692f4a6271b140ac8aab045e08cc1905311822a301a987c4410c3d4c36104837f103e1e3c8fa530b83061c12984c5310a6a17aa56bc20515ae0e82983c129041e0dfc268881f15af1e6c3cf872b0e722b5a982c1490c724ac2981c33114812b2618e831b02aa431a398cac90e614b5e26892d6a60305248aa4137845a04da87cc18106ea43e297fd1530a092f661088bd8a5fb04a495852fb83224be615d8368a5ef08bc119831aa5eb081428287ef0fda1cac39a8ad795ae05ca96dd2db0a094bce927866106f24bc64188686a5df13c4872865f0fff1f7c3ff45618ac2161a621c02f215e2d522f2c5e51885140e161836882e31334094850322a605c2976c4e322c51d0e198820f0e854bae09692b08e87049c1bd8742a5d3011409c52e78466187429d52e5857e0c72971d089068d455624682110252455489752e18792018c190465b8cca062425146578cb61a8c32b515d86e6457296fc0e504014b7626d84b8a5b71fbc3f68825102619543538abea5b3197c0c192d78d0e1cee39d81b6a2134424926482390461952958d2b10ca94b5615d9090a5a305641904221844247ba0a7c14f08dd4ade094812d13bd4ace108820d122d4ab636e8a98a5531b5c2658504a54b0aec17a52a383ca12da950c43908dd4a7e267837f0fc54a6615d8e20a52b0aec71081ef06414a460a483068def1c2c37b528d897212cc0cb844aa51718dc23848239026208a944c6e10a1149fe0a481728a031b84280527189ae12e2936c3bd0bd548469088172a10306740ca844c82ef05dc8408654a4cb056418f4c6d98da1d1a92ed2710e95001e40488110eba1d440038238a48f08241bf881ea47f1f7c3cc4c89806a322494d523d806a02ac644cc2504712df60ca8c8883a300e411c41798d7e1adc5be417582f207440ba4ad783ae06da564c77d060d24ae564892b08522b5a912c4bd082d244648c89112437109c48b4b0992f629bc1958a50936b426419049b1936226d42468b3e933f267c2468b08a40f019486350dba1b601ca8dec053237926c6247848b1361480e31c8bd897a3084424886390dba2f4428451ff904a19528fac6d30ca9479e31c81492181470e36e82110922142283cd079048902be10b80aea28b045416547e3a28a42f43f140af8dca470c3f140ab815e000c05551bd806201b486d8818a33744c42844c5798ae19623bdc77b23352eee5dd806ca37708640e251af979a1e8a8cdc8210ca904de1d88136a317151c94c46ff8c161bfa3b1c2db0ec5461e24492b280af084402b50838a8a420a5b0c08116c1460e01b87a2972314fc5c84bd98da62f6220dc4290835453617192a8a0af121482b4cb18ac232c24d9d135136530c610a8c30a23300d411c4bcf80722f3a850c53f2141)) (q (ReplayFast.packedGroup 6 0x1a0c302860f0c2220dc41888250f124fa450483eb080a102c25d91a503e22bcc8ac8379232e1a248478b31087e118422d8651197a15dc3d753e98c1e13bc27684f111ae2ca24d6c3bd09e213b49468b3509de2ca40a086ab03ba07544d685550a9a42fc59893e5897a0fac26e84111412027c5c3837915e6484e0ce91a5223e4f925c3d213220526b60a0928d077a13c42768b3509de2ca435581dd03aa1a94312861107d613748d28a0915e60de45c389aca51b13bc27684f1077a2ca40a084db09de13b42788b290cd60fac946861124294f9e0ce93e58cee0da241ec83d0f420e8a599c3bd16660ef427784f1186a2cb2907c66b09ae1b3c0f5851499470dfc5c3478f8aa215343014653874a1e3c3294c958a5a14e43124b8789a2483c47e47b18a9a189221fc4ef09e232546518b87021e10fc3d883e4991f154464753df89aa143a0cbc197004d4f7627684f314f126564ca933b83e2108425d53198dd2138428752a387da14ea90ac4b3096a1afc90a4bbf977e456a8d2c19d234949c637484d7267649c2339c4bb0cdf19bc339853aa36f17743ad4d138036009409c4d0d802e4c62684c5630c8214ea680c28d240d33c614e9206999713742718bc4996b166c2ce84b2991f167429d47af806e0f943d787a298031f0c3d14bc589e613bc27884ed16520ef458c4b938dd248d25b7c47308952cae00f81389627202483f4b1185d204ea4d3c01700f1236624a90e087cb13cc27783e48f830244013408f811e009a217c08b01221d6a0a0c9a7196a05045e284f309de2c445b7842f0f821f1c401871b11b22e4c0778b1307ca332a589c3fb108a342246cc4091a260f8c1ff8cca87c713cc277858f07c510be5898d0d16222dbc4d38cb509e613b421784310be603bc46c4b258e221f1a589c9a7079a32d2588c9a7079e32d24d3c141178a269c2308d00934f269c3d6875116220f446864b1198022c441e98b6e962305045e293a305ca323a4d3caa118010f9604183e482834f7465a8141079a34320a0d3dd196a050466589a70f8213cc2768b111a2617cc2174b11a7ba32d40a08ccb134e1f0427984ed08122e4c21880ef079e2dba4d3c4f309de200c1f183e50b1e020c46ccd1308122e4a0a0d3dd196a0fec9ef8d0927ba32d427984f109da2c441f883eb0282236458989a71a021144678844115ff0edc9a449a7a7ba0f2c65a41419a2634249ee8cb500922cac1eb8d0d0be62cac23e87fb024a1abc27981d503c21a940a091b715fe269c5928337256105069978139022612dc0a086b30d7e180c50184d1164d2cae2878cc70a221acc99792a2962334249ee8cb500924f945888d01198e4cbc2288cf096234f9427984ef09e22cac24a8b1096574f7c68993dd196a0f5c68685f327ca13bc278849527c22caa9f2d3df1a2634249ee8cb509e613bc27884ed16522c641f793e507ae34342f98b370bba180c3738b3b0d02323a9f2c0491a02114467881171a0e445a9f1c6ed0a1d4f8637690bea7bf4f741fe8cb4a7bb2e7c60053db80b601e29ecc02f04721d3c387805300dd06163ae808704ca061437a42b78c160ada9ebc4e727654f562c783e8a7a700ac0364ac78ea22d52400c6e10a0d1d9e17d82350a3a1d1c29188008e6310b42158ac6820b08ac3b34103820a040c0838730a373186430a86ce8c5f1b4c33091b90c5e1a1a3e1c7c30f514f46307860d0d9d4f3e10993c8a79b197c262868298e304cc09a914698df31c46378200a14b04a42418173214a11ba98ec5bd26394f2e2e8842b0bed457e109915f01ed4f2631b8adca517052c244928a8e5b1cb49a845098dc214222fcc6db085a14243f787f1104a205c32886ad0bf1142610a842d0a114f1e19b90ba80e70094225407186fe0eb2000c073000201c2061c135018607329e2c59d07f14f0e2b686cea78308bc14c53bf8396063c1fc53bd89c6331a9ddc4631cd94ee610983a2a10b00e4846908502614ede1099172a76b1844223504fa09e406a9d9c5cb0d3d4cd60f481f1017646ec99a813524814ec635f86b30c054ebe2c185850ccd26d60ac9089240e26d29d6c39d05514eae113805316f32de411a53a986e626f2585c9bf14e60de452b4a1786e6285a57acaf516154e9e5458a970992271a9c0c4cd27014e962a09182a0af12fc82b4ee78a923b9a9adc5ad26b54d061069340960f1b6c58352718cd649c2972c64325c94a461979290a74700bc11d53a18a8e4462932c64924c9481e2b8920692a319cc4a851cd89ce47329abd35725114e7e36e8504a4df00d4937539d846209f298dd31b21114e6e7e3928f1d5d4e66892846108a639a29cbc05926ed413e827845b1ce14dbe9b78e22a72b13342638a8aa727087c86f53918306060452e538f891626a289dc56b04a11d9e2cb87670fe9168e370913b0bed05e605f85cb04fa168c11886b70d7e1a64310817927154e3615d8ec0a71715a429d5369a6d229ba9c4c12915ad207640e916ea70f2a64537833712f5207640e934e98170224605538588aa117c826536780364d9a9c1c34d0dfd366e22b8d9aa70312fc4e24bbb80a62eea9bdd37b068d4dfe17b934d05e54df617b937b86120bd29bcc4070d393b9e2a285411dcd40662a185470a9240629bbc56b218d4dd62ae8c04a6e73e7422d8fb2a6e334b46c2845b1b35) (ReplayFast.packedGroup 6 0x14a42c3438b84624f0212fd089132d09062ce827c8453481c932416f857a0c620a6d1df0389043663b92a705a22f744c78397073604346198c1b04ee09d46498caf170a163c2a3915b257600d48bf874f0cf61c646598995015a2eb40d0837905de0bb44f1895918cd043695382d117ba263c1cb8399021a0d34626925f0e3e328495d8035076232cc62f8bad02124eac5af845507a63292086c399072e0434626925f19420ec45ee871f006a4aec95382d1131e08a411a87470e9e1d7412f814d04821c0408082cf0c2632ca0a6c39707322912086d2a705a22f744c7810d24ea319c17d82370a361472086d2a705a22f744c787470ee205340868c66829b0bec3b38005056504363a3814d0a3604320a6c75d254e26040c582ef1965043619187470ee21d7495382d11692263c1cb838b072a148c2c985950b220ae415a800f029a041c086830104be0a0452b89a512de083c0b749a5872a0e5c52b8caf04f62e145ee8b49131e0e2c4d28a61054e24340778c9a934b1b8c3fe81e3041e4f624d1c3971379265601981ab0159257e2a392cd2741256617d8c4c9287083c10988f08e872fdc66d894316722e7c65583cf16d62d543a590950e860ffc66290a1081234124a1cb9f079a32aa46bc01d134d1f062168a788e871d0c5b587c1079e32aa3e0c74316d62e3c6858bed19ce116c22980a707ba33da3a1c7431a151e3e90488188e871d0c27c84fb00a6250a3a1cb8f0d8207d43e08cc5187a30fc0408bed19ce0ec43c78743021e235c5de47c1971e1b040fa83af01062fb4673878f0e86043c5de87c111af30dc62c478f806a089c37d87170f1d1f061f0827708251e3e05480ef19b51d0e084810718b230bc673472981021ca428d851920f2098a394c2390d5e1d1c28f875d04c51abe63682388d57133c105919e8d4b142485e93508bcf12fc67c91eb106513660c9821d09b207220f0c0cb23b107563ef87d282831ca40b940738736179c367407189e601cc03884ef14ed01ce0a0847d00e601c435784f303aa078435284f109aa1fec24a8afb162a268c19b8743256227f4092821d03260722275c0c7082d07762e08602828301cc0a084eb03ba13541d0c9ab0aaa14440f292770f81077603980710d5613cc27781dd03aa1a941d090e115fa138446b44eb80e6438403886ab09e613bc0ee81d50d4a13ac57e83a10f1e235e58f84e313fe328c4d2478f89c201ca1d0c4f300e213bc03990e115fa1aac0ea86a5198e143c4d289ff0dda1ba458e8b1b07422c7a275c073028213ac29685510a9a25644af81e5132a143c3e086b30972235c221841707be0f143c7499589aa01ca4afc95f00e52566039895912bf13542884959828213ac2a6807109e601cc50383df00ce43844f984f113fa1abc0ea81e10d4a07944af899521122564502848f02ed26562788073140e01c427989fd088613540a084eb0a9a01cc1ef805b0aa214b428786b309721e3c20b48d780e626ac87080710d5613cc0ee81d50d4a13c44ca44eb80e6281c4d590e100e21aac27981dd03aa1a9427884eb135a2bec46b89fc940f136466349ad82821834308860f00e611ec0f784d5096d13ae03984eb13571ba426b850e932b2bec46bcb171946268a3e0c4b70d66143a329c5bb0ca614420cbc19b032d1e3e01f87c08e8704a424792b087eb19bc64784b880e74f74038c3bd0e860fd4039814100e2485c329c6930c4901c632984f109da01cc0a085510aaa1a940ea81dd0d561d0c359921707d6235c25e86930822282459a809f27ca2cc437780711605194e61a874287430cdc1bf86530d0a0e823a1c4f109de0ef454046538d5e075435285f30ca513ae3128140887f087c28843f580e610fc37883f5077a13aa302c68723660e82275c4f109de2cb458089ab15e6123c35781d50d4a2a9a21fc3f509de13c427683bd16510fd603986b30d6e0504308899480e70ef421f878f09ca18141de8b33087e1e3c4d6814100e61afc1fa85150ff6079427584b70c22112c01285e50aaa15343a144eb8d5e13bc0ea81e10d4a13c457992fd13550fd621f84e10f1d01ce3c7843f16660ef427784f1140e0c8c03984d721e62ba2039ca07077a2ccc21f878f135a0504275850f0a2a1fec0f281e903d61d6c9e883bf07960f443a18af30cd60fd425b80730a752bce27784f115d32c0419b89aa8e871fec0a084ef03c21a942788551264630d45668b010e8626aa503c78f087e05045038551237e1e3c0a0854d0aaa15449918b33077a1abc27781d503c21a942788acd262e26aa503c78f087e08843c7843f077a050427784eb09e2281c58088cf24e2483c1fa860d0ada14ea503c6af16661a941de843f0f1e26b432a882b0f4207541d249ad89de13c423e848f0a1e135c4d54901865a4c323c7c43f22ee10fc1de8605087e30d40a08b330c5210fc1de84ef09e22cbc3c78b0113564c5457487af867e43ca3c7d30b1355181627784f1186a281a21fc3bd028213bc27884ed16524a3421f860514121a2431285550aa20fac20646898c1e1844667460589e213b459a84eb09a22d2c30285dd27a21e3c312460589e213b42778b290d5607740ea8b31166a0fac8ba921515e618441bc8625170e1554480443f877a13c4276928d166a13bc5948b3302821abc35581d50d4a12f44d685ad255e)))) (q (q (q (ReplayFast.packedGroup 6 0x33fe15d82f099f71bbc4a24cf986f244fa67bc1e506d533d606381cc927324e43f6481d8ba22072673cf9d08a63eca659c60b1965339612c827c99b74a1c9dc4cd38412060c0db4cc58cbe1b64343478b8f16423a660c1f50d9d32f6177813c9967043c1a682b920e643fa657c19106c932ae11385470b1e48c48464ca5a01e116472c49f185ca39b23b3c76713e11ca601a8728994700bc2a392cd0471328615d831b06321af457d4c9b9cda116c8254c9388fa4e62647c0cb1903085407a4c77842a488c2834c6d842a10b42d14c67884e168a62cc1e52189314e10a91608757086c1d54c4da0be0a6261fc5d122c11fa68c491d50fd130f609792d697d73f9c7f984571f95072632f90e50da61f74978418d831a04cc0e44ab38c6e0cdc9198beb0ca91d9e1bf876693e31d9c4f88ab29877268c71182db1d211f0e9c093a68d2b1b3c25889e28d1f1a5434786ce88671f0c2194c379c8a3e6422d8fae98670aec1a4426d833209b2617c3732499309604c83f88b3316642cd86ce98034a7c47b408d811a4b7a5fbc33514692fc61e18649263518b6308862c97bb0b7c7f84bbf8b9216fc29d4af794e2298c1b98a9c942f122c51e4963a56e258c097898c93ef0bbc1a4425f8d42097a4f6c9f7142e27b41bf8af6942f0dc450b4a7b94f610a45494bbd9d7e3b6c22d8e1e9773024c04a85aa87ef03741fb4bada0323b9c762853f1d852e7654c8335147d2e3e7f88e5508c23f3a06dc39b01b602641004b8b938e272c2488954970f19241a24b858dd62e725b5c6f925a5023e118805b007e023a5b0c3c90a5e0fe25afc6b50641111661182f082a70f0c0a9847b088a14ea5a9c037169715042ae91ae969302d46864adf869a2b7c13243f787ee1d6a59ac5dd26592cce10584c30a0d2cc62738416965f19249684b2da5864952594c26f0cea0db258ec55d25912c6e029928484bf097c8a449fb900a15f24f4c3691835278e8dc844c93a7155431649a393460b741728f649347395416c8e38893705245a9929084f30dc48b841019902040408681eb03e6126c5dc927904f206ac0d78b8b080e33d213cc2791372126c5dc82e517e11d9e4e989f113f627a224dcbf1072e09e41cc921918a604040868cff093633d4202840707f633ec5c58cc10a8e00d458e449b8202043467f8555072e09e41cc921918a60b6436186bb03d607cc25e8513134618b43b386110d02339425b8cfb08120ff45c581cb198206c424d89da93471b0c35d923a8ecf12f43168ad90c2212fc25b8ad48713031c0e542798712314c13c8bb905da33fa13cc38918a649cc672827908b233d2392c7250e9a492a13cc2d1020204342038b8b17e210141fd8cfb04f233021c4cbf107121d9c080810d080a101c13e476793461d9c4f180351715268e67a81eb19020e2461d834d03e62ee40e481af1345278e640838918760d34080810d131e07e436181fd0d7607ac0f98cff08120bbc34e8c6f018e278a3b3c1eb19020e2461d834d05a2263c0fc81fd03e61d9c63782ef19fd0e261c4803504ea2e2a1c4c39b072e306c660827719f632041688547253a423467a874f0e3233fc2a38101021a101c5c58083132a2c745dc42798a3a334a0c5c0e70551040667f8bf11652314c01e8549163633ec640818b165e2cb416c908d0e8e1dc43ae8081069a099437f90ff0a46339466082b90c22129c080844c83170e245f88b2918a6320416c8b1b19f633fc2a8803d0a920ecc4c781f903fa07ac0f98b8b031609e461d834d0dfe1d9c6728c6f0c220bbc316438997e22ca46298c8105b233fc01e8549163633ec1d9898f03f207f40f581f30cf61a5c5978b8b031609e48468c3b0e9a0d343c986ff0ece0e246728c6f0342045c1778d24965f33d45f88b2918a60b6467f803d0a921b0c0f9908d08ae118c3a78ce517721c6492d8b610972307c61d4b2d84ee30ea594ccff24e633941cb8c5f16512c6e1cb8cff1636314c9398c5f19ca2ca622d8bb896372fc458d875d0e8e151401e8b2d21192c6e5f88b1b1876151401e8b2d211a1d2c84a8b29013e0ecc0c58cff154632041a686810dfe43fc67a8ce5155a3302596cb29013e0ecc0c58cff03f207f40f581f305aa2b846374b29963630ec5c58bf119022c7e92b82d90eba1d1c8ad4b1b963600f45f84b1b99020e6c1cb8c1b198233fc2a28b1b04ea2e2c5f88b1d8106163c16c915b22fe1d1c3a788030e320fa4056849906f2496c37f8ce4963732041cd8397183633041d98bb905b62c6c04f818a963715145c58083035602b438c874f211a2fc24f1c2fb13c52c5e3cf87bd0856174406691ad019a10ac3cf879d0e46205c07a93cb013e16b42094b1589f2472a40ec42b10392c0e14990c69603489c1b486710c592bf61c881490e792bee0f783688f97141423487cb0fd92bce36c818309920eb2574c643063e0c8415f8348954f141c8f584a48a0719c42814a778cda1da2522c527229d281e19f9264940b174c40dc6e10a1210b440d49ff9c8e116c7cd451d8a8e14724fed3731c9127ce1748348856f043c15b49ad821e0ed415b49ab8d8a4e5c18f49a7841e4f224d2c40f278a105a4c0c5490a863e624acc5411dd110f601b90ea814b00dc21e80a48b3b00d48468c250149165621e80aa8b2700dc60084348a3b00d45df451b8a5e) (ReplayFast.packedGroup 6 0xa2a012c89d0042097445083ad09da21f433d839304660894141828104860bfc744802511261b948b6879706b206041ab85cb109e1d147b1863b10a3151c8514359a2da1e5c3c48021048621f41ac86630b9608cc744887d0cf608947b1854710a2428a012c3ad09da0a8c15288a710ae1b84216802485ff0084140828309da0e4c1a982ff0dca074c426c2a511250eb610b8215041621cc151885483a71b7437088e0819f331c06788d110f208cc1178b2f11b613c4104823110fa3b0446381810042172c13e809f017e217406581d30f3e4ee436f88de83a721f40108393046608bc39c81e30372050c78f40cf998e08cc118887d1d82033c0bd81b30b9609f404f80bf22da1e7c39181d310e221540c491e310ee344443a41d382f608cc118887d1d8206040c18859118a478c68888c2836723040c08872819f331c01083ad0196033c0d9885a819f00841d680cb198e033c42a81b3854e3132067c021113a0eb48b6879f0e720a0406780d10196074c083c22f1cee08cc779887d0cf6089411885cb04fa3c2c04f80bf0b22151c0d9884d0b72041c01c90950df50eb66638233046221f476088b310e2230437285cb04fa027c7af83ad0dce3cea459ccc711653cee43e84bd0d3a0e2e335838a916721f479d82a711653cee44986e5264e21b4276887d00420e4c13f8233045e08c4154916d0b861e7c13e81e3013e050c9828f1f864212f48e84cc7846608bc597823110fa3b04010839305460a94447886d1142229c44c886310ae060437080cb085a015a579c87d04664494178489d95e60a94579887d004221b445088a70546174c3708857085a43c43b690d10fe620548768b330bee12f444e85ad185f19ac3b44af391262bcc617837110d930be57988a1042e45b43cf8739185e3136459887c985f08c473e82331e3e21f433d85ed0b8609f479d809f0a8e16dc408875110da08dc0c0917495e708cc118887d1d82223a459c5cb1ebd1e763ce88170f3e1c8c0108231269e2fec887455f902e49421adc3590abe0d6a441c5af0a4921f6579888310fa224c459888f235a1b641538f5f0cc216b4617868520cd30be45988831126331c4508c4d042e46d243ecaf31106008413f82a922a6220c43e88931166223c617886c998f087c43680bb09c614cc66383d301fd46b64598373111d467e2468740a33b064c26e9248989b008413f886d1142313410c9153055145fe063827c9ebf008413f8231258e09f2617c4d120ce1e6440986d9030208c46178bfb07592bce57988b2962743fc3ae8b1295e708cc11883650322220c7af8af29fe700dc9304f5f91260dfc4364af3910608cc118836503220d9c32e8ff311262274436820909922bcc5fd91b491070a8c4414c3d818e225610d91dc91070a9444188a1004208c442b88a7116608542e9842d112a223c61e886d043631346188bfb0b45313625e84c1113a064c1c44c3d8cc208c41bc84cf030233ac8b58bfb8b5a2fea44ac42d10a200841198225046232bc3908d1f10d9220e45982a5114e1b5442b8c4d0de245dc43682070ff6135444e865f030630f444a8882992b13543fd455f84ba157a626c6f1189a220c8bb8894989b08cc11883770702223c657886c912b32549b3487f965e125a180c233045e2cbc4d9402190fe008414e8856804b0e44119822f04623d7c79a83011e0d0086010887f0536224a010c02110fe45fc8ce802522da465c44a4025804a21fc1b88373116621b4117823109ce24cc0638c4ca33b0a7c4534025804a21fa8cbc79f0f7a309a012c025111d008601088a086030d4c17fc35505fe0c04860517189164aa20eec6e703b9457e43c8371118d319e42d885906e2215246ec4cf22cd21ee10b8c6687170e2c46e84c710f10e2e26684bf10ed0db61099350804321ec063823300421acc118822f10fe1adc14c81f106da1bc4374838a90f708cc01086b3046208bc43f86b7053207c41b686f10dd214cc1c5c87d071514ce271905e871708cc01086b3046208bc43f86b7053207c41b686f10dd21b4443688b309a221ec44984d122e21e64409915d111d0096119823106ca0d9c0f886bf0715008643f802122fe14cc01288e3892a0f22012d17f0a72009401085330a1e16ec26a81e703d20f24226838b0d8a11ea43dc87d10fe0a7c469887b11c6457c464518989aa0fe240ec213103945fe07185e9071520ce0ea8832a2eb0b740d9515f8cc21b64833919d0f31454e06385c52739453e0638e36a27f172c063939ca24b0eac6894ff3833a3fca87cc23304623b022f1c5e3053143be36f915ea17b124496d508f867e251262cc6bd0d6a31641b450838c7247fa290c2470a420ad264dc5df1355324e8928c93193541e60189082a0e7117422890109677131c26884cd167540666f38fdf035a39327f9c233046219dc1b64c7d97860712396c20f0e5a31f2607c6e5181d053e31f814e9fcf133487c4fb383ce43123c1c7830e913ebe36b8504828313bc0a04ee986664f3a0a0c12902813b9e24a903c88df10e423781d7226d0036006813097b318e45ec4ec58cda3c42196c639065a19525ecc32f17b13b0e0f286b30a291bde37b806e8fff18dc3ff88329d7f083c9a84e6d8dbe0cdc9c4414f8872053a70fc32d2175303e607933c9a4b109c61f4d0ba2a64e7a682c21521dd)) (q (ReplayFast.packedGroup 6 0x31042938cec83f704fc36382d107121d0c0fd8b5d16a22d5c1728613169e04546038b4d23e2029a0fdc1f503fe1b1c16883890e8607ec27a80a7101e444462a9311171913d627a84f905ca13da0ffc1f5167204fc36382d107121d0c27d8bd3117a184c092862703fe14fc5fe44fb83ea2ce45b4854309f615f4563880689f713d427c913483ff2ce44538b6909ea13e440785b3226a27ea0fac6b9027e15340f686c719da444462a413f8d8e0b441c4874303ea300c6308c9105ca2f1c08a91111a0613ec6038b9523fa2dc40ff813f0342114c65b84051a2a338c2a380ef247913ee17286c718c22f1c08a82d107121d0c0538c07172913de24b8c8283ff005445c41fb89ea13e424b8bf283eb33cc21b8bed17ea13da0f6c4fb03fe07ec27a84f903da07d488889b318dd1b1e27d82d111760b6c16c8c0317ae22f42a682ab03f61b1c1a2834906420a9489548bd87121d0c40780a717be2dda45dd1110d72320a27dc4fb1806230427dc4f909f60c8c36381fb1176452418f48bb917613e427d88bd22922e6c1718bca91770c8c45d83230d8e07ec11f831f117a22fc460c2df192122fe60188bd8646418c5d78bd305a62f6a45dc8bb117a2e9c16f8baa917b0b8c1728c6491772f5c5cc82e117b522e627c84fb116715941e4478f8bfe4332360c0ef0f1d13de27b84f91166437467946b989ea13e44d94389871212f436086b90d3a172c1c4c38909ea13dc59d88b9097e131450a48b989ee13d459d8a0f0996282a1c4c4bd03da07d41c448b78996252a459cbc718c20b7460148a780a626ba450c48b225d22764cc895b06e6257241bc83b0f2a20dc3ea846e91330dcc3f14893867e316447a831d0d663eca447c88f091612344be488f92f2123c54a4889891e1234590487d822a0bb409e48778e26498243ac0cb10b5217e264885e90e71bc48bb41c789ba064c0e3487180c6327a212d393084a1adc1e99234833b067433b92f8838f08640e3486d8fee1e849e348699f163e1c22b8f8281c303840134867a63a09bc5c1853a90c718448408e2090bf060c89b923f248d21760c1820b154d216e216821521e92166215921a90af0a7c60d485585be08da2c0c22716f102ce05980fe8aff01244e845198b0214642bf45b3805a16ca419c5692785127e24784391565053e419814e88d711ac0ea849e90a72b3c520485187d60362427c4cf17f1062e0c58410909b2cbc1a3479d83e6330212ec20b04b905c624681708ecf082c7f346a5808232f231ec39d0ecd18ee10b86a48bc31b9499e45d58cd64b72296c54912b1137e2a18bce82df085c4a1415182a205ba1fbc5e107ed01c60388bb2893701c464e43ad80e22d8a1c5c07119b90d660388cd886af01c4635435580e22fa21a9c07117110c0e0388cde860301c465c42ff80e23332157c07119c10ab60388cd4850b09fc010914685070e448f3425d8dae44220b8c20502e1090e26492d8844b081447e41d38db24572003c547000d06de2e0934a83670cd45e8418b882e13741fc4009801244fc43e40d981b21d6a083c4df249103461528346804b12448e1832f21061fba004c86d004a215c15382a3001208cc118887d1d8203444478893114e082413c879f0e7206043749163097a06dc094886281a30a8c43e823304623b044478371112500960128009044221f2012c10710fa002429c852d0b860094270869f068e30a431540cf8dd246fa012c87d00121ba4119822f0b8613848e8851503ce0c82004c8a103160eb427680d1054600940678009113a08cc118887d1d8200841c988c910be0d3c1a680cb11c2126c434418b81a20a8c1188021050609f404f818b1862215a0c5c0d110fa12f41c5932481a303440048873046608c443e8ec111a2009446980210b9609f404f80bf18ce133461840d1846221f406885cb04f90346119823110fa3b04004915f004a033c010886d06e223242e980bf18ce10b43ce8e1f119500960048233046221f4760884d004a21b2067c233046221f47608021072608bc067818b01a20a9437385c3054e22ec43981b310b62cbc06588cf1e760c0443388d5029631220c5c0cf001208cc118887d1d82231c43c88bd11a20dd40c588b681a3033c0048233046221f4760886d01a2232445f88d306ea22e40c5c33f15e503460688c4c820f008413f818a81a3002444e8233046221f476082a3111208cc1178b2f10ae1b840108393019610b4447889910c60d3c02b40cf90da08c443e800904663b04012c371111d00260678889046608c443e8ec1111e22841d684ed113a21f433d8021072608cc112822f04ba00947798e7706a60abc15680d10ba61754142810722da1e7c0f1814910d2170c78585470b72428c40880091811041e453822f1cee21f433d8225054a170c42988511e150346119822f004a3bcc156889d06aa0d4c010825d11420eb4276839301a2041c145876d0486078c0e98149054a219a121c76d0ed6078c18186b0820f21f42e5822f004222740698e7710fa19ec118827d1e16151c2dc88091022200c3a88c0b0ee63c141ff8f0281a308cc11780251de60abc44e835506a6008412d825d114213b41c986e522da090c3cf87970196034439c87450c7a0a0c785822f1cee151c45083ad113a21f433d82252146041c42742838b9621f2121d16d21a6) (ReplayFast.packedGroup 6 0x8140a04b0183222c020c2c22b0309434e24093c882070e4408150a58296429243dc5d110f539b62478e6c8393131c0e445958a821652082c3af020926d632489b48c5f0de431750bd80124d9285bc6a1240d39261728e48858b06541624a0d88ba28325ccd0151732396a841d18908212f7e0048bdea023060490f4ff994da28f419889789fcf0c7497b9068975f11645d790109f670cdc4df4fa794da2a5419b89789f0f187484090988c0b1b4c3024f6386320c7c1198b949ec34bdc8d34f5f918611ea162c009058a0daa623c11d04010b0e161836696172e848e7909e95db00249204aaf96163d7a4faccb91c9d27ae4f589f515760dd457649f5988e0dec55749eb93ea311c4f54b0b96160dfc1b88a649ebf27349d489be9e770b041b24e4f952e25e45369307138d325e64b8e4f1d5e0b747b046858db21a1440f4f1f947a2a5c1c089c6858b09bc16283689e0b306c281911a9de7230c5a64eeb82ae11ea5efd13317bd39a604b82729c43270c1bf8a888c7b18f45854e1f8dae24e428346458c8a1b3a12ec37904b938467468ecf1d923a046598eaa95cb47145724e098dce1a726e0c61105e936fe2c2853a9a2b19ac3674d118dce07742e086bf0d39340e9d8869c91ab081446a4615925e185422640ff826604d401340bd843202f407f4cfda49202f45e146a3829608448aa81290d464912679cd33251e35ba2cac0370b290e7e36f839e99df360415b8d50871300d41c44ce3847e09442b7c98f0add32ae1d78caa99c3481c5974cdf98660d1a66ec21f01fd336600481cb039a01048ef4cd7972a30ca25cc3c3078a12e2579c197096912be0f98af2833314c40cc84af004e065487d4cd583de02748344ccd83de066430d8320998f4a2c5344cc385ea330688f8c928337154431241998336066433c4cbd873241a40138201023a0c825c6cb8d040132e64bc8a6d0656293a5e8cbc3219e437c5e84cb78f0e04e2653c4cd099627324d3ca9d12fe29cc5448337134d327e00e83c8993b230431249a589d22692648c6e70c061afc9bc4c8d8d76322e3668602941f12fc5074ba58d6a2e92619c31f18660c82641c03d169531be3c392e898d741a41a34c6792e629f419b8a6698cb149c298862487f302640cb83f8886710cc8754c618a9246f262cc229136531560048026989b0e6429d8b9511722b22624c097004d0d8e1cc81590c9208041b186ce988325ac4b8833312f930a60ac864905760c824b3c89d12cd302637386989807230445c82f497fb0cbc4854bf5882e2fce26a8c3897db2e541904be9824e29025efc5ab0a75054e0a98d0697b7297c3308a968cb31b6c32c4bd78dba1b4c5a04b158a924d6c7754a0d973239ba39bc737099e130450648a7872e1b3c4538b1497a71af42d58b94971b00745c64bd1814e0f225e7c8c308950fbe1f7875a979b084485e406180c2093a480c63912012f2e5ca86ce978f07fc4874bb584460d1c18782009767118c7724baf88c6236a2cdc59b162b19c429d4645962a191429d4bab8cf21b3a45bc4bf116d2e9e337930e973730e426d84169433116c7044a139432132c5094b9988c2117c80b4b958c8e190c29d44b98cde065c25c45a58b4a1b3a5c6c02302b52e26247812d02e92e0e7c88ff90c9e3fc25bfc47707bd2de600486e7275e1a6218ac23f131e22e418a85990a752dde9bd834896e71534309911a858b0b1429d4b7195d20d1a5b4c541235d2d8e2a08bcd23052d76029855d259518b62aa862c96af2d5c474812f11c92d5e094812d11f12d465a88dc10a7e36fa5a8c5430a8e3842091c1f103ee048a25bc197096d2d3e13785aa969b19bc2594b39a50208d2590c68120912bce36184b8959f00d45d0435f86be09f255fc8b905952ace2d283f8954f1a042db4a15a05a3dc47a48fdd196640824fdcfa71f0a1a047d549e39dae3b4c3408eaa935f19bc25c49a386c609ca4ccc19707e602724add24101fd21b643691c292b32f84497494b9afa03bc7f2494393463ada47ec48d025a0cc4372837b25e9224e15d88928b3f446c2cf841091eb134455f48f1850a0a62030c06100ba0802470c42711e11b0601886c091bf008c09e48db9cde39a422b8e5a91ab123c8d148d3812e0802355c66106f21aaa468c21b229521c62a38236814f029c4384055814e0152419c0a71065036e05380da811b029c0464599814e166234ac0a70d29233e05389e28d1f029c34748cb814e47da039c0a700e5232605391f8918f029c9aa48c5814e322a461c0a72371230605393d0917f029c64648bd814e33ba45dc0a721f922e605391c88237029c08d482f814e20ba2b7c0a70add229e05390b68f0f029c3c346cf814e1b3a100c0a70401203e0948743891e2592363c03f17690016007800501511ae671086248c2b14c430a919106411a962f9909a871349ac64240a7a2221ae43528ca719ae2fcc1c487430d8e2e3405383fb1985029e05383890e8614742028cfc8d8f1a946538389080e1d0a352cbf3014e4a3a313c60b057116ce2b2858689f70a3413e44f98a56161a27bc02f180913d60178b7283ff10a453341fba2560c820fac5650f1d07b68c6829f225504fe298862a814f07b436382d107121d0c09f81fb03ea07fc45d82e5101e029c35281150276070c5bf41ff83da04fc0fd86c717a6))) (q (q (ReplayFast.packedGroup 6 0x2f4c7b04f97911e27e67cb8b9f1d3926861528275018e100c4d08aaf1f062e7c74949a180120e5c45386bd17be22e41b3499b81ca1e1a4b3caf5113a12444f7489d913a259c4d08371133527be4f789f88f07123c520433d867a1e0c84651a38b4e19e28c7c6ed231d2cee59d8fbaa3131bbc85f517b8aaa49da8bacea1251e3e626c7cd8f1da24d7c78a515f9d3a4a3c7cb5155960e2a628a9c54f225540be5ca831ea04717a48114fed9fda0a62811c0e30531403e473891b066e243a7f6d26503ee435c323831e862b092c18a409181222aca23cc4790b413f1e36788330c952cae00a8b2a9f8b2e5418d4f738aca43327b5c5410a8a3efa01dc0310076349a7aecc47059d3d2e0cf80a69e6712e488b4e59a16e452270ec3ed08190c9e193897d065225b2193c335064d285e50b8a4097bb179406c4b3f8ba6458259dcbdd1dc52c3e4e689c712aa2f644dd4b07952a10b448d4af1a6a20e945838b3e941f2cec2658a0e93f327e45788379161d37d699990b306c918560ac86151a290c2e1858da987320d1a3b1cfc71ed63d046fa8e5901021d8a506ca0d173132965088bbd251e3292666c43910bd312698c87b097eb2fd42084c3b9fde3fb42f98fdc982f2abc70c928f1f92392c22c8fc4926b253c1b98934975f0afc17a4b9ba6de3b1a5c7c55d182d2df688f82f49647170c498860292a7401c9478ed29283254c4a0894f08562c8a4a0c427085a250257dc041038206f402a4943891e25d2477d28f1db112ae8178f4b204632cc7b944a7966a180a227cc3b12850c2e1e983cf00b60d1c18584ab089e03ec07c80fd00ee0a7491a92070d6a10440048b7d04f9113e255830b15f60f4c02d82a900f200fc13e826b04ce4c641e783d307aa0d1c1a482a9051a2ebc02d8079007e449c86f8bad05a20be42088417277a2fcc25383bf11de0bac2278bbd155e385c2308ea6889f113c94787470ee22abc34748ef8aae0bd415f911a8d1f3d7415b8fc489570c2c1a482d1068e0f541e983cf00b609ec13b80090956039c07c80fd00ee0a749de9235240e1ad43748cbd00f64ccc3478aaf11dd1a3e9478aaf0d1d23be6da8eb31d4e00dc477468f9e6649bc6f244ab801209dc1858afb06920d1c1e983cf00b60aa48938b8f0b7a1ba42e384ab172a143c555868e971f0d241a385c90b7e4ef45cd8bf122ba0a640f881e903ee0da42888ae9255e2abc5c74b9ba77a00241a482d1068e15c49be8bbf2202184412f840117364a3c70e4b9b955e2e6a4fcc9ef13f12e6e9cd8fc508a23f225bec09b1979113e6d4908c86172bec1a4834707aa0f3c02d91530616113c991800916fa03ec14e827d0822306c887929496fb0d2400483cf07aa4c8c1a3805b055201e4893803f04fa09ac255853b077e2e6c20844ab857e4d1a227c30b068e0f3c02d844f01f603e407e8077053a002413e8c490822442460d809b20d22df4013444f95f61bcc1e783d506162eb48a9834905a20d1c17c83d300b6002415488d721be01e48938029007e09f4135829118062ebc208841709560efc8bc853b089e155c4d982eb177a4a3c846900f135a3daa5d7cb2f175e2fc2185cafb22a60d241a383d300b609ec13b800922aa03e407e80770b92172c2df8b9517e21bcc65e9333061607bc66a917b07e60f2487d883286170d1c5ca8ae906424e2c1858c47061a08040138599199a1b3a8aac27715f6454c1a383d300b60aa42e485bf17e2457c0048347172a016c8938349079e45528afc29922bb17a4996515583ee0c841758cc0a2a70d241a3805b16f6481c1848d010ae2094c14e912704fa08bc8a986f318062efa8a9d347263931261858c471892080257dc05b054e01e401f8349068e0f541e7829f0b8a481c2088ba5276209f442b82bb15f630ca8a5c3bf254543760f790dca28f215c13e50a58d424522195ccb91612109c195425f84be481a5a0c43921492c9e3628bd294632904518832f12d5254e4a98b4108522c9a891c027188f04646234d1587a642225d7c2eb0aad236e8918baf11b52dd6374862896c3150c8e38238864f0c9c529492b8dd634522d2d309118116862d085a49247242451f842d1479129e253844889572d845ba84ab10651cc649587311246109c494417582ea084497f4c41947a28dc2138a3e91e731044798bf7866e4c0a479cbf714e123be90493a491c323cc47088ee9b5300f46d44bcb87322f2a89fcfdf1c0206ac730512585764daa0bcc1790d1d444e29785290a6a167a888c4f90f61443e3238649172a0fb41e44da9806a00e46d4510998364f9c61c5083a106105a27cc53109f1292622b904a865725cc524832b14cd404e1b98a5e9a0f25bc1b9897e9767150c91e4a7b97324a3c5d98e229423404c9478ee09407341c1e18bbe920b280c4828429142124464e48a9b1526097453047c1a00a4a3c76844b1922229ec48888590f8112a625884a9081d43f615e832086d30aec1b486bd186543d684490eb925e338286fc019222543760f381c48e6f13f439b480f840a203a352c53f0d492176261885c893f1b7c24f4ee989023ba241bc4c5106d1d0e3698742829b00240a650d3841e434a852c20521492e2619a8b88865b151c55140d58dbe0cb2059c0d501650b0e33882c297af1b6c5eb48a18dba22822b7c23f0add336e1038cda8283) (ReplayFast.packedGroup 6 0x191413b824b053a481c1a489a510ff21fc1a34c2595ea2f849d349a580120ba484b82bf057a236c5df83c30895092e2df85c90c8a1104004827704f60aa41a48c251e822e54184937d0496125c6868bbf077a2e9c4d24f418c8a0d1a612c009068e125c0ac8b2f15d20ba415e8aab009623c2587cb2f02b200242e385bd172a0e64154822304960a4c98e878704022e9c0cf4a118692191613b8f41067e191484b82f5024a0b44151827b0b96223c7c68a11112b12fc26584cd15222a7444a8b0e8c8b3d0419f82d107520e9c13b9097054609ec0048395092e17242df86450b960ef41e184b1177e103c4a98ba7184a072c3e146458d7a1b14322509785d2256446d4fb18276236a76fcedf125d3d067a08fb0a003223c6294fb1911e3b8c5cf90149e830a6c1d48395092e0d14670849700123b6a76fcbe121313b6e2df83c311f622e45df4ecb9d063a9a629c923147e28f44848a1b0ba6314a747c0ef1f853a0e22b8ede83c30e4c0f04d15923a0de44864cc39db63a0c7658cb31d1d1106185844107a64382481ce11251e3f0c3b1cf3f1ed23ff46599002833300241b383650332166a364c0371b7518564828903085628022b5c6bd0d8a1b2432244418ec61104254c33f0615110618582a30ec6313c86f829b0752172c2e485bf0882481c3148bf11366330c49187c0888316fc2e4800904ee09ec24b86151a2a2f8422084a921322efc5e5856b165d37064cb902292b3256492f4cc39982113a3b1c30b05461d8c652c05b224d1d8e1e982a321be0d1414d83a9072a1d8c00482771b822f8492f82f50aa2184493b92bd07864c723b1c27704f61d8c5dec3c3001216fc5df88fb18051d8e4d982d119862ef465282eb251e10043b18f410b2e40026e0c92f1b8211327c6ca95122e25e45278a97041a1d0a7c3cfe526863b626c1d28f1b053bf65208985066e2ad20d9c1b30b6937e651989b906e228d2681c6e71a0528666d68a191bf13a8e26889c69d2f20dc9e64d119236247447b89130392245265fd06714cd32ee4a88cbf0a75327e36e8650969746845344b359b9603bc6a348d3899a1d02462c09311a521c62db90a710e1023608a88c4807717147d8808d0dda180c2ed8ba5217e00ec7d8808d07be12541e48015003a3d84152882687ef0fdc64f403b8b8a3ec404686ed0c06176485f93b123d217b41ef8495166a007400f908325d20a9413a8f8d175a2d2c01d909b0b2220243ae8d11155e3a8c1a58be105a243fc65d918b1d2d34462708d109d4718f4314836b06ce3e1c4fe4ce79b6e206468c4c0194da0df454b49398dae24e47d74bc7923a243c1b9890c86c30d848d14b53842a3eba49bc591192524d649a89369133245c487891d1132243212ec91711ee247412e890c941f243c057891693d7243c48b8c0112390fc648788f706fe24720d9d0970f4502362e282a51d4623cc7d88ce7011a48945a9408d8bda3ec41528ea311e63e349d88c8d07e20a7c67382a70012283c373869d217e12f424b80c7016e03149328b7f078a088c0468027032a27ac3a08a7112e228d45238bc70365283e1f888f3141d3a8e2e28ea296a70a9c2f68efd16a6243c3a089169d470fc415290e31f622c8c5d682d1054a339c15385ed1f1a45d488b8efd235a2d4c11b890f122e247475186810e81445e7d88b23054a445a591c0090dce2c8a88bc5ed1f1a0fc4507cce7018e283c5574d4183ee33525a9d1af222e03bc6ae8b531a81445e68d8dd90062445c6e251af9ad203bc6f051ad8e9e1d243d586f90af6157477d91831b89445e2ae8de116d2376277ecfa91f263bf45a98ddaa1c7209c7dfd265092d00ee7978f2500763bb25a5cfbf1f363c0401dc03b1695283e24b926508e6393c87184bd2486283a7c6ce931f1a3e0c6418ef8a1c7209c3a0897114e229cc5ec8a469f6317fc1e883f091cb085410588e49043208432849ff93fe3ec27afcf93251e3a62788ce93251e3e0a673cce70bfe11f41ef4ce788fa0fc25e9c29f240d0fc61f883de8b77030405a8f608ac700243338f1088f3341c4b843f187e21bb42fe85bb21c607ac23c813b0ac6012498c87b126fd158e14f82a507e2339c41386ed21c611e409d85bb03ce143c2fe80090b0a4b949038bd3063e10442b18d09a23609f2673c3f10dda17f42dd81eb26321ec428784d51a1226846734d098b0a0fc437685bb03ce17f40f593190f62143c26a84790012342429a911719cf339c7dd4d098aca14ec6848f5e88f30f3423c4c938a8e4b348464479853e481c15283f108f20a7c41382290dda16ec0f3831919820fc4152847911e6209c37685bb03ce4b94624447987e24c641f886ed0bfa16ec0f587b10a1e135423c89fd1343230c223447987e21bb42fe85bb03d61ec464985850bfa0fc437685bb03d6230c2b2850f001214ec23c89a08f6323043d84a3185e64ad417b4327864e28c28d3c59119453e5e507903697bf10e47ed49a18b0616142fe86010012104413a89a1275e30244608bde87e30f341f84f4b81de2122626c5472135167e92e823887e30a7c90385830b0a17f430082a5054e00242cf8417081a031406380b704463e5c41388f3073231347b0815119420fc47a5910e8b3f0a7c90385830b0a17f430082a500123e5c4138c4d0a6a2f4c2cf827c97a7031413a80b70806)) (q (ReplayFast.packedGroup 6 0x73460b46918c722b72345c2a3069101ce01486910d161a5c220800904f601cc98e862106921d941de87fb092d01ce2b6883300e64afa3b2c395053616922b5c5d30ba2288a125c56b08f507061c985d30c721b6c9774029849600a41a241bd838206f4100424b84960a6c01483488497092c46d472f936a186484446af95822b4486989908b3b23a449090d31249108e00b88de84970f442208277049600a4903834905460e9c13d8323084612542af859d089e3e1c76f8e2b26e22e6c50c805313523d2a2ceca4112d6286c4848a39041a0e4c06584f102964a2c3ec872f0e7a23540bd81c51371157e271813a88470d241d483990012125c76d8b2e805311043bf83d10051066648d8a7d08562a62014c59d0752092c59a84950b9617242df840122ee135427e859d0536481c19f83a9074e0e541258441001209dc13d85ad00521b1435f938b08464c22014c2d104ee09ec2d689a116de157c1748b2b0d5e23bc20c83c921f60d2c0cc80290ec92dbe4198fc7180622e459583c9083223ba365cd831a79108e21186cb0c3e0ba42af4b358b3a0a6c22083a905460e54168824b001209dc13d849708e60ef42008edb09621aba587cdaf01de34ba56acd3701de36e2508c09d02ad1ca6029872891df0b4456a459d8b3a236e220877f9ee60f7a129c99704a62f2a2cec24b11b61dfc17a82d1068e4df415f82bd0b3a138c24b459d84f6110402581a10496002413b88ef055209fc47893130a7a32c468b804b078a11cc013937114322e6c8278a111c5601ec2ce8069149123be00482192482466a3bfc00904ee09ec0e081bd026a0d1c1cc877f0402100466a477fa66a31c415447658efe3a145f5852d0eca3b323bfc23513522e7c3a38b0f0eba1dfc87f8d471b9603bc609477f9ece3ffc37f8fc08d5f3d3c4778e111ed23f0c8018b4713524e0a2afc2d11a2e0bd4155895926e228645cd8e2b209e014c11a89a926ea157442486af0e8e1d2427a80ef20ea1be4910857b25221b6c2af877e95ab2b5459a8e8516de2fae7538e8b1d7232cc75e4b6f8a5a3b3460588030f4a460c6734b35968e08d44d487470e9e200c3e28b9f08622c4659a8c0b1f823d9c9c18ffe961f3bd47818f0f27063bba56acf4f1c222d1c11a8747100623bc6058ffc94232e6c9b889a921aa13d471548db8b9611041a3839911b60bd49be82bf057a09ec025800904ee284415488f10b922aaa524c55d0d5d2846004827b053a490466e84970de63b6a46dc34704960ba45958a110552002413b88db092a142c8ae85c90b7e10045e586a121ee0f22508c24b08820a74004827b11b612542868bd11822481c91c48db892e236c274489d913a123c4f7461b8c3648b24f9d0690641268623989a0935314b42a1901a91b7172423a83c3174e2efa43dceb7173e3f3a224c0ef24dd092e12587fb08911a3e7728e831d8d112613d8449039a27cc13d8449039a092c10e81cb20c2002410e8349068e04d48ef85150d6a01941904645a726408c15445c79b6a03bc75545619b32355c6bb8d4d1966362a224c24b0ff609dc2e384490c8a158476f85bd8b7a2c3a2b0d09705761582322c6451dbe3ec2322c2e9212e0af415f8b6f11b5112622483488ac31584557887a8ac32abc7fa44498b8e09dc22486450b7a158443d4645961e3fd42b0c619155d11262e3824b088209dc508856105ea0b441a383d105f2112432283671d860d92322c645155e2fac7658b550e8e1d3c3b887ab1a1e1a3a2b0c34704ee2f8450882d10b8e092c220800904f60be44d48cb51492152c8958561172a0c840fb8c1105cd29263228aaf17d63b2c5a38b550e8e1d3c3b887ab0a861e8c34749a985ea2cac4d44a11868e284417a8b2b0b8e002413b84491fea0f4482a8aaf069637d40148ee50a863df437f904c8893045c23984489423171c7fa827717c22aba0fdcb9503f526a661a84731dba14c41e446959d624a3c7e445c784961ba434d866b0b8e24bc58888da8c8b366c6c245c784961ba434d85c70012199c13b8645068d19266e082a88c8b43dc8b182a88b7b41cc524901488bb12fc2658ad48497092c50842e785320aa2125c5bd04960b9c1748b9908ba4eea173c5bd0496191413b82f50b9626a4099813504f609dc322824b0b7a26a482f8009068e1bcc32489b305ce132c4d342e78c8a09dc12585bd05ce26a2324c39921121924597806504a6009c8ef8695013926a643d8ca7184921ee7f8845d1f9d1de684489b28b7b092c32285ad0b7a414c2469065091626744d883bd10f626a22dec5bd0b9619143bc4cc1952e404c536477984f6073413b82e78b5a0b9a2dec27704962c3c30c8ff50c8a2abc32283490b7a171c1258b0f0c8a1de41748cc107864b9a3bcc2f51a1a0d1c3bc89b320a518665f0892f0c312c3e829901708a641323bcc2771d82338414e8b0e8d0b1a1426684cb0b962782342c9dd09a2172c56c461986ce0d9430c90808497172c23e8645088209dc13d85ad0646092c0e682e70d0a1d0460784bf09962a442078cfd07d612c2342c1cd05ce11f44b88a730422132c3428caf14ae198449c468593e60732173c32312f22a5c5498a6d041e3afc3cd877905ce32bc52f8bdb06e61a12173c12506460aac1748a3d06fa0b9a7a0ca4f12f22a4c53681490e5926960c984b48497) (ReplayFast.packedGroup 6 0x3b7249aca17095e1f2482d459d895e41ec82d418f8b96063a0ccc0c725d1063e4f6859d001216fc2e48277031e0664154807305e627c449e8935057e26a249ec57113fa265a49ac8270d5d0c561cd82bf062a2e546508aab1755066687989350ff5063e13b827b13da12542ce82d108fa00240d0821d09c645dc8828cf5018614cc0e5887b1c6e1fec36886b7024a063c02683c1055201cc14c93c5225209244138fad142235b40cc8e93127a4ca20ccc479134e06645e384c5041a461c5404a119f423a7c7968ddf011226824fec2bf177d2386470939e93e30ee49bf49ed8b3a0f2c16889df265612c24efced9251e40324d4d38b1fd924160f781f714211f665ca893e8c2b241430a842d120a1f6430a49a59e523e7c7c28fa319663d5a4d0c0351671256641384b11ebd252e7e1928f1d5521ee8ef81ca835f06bc89f42c394823fe41618c3f1df916761e5894b005211f413d8959092a43cc09d88f309c638dc5f3887b1482167451c93cf146925662d68959053640044a5813b0052416c4ac829b04ee252c30d92071f7d256613b894b005217242e580090552268409d86f3055223cc0048959129e3d7c6e087309343172c37982770052172482d813b12b3186c7df8315852a0c5230dc1150c3521ee43d8fbd20ba3e7243dc87b05be1a3a4a7d091092d186e8a2861b058d252e01485cb04ee09ec257894f21e623cc4a584a91e21253e01484af0b5a1aa401488f31f5a4cac398494b89c607324a1c37d1f21012e062804a927f350418e48e5952a293c1978978888f24bc223844d165e0a4c08d48e184222392165c2cb05920474883481d8a62190c564477fa40e281a357cea5173e3e72257c6af095e3adc1708e228d5f3e447248ea48cf332941ef461992d228b419b8a208ac3455c2a9c5b307bd142e2cd836a895f0b8c16f8e54895318f430c89fc88930f2c01442c3957a0cdc4c642c19fe227c4771414f922a2434485814f12250a5e14b8a87090625f214bc481128509367a8904b205632cc7bd4235948204ec35788e109a20dfc6258e6e80e700a41e5802907fa01cc13b827b0012154c11a41f9a1ae07e211ac4050b7e0ee4288850f03ca07a435a86b7013a1d6c11a8153269108d615481f9a2920a62070d32f12b20bd206ece0b01de1582039c34900520f2c07080290b7e154c03982f500124e2c15f834680e7038413d8935005216fc2e5827705ea07341dc86f307fa00242a985ad049a07e44d9829705862f8416080731282414c3bf80dd0c2a309411a41f987864d249738c0303f2092a14bd11f13660404601853b10660f1c57990fa849b07341fe8553049a4d24161894a849b26cc81e40e1869200a41e582e900520ee42df89350b960ff413b827b0012154c07086c50d7e0934099905f12ce280c9c5841f0c3d093637986bf05d20d9c40e844881c30934174812500520ee449a85cb07fa09dc13d80090aa60c8c070813320be32bc3ad8967127e280c89a841f134a12a414b8d751fd637ac077877e895312a41a34297a26a0a5c6d0844181de383a070c24d05d200a41dc85bf126a172c379827701c204e422084498aa6002429d83fd02724cbc0888113049612d44d98679020220ca070c2e905a21bcc01483fd04ee09ec0048553058612bc379800906462cac09c932f224e044412589b30a1603846ba8deb08923cda070c0e113da2bd4216877e849b00a41e582e900520ee42df89350b960ff413b80090aa626844a782c306ce0d94552853b0226009c12682a893430b441dc827704f6154c099905f12ce280c4d9841f1429259e0c7809c929f40f44b38fe492971bcc2578fe512ce3e5c57a44af8a6212bc779494787320c342cc493d929637ba49ac405005101ce03988ff8bca1d6a42fc43710bd122622a8fe888e3122431b814b17de11c20d7c1af203123be48b891520ae2432470c9d912ae434c4ea4297852e238220fcbe70326107a14bc9410efe23bc49a424f852e093a477cc51127922de26587ca8eff22dc3bf48df81de2eca296c9a90a5a3b1a0bbc639029205da46dc397058d22560cb8672903b1afc36282e921611f16686932f1dd50fbe013807307dd05361bd814c899313240e6478181de3222218c001164a10c20d8c05f01c906be0d781b11b551aa650b87808b471aa42d147b393ba23e421689de8f030a6c629477f929e13144a34763912a3e3239bca13099a13445a146cb994e3e3232ac6dd0ca9191610e84e32209183e17493e68a17330c75744c9827a044c0e540c1816a0304013444182260d921b7c36f1379107e76e8be70a6226ba11ac4cf09922cdc5828b19103a251a0a6c38114e503864f68af5085a1d043c040dd885a1cda039c0dd01c100a6220877f088200a40398c65219a09ec31482ef009609dc2a8862522020b4493b8ced2582142c460860f074e0a8c14d8765177a10641e0841f092e053420784fd09aa08d4708864519e6171c68846458c8a2b54587808918161ecc3da834d0e36384c4ca8db08c8b345447b4235a51e08d46798de91d1e344211ad28f1a2e08d43a3874f10061f143b184310c8a150c58846458d9603bc6fb460f801200a42a880730c4a183c2df844118ca09ec67692770c520b4417782772202142c129887f092a19141a383c902aa2ba23ecc42711fd142e1d486f30a16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec4cb813306820c944d98e9d1f4a3edc6b288df1bb91a2627388cd0d122bfc8ed480d869220324d4c5f30b1e328a0b7c16f074926962a685b285cf09d417345c38b8615349eb45c38b8616ca4d1c6930d1a22f42c349a187322b84671803a8b87170c373800909ce4f5c34e854d0aca199a4cdc2a5069125763738602901b23cc4d984971019167e2a3859e92b3473c7f941b9806a4a0c88c40eb83b203ac0dc47f9889616f23e9c1832279076e31b865f087248cc3e987d50fbe1fe40ed913692a7254c37092ac92a72a4c36d8a94928f12441088d0b02e522ce45983de928b0a8c41349418b22099249fc2a306151e2e3c590668bcb17941f7493d821a2e045ea935d185924d665c8f40925700bc5e0490589ce0732481c31104a1009636e802491b72d2c523478f94de1d0454941cb8432072c09981350f1d230e5938320914f086463e48678d4e47d22b4c569219120762f98b5c86c322e41b086ce8fb31574123427184e209f23cec4f923e11e3e57681bc8ecb266427447638a8e45f49d04659965e48e41e441138226272a2d3d1310cb1025e04b879d0b4e268a398cb1520391cbe1178065004d1ca651a911d14791b2e2f98fcc8a17002428546798696317a09fc527027d0b2e30982ca8c931aec900408d914e02322b6d3af2761154e2b683c883c308340f0443181de10c22a8c94725cd103e5cd9371005e103a296c6a703e9103e296840e8953236c55f4449921228dc2148a3c83ff1d040ff444581160392207cb9b209e2e3c71543fd98ea257214cc6bd1fcd0a566538ea3152d07d63698682835f397c802845b2059063e84492e08247300451e40dd86ca2a94859409384e639a40498b8c81b7002413b827b01b6172c2e285bf0b9200a420283fd07721cbc67692770c52319431282d105de2d340e681af02460e5414d83a90ff61d9464e83c111f601e44d98a15031e1f0c06e41238c520bbc93b8ced055207d428786b704be048a0fac2a90d4218a417781cd24ee00246328b4d05a233b414a41af81b61714224414f888a0bda06dc0db0bfe172c0708c650f1d036e14c82d104f609dc004872f0aa2172c2e280db076610141fe83b918ca189493b8c23169a183488082f1127e049420790f3111e1d8c0fa84b122aa0ef45eb8f8d035e053a207cc2307720024312860d127e440493b8c6505a2209c32489a509620aa413f882705e2103c88a8b2b155e09546ad8f231bae3a4c3948ef8881f0f2c9de429589621f0c0fa40db8b7e17142e5872f0aa20a6413d827718ca189493b8c232202036c14d881d21e60bc433c8497024a0b4414a86cb077a12c448184010aa50a5687982f105a200240998945043604d465d86b7132e12c44818401277d036e2a88c2305e21894168800905520a5406d9115155e3c44679894b0952403a06dc4e3026604d4830821d0d12103c4d080db27890a56154839b0aa2308c00486f3193a0a542f48fc512b11cbe2e280e0853317142e5862901c1048e14c812311e11aa614f86a3a40e00ea342ca3314860dcc51a46159ca2385c7178d291b4e150c3c0459d8476150c60a459b8a864a5c2be45619a1a266c09c445d88ba2b642628ad28aa7368c4a944ab895e32a482d44a98b8e03bc9478de4890f0cd45e6441fa45612ba1fac47d1419041e0c9810686b70cdc869424f80ba093a18ac39512550b0e119909c85831a9c1ad41538a56054a12ec2072329093687c8866849715441fa4235890e1a8a0fac4ab1fbd06be10a87ca831f23dc48b8c5d11cd04f6202855282272a3c2618a9481c3063c00485bf0b9209ec13b8235005201cc1dc83fd072a438414d83a901c226cc48288fb15fe230c12540e1846a04f42d6818f03ea172c2df85c904f609dc0148073067e0ff487083a9074e0384174812507720b440d7932f027228540898365122209742168f8c835f0ff41dc82d104ee09ec004905f031a259c501841f049a3fc2070c3b9001233d417a80e1035e26cc48289a8835f0b4416082c3035e24f2161c6151282134482942c180120efc5a687c320a508d609e827704f607d40c7800905ee0bcc08a823507720ff44f893bd20be259c501802713660f04258903c846b04f417b85c9031e12a209ec27704f607d40c78315077204f41a483a7068a0e54870829b0e5e16744d9813b05821a14829413d862a0ff41dc827704f617242df81f5031e002411a857f189e04ec09e92c1277a04542ce893520b61f6450a821b0c921cc211ac18f0b5a12bc11a90e10d5108d625781f519ea0c541fe83b904ee17242e5818f0b5a002415488f30d423e4416182350c7a14441e1859b19ed0c562e481f5031e00a425484af14f507d60c781f521c210142d685c904ee0a6c014831505ee12a62d98678862b0c544a286b3245a4004257922b18b22cea18ac561095e1aa20fac405031e172c13b8029062a4ef425482f703ea19e2254c13b11e612a47c8431588020aa43508405005217240c7831513da4dfc17b80150cf2161c1e188b2862b100415486a10b9216fc2e58405031e1374447831493db23cc2b084af0e623eb218ac6f300520aa40048b3b0f82457c3988827062a0bca49ed0211da224f46ff49a995fe1874125459da0be232c0e642c38b3a24d44b0873105863e924d0c5e9132f0f041f7493d8106268220fc41f0a56) (ReplayFast.packedGroup 6 0xf741eb8ae1134204340d1879d0a920b44154898f07320e5407390af104e2d620adc04101fb000c9ed40fb8006036a07cc6d50dc60e1206cc753172d02a633182b12419027684f808324c5000e49f800280eb065c2264003879e000c1d180fb07aa039c03a8de11d423e6455087ad0e3601dc13b8f2e80ef00d494d4075813a0e8c07d80fd01f201dc0548dcf1b66376403a928e8153000c1d180e701523a5401b85410f461eb438d8277253639ea054c0e726a6000c1d18b9f04ee3c9203acb8105a20b744658da480070f3c67883a301f60f540018de11bb6378c6e28dd90be605e2039d1511d41000e1d1809d19e201d403b80d901fa03e41ea8073046202a403d80270106056c08d87870006116c7b5870282b7307c63440d999e2027403b83d500ea03e407e83a300e608c4054807b004e3d540868787023638f47ca8e9505ba0f4c22a915e8153039c1638f9b1f323bec200853f0aba036405492930e29036601a8e9480e7039c03982c71f263e6c7aa8f251f321a94404875d24ae3e0a039c357054e039c001807b010601fc03e8081185a3ca47978eed185601cc7928f310a8215743d185950be61bf43d38593086616242c6858b00121be4105841907f2009c2bc8201243a1b740a1815715d6430204eccf1074603ec07e80f900ea01dc1ea80e704660f3c04e80d90bea056c03d8027188e2e040408c2c82b7056c20082c71bc2376c2f98de288033e4c7cd85f31f310b1e7b5920a82b72eb40ad8de11b8a37640bccc831b65056e905856e81b303ec1e78411013b0f3c1e9823319e20e8c07d80fd01f201d403b80e702b60a741518277127a311c013826d12ce02740f781970802036421286c50d6e1afc4d58f5d058e184c2a981790d35154e3b28664880310049328553063d10067ae925f0a62185c23d83c882b703f407c80e701f60e8c1e7807700ea17d449e8233188e009c04c820107a61004288899919e20a7415185c90b963364332850b0786056c650893b18b23eea332caaf0f863e2a30cc03524d64e822fac233183e026c891456f9f323a549a98f24895312bc520444f825204b44dc43a3854633c441388f300ee0c8c0a880750012009c999844f09522a74531829d14e20a9c9c386d512fa083c1b983a30f2e1e24191882724ca2a1c27886190ba6493c318831b05561e2c85c89cb233a2a3a254c0770646209c479815100ea0024013844f24ca0a9c9c386db095225c45348a7309e218dc14e93330c32295c1c985d30cc21ff43eb928a89530a9c9c386db00ee0c8c41388f302a201d40048027089e499419b897509e218dc4bf88f3054e4e1c41380fb01fa0a74999861908f225bc2e9924f0f2e09e48b689551f4e138c66c444f8012172c22780fb04f9091e1c78246889f01dc191882711e6054403a802701f6026c13b83cf0821098e005804d04c609fc86343e98d7a1ad42b7890286531ad418684a8848f199427787fe815b456c3a787190e8e200c01a858f01060fa48c080ad09322d9a039ce7f00e633c4778407380e60f547a283cf268a3cf2039cd4900e63d141948f47005e014c073806d0e1241d415390c30ab2091c17c834505a24ca2194c02f00a6039c0398f4500da1c2483a82a71e4e3d1c2a685870ab2091c17c894480e700bc02980e70aba150c857806d05a21c243889075100e2e5c2be82f906520d1479340439d22010c77b8f7900e63dfc2278d5900a617d46ea80ef188517d67488f7900e63dfc0218ef70aba113c6ac827b16aa3e043a486f9172113de0298543229a15749d184f509ee1d1c3a4816b20ea1be4910857b252218e42fa877a889f3a44227803d079e3db2227c0431dee01cc7bf855d1d22150c7bc844f1f0217cc5b6444f889e09ec6ea444f9d2201cc7bf80431dee15742a18b6d1ef201cc7bf85f31f0227f482d89fd1eb6010c77b80731efe15747488543047630143a7864f0f563dec8c183d91ed901ce74883cd173e3db2021c44f00e63dfc903829f053a036c7c080431ab23a442a3881922a63db2227d207053a036c7c080431ab23d94748802f051a3c842c8854704fe1e943d687a90eba1d4484a8261211a0ddc1964073a40e0a7422780431ab2481c1468f2104fe3a445aa87470eba0a6c039859104c20d2c7b282f320b61a149eb8df880e73a440218d59005e481c1468f2104fe0a7c14e829b16aa01cc3a38f810eba16441308f65140629bc1b9859e8087481c14e8043089f036c7c04043a40e0a7402c828d1e4209fc0218f5b00f23a4401f80411baa38e417190e6808701641858e910546449c03c844f00864a3c7b64a0d8e32424a501c5f31ef12076077881c93fb24fc06d49ed810241c438b909524aa02b41bc8aa2926724cc1c0837f146924ce4dc837d137d241631581cf0c223baa46fc0c70b960d0459843c788463c721d5c3c7075623ca466d16921e10f1e27383c688b7385474a845b1d350f1e67a85cb001204d409984e70c920f1c05a81bf0376029c01343c78b96139c34f82ed04fa489c3118621026604d41a083c7053a1a2660d8414878f172c13e83ab00121a24154826904d6009c1e3853a8d13172c9ac85c312b909c613880268683172c063890527ae170c00484e50342012406384e712664744830887d244e104c13e85a918360a3414d8321079e0f2c344925b1872)) (q (ReplayFast.packedGroup 6 0xc0424d405f80be118424d805f035a101c22f835880bf01c402f808b035a06fc022932f0936101c1ac845105fd022e02f81ad169206b4022847d01164cbc24d840707fe14445e2800916562bca045c1ad008a06ec0e18009118a274424d81ad055e0ffc0f984b51789017e1aa8071035a011402f8157037e4cba02fc1ad0012045c022808b00be009a0abc1ad008a055c0dd932e82af06b415786111dba002402282011692055a1aac45305fd0d4e017823886070bb498841ad835a0c065cf835484770b9464241ad84760d4c24d807106ae0c041ac81ad055e155427984ef09e213b41dc8303140221e45058a0907d612e2181c359055e15544cc927708b20bfa180c3fb080a0c0418183e50f6a1d449d0835486af332c0e6423b86a6126c1e783cd07960eb41c582ad00560f8c1ac8355047604ec0d084d3158e1f9a11dc2af09e213b416882ef04760d5c3a7864f02da1f6c24943e3880a0fec181830107c61ed43a88b5506a9134e15784ef09da134c228867b0c5a0bfa17dc90322290b5617d82d50a410b062e980cb0b5e16c42768c3110b643b401587eb21a21e248788753165a4984029924f0e26061416049ab9aba269e5cf8d3089130b842448ff0934743cc1544443804e110c25b49a186ea40424ccc4e10dd20f2c287498f8a8e45f411c4967948225ac51a835b14712566272813a85bb0b7403b4945824e0b82325ca71181e2a5202ac1ef00a9040632586ce80c3040403045998202166249fc101196d24f608089a2839704040e5493b820231ba1b0c10106c10236080808c8ac304042b040938202024a0dec10103791ec608087b0926704047e3492b82022f3a481c10115f5168608085a08b4b04042d248ff82022ed2053c101014d015608080549067040441948cf8202233a464c1011191231e08088c69183040446048bf820222fa45ec101117922ee08088ba9173040445c411b8202046a41ac101106920be080882e8f0f04043c346cf82021b3a100c101040123b606d827c919710b4936422f98f208ba462c101037603fc0df80a6900f0bb483d46cd88c601da35dc101118a09ca324c04120f51856102927e89ef150c52443998c42188c29d4397a29623fa11ec2d904790b861708e5109ee0f3472542e19c9a385c1cc8d2916aa0b847298e170be6151c3a58749212a1be484d92d3072d0e8e1d191c527410e6627b83988a2717cc64144f7973e385a1cbce271a0238ba170c2e1072e09ec13b86151c990e5e1cb8399879e392a1cbc2e11ca2385c2a1827b1b4e09dc71780812416039c06d42e19c9a0b8413d8da685c30f3472582771c5e385c04085490d820f5469440298052036a169c2df05a60b84709439593220dfc4ab41f396ea14520f5c003182103662ae80d881bb002413a80c501b904364aa812f12d504061ca8da9100e04341e692750d9a144c35d864907320b44080810d131e0e5c0f581f3072a0bc493c8aaf05562ea46438b5b09ee31ea366c6bb191a232a1ccc6bb0a260e64324c10d080e19221ccc5130d7632341cc839524b24b3c19280bb094e318a35dc5130812043227ac54709e9144e08686cd0d760f341e792c5021a0f3c28948cb80064b3a289d0cf01b50ff6289934107f921ee2a289592135043608692aa900f30345ea410d973e043202cc059100b000c89347ff937a27144e19057138d1ff61c8863918ad1f4e153897a8f8b12149cf47ab8be603bc5854089869a02244a04013814201a4009478b8a2e13a23bdc2a50a350b7616e938508b2412a3b9cdf103563f0a219cb9907ea118c8294079800601e2014c2a700510c3e1a68b1280c30c3c030402d8866386c0168d388ecb09645f047538ba60a2a38fc0bb114d166629d86670b321a720a9c53502a5068e1d881a28e07131c3e946fd8c864cda0fec53903f91b0e00183de8aa7132c2a943298d8a0ca202ec05d16050eae19183aa832b065479d40bd800602f2059c0030165199614b89a68cc742ec57844478732111a129cd130f8908be1178252836715140d941538a72054a30bc00910f507f629881fc8beb137461e459d9b662e7c6ec459589c24eca251c4e727ae0bbc67a41d58946075491945798fd643443fb83930e7a0a2c0a191d68adf0fb45a74553842212347d74513840a081c10488ec894f24cc5398a4306f6273222dc97512ee25fc4aa8ccd12e110ce01780391a5510962128ed50a823aea212c5430a924022200c6ed094d0f760c983eb077e26ba16ed38520a501de7118077173e396a03bc3cd00ee0f3c696407787ba39cc03b82771c6501de7388e2316aa1d3c38c82dd1b5a399c077807687f32c744028b1a87bb39c416e8dad1c462d543a486f90746399a16ec3dd1ce20b7473343dd84f609d47398e33234e388a1ebc16d12550e8e2a185f3073741f44af42dd8be6102473942c781de46f2158c55d0b3907f63208ba6834708b495c41799f66272a0adc117180d0406080839b072a4b1a080c179079a09ec08085ed072e0e641ca809f021a1c7c0d1873124ea107c1798773064a1d2c639909502b505e635d827b1915056e84f909b1992307c6224101817e04044c7823f0d9a07f435d839505ce09ec3014101817e05e40ad8ae102021aec0f582b1080e144c44742b1931e08fc36681fd072a00ec17341798d861aec1cd8395013e) (ReplayFast.packedGroup 6 0x2a3c26092371862216c5ff8c6d0fd61c84015853f058243443ee8a6321e21d4c0c4865b010227b402982c302161bea05ec0eb11be2a7453880bd14820df42659166817b01c405e82a9123629c454c80eb11be2a74265910d10862bdc3f38826817b03ac27e88ad03ae23cc99a80bc81d7237c54e84fd0ada2c1c54c82a514e2132c07581608adb0a9c54c842714fa143e0018c1c8533086c375829b2399075e447864a80e313f41528a710b8a031c03884bd0996105c1a08a9c80e301c40758161153901c6038882282e71fbc3f6872b0e6a05cc0eb81b482c305840ced1e90339058654a894d12f903ae0388a9d073a2a541be837f15ee29044e580eb026a223c3a08323104e0aec999829925f503ae1ce888f0e820c8c67f882680e32a54372838d054e246c10a850f151e03ac2b6850710861fc43fb906b00e229f406690b50756272c0c182af02c625f2038c5c10dce42fc0b085c10dce42fc2ee88ad06e2298c3368ec5117a15bc038456d8b821b9c153891b115a10a453e856d0bba42fc34e8c09117a139c03889cb07da0dc42d5826f14c503ae2e086e7152a0a9c48d916722da4474214879f14fa42fc07581618b86272a075c739054e246c54a838d042a060c66980eb03c605844be4841854e246c10a837f0e0920f654a82a71236143c54e837f22ce44742148a7d077a26ca287c5c109b619ac704419d9396067426884c7153a2104547419d939625f409486ed107a06040c18a63151e135428787fb08fa29c44208a9d0af24c1c520819d104d20f64e5897d107a2a3c26a87fb14e21ff454e88418b82033a41ec9cb12fa04a4153891b040e20f454e85c1133213840db840d013e0f840da87330fba464c8458a62907b272c4be883f10470a94538481d903a2a744e58841103a2a7453889cb20ce1e7c39c897d153a29c44e5837f04121b64411843f0252134423e857919f22b5c669883d148121064be8a9914e2082436c891b20ce210441f8a8e9083135461a8b1714f920fe0c187fc907b209c531819d151d208e26a8a8f0306089240eca99153a29c44e5837f152a1cdc88e91671366109c1de8a7c900f25f45f489ca8ffb419c1bf91e504491f9e0c882bb10811f6e024893e8f4f125409e47818e4243b23bcd08911651dbe2c790788ed700bc37f47458b0636fa39dcab915821cec4ea473f84de0d9a364c5fd00e100f6364803d006a37c2364c6c91d7512de6678b2b096d00c60188b471a6a00ac6db473d8aaa184c1f24725a31a4ddc301471184261c1636c883d19891b3636988230d0d0a0614081e28d83379c7558fe126a63cd2254c2f70951053e0a7862889532e0c25442d785c23d4c17182d71d110bfe17f876b05111ac647c892d0d56247a352c29b04e623b21c4c38924de3ce2316c27b17a117fe09d8c4b009d17ee31480768a9315246b283cf13f11526033854913f11606015853f103915267d28fbb1d3a152413d8fb90a8e09d47958f89008e359401784071f6a1a0419688110ea2423416c82e51eb221f402745499bba152406d8fb91aca144474e454993f20f342a4454b8b5a33922a4cfb71d3a000c6b280e70a86304c6788efe817302e46084343864a0d0c02745418dbe1b645a24519807242b4037413180661c9409880a10b0112ce1ff84b28a2700e4172929c827b036c09e800307be101421f413d8a9617fc06d8003027a10fa1a9d32f16f907ce1bf88dc834f151c0dc40a58ede07ca027ce41014a36940278e3d0812013c71e80a51b4a0ffc20385fa814b0294693804f079e38f2052c04f1c7a02941e68e44814b029472383a31c29029670a85430f0209dc716404f809e391c07d8d2704ee09ec71685131b49013e2a2804f1a4e20643d6875106a63852027c04f0be60292027c1a71c5a013c13a8da4834f385401e804f1b4a09ec72385910365013e0d38d27009e38b4289ce1501021524360404f834e349c077804f1c8a38546308aa11c4a1eb471d85670e3606a45678e3500ee2dcc71f41a7809e02961ea8e44809f00dc1d993a50f52425402780fb1c8e1a942898e2d036642842db80770b1238fc33d809b051a494c8c8827319fe2912027cba31a4e15040778593274a1e9c37c87ad0e2214649e990db0016013c0288491128e084405281a70715144e71e8e250a2638522fdce431c8e38fc206858f079e17ec6938e15005e263a2fdc6811c7515e616885218c5204ec03b4031806e00c401e8d188a2303bc2a3911910921d3c0058a0c89e725fc19b8a7289e3052c95044ef8bf642f2276c68d0d261b3a0c3c18703c5134e10a8d248973299c53e897306b629d2221d14900ca110a227c0490c26201c17684e713a50436227810c89370cfc4da43ef80120fba249d15909d11186497886286df37e41b789bf06ea295a1b7c37b06dd116615182eb0691114e23a8932886711f43bc43f5a0da14221f2c0092265008613f802115550426084908480bf017c2bc43e380be1ff20edc05f03b5078602f81e0875b017c860438b80be48421acc05f15f90d5e02f8c5a8207017c081430780be0c1a141c05f05050d5602f92f28603017c92742ff80be1cfa0f1c05f03c50b0e02f8704855f017c39e42ad80be1ac20f9c05f107d06b602f874482af0b0c7f3408b87ea2e6421986cd1cd501c62a688c10a75017e02f82ad0796))) (q (q (ReplayFast.packedGroup 6 0x58405f82a300062f0c11983bd091a25ca119c2a7077a27045338973228623f43a08a59146e4a6419541618dc20a8c4b089b30a0a1fbc3f587f70faa1f743d082a304660584059c97114d602cc53441618e8209e40b08a5d14b602cc4b74233937e27144aa89c30bce1d040b089bc84630a8c25e84e904620ef453f89c114ce25cc1bf894c84631b841518961136614143f787f70faa1e8411983eb046108ce53f8cbf138108c605f82a301b2214400186c50d7e2f0c60884bb223e4f9c1908aaf22de236a0b8c82d240a0a2205dc42d02e2077c42d40b38e061a9c13740278d1a13a200dc02702720d1c00180bf0d860ee41db801b001201c44478297043e48d41e180b312b61acc0a982c50c4a2abc5c1401b80060f7c05d8bc31822229c00d8113009218a43e4868b0272416c9de8a168037000c5e18c110226006a09cc827068e1522058c2a70fa629bc4e4930b1535006e345801a804f000c05f81eb17860a8c14e80b119c20c8491c86b50d7a2f4491a82191366009c118836b26c1009e05f8003053a02c467081eb24722f440f482a315d20f7c1db8397004d02c605f81eb00060a8c574801b06920f7c1dc83b704660af401383c10bc9009e00180bf054607ac1ef83b900360d240139235043e1ad487e895a804f02fc0f5800305462ba400d834907be0a745e183b9054e02c435a86f3252a0c842e584a304fa11645e482bd1836009c2ea844d211102c605f81eb00060a8c574801b06920f7c14e8bc3076e0c8c15380b119da189467083210d7248e42e584a30cce1a744d9863112c212f426d878f00e230ec56e87ff26c625c411a8a68816302fc0f5800305462ba41ef829d17860ee41db82a7016233845f686591652007c45f8139004d02c605f81eb00060a8c574801b06920f7c1dc83b7054e2f2415d82bd0e3e009c8448bf107860f142a88270804f112c4d984b9207a12249b1842726d1006e00183df19e2009c120801b053a08a415180bb016209ec13a83ff1ec2002459386b50aaa48d49bf880c8483304418c831f04660edc5ca401b8006006c02383bb182240ba013c003053a08a41ef852f0a5214d429b8305004e005402383c917ba16a412043058a5e0fda013c5370a5e000c678829d04520a8c15380e71ec241a435a8319246a26cc2a488f31f4e4e1c16882bd004e0f0405f8bd1040612e42138d8f1a4907ee28d81fa85032bbc140408d85d20454194808c85cf22fc07f42c18526481a143c6b50a29047e242811f22621f120d3d04920523b640d38e0685032af41b98ab084df120c278424d8bba0fba02ac1e700a907be2168c8e80c307bc03041538c82054a117c6750e7d07f6371854083b714ac0fe41b7933206da0ebc3d10d32155c63c41cb8b4a14ea046c233011906765958560831b224c1b4417b89ba0f720b7c4c503b5044e0e591ba81d723cc41382bb063103661f590b6818743cc24b407180e22a5406186f112fa036452090f3067e0a8c14d832314a6246c51683910292032c8bb90e1139611f43fd814109aa2a3a06cc97d01b204b42bc8071152a21cc06140d9818601c41108a94818703640388a9501861ba427291ab133213848f785cb081a47449ac869f03d2105c07585a105ce188c11740c380e22a5406180d9103a4ef42718645018e125457b8cf51c6e2a1c5f38bdf151d030e5388071152a030c52080eb09ca23cc1a48a9d0c52250a075ca4114e2272c1bd813b100e0b82061c0d90186272c40e8071152a25f40948a7101b22a6437191ab23de4c6448d81e508fa12542158a8714fa052c61a872d151e209c0c184c72532448466d40c381b22a640388a95115a08748bb84e30d6e030c0c6899714fa10ac48d800319f90366038819d152901c603884fd01b21cdc54e89cb01d6298c089816f153205ec151891a82f719840c0837922d633ac216809f0b5a339457c416f854a044e06c807114e2207403884fd01b21cdc54e8113139503ae03884fd01b21cdc54e89cb01d629c440e8113908220f454740eb81d628b403884fd01b21cdc45788ab0546246c3c082a5153103ae06c807105360a7c40e40d980e2272c27e80eb153203640b78b0702f629c40eb8ce904ce044c421916706f629049c6882683af05ec075816f055105ee0b7891b01b219b40758a99115e22ac14d8a2d0e4243b425e932482df0a8c538897d00e2272c0b788fd148105be1518a7101d62a6403889cb041613f406c81610cc61e5c868879b0faa0a7451685d302f60a1c0b7823f068e4a549c683130c8e2ba4126417b853a28b43cd877d0f3e05841518a71071a25f412c91071d824e340bd82ab14a60c140a4828082df0a1c2eb823f14fa30841de8a53150e26cc8d0416185460c8c479882702174c7c9c686470c86093206cc0711396133453180eb1532042c48d90ed0fee1e8406c8a7106e245b206cc0711396082c2668a6301d62a64085891b21da1fc440b87eb21a21fdc27e8b070302254c4be888f053628b40658a050ea6494442d83590a7e0362085ca6300e2272c151897d228229c2075c2a70dce01c44e584fd115a25f41528a71111e450447e8a6314823b1433689310c4602f4413938d04de2f2a05ec6e5225e1fdc3d084fd02dd01c60d088af1156237c54e86d701d601c454c80bd05460a6c48d8a2d042a0e4c06585d30bea) (ReplayFast.packedGroup 6 0x6a68e8882e81b7153403a8d6b0aca0f346ae80db0822356c68d843d0f5200dc2a289ed1a86446c3098d4f035234c20ccc6791a9d036e06d84030331036e13d840d0d52036a0cccd671aba115c2318d63009e045c0cc42ab9ad6304c780425b8ff216f408b808a849310b453642318a1a05da116c13b12c6013a113c349009d08367068dbd05623722104ceab1ae23c1c7f0802f00a613da0f5c12905c1074e113822d1d19072e8048f0d16ca35fa0e3c10d00ed064666b8346830f23dc48b84cf123905de1d382228287031c09d412b8cf617ea083c67b1576050c55b849502564ef455e89d50dda312c09d93df1572060c083873b086e42241a14143957619ec4c18483028647a48bb84e3148218a455e86d10c6e410c2158ab5186a2ae432f816f106e17c40fa41438cf6312c290412b892a0ef455a842b277a260c625813b0f06397a083c7dd0fd61f941538921020e2aec37691e913060ff414f8a9f0726032c157835902962aa455b849521124f7c8754107854e248427e899d16a5040e30086c881e70e044a240cf86de1ca205ec0090e8902c60a4838a80bf02c402f897b147e02f433d86291232083403886d325d62a1424780f3019e12547f840f3819e02f402f8a3f07020ddc4e4864514c1033e05e805f147e25ec09680b11232083454989b10aa61b5c3f788b70e5620940388b9d23ea2e2432b863500d62da202fc0bd12f6033c4e480f300be2944038848f0c722f64083832f15262a34095865f0d99017e07980bd02062a4c4d884cb00be29bc9c387e280bf224c02f8a60820703cc06789c90f5e040c530812b270e02f43d78a6f016224644bd820d103e1e6440981d2825702f4262914f1519040e3d780cf139202c409540f3819e272405e80b101e629bc1b98a61020604ae3f382a88207033c4e480f300e22c2452880bd14de02c448c897b041a123c901810702722a4c546849f032103ce05e80b1123225ec1068071091e040c530838f0256017c5288149065e18e48fa88290536072c0f1405f825602f4330838f12f6033c4e48071091e1b4c0588919041a423c19f87af0d6a0a6c5498a2b0aa6132c49c80cb0fde1fac3f8805f104a1e24161906b0d5a050c8fa831d02be058c15587cb01e621ec1ae412b819e27240c485f51519041e05e80b1123225ec1068743065e480c09284d91525040e4bd80cf139201c424780bd0da60e7416880b11232083445488a506960a6c4498383145629443c8839301961d0c0a4832f0c72480c0818177024a04ac8fa8a9300d2136441486fb030e2a32067c0bd12f6041c0678a9313621aac530889314a2050698a8070820f25ec05e80b114de041c53087fd03062a3467482a8820f02f44bd81eb14dd02f60a08a6f12f62a6c08389c9016201c49c3848f017a2a4c98c897b016205045378a9b020e27249c38071091e02f4549835b032105064bd8a9b020e272409480b1123208340678a93136213340e381e5041201c44a9884702821fbc395827914a24a64530838f03020a6c51580cb210e052c1148a8484132a6c083813b12f627240948071173a050402741c795361bac862807102830c8c54d81071392033c54984cd136225ec09480b11232083445488a50dba211c4a391d302e605240a2806b01de294400985cb067e204409d85b71cc9041e14c84e513622a4c1d580b114de1e3c60784bf096246c454640cf8162246414d8a2b01960e4c879832300e2041c51f87af14a225ec0a4848f262a050454d8a8d0b96033a083c2d112f6088451f8127034215e2058c0b1054629ba058c7d3041e0e740838a9300e24e1c36f848f016228fc1a492eb0a92064624a8a84816308245288107152601c4058821f0fa600240e38a6125f6064415d86b30d7e19dc1b28a8d093e2a1499a8362838f08245288107152601c405884e515361f4c247839d270e087c10780090cc20dcc30386050c6e13145428a8d02b2071c0c9883505cd082603887d3091e0e749c3820f0d2102c60838a9300e20e748d580b0820f041c1ce9386820f082426584cd097e041a104d19f0fa507ae0c087fc8397032c5154107953627240838a8c838b0824261899283374e845aa9044827b005400e82491ec1046e2e886e10835036e2a6893d222101d600d80da8053080408d8074803709dc2d6800306d200a42e585bf0b9202fc151800903d62f0c678902f033604f400d8bbf0a16184c20f836b08fa0f2c0e582190226186c0e241cb854e039c14a8aaf0d8224444fa8695084e08c200dc3c30546125c00d413d833600a41518cf1001217242df80bf03d640bc2e5813d1846209c1e586ae8337066c298837b06d200a41518cf1001217242df80bf03d640bc0cd8531053a172c153801b092e1bcc41383cb00120a9c1de81cb0d5d066e0018009177e02fc5e1827706ca00a42e485bf03d633c48178369053a0a8c2e580e704b6066c518425b864a291425586851466286c6eb8f231d26096c1c443bb8772054c57f437b80061e9c10f862c805300a42e5836907960dae151801a86d30a9c7b9432b93661522194c19f014d006e678801a860b045491442c58422141486589a082ef0cbc0bb4279865e1852138c4cd09a22b62120c33500e108d61ad89be8467419c91f918482c30a9c1518161097a26c49c3878e82c312f4213823109b6)) (q (ReplayFast.packedGroup 6 0x113c1fd80d5010637ec6dd8dd3005e2d5416c87470eba1dc40448dcd010e37f430582b719560be42ac855d015a371a041c12500fe14fc0428573080e010c1fd840501aa113c0e980831d923dbc0cd82d9163e1d1c3a48f430ee21be4043901f0762182c15b82f901da220c2bd40ed8ab2157478980ad80ca095a041c0850056049403f853f080e010c1fd840501aa113c0568e8d020e020c07680f88107020c2c785b5013a20241c083790ee2200c08493d51d9e126492d4107810600ac5d087130e2a200c38593d500da1264029925b04be39e207cce8d010600ac083927b0e26200c07c93d50932127492d8ece820f3a3433f867d009206841c08379020e1ed43bb8109265e3b3a084c10f0c4d041e2f78be50106163c29f93d507ce1264613925b0f763b3c156855b026d03e60748be5010600ac40193d507ce1264613925b0f7e3b3c1578051034502b6041858f005614fc2b984bd033606e44af86190e8e0e041bc837f034a200c05693d507ce13f48708c27020e1ee417787df226e1bfc7b88f5702da193c19e40d59bce3aac7e893a10372163c041874712be186440186d501da090c9ea4043880a01fc04284070a7e010c1fd81a6808701240d0932f269a3f941bc8ed9206a1dac0214085810a365c069c00305f5021e02481170c2232b4997408587f6113c203807f0a7e0f3c6b88d531a42361c69c803505b206e4056837909aa1bfc92d8d8c80ff1014042807f079a411a042c3cd208901fe1fd844f080e19ec1588fe1204a380c7ba8ed50a8e00d416c81b9015a0de426a86ff24b640c203ec3cb000901ee177862880832c84821403d8a7e3b5a008c2a11f0d003e0d58eaa800b01ec805815f2012010479f8ebb04ea3f0c6f893a10e8e1d3c83a8719000a09fc14680851e1a1574122800b009a201418e400580f6402c75d80411e7e09d46f893a10e9a1e4c3a787191f86057c2128c990822306c1a580050cfe00f472b877305ca265405583830016003c008807d00fe0e741098131064a078c161879f0e3a03541d2403d80823cfc7e1807b000a403433d82750822306c1a58417007a057c2128ebb155a400c37f80d31ed100160208f3f04ea01ec2088c1b0696001407c81a10ee6395c5f180411e7e09d403d84111836402c75d8df127420d2c00280e70e9a1e4c7e18087275a0e12002c07b20163aec0208f3f04ea37c43b1852327421d3c38c87470ee23f0c0af9009176600140d087731cae04247b482d90571042609d82ed201903e6073807b20163aec0208f3f04ea37c49d0874d0f263f0c04393ad070d03568a680f681a70bb4314408582be01040428f3e814b0e7c3cd882501a9021e0208f3f04ea00f475d815f201225243a486f90bda37c403d900b084a0e6a042c27f051a072a03dc04104ee3cfa020c04100ea402a020c07b1afe152c04380c7008101ee7e18ebb01a600bc2a382c91f2608e43a3875d0212164413085d304ca01ec005874d0f261dc483a808703c237c464c82df01f202147b48115014a3aec017854704721d1c83a804502ce1f643978f0c814b0be4831900c810b0b7c1328085001e002c1308adf05660b5417e8609014a0a2a164c08705920bbc80642c9810e07846f88fc3018e011475d802f01a616442a3900d054240245aa87470eba41d4130827f240e3c345cb82f920c63da437f906f2005078675d80d324aa1d743a38b5502cf057c8044109a34e3aea043ce5702be40240848d7f1d762d5406985910e8e1d74132800b04c2021c92a85471f860b9428c884902ba07820afc2a12019042672b80d31d7600e42a38fc305ca42343a3875d24aa37c407ec03f01f9034e806834d06963aec2a382a118be184c8048e570072034c7c982eb17620b341648f0d0032007c17c82390e8e41d45cb80791afd034e75d834d0696317c72b82a12012137c3a590951f86034c1bc832c81a73aec2a383431be20d347e1834f06a20d2c62f8e570542402426f874b212a1d1c401875d05c600e42c88c9919260cb436a85ef0d02401c2018ffd075e1fd493e8c0b0932034c4979003021210ec0b3815f167a156c1d6434d9ed20d347e1434384b22fea192c15f02ba3e4c1858d7e863b265472b431190ce23d2096c12d00ed01060208b2b00f10b7646382dc838f04ec0e342e7a4ee1894306847a8563002415842a1934a040c13dc3cd07aa1aa2117c969140a239a0fdd321025204b44ee41a99f3e376c7d580ad1d31040e0fd83d10352160c00481030a6a31220fdc3d103524384004854d09f20d241a382eb03f6079c32941a98a9a06a415385b2835315cc2a683d1064601d417382a1063a0bac4d285830012040c0d485890bda0b44152822f053e0c2c1a38ce104f63fbc7578d75005e324a13dc961097a0c4426d827a862327bc1888af4835314d40d486248623195c89888e085430c942a683430ace44ac150834706220d742ef80090a9a0d8c21992770cce22ea1b1c3d126321bb43d8435d864a153489582a1068e0bac00483d119c226cc98c82b085430cfc150910a86870c9417583d106860d745719319109a26ca1aec77b068700241588325001215941cc432587a247c43148611263210cc1a2431d8a9a1e7409f862b23e614e408142e78012170c158c54d18ca2b8c081858684f701c432b9173105226fc3eb87950165) (ReplayFast.packedGroup 6 0x3f64047842b1816016a047cc131d6501662d6805880f700f4759854700f235e40178fe100be023c13a8f390b2208e43a3875d100601ec424842b18160ffc7ec408f9d663f842888dec80f715c413140798b8a3fdc6bc8eb300f237b413a8f390b2217b465140798b8a027c02c405b84ea3ce202ccfe11bda3acc7fb803d079e14446bc403d9d662e7c7e5403987a600e400782a7054a237c627862911e615242578a16807300e415385c500b20a7c5bd88d705e24644929827d0a5e0aec1394039854e002446b803900b603fa01cc8df05ee00e42aa814e80730bdc1508039006e0c7c2dd90dc80730bdc1788613054e0f4c86f82cf19f604e415088d7001e17149d8922d011e26cc1de8088806f17145d2402d8b8a3872007c3d50dda171430185d9054e235c00783cf00b601e401f9082801f1bb42e283d5217d003600682a1001e00145cf8ed880232e7c769400f879a00362e28011001a3b5413e8fe1001e0b4417282d91cc62edc7ba400f802200342e290451e9a164476a85ed231500362e28011208a3b542a385ed04ea01ec01b8b9f1fc200d46c982390e9e1c9c007810f1f52010c16f8e63035605a4006914c802300b409b815f005a00442f6803902d600f471891a71a5500f606382a5005a2e7c01680110ae617142f680050086324402689cd029a21c201cc02d0192171401e802d007208e43a5909502be17140168011007a17b41ff816682d70f3c064802c82cf427c6268f4282bf09d401681378022171401e85ed00f644643a58749212a1be4855402d805a01ec01b8d39005600442f681370ae63aac016807b02be386c0d585c5006e34e40158011007a4ec42f68005013a3b241fd8cf513c638244e6415f8b8a0a7c008803d0bda057c02185b710161be496992071cf1057e016807b006e34e401580110bda04de0d9851f16c500b600882751d02171401e85ed2136202c37c85c5007a17b49698bd31cf100462e28ed70b8a04dc016801107b2001209bcd95005e150c2e285ed12921d2437c92d317a63c6a016c5430b8a17b409b807b053e00d44a4802d0e9104de00885c520760014098c40727c6223a008c5c51dae00f45e985c51e3617b457292d2801f17b401b8b9f021e01ec14f8043001e004403886d327421d1c83a83231b26481c4af8f190a3e16342c584f5244205ac1f1410f80f642a49d0400f80f64e843a486f90a8e0a7c2f68e6325a6003a008c2e5002201ec9d087490df2151c14f85ed240e3f849698f06805b2dac0164037821e00dc1ed80c8821f00dc1508ed8807b150c01e403780f617142f6810f006e04c45cf8ed70366147c5b44131973e3b52087c3cf0009026e2e2827c812f05e44aa407b9b762e7c70382a100ea37c42aa807b1b56025c6ff809b0cf6115493b8dfc813738146dd8e030a8637c403d8dab012e37fc6f382e5046e1d2c84a845f1c020fec83f8dfa80f7025c6ff8df10086012403a80091bce3814703855515ce374c6dd854705b208dc3a590950b722a8c28f858f1b9a37ec04d82a11c06166c3278ddb05de01ec4ac890510a5025e1e58df080c3018404b82008213198447a410787260bfa07cc497065502ae16b82d3009e0b9416d8e868113444c0c5407d86de0822036c145028e1c02000c0bf000100b69038f1a8003000c00d80e7053a01f404480011cca34ac2a38c13001f481c71440018112003c001807d005a0a7400d80e7079a0f2c90380f901561d3c387806d0002014c0b58f1481f3000c007808900fa00b400d80e71b2a34849d0874f0e322e844228d8707f63642055c23903362d42044c00f000601f401680e71b76386c044870d0e2e2e844228ec907f63b4a044c0031a72039c000816b07963b42007c00300fa00b400d80e7000a02243d187ad0e3603246dd8e1b001e02aa064cb9f000901f600d807d0112001414e92070006039c5cf8d39237a39e203ec003053a30445e1801b0766010c13e804d04b201f42aa8ae70192044c1778b2b1a1a03e428186b881f30b44001829d0546304400d8c1b04e62abc209852f1332431c03881a9063244b2064c555027647cc2118b0104e501f61d9800900860124151807d0192290c2539331043204544ad40c9876601f40218049054630445e18113155e4d346088bc302262734153805f053a28bc2e982a314e61b8c4bf820f05e64f9c1918a91074a1e7c3cb87f321a207141448a9701923372076c30b272503562d18e1e815b04ec0fd804e81131cc41508bac810f0f4424a840080fb01f40024083a6fe04ea03ec9990796223c81e404d80ea01341e58fdc809b3aac1e78d711fc60f347f0802f0a7e2d543a58749212a1be4026807d16c20cb479a848f1a024f64783407d8aea01c2026c53f20fa167a021c0050796010c33d800500ea01f404180850d0240dc31482ef13f6013432783cd207d01364fd868113c601341e78d90809b151c42a874d0f0a0b7c340816d07ae4f6419d804d1e2e0be42b88254810b3f7c7ee80750106155433d927708a23f6a041c0411fc901fe08b8f33089501f67f18041208219ec03e925b23b618441d082950012254457f407da08240ec228903280870014021840500fa0fec813407d80fe101476b85431fc6101c70280352092113c7bb81b906f21bfc04390328087001403e807f024a14fc04284070086)))) (q (q (q (ReplayFast.packedGroup 6 0x8de00089ea846b002465d422d8012452a111c001141d087e0048672843300041f8420980022f1a0fdc001201d07ae004910e83c3000449141d3801232f20e8c00918d5072e00489ae838b000447f41b980022ff20d9c001096106a60008b56834f000442c41a38012092a0cdc0090cdd065e0048196832300248ef418d800223aa0c5c001256505e6004906881cb0004072416d80020aa20b5c001044505a6000892c82cf00044904161800224920afc0011251053e00088e8829b000448941438002241a09bc00112110466000890a8227000447b410f8002243a07fc0011219035e004853a817f000448b40b98002239a055c00111f10296000891c811f000449340898002245200bc07100ee04a411a89c2800302fc00082a3002e0d22026c183230a46640da4001854602fc08780a511e60004287801b8276000e086804e800302ac05288f30036013400082a70c520224001813b0bfe02b411684af084e023c4eb82710e810226314804d00020a9c82d8c408007000c10c88a7078e0c1404440b380120e5a055c0ab014a23ca055c8df014a17fc02680f911be0a9c116804d015a02ac1de808e8157237c02680ad0a921d0425e83cb22c9029605f8016811f00042138889271d01fe8a483c311c50136678804d054e017c151800300e2209c05f8c11235601fc23e808f014a02ac5238a73262a26fa055cebf0f361cac41280ab029218e446a91f5139902ae52a930b13750296001853319b9023e4b8897f12da2404052808592aa191423c407fa35601c42a4843f246a4ef414b848f09aa1ad44b8897f12ee255442f847a809b0a9c02f804d00e21b6c35a9163097a499414b86310546000c8d580bf053a4bb426a9393182219942b5807f08b641dc414882b0fae1e543d08ebf016626fa03fc071012e03ac1aa8a5d14b625bc24f8a56809b4bdc001831b063e055408c80b8801734cc00582a11af9002e01e8d71009a01fc13a800b1a390136026807f973e35ba026c04d00ea35ea026cd451ae216446be803d0a8617cc2da88110ea201fc0e882e107960132030c28d07d20aa419f83a70752093c89d806080170e8c03a8035013e0f3c6bd80ef00fe310c3a7800b24d101fe2a18b5522323472026c04d05de050a026c03d0812023c02d80090aaa101c1ff804900fe01347c78d7b1fde00bc1fc825f1e15013620380090aaa0ffc024807f009a3f547eb84511fa5013601e80090aaa101c1ff804900fe016c02689a901550136042804c815735d46bb84511ae500fe05582a1007d02ae01f80558b8a2de201fc03f0b8a324201fc0ff007e1b9c2e290bf01ae0a9c270800d164625742248275054a171499c82a705f601541858c9b059602aa07fc29f1646266c35140ed866601c2073cb230691035e06b85c50d3d035e2e282a11a0502462068091082d02c614f90f4811f150c29f8eb480f31d94144407387f6357a02ec3910161005e678801700ba01cc03a827d00060a741518c111786044c00082a7068e063460d807900be01c40a680750002000c073803d0be615dc6bd8eb518263c2a03cc29d04fa306c15385870a9e279a039c07504fa000c14e82a318222f0c039821f054e0d1c28d818d0d7501ce03a800318222f0c0898079246a2e4c1a386b5031a0c840398aaf05d63fea03cc00319ba035c07688e280e70a9c02f80010be600f48d58aae80bb005c03a827d00060a741518c110012149c297805d043e064435d405d8a5e149c03a827d00060a741518c111786044c00481910a5e000460d8273082634340b08979138e4d8c0f54017802e14bc001829d1822006c13e8cf100ba087c35d908b000630445e1811327262fd41dc8c6526fd017600185270a5e0024608902f05460f0c4d984970271005e00b8009177e005c001829d18222f0c089800900ba47ec29d807304a2431c5958cfe80e70a8c0018c1101d614f40018c111786044c15382d100be01e4039855513e101ce04780ff251e01ca03cc53d0002000c073854f0b3a26ac03c8511055501e673a82c71d29017613e8003053a0a8c6088bc30226306c02e85290d76087c09b405d80060a7413e8c1b002e0a8c6088bc302260a9c004858717ba053c03c805d19ba04de00080710826058425e89c726c625e47368a6c80f30be41538587000630445e181130002039c932831f00be04dc0af8aaf007a17cc6bd8eb51e1600bc03c415f854e017c00084b9084e46ac7d34137854e017c0009059155e46ac09b91d0829f0004153882700be416455791ab029b104c09bc16126c5005e0018bc30a0614d4298829d0546304400b807504fa09cc00e90c716e1005e00b810f803609f200bc003053a2f0c28185351822044c139801700464cfc309937e81ff00040018dd91aba3bec2c08f98811f3e6c00180e71ad646f4780407b93fe17cc61b407997762e5a02dc05b079a00f403c8db5079e34cc755807b005614fc3d583fb1d5101ee03c8db5079a00f41e58eaf079e34cc7588eab0b8e17cc2c084ff1cee10d43e3871b21d2340473e4079880e01e475b83ff07963abc7588047001201ec03f84511d5901fe308807e80f7117c17040798aaa3ada02dc0751d69016603a827c807b01641e7803c80b3016403a8ff680b300f402c83ff1d66151c03d8d79005e08e43a3880300f2017c02c8f091fc2) (ReplayFast.packedGroup 6 0x24dc15d88571a95026600a85c50bda01946918d3b1b3e35548ad8035192624dc3a385231a961dc415a834b10ad025600a85c5053e442413e408d86464db2032c0150b8a17b46cf8d231b1234ec2c79266808f025404c81c4807f026c00ac0fd002900ee31e86290951005e1868360802b0a94063808d002a00ec00c83d1068e005c022932f16561de200bc0150b0a02341a4834702060bd415f83e5057a0c341e880c70b060c8c01f86011176066c46792e3002d00ee1e6801580760f7c04680370076011c376821f049a176c03288e3002a007403182a50b8a0d1c1a48ae904aa0bac2ab83e480cb011c10f8064808f2f4c152808d01a2011c1a440d18032003423e8323007e031c01140478076023424b82d10bda2cbc23982e905d6103a01dc0c7080e00ec1e593e2807702dc1528047041a101c046803f0076034406d84b3069245ec1e2835281b7007c0bb832881a3011c06880b702f20a9413a820d006e02341b38309186500ee15280d1011a036c01d834881b7034402380b7011a05dc14f803704ca2f4c0e940d181a202363548047011a036c1528037018e02dc09086ed049a209c4798fe70e7a27c2090c00d01b60a9407dc0190139036e35483cb0262152204ec1fb1f4e10a463340298b8a048430e92e718aa0f945dc802880e70bb44a7403382da0a348bf4007806601cc07d8f991f363a544c08005074637642f982751e4a3134003880b04fe1be496992071df501ce1e780339ac235b403a8d6b00e6357c0198d670016027402785131a61027603a803300e6104c6b580db1ad214fc6af8d6700161a0413a8d43061e06645894073801600cc6b389a71aba01d46b58073009e01241ff8d1b04de35a429f85f3154e20443a88d6d10fa353c11e8d3080e701cc1378d6880e7002c0198d67134e357403a8d6b0be60ffc68d8aa710221d4411d8d308067269c6ae80751ad635b420380db1a3635a429f85f30566013c019800b0356027403942b38016269c6ae8d6d07f6357c2278d4f080e346c03a8d6b1a620b6428e426f854235b20c2c6d30c6e09bc0b78837279a1f442f788208153174c0658393042a4a240a88b3f140a07ac3f587f700d201ac86890f1105a1644040806d030a02a443b406d86b20b0c5cb806d0eb102a6065818102fa05c2037c591010200ac03786f70e121c343ae852513da02a44a042b190364a2435685a6855f058c84342ad8e42141a08fc6dd023d04261bc81088557172c59840e18b8a038203fc5cb17090196032807e855300340b640db8206036a153c5c5231d09362e28602843f17149f0420d8b8a4ec20ebc5cb03ad004e035801281d70c8c0754173840a05ca0f6c4530d9d05be369816e81cb0a7c07241eb885a0fd464041b7814e238a0b3ca4102c2059c1ad814e83230d6c5614157946e04dc2698a3c82a310b46828508822f212c0ec8c7681df016c753404b8772012a06cc50323f6035a059c03f036d022e0d4812a80730e4c06582ae805b223c006801924ca0a94011c295046e07fc4fa40198b8a0f04011802d27c246241de801900722f4c4d98549027223cc0a883b9049900e6016801907821aa401c86c70b8a4f842ee895d21b10066011802d0b8a462418583df06464f841de8019078200341a4834705a200ec68b85c50bda26cc5e9805580e2083402a80ef1a7636741d18d9e80ab02e408790d3029900ee2e28ba50bba10bc0238c5502f20af45e98320805b00641e0803b02060a941a48347016600b417a82bd018100b601d8103079a008c1528347077a015405981170b0a160c00c808b0b8a13a4249819b22f203640fb933b005a447c5af4117a7c6145c0f48403236d02ce01d82a506920d1c081801901662ebc05e40b38b8a14d405940558206015208acee11926414201dc3cd078216141ea81ed0075008e1e885c527c24caa00cc3c1100a00643768191077a26cc37786b30d6a0f040f58049076e09340118111022e045409c815706420d244fb90b70dfa08b20f5c019032218041ef419180321bb4995411d97a60c7a00cc0190b8a177430183c1100a02361e686a8803317142ee8603079a00642e282a50bba180c2c28583011a0a7c1a383c103da04740fb842104a209d410f411d869217148db811d018e0644782827c823b46dc1a38d0d03d6095200cc5c5054a0d2416885dd0c0616142c1808d053e0d1c67083c1100a0a845bc8019008a012409a892b0239087e2e284210821047617c85dd0c060a8400685ed054e4362059c0bd07da01861e68410805b0f0439285dd0c060f44217803f0b0a0f041528275018a031c12681d1005a01845b880bc80c30fb4030402d8b0a160c2ee88b9023a048405e80b3045a00b40f4821f0f15005e00b845a854f13f40188731054e0aa40778593086a1f1c3a8908d1d8d0aa63988dc3251e42346e889ad1be50a9e01887311a7e4a3c84683b519dd0186128834680030004030422f800208ba0d8c001036108c6000823082ef00040bb41878002061a004c009077500a600480288547002425b429d80021a9213bc001134509c600086b084cb000422240c180120302131c0090885098600083fc84af00242cc417b801205ea12ac00913e5094600488c2849f000444c419d80020672070c00101c1092e00088e0848b00043d94243800223ba11cc0091129)) (q (ReplayFast.packedGroup 6 0x57c045808f097e01d401a88a10306082c3f587ed0fba1cd404e83e10822027c058c1a90369027601484a101330ef40b0408b8046057c245802900ea0fac04c8411081a137426d816904e246940ad808a813300a41f583c1077e057c24583b307720edc0cb817b039608e401a84bd086e22843f787cd08c9008e04c8022813720dc3f093cd104a026a04cc0cf013202c461a809d012203444c4839512ae261c0e4899081a30d6c4ec8ad1107e2b32067c091146a02f643980b38c52071a058c09d012210ac5658ac3016212f427184d513ae2b1432f8183087207544c240b1813a10ac56187fb146a0d6c4c2409d812210ac1de8acb11b2125451a93bd13ae4c2c4c2409b8be6194204cc6e3071a10ac52093bd013211f424a85f30be2026c31b835b012226444c28c3506ae197c4c4409b9482261c5fb93b6813329043718091277a11f424a8099132226144c38c350c6e3a5c4c4409994821b8c4cf879910260d6c0488ad1158630d49e68acc812b0e4431f92ee8123088404884e5027602544798226812b0244272810c8123172c2708999012a1ba42ca86210c461a748e88257077e024204ac4d70dd214540f2866b0d361a743108833034502362e9884e800b0014365803c810f0cd483b40818796109407e8d39000a100c76488190f4a1d7413a8e811d563b6463f83031d1901f6350800e80db262c0a7842d002d019e06f800e80cb09ac2f1406184fe003a028c42d0dc22ccc3f8881720d61fac3c490d10fee060c26182150726174c06580390ea643c40f7887524a22fe4028855d0102028c29f806d00dd017e02a89c7085a044a02dca35004607cc4dc403388061a5c01786210c463424349868d106500be15084e709b6138434b805b005e09fc1fd83df08fa100c25e827d09f60a6c61c8267077a01f4038800900aa033c0158ee9049100be1fd805b07be1384017803309d9016e1e984e708060fec26d84e10d1a1a4c34b805b005e13b4460827d1872306c21083bd08c224cc02f89e903ca23244d98c9700461f0202fcc1b06be192418b8201001e080c4d981af00e200dc004876125d6008a02dc40309b6138434b827d053630e414883bd09da20340e7403388ea125a003c00700650006003800080ab001c02f404b800e0a02023c00703f900fe00382768077001c8614037800e254a01ac007048900be0038568805b001c49a4029800e3102011c00703c1007600381b28037001c47d4019800e17aa00bc007131900560038ada801f001c0b6400d800e4e1a004c00700be05342168a82800f00240038017054a039a004c007054a02cc0068019013a005c00381dd09de00d400d4007854a007400b8007054e003c35180370796481c28b81e7011a152414b80070a2e07a40f3801d002e0a9c00786a327c60fec1db83b9006e1bb412685d9006a005400482e704a609b417b803a803b005c00386ed049a176400c80150b8a0c2c01183df210600740434023800e0d1c1a486ed002e09342ec85db041a00d41dc83b701ae0afc01186fd265e0bd2011c017000e1bb412685db068e0d242ec83b701ae0afc93b8019012a0f2c00b80370032097c0c74007806a05ac2e28015000e105c20884e9095a005c011830b014e0f7c1f98019092e2dfc0728200804700d401180f917a600b2011c0fb0019001e4478007097a00d40068019013a393c0ff8236800f00542e28413000e0edc61180190129001e1dc8017041a00d40068019000e008c04e932f05461f0c7de4023800e00d40b583b9002e00dc01a8019068e34340ce934d0fb60a4c12a4007801a006404e8023092e00542e280071a2e008c00b800d003217b4195914913660d241688054800f0ecc00b80670616001a011c02302b2005c01b811d00460f2c1e281590786422400a85c508260edc1dc8017041a00d400c816b00522cbc670804704c6054c2234023806a003400c8347005e11f4011402f911e1522015c0710486053200bc2a50b06161413d83490b8a0f44025851703ca03640818347053e4f8c26a90f50dda158c168830b006a00542f685fd00c2104401f801705ea3434139858900ca00ac017805b19260a5c7f7402f806a2aba015c035002a00bc015805b113a36f2032c03500162274032406184f60f4402585830b0a0d2428b81e501b2005442b80588097160c2c2827b0692171400a804b03e203648a380150b8a0182025c27b0b06161408183490ac6026401a816b003200542e2820100960ba43ed80950821012e13d85830b0a040c1a4856301320a7c1858347006a005468b804b254a026c00e801f033e066c45d830d05e9026e1a482d10b8a0f441a380350bda46340cb8b7109d243d43e180bd1366162408a4099806a05ac081830b07a20d1c2c18585003207dc189815502b222ec459819b0fb613a416e4035806a47a41528099111e04e201ac03523d2003400c8099054a0a7c04e8229065502661e58098806b0a9404d80370132005401a834916460bac17790dd039a0fec1a383210796034201ac34901320f2c04d830b016204e401a820d25f64f5c19191e90b8a0054006805910ae104c25e8441049d02c604c83b723d211f44d98347078608d405840d1a2f6097a04dc3cd0133171400a84110032105c26e8c3904f900d617c82d1002a17142f680651a4634ec6cf8099006a) (ReplayFast.packedGroup 6 0x4af49da801f186a238a002c0c70122008403a862905a20f4414d83cb092a11f400283cb00420f4405b80c704ea024403a862905a2319414d84950a1a135420186a1214a238c0db81f9003e018c0cf86c501d6337c7af807b00a900160088e19251e01540388665000a0dfc10c8e21012e4f3a010c0c707a20a6c04880c5079602dc13a802101060d1c09d92e9032a0444168932f16564d340708495006a3964201868f155e4a3c0028054806b408c32c402181c200d45bb8349068e07445b882f5057a23c401083d10aad016602a8011015e088c6138a78808700440768003104e01b40998135008606ec05a81bf018205e403382008087022c00880ed000601b409a8075104e010c191805920c2417c972800f09f60c64032887d1ec60edc12d4059802203b4001806d104e003c09a8133050a06f40bc826900b1022e00880ed000601b441380430646125c04584e3026a003c10e8617050e04f2045c01101da000c0218497043a01b409981bb014e0302036c0c7039a138c00880ed0006073425e8827001e1f9c00681fb07563e9c216910d00e221b46834043904e0c8c84882bd24ca01d402d83c5018100ee35082a88023022c53680110076453c535403b811629b40088971012229cc0388055277a11f424a818514d100464df80710022123c4b84011811629b404d8a69092a004453580430132299c02a808f012229cc32f810f019a1fa4154827f00e201d481d903d0b62319401d90390aea01b431981051e9218bc1338a5680db022c5368055013629a424a8071012229cc0218cd1002229ac04c8a670ba2043c06682a9040e1b6c32f808f035a0d5438e8a5701ea099c036409b80aa0044535808b14da010c04c8a670ba20244539807102de25c204cc08b14da0aa40488a730cbe023c03883bd0d4229a41f08439090211aa021c071011629b40488a73002229ac02a86db021e10ac53383bd14d218dc8728481013500460458a6d011e043c02a8c3509aa299c2158011011629b426a897100aa043c61a8a670856023c0488a73008604a4730408f811629b40488a73011e13444df408f811629b40488a73018e131471b8a6a8117022c04784cb14e5023e04584cd11be26fa045c97100aa043c87687ef0faa01c40478055021e10b410a80710db6022a047c3bd198d022e53380cd0ba21072036c09f00b10186466850880b713ec007404b800604ec097812a8093081c10280b8808309040014035895e0bdc00140338c6e120423740239a3e1fb440984cf0cc20de48814017866618ea00ac2d10c5204bc0d0813b025601d472f8e611cca0f4c0198d2b0ede3972001c017000600544398a34802f000c04880b2802b000c04886290082005c5fb8a41006a1e6c395805500460054247835b11aa3b9c4ec4041802a04ec00b8a4100aa008c09b8bf703be43bc0b2815d0296000c0488e5f092a04ac568403580aa1b8c09b8015073a000c04884a72771005e00b80030122290c0118003012218a400a813712ae0e542688711208613544c44015802a0ef41ce8966802b000c09b8213012200d4020801515961b8c9dc84e3162d01060208003130a29049de84950321010636c8035026e01548cb93b8806b01d40018091008200d45654041800604dc1098091008200544c886e309c6290458b899e808301d401ac39d0006024427186290082008c322804a805f14243f7882520ed000e51e802f146a000c02a802311e6210a017c29b005e286a014c0c70436441467a84c900920a6c344827c8007000c51e84bd099612fc014806d006900a650b8a3d097e132c017800300aa28d401480ab139e276c4658ce906dd00a651e8055004628d42f087f70f42085c03a805b02d21174063802907c20fac08d8aca80b728d452083ab13c900be0018a3d005e12f425f806100b601b6992866b0532276a02dc061147a00bc2658003006b27842fa845c805f01540118a41147a122c28087eb21a204dc878822b110a02a44b54003948204dc51e8055091600bc00185770bf100be51e820b00aa008c2668801110a22043f688130342042402d8a3305361c8450d4003947a082c02a8023099a200401a88851102000c24587f1102e1fac3ee87b721a2290c036802f0b7220443ba8c27146e022c1548a1b073a02a419c408b81c617a48bc83bd0eb628ec51c83e1094100be51e8055004620043f888170dc201d459f85f702ae286c2e680e320921d6c017904080db28f402a86e10046173c2fb85910b1a163c878811b10ba286c51b9179147500d609b8055147a122c1058023056215dc2ba80350cf6133440087f1102e1fbc41286e11102221483b878d0d5a18cc51c85f72146163c08d83bd146d00d631481a1038d000e17c81a102760c9c1a28002805313740c981cd096a15fc20a40239482008c0368161005202440b4803508fa053c0c2808f09aa1fec0b3406d8052125401ac023005202440b493bd21c202ac51a930b029d00a6011815f0916022c04784bf00da0ecc01a81690cbe00a40b08637087220dc23281f50f9e17cc4148c9e80530ef401440358766057c25f8029068200d4450818304161fb439a80b111421fbc3e684bf091602740d584670872026204ec1832272053a036c023013a01b40b480c7055501b6011815f0116023c245802900da061404c409d8046))) (q (q (ReplayFast.packedGroup 6 0x6c14d801700e20cdc008849100aa1b8400a8393004e224c3bf9391008a00aa013c01700e20cbc24880550372015c010c88b110e02a200dc019012201d400b8055138e00dc038812900363e9c47280310536224c5459395002a297c2e982470efe2a0a00dc091111e01c401b8017031603e42a4804f00164ecc17689652122293a00cc01911be0044048801700e20d2400d886d0922011c02f401b802e000c00c801106620d2404888df0159006614c8017012200644e3804100e200dc0018127031601d402a829b002a174c00d8a77264a297c32e8375230e0b841838a83006a293c24d82288037024400c89c70536005c0208071006e000c09386eb0316136c09d80ad25d601dc541802723e62e1c00d86ce80331bac00b809100ea00b453b8b850cda01c402084bd09ce124412587ef104a195431886cf00e2005c2488041097a092c3f788250caa1ab4086894703be015437081750fd643440c5896502760b848f9813f023e0a6c00a80190ea60a241de8021029900b614c802d012201d40388017008212449ac8033068a474418a805b00c200fe01f806385360052030c09100ea4d648e8831500aa1b84001818b024e461c14d8055002a126c540814d1136225c028405b802e12440018055006a0434170829b002a00fc1ba80ff112222340288a5c807f0154089886f10d6017c0544033802e01c42488041021a00fa016c091097a043409d80550dc2000c00b80710082223c4a3824b02ea077c0a487eb05c2434414d80150ba61d4c144802101fe0b1408940218ba630c45fc806b18da15dc5cb89ed0ead005e016805b00e2004401089790172015444780170c7600cc00183230086209c4bf895502160dc44b7405b8022015405c802112f210b4447926c80430084016c29b0059008602a809112fe1b5405c8011042601849dc805b12aa018c010897680c70154048897f0daa02e426a8c35162e25ca02dc01101720154048897f0daa01849dc87991026453c02d4061802202444bf837f0109016e917897680af015421688e480a70a54156404d852a43b2016c04d002a02e4065805512f2218443285d3005a10b4038888f045e14240a881eb00c2458429f85750fd643443c4875300a601ba026c0150de202448708c9522ee12544aa897f00961ebc02a807112ee25d40e0896c808f000c0938335007d011628487ed0e6a13348f680bb01d20aba01fc549006a013a01ec52d010d00ce1c6842d042a1b5c24591710996303c46580d50bf21fac326867d0bde06b2018c4db185d00b610a8211017100560078015145201c40488a2f00aa325446c8a27144a25a414b8184802b003c4b4814300aa10b410a86e1006226dc26685070fda1cd43f787cd02521234016800302761d9c50f80f3145e01fc00a8468805b050c01889b7099a0154370842d0252045c05d80e9042a141c24687eb09fa00cc50e833f1126287c1c78023030228bc16180570dd6058c5128549005a013a019c143006226dc26680550dc210b409482150a0e1fbc395848d04f201c2018c031053228ba018c9690aa6132c3f787eb0faa1f740388bd9143a17d4513803100660cfc1148a24806301c45ec8a1d0cf6050c10a80550dc2000c31492eb025a289401a90f480430dfc26887048017002c1e583d10806070c2058275008a00d416892e9269a0444010832305de08c42ab89df0f0e0b04128803d0122001424a84d500aa01c436d803100c625a44b6897712ea25542e9809480632a2431b805a80430084018803da6560072018c00b07960f440648080805b00d4932807313e2075a005c03100e2002c0108075097a00d4168847d024a09f412c802d053600f496a803f077a00741e58f5e807b002c010803d024a11f425e803100e200b414d807504fa2cac6868035053a4704586852f0a6a431c9328a3115c61bac0f6403f80aa239401f80b900c225a2016c075001e004427d9265005a44b43a0403f80e2015447281b9065e018450e40318016008424b400b807a0f44069803505a20494191807505de0ba41188d0d007e0cfc1d48047092a135413e8be7006201341fd800b13bd01361e5841080170d2c26a809109fa12f41f083fb17e6155c0058419045a19c430f863100b6018c05c843112aa25dc078804c80c7015403886db08e2270c98a8a4a80b72a244e68a91168225fa018c075000a09f424a8031161a470429785350201011e01e803f075200d468682ef00ea011c5c286990cd20a72023c035007a00fc24b83a9067e343417482ef00ea13a430781db053609f48e08b0d03d900fe01a82e900ea003c02d800510fd00f6271849709ba0ef403a827d18720f2c03a84108063001424a800f04fa1ebc049400b80621cc4005803d1a6a354437f8d80807b4a3c69f4035806a157c01a813b007a06f423b8496807b00d409d81c3084601d499581b1051e09f201ac13b079601d42754021800a00fa00fc0910179003614d8a2e800b0f2c14d800500e2024424a847d00ea00340088411082e0f8426a801f012e0cdc279823312ed007e1308011008e0e943cd8799104a204c332845b06b6270c7108310801b138c20b400580420f4c1e583d1003e12540488c6521ae0314063829b00ea18a41688005269a0bbc595893b01ba14345578869007a46a44a585f30019007e0488c65092a) (ReplayFast.packedGroup 5 0x28c011802b1062440a015c0cb0ba60e4c86887dd058643c425281450b2e05c200fc0cb003d009e065818b00aa006452f8bdb003f0de400f8023825211fa00fc37901960e4c36a801f10761a1a00fc73903c6057467c4019819601542e981a103162f8412c8019020e1db40a48739149e224c78f82248027032c003889f1146005c0c58055030605f40bf81811516297c5f080190eda4344391881501ea03dc92880a3034a01a400986f50f5a1d1c21e93a101dd006e0d0829480230a6c002400f80aa008c0318d1f0fe2205c83587eb21a2133c36a85d3011a21d40f780cb21e24944145853f0aba49543af87550df22e5c2be832f0c7212440174007800a001c3d790f3064601c400b800f0092438424a80550db6203c09491871495003e00286f10002004400b800500e21bc424790e1192a45dc24a800e802345dc4e6400f80aa27140c289c2800f007c002c00f0002005c0388007000a0044052930b0225003e00d8007000b4ef4002800e803701c400b801100aa267c3cf87bd00360d6c4e183bd184e270200dc071002e00449858071002e004402a899f0f3e1ef40008665077a309c53f4007802e0044000800700362a5c4e3930b00e1006e008801b066e01c200dc011041e01549a8879f0fe601342a980a4800f01d4008800100aa006c01380bf02463304063800706da1e5c868801904f9001e03a8323000e32e2013c011002e009c4368070804f006c03a80110002005c02a842d014a0824265848d06fa1d040018323031a001e0038ca080370044000801700aa006c013842d129a0292013c01b003a000454b80550022005c107916f0f32204c03e805507d648bc545401b80aa004400b820f22de1e6c3ea8043111e49b400d803b077a0fac541846d1515006e02a8011041e45bc3cf87bd00b1006612c826721e20052000c8df004e004400d83230032024400b805500e20d1c00089c702262e2c31d400180220c8c000849111a50006008809100ea01544cf879f0e7204a41ad8a830002449426d93630d3e0bbc1704001825202440088a8b272a334c9b18c2905760004760402780360c8c00c80170122062c03a8031067e223c0388027005602fc5458a4f030604a402e80cb00c500ae01b833f06460154015842d26020462015c071067e0154012888b110e29340158118804f271c02f80251375006e048801700aa006c0388491004e044c28487f70f42267c01f8010804f006c00b8071092201d40138549005a00c406184cd0252228402781730016343404f8769077a2acc209402d802e01c424888d3002100ae0288062804f006400b8071066e004404880750062)) (q (ReplayFast.packedGroup 4 0x43441808147105a18d43198706803302fc02a86d50d0620e440b93cb077a29e2009c0710536123c0c58055018e17d400588d1151604940c28743150643d4527400b8436031c882800b11a100360008007152e005c002807100aa029421688b1116a1244054800c801f001c00081a1052a001c000800f152e029402a90ed0fee004c5328181085a22c445a80170316001400680a90072059443a40138002003c00380a500aa2a5c21686e1116222d40d080170316001414d80530029003e00b8007001e00040d08187017e015436a818b000a123489781290fda1cd467c80ff00260e04001889302820462009c055002e001c0078005025200040d08187031602fc24686d5225e1fb439a8cf901fe0a6c00a85d30fd643441128c1903b201e4044400f800e001402a800f003a10b414d80150032032c0094019830606045458a5f07d60ef49094013800206840038055001e0a5421681a7002e062c00283930ba6004c112873321a20b0c1458149029608fc5278009140e012a009c0550ba606840c583791e3e297c4498019149e2a2c0a483590cbe041c3f291e0801f015436a81a1002e001c0c580050002003c00880150ba6032c00d8013004e2a2c32f801f14be008c78f8893149e0a0c038402380aa062c451865f003e032c44f825d0142) (q (ReplayFast.packedGroup 3 0xc449833f0efe03e4005800923864d5c3f5864d0601002602a842d04860022005c05501fe10b400c40038bea015400a80710922000c0208029097a4e7c243811f0fde1fb41bb88251026195c01e85f30032002c87a814d112e226c3c0401980aa03fc448888d0151003e0008017000a001c0078071092200fa009c001002e01c4006800500c60154009842d17b20462009c49100aa00940108118800300140078007138e0034000801700e2004c52f8bdb0536123c44f88a3017e015436a818b002a174c06585f5151613140c2818915060a0c52780190b5e16c400d910306ee1dfc001401b81960e3c41d883103c6) (ReplayFast.packedGroup 1 0xaa005c002800700ea062c00686d50002004c0388491001e004400a85d30bea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29093 : (runProg 6 (evenMask 217) (s29093,get4 s29093 0) p29093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h42 h58 h76 h82 h84 h86 h88 h94 h99 h100 h102 h104 h106 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,Z7743,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z5168,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1958 102),(R (R Z6231 u58 58) u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u88 Z2903 88),(R Z7018 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4197 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,(R (R Z5298 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u42 Z2245 42),(R Z6514 u94 94),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3197,(R (R Z7195 u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z406,Z4763,Z406,Z406⟩,⟨Z1356,Z5738,Z1356,Z1356⟩,⟨Z2475,(R Z6687 u58 58),Z2475,Z2475⟩,⟨Z3325,Z7341,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),(R Z4966 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,Z6054,Z1519,Z1519⟩,⟨(R (R Z2673 u20 20) u36 36),Z6842,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3579,(R Z7632 u58 58),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R Z7798 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z794 79),(R (R Z5211 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u99 Z2016 99),Z6286,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2998,(R Z7049 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z249,(R (R Z4238 u20 20) u84 84),Z249,Z249⟩,⟨(R u88 Z1217 88),Z5431,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2317,Z6546,Z2317,Z2317⟩,⟨(R Z3229 u94 94),(R Z7235 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z452 65),Z4815,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5833 u124 124),Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R Z6724 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7422 u58 58),Z3395,Z3395⟩⟩,⟨⟨Z671,(R Z5011 u76 76),Z671,Z671⟩,⟨Z1629,Z6118,Z1629,Z1629⟩,⟨(R u113 Z2738 113),(R Z6877 u58 58),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7663,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7828 u104 104),(R u65 Z63 65)⟩,⟨Z934,(R (R (R Z5233 u20 20) u84 84) u124 124),Z934,Z934⟩,⟨Z2121,Z6342,Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R Z7111 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4470,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1267,Z5541,Z1267,Z1267⟩,⟨Z2351,Z6610,Z2351,Z2351⟩,⟨(R u127 Z3255 127),(R Z7253 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4882,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5870,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2544 49),Z6767,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,Z7448,Z3464,Z3464⟩⟩,⟨⟨Z710,(R (R Z5065 u20 20) u84 84),Z710,Z710⟩,⟨(R u100 (R u99 Z1798 99) 100),Z6164,(R u100 (R u99 Z1798 99) 100),(R u100 (R u99 Z1798 99) 100)⟩,⟨(R u102 Z2793 102),(R Z6915 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3689,(R Z7689 u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1045 u22 22),(R (R Z5255 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2151 42),(R Z6448 u58 58),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3128 63),(R Z7154 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4722 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,(R Z5596 u124 124),Z1300,Z1300⟩,⟨(R u102 Z2388 102),(R (R Z6651 u58 58) u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3272 63),(R Z7283 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z569,(R Z4917 u76 76),Z569,Z569⟩,⟨Z1491,Z6000,Z1491,Z1491⟩,⟨(R u113 Z2621 113),(R Z6822 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,(R Z7583 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z737 15),Z5114,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z6202 u82 82),Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6979,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3737,(R (R Z7715 u94 94) u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3810,(R Z7751 u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z5179,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1969 102),Z6246,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2930 49),(R Z7026 u58 58),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4202 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z5302 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2252,(R Z6526 u94 94),Z2252,Z2252⟩,⟨Z3201,(R (R Z7216 u82 82) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4770 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5748 u124 124),Z1369,Z1369⟩,⟨Z2479,(R Z6699 u58 58),Z2479,Z2479⟩,⟨Z3351,(R Z7350 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z634 15),(R Z4974 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1525 u22 22),(R Z6075 u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2700,Z6858,Z2700,Z2700⟩,⟨Z3589,(R Z7638 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R (R Z7802 u58 58) u104 104),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5218 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z6298,Z2039,Z2039⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7061 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4243 u20 20) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5510,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2327,Z6554,Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4822,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1398,Z5853,Z1398,Z1398⟩,⟨(R u113 Z2526 113),(R Z6737 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R Z7427 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z683,(R (R Z5034 u76 76) u124 124),Z683,Z683⟩,⟨(R u88 Z1650 88),(R Z6126 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2745 113),Z6891,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R Z7670 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R (R Z7832 u58 58) u104 104),(R u65 Z70 65)⟩,⟨Z960,(R (R Z5239 u20 20) u84 84),Z960,Z960⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6406 u94 94),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),(R Z7117 u58 58),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,Z4502,Z300,Z300⟩,⟨Z1283,Z5563,Z1283,Z1283⟩,⟨Z2358,(R Z6626 u58 58),Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4895,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5915,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2551 49),Z6785,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R Z7469 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5070 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6170 u82 82),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6927,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3701,(R Z7693 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z146,(R Z4110 u76 76),Z146,Z146⟩,⟨(R u86 Z1052 86),(R (R Z5262 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6462,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u127 Z3152 127),(R Z7162 u58 58),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z354,(R Z4737 u76 76),Z354,Z354⟩,⟨Z1317,Z5638,Z1317,Z1317⟩,⟨(R Z2397 u106 106),Z6664,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3293 127),(R (R Z7291 u58 58) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z579,(R (R (R Z4922 u20 20) u76 76) u84 84),Z579,Z579⟩,⟨(R Z1496 u94 94),Z6012,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R u99 Z2632 99) 113),Z6826,(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3536,(R Z7590 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z744 79),Z5127,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R (R Z6207 u82 82) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6986 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3756,(R (R Z7722 u58 58) u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3817,(R Z7758 u58 58),(R u1 Z14 1)⟩,⟨(R u15 Z765 15),Z5187,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6262,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2946 113),Z7034,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4207 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R (R Z5306 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2261,(R (R Z6532 u58 58) u94 94),Z2261,Z2261⟩,⟨Z3214,(R (R Z7226 u58 58) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4776 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z5823,Z1376,Z1376⟩,⟨(R Z2502 u104 104),(R Z6710 u58 58),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3359,(R Z7361 u58 58),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),(R Z4978 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6098 u58 58),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6865 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3601,(R (R Z7642 u58 58) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R Z7820 u104 104),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5222 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6308 u94 94),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3018,(R Z7075 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4249 u20 20) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1254,Z5529,Z1254,Z1254⟩,⟨Z2338,Z6564,Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z480,(R Z4836 u124 124),Z480,Z480⟩,⟨Z1406,Z5857,Z1406,Z1406⟩,⟨(R u113 Z2531 113),(R Z6752 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3446,Z7432,Z3446,Z3446⟩⟩,⟨⟨Z691,(R Z5051 u76 76),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,(R Z6904 u82 82),Z2764,Z2764⟩,⟨Z3665,Z7676,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3907 u20 20) u84 84),Z7844,(R u1 Z90 1)⟩,⟨(R Z965 u84 84),(R (R Z5244 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2137 42),Z6426,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3092 u58 58),(R Z7125 u94 94),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z317 15),Z4538,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1288,Z5576,Z1288,Z1288⟩,⟨(R u42 Z2367 42),(R Z6633 u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3264,(R (R Z7273 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R Z4901 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,(R Z5964 u82 82),Z1456,Z1456⟩,⟨(R u113 Z2572 113),Z6808,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R Z7482 u58 58),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),Z5102,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 (R u99 Z1852 99) 100),(R Z6182 u82 82),(R u100 (R u99 Z1852 99) 100),(R u100 (R u99 Z1852 99) 100)⟩,⟨(R u63 Z2814 63),Z6961,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3716,(R (R Z7705 u94 94) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4142,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u86 Z1059 86),(R (R (R Z5266 u20 20) u84 84) u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2214 u35 35),Z6476,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u127 Z3163 127),(R Z7171 u58 58),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z371,(R Z4747 u76 76),Z371,Z371⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5661 u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6671 u58 58),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3300 127),Z7299,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z587,(R (R (R Z4926 u20 20) u76 76) u84 84),Z587,Z587⟩,⟨Z1503,(R Z6028 u58 58),Z1503,Z1503⟩,⟨(R u113 (R u99 Z2636 99) 113),(R (R Z6832 u94 94) u104 104),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3553,(R Z7613 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z748 79),Z5137,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),(R Z6214 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2862,(R Z6994 u104 104),Z2862,Z2862⟩,⟨Z3761,(R (R Z7726 u58 58) u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7766,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z5192 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,Z6276,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z7043 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4230 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1181,Z1181⟩,⟨Z2295,(R Z6541 u104 104),Z2295,Z2295⟩,⟨(R Z3225 u94 94),(R (R Z7231 u82 82) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4781 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5828,Z1388,Z1388⟩,⟨(R u49 Z2509 49),(R Z6714 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z7380 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),(R Z4991 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),Z6870,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,Z7649,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R Z7824 u104 104),(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5229 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2084 42),Z6326,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3025 63),(R Z7106 u58 58),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4410,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1260,Z5537,Z1260,Z1260⟩,⟨Z2345,(R Z6603 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z7249 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4857 u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1415 u20 20),(R Z5864 u124 124),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2538 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7441 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z695,(R (R Z5059 u20 20) u84 84),Z695,Z695⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6150,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6909 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3682,Z7680,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z5250 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u42 Z2143 42),Z6436,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3096,Z7132,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z335 79),Z4634,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1293,Z5583,Z1293,Z1293⟩,⟨Z2378,(R Z6639 u104 104),Z2378,Z2378⟩,⟨(R u63 Z3268 63),(R (R (R Z7277 u58 58) u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4908 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5982,Z1470,Z1470⟩,⟨Z2594,(R Z6817 u58 58),Z2594,Z2594⟩,⟨Z3505,Z7573,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z732 15),Z5109,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1859 100),(R (R Z6190 u82 82) u94 94),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2834 127),Z6972,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3724,(R Z7709 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4174,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1112 86),(R (R Z5288 u20 20) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u99 Z2229 99),(R Z6496 u94 94),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3175,(R (R Z7181 u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z385 88),Z4754,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1341,(R Z5707 u124 124),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6680,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z7332 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z591,(R (R (R Z4933 u20 20) u76 76) u84 84),Z591,Z591⟩,⟨Z1510,Z6038,Z1510,Z1510⟩,⟨(R Z2668 u36 36),(R Z6836 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3566,(R (R Z7617 u58 58) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z752 79),(R Z5146 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1923 u97 97),(R Z6222 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2884 u24 24),(R Z7000 u58 58),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3765,(R (R Z7731 u58 58) u94 94),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R Z7748 u104 104),(R u1 Z4 1)⟩,⟨Z758,Z5169,Z758,Z758⟩,⟨(R u102 Z1959 102),(R (R Z6232 u58 58) u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2906 u104 104),(R Z7019 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4198 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1142,(R (R Z5299 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u42 Z2246 42),(R Z6516 u94 94),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3198 u58 58),(R Z7197 u82 82),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z4764,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5739,Z1357,Z1357⟩,⟨Z2476,(R Z6688 u58 58),Z2476,Z2476⟩,⟨Z3326,(R Z7343 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),(R Z4968 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1521 u22 22),(R Z6058 u94 94),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u100 Z2679 100),Z6845,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3582,(R Z7633 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7799 u104 104),(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R (R Z5214 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u99 Z2022 99),Z6288,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z3009,(R (R Z7052 u58 58) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z258,(R (R Z4239 u20 20) u84 84),Z258,Z258⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5443,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2318,Z6547,Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z7236 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,Z4818,Z455,Z455⟩,⟨Z1394,Z5834,Z1394,Z1394⟩,⟨(R u49 Z2518 49),Z6726,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R Z7423 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z677,(R Z5030 u76 76),Z677,Z677⟩,⟨(R Z1630 u24 24),Z6121,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2739 113),(R Z6884 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z7667 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R (R Z7829 u58 58) u104 104),(R u65 Z65 65)⟩,⟨Z935,(R (R Z5234 u20 20) u84 84),Z935,Z935⟩,⟨Z2122,Z6344,Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z7114,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4482,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1268,Z5560,Z1268,Z1268⟩,⟨Z2352,Z6612,Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R Z7254 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,Z4890,Z512,Z512⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5871 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2545 49),Z6781,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R Z7461 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z715,(R (R Z5067 u20 20) u84 84),Z715,Z715⟩,⟨(R u100 (R u99 Z1799 99) 100),(R Z6166 u58 58),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R u86 Z2794 86),(R (R Z6916 u58 58) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3691,(R (R Z7690 u94 94) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1046 u22 22),(R (R (R Z5256 u20 20) u84 84) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2154 42),(R Z6450 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3137 63),(R Z7155 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4726,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1302,Z5597,Z1302,Z1302⟩,⟨(R u102 Z2389 102),(R (R Z6652 u58 58) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3273 63),(R (R Z7286 u58 58) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z573,(R Z4918 u76 76),Z573,Z573⟩,⟨Z1493,(R Z6003 u104 104),Z1493,Z1493⟩,⟨(R u113 Z2622 113),Z6823,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3522,(R Z7586 u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z741 15),Z5115,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R Z6204 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),Z6980,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3739,(R (R Z7716 u94 94) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3811,(R Z7752 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z5183,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1970 102),(R Z6250 u94 94),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2932 49),Z7027,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4203 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R Z5303 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2254 42),(R Z6528 u94 94),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3208,(R Z7217 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4771 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1370,Z5749,Z1370,Z1370⟩,⟨Z2492,(R Z6700 u58 58),Z2492,Z2492⟩,⟨Z3352,(R Z7351 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z643,(R Z4975 u76 76),Z643,Z643⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨(R u49 Z2701 49),Z6859,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3591,(R Z7639 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R Z7811 u58 58),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5219 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,Z6301,Z2040,Z2040⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7067 u58 58),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4245 u20 20) u84 84) u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R Z5519 u124 124),Z1235,Z1235⟩,⟨Z2329,Z6556,Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u42 Z474 42),Z4823,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1400,Z5854,Z1400,Z1400⟩,⟨(R u113 Z2527 113),(R Z6741 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,Z7429,Z3434,Z3434⟩⟩,⟨⟨Z688,(R Z5042 u76 76),Z688,Z688⟩,⟨(R Z1655 u94 94),(R Z6128 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2750,(R Z6894 u104 104),Z2750,Z2750⟩,⟨Z3639,(R Z7671 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3886,(R Z7836 u58 58),(R Z87 u82 82)⟩,⟨Z961,(R (R Z5241 u20 20) u84 84),Z961,Z961⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6408 u94 94),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z3068 u124 124),(R Z7118 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4506 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1285,Z5565,Z1285,Z1285⟩,⟨(R u42 Z2360 42),(R Z6627 u58 58),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3260 127),(R Z7267 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4897,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z5939,Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z6788,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,(R Z7470 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5071 u20 20) u84 84) u124 124),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 (R u99 Z1846 99) 100),(R Z6172 u82 82),(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6936,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3708,(R Z7694 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4121 u20 20) u84 84),Z152,Z152⟩,⟨(R u86 Z1053 86),(R (R Z5263 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2210 u35 35),(R Z6467 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u127 Z3153 127),Z7163,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z357,(R Z4738 u76 76),Z357,Z357⟩,⟨Z1318,Z5640,Z1318,Z1318⟩,⟨Z2401,Z6666,Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R (R Z7292 u58 58) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z580,(R (R (R Z4923 u20 20) u76 76) u84 84),Z580,Z580⟩,⟨(R Z1497 u94 94),Z6016,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),Z6827,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,Z7592,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),Z5134,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),(R (R Z6208 u82 82) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,(R Z6987 u94 94),Z2855,Z2855⟩,⟨Z3758,(R Z7723 u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7759,(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z5188 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6264,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2947 113),(R Z7040 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4210 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R (R Z5307 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2267 u36 36),Z6538,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3215,(R (R Z7227 u82 82) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4778 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1377,Z5824,Z1377,Z1377⟩,⟨Z2503,(R Z6711 u58 58),Z2503,Z2503⟩,⟨Z3372,(R Z7370 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R Z4979 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6099 u58 58),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2713 49),(R Z6866 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3602,(R Z7645 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7821 u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5223 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6310,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3019 63),(R Z7081 u58 58),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4250 u20 20) u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1256,Z5531,Z1256,Z1256⟩,⟨Z2342,(R Z6566 u58 58),Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z491,Z4838,Z491,Z491⟩,⟨Z1407,(R Z5858 u124 124),Z1407,Z1407⟩,⟨(R u113 Z2533 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7434 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z692,(R (R Z5052 u76 76) u124 124),Z692,Z692⟩,⟨Z1712,(R Z6143 u104 104),Z1712,Z1712⟩,⟨(R Z2775 u22 22),(R Z6905 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3668,(R Z7677 u58 58),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3931,(R Z7845 u58 58),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5245 u20 20) u84 84) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2138 42),Z6430,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3093 u58 58),(R Z7126 u94 94),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z320 15),Z4542,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,Z5577,Z1289,Z1289⟩,⟨(R Z2372 u38 38),(R Z6634 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3265 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4902,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,Z5966,Z1464,Z1464⟩,⟨(R u113 Z2573 113),(R Z6811 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R Z7567 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),Z5103,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 (R u99 Z1853 99) 100),(R Z6184 u82 82),(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,⟨(R u63 Z2815 63),(R Z6964 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3718,(R Z7706 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4146,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1075,(R (R Z5267 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u99 Z2217 99),Z6486,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u127 Z3164 127),(R Z7172 u58 58),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4748 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5694,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6672 u58 58),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u124 124),(R Z7321 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z588,(R (R (R Z4929 u20 20) u76 76) u84 84),Z588,Z588⟩,⟨Z1504,Z6032,Z1504,Z1504⟩,⟨Z2647,(R Z6833 u94 94),Z2647,Z2647⟩,⟨Z3557,(R Z7614 u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z749 79),Z5140,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),(R Z6216 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2871,Z6995,Z2871,Z2871⟩,⟨Z3762,(R Z7727 u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R Z7767 u58 58),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R (R Z5208 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,Z6278,Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4231 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5311 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2300,(R Z6542 u104 104),Z2300,Z2300⟩,⟨(R Z3226 u94 94),(R Z7232 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4782 u20 20) u84 84) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5829,Z1389,Z1389⟩,⟨(R u49 Z2510 49),Z6719,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z7381 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),(R Z5001 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6108,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6873 u58 58),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,Z7650,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7825 u104 104),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R Z5230 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u42 Z2089 42),Z6330,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3031 63),(R Z7107 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 Z287 86),Z4426,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1262,Z5538,Z1262,Z1262⟩,⟨Z2347,(R Z6604 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4858,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1418 u20 20),Z5865,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6759 u82 82),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3458,(R Z7442 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z702,(R (R Z5060 u20 20) u84 84),Z702,Z702⟩,⟨(R u100 Z1754 100),Z6152,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6910 u82 82) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3684,(R Z7681 u58 58),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4006,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1037,(R (R Z5252 u20 20) u84 84),Z1037,Z1037⟩,⟨(R u42 Z2145 42),Z6442,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3097 u58 58),(R Z7136 u58 58),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z340 79),Z4678,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,Z5585,Z1294,Z1294⟩,⟨(R u102 Z2382 102),(R Z6640 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3269 63),(R Z7278 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4909 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1471,(R Z5986 u94 94),Z1471,Z1471⟩,⟨(R u49 Z2596 49),(R Z6818 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,(R Z7577 u58 58),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z733 15),Z5110,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1860 100),(R (R Z6192 u82 82) u94 94),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2837 127),(R Z6975 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3730,(R (R Z7712 u94 94) u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z194,Z4178,Z194,Z194⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5289 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2238,(R (R Z6506 u94 94) u104 104),Z2238,Z2238⟩,⟨Z3177,(R Z7190 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z391 88),Z4756,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1343,Z5726,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6682,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,Z7333,Z3321,Z3321⟩⟩,⟨⟨Z618,(R (R (R Z4934 u20 20) u76 76) u84 84),Z618,Z618⟩,⟨Z1512,Z6040,Z1512,Z1512⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6837 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3572,(R Z7626 u58 58),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z753 79),Z5147,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1955 102),(R Z6226 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u88 Z2889 88),(R Z7009 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3769,(R (R Z7732 u58 58) u94 94),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R Z7749 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z5170 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1967 102),Z6234,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2912,(R Z7020 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4199 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1145,(R (R Z5300 u20 20) u84 84),Z1145,Z1145⟩,⟨Z2248,(R Z6518 u94 94),Z2248,Z2248⟩,⟨(R Z3199 u58 58),(R (R Z7201 u58 58) u82 82),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u1 Z411 1),Z4765,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1362,Z5743,Z1362,Z1362⟩,⟨Z2477,Z6696,Z2477,Z2477⟩,⟨Z3327,(R Z7345 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z630 15),(R Z4971 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1522 u22 22),Z6062,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u100 Z2685 100),(R Z6847 u58 58),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3585,(R (R Z7636 u94 94) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R Z7800 u104 104),(R u65 Z31 65)⟩,⟨Z811,(R (R Z5216 u20 20) u84 84),Z811,Z811⟩,⟨(R Z2027 u104 104),(R Z6290 u58 58),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3012 u106 106) u124 124),Z7056,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4241 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5452 u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2319,Z6550,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R (R Z7237 u58 58) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,Z4820,Z459,Z459⟩,⟨Z1395,(R Z5835 u124 124),Z1395,Z1395⟩,⟨(R u49 Z2524 49),(R Z6731 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7424,Z3417,Z3417⟩⟩,⟨⟨Z679,(R Z5031 u76 76),Z679,Z679⟩,⟨(R Z1631 u24 24),Z6122,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R Z7668 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7830 u104 104),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R Z5235 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2125,(R Z6346 u58 58),Z2125,Z2125⟩,⟨(R u127 Z3061 127),Z7115,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4494,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1280,Z5561,Z1280,Z1280⟩,⟨(R u42 Z2354 42),Z6616,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3257 127),(R Z7255 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4891,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5872 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2547 49),(R Z6782 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,Z7465,Z3467,Z3467⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5068 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 (R u99 Z1800 99) 100),(R Z6167 u58 58),(R u100 (R u99 Z1800 99) 100),(R u100 (R u99 Z1800 99) 100)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6920,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3694,(R Z7691 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R (R Z4055 u20 20) u76 76) u84 84),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1048 u22 22),(R (R Z5257 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6452 u94 94),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u63 Z3140 63),(R Z7156 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,(R Z4733 u76 76),Z349,Z349⟩,⟨Z1305,(R Z5606 u124 124),Z1305,Z1305⟩,⟨Z2390,Z6654,Z2390,Z2390⟩,⟨(R u63 Z3274 63),(R (R Z7289 u58 58) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z574,(R (R Z4919 u76 76) u124 124),Z574,Z574⟩,⟨(R Z1494 u94 94),(R Z6004 u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 (R u99 Z2623 99) 113),Z6824,(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3524,(R (R Z7587 u58 58) u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z742 79),Z5116,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R (R Z6205 u82 82) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6982 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,(R (R (R Z7717 u58 58) u94 94) u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R (R Z7753 u58 58) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z5184,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6254,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2940 113),Z7028,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4205 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R (R Z5304 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2255 42),(R (R Z6530 u58 58) u94 94),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3209,(R (R Z7220 u82 82) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4772 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,Z5751,Z1371,Z1371⟩,⟨Z2493,(R Z6707 u58 58),Z2493,Z2493⟩,⟨Z3353,(R Z7355 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z645 79),(R Z4976 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6084,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2705 49),(R Z6863 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3596,(R Z7640 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7818 u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5220 u20 20) u84 84) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,Z6302,Z2050,Z2050⟩,⟨(R Z3016 u106 106),Z7070,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4246 u20 20) u84 84) u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1236,Z5520,Z1236,Z1236⟩,⟨Z2330,Z6558,Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R (R Z7242 u82 82) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4825,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1401,(R Z5855 u124 124),Z1401,Z1401⟩,⟨(R u113 Z2529 113),(R Z6747 u58 58),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7430,Z3437,Z3437⟩⟩,⟨⟨Z689,(R Z5043 u76 76),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6130,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R Z6900 u58 58),Z2753,Z2753⟩,⟨Z3641,(R (R Z7672 u58 58) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3895,(R Z7839 u58 58),Z88⟩,⟨Z962,(R (R Z5242 u20 20) u84 84),Z962,Z962⟩,⟨(R (R Z2134 u97 97) u106 106),Z6410,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3080,(R (R Z7121 u94 94) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z309 15),Z4510,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1286,Z5572,Z1286,Z1286⟩,⟨(R u42 Z2361 42),(R Z6631 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3261 127),(R (R Z7271 u58 58) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4899 u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,Z5956,Z1452,Z1452⟩,⟨(R u113 Z2569 113),Z6789,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R Z7471 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5072 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 (R u99 Z1847 99) 100),(R Z6174 u82 82),(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,⟨Z2806,(R Z6939 u104 104),Z2806,Z2806⟩,⟨Z3710,(R Z7695 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4122 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1057 86),(R (R Z5264 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2211 u35 35),Z6470,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u127 Z3154 127),(R Z7166 u58 58),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z364,(R Z4740 u76 76),Z364,Z364⟩,⟨Z1324,Z5659,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6668,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),Z7295,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z585,(R (R (R Z4924 u20 20) u76 76) u84 84),Z585,Z585⟩,⟨Z1499,Z6024,Z1499,Z1499⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z6828 u58 58),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3542,(R Z7596 u58 58),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),Z5135,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),(R Z6210 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,(R Z6989 u94 94),Z2859,Z2859⟩,⟨Z3759,(R Z7724 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R Z7762 u58 58),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z5189,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1975 102),(R Z6266 u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2952 113),(R Z7041 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4222 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5308 u20 20) u84 84) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u100 Z2273 100),Z6539,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3217,(R Z7228 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4779 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5826 u124 124),Z1382,Z1382⟩,⟨(R Z2504 u104 104),(R Z6712 u58 58),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3373,(R Z7378 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z656 79),(R Z4980 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6100 u58 58),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2718 49),(R Z6867 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3613,Z7646,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R (R Z7822 u58 58) u104 104),(R u1 Z41 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5224 u20 20) u84 84),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6312,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3023 63),Z7095,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4251 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1257,Z5534,Z1257,Z1257⟩,⟨Z2343,(R Z6567 u58 58),Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z502,Z4845,Z502,Z502⟩,⟨Z1410,Z5859,Z1410,Z1410⟩,⟨(R u113 Z2534 113),(R Z6754 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R (R Z7437 u94 94) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z693,(R (R Z5054 u76 76) u124 124),Z693,Z693⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6144 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6906 u82 82) u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3670,Z7678,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,(R Z7850 u58 58),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R (R Z5246 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2140 42),Z6432,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3094 u58 58),(R (R Z7127 u58 58) u94 94),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4546 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1290,Z5580,Z1290,Z1290⟩,⟨(R u102 Z2376 102),(R Z6635 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3266 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,Z5968,Z1465,Z1465⟩,⟨(R u113 Z2575 113),Z6813,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z7568,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z730 15),Z5104,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 (R u99 Z1854 99) 100),(R Z6186 u82 82),(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,⟨(R u63 Z2824 63),(R Z6970 u58 58),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3719,(R Z7707 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4158,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5286 u20 20) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u99 Z2223 99),Z6488,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u127 Z3165 127),(R Z7176 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4749 u76 76) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5704,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6674,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,Z7322,Z3317,Z3317⟩⟩,⟨⟨Z589,(R (R (R Z4931 u20 20) u76 76) u84 84),Z589,Z589⟩,⟨Z1506,(R Z6034 u82 82),Z1506,Z1506⟩,⟨Z2652,(R Z6834 u94 94),Z2652,Z2652⟩,⟨Z3559,(R Z7615 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z750 79),Z5144,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R Z6218 u82 82),Z1911,Z1911⟩,⟨Z2876,Z6996,Z2876,Z2876⟩,⟨Z3763,(R (R Z7729 u58 58) u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R Z7768 u58 58),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R (R Z5209 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2002 u35 35),Z6280,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2958 113),(R Z7047 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R (R Z4234 u20 20) u84 84),Z244,Z244⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5312 u20 20) u84 84) u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2313,(R Z6543 u104 104),Z2313,Z2313⟩,⟨(R Z3227 u94 94),(R Z7233 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4783 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R Z5830 u124 124),Z1390,Z1390⟩,⟨(R u49 Z2511 49),(R Z6720 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z7387 u58 58),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),(R Z5008 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z6110,Z1606,Z1606⟩,⟨(R u113 Z2732 113),Z6875,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R Z7651 u58 58),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R (R Z7826 u58 58) u104 104),(R u1 Z45 1)⟩,⟨(R Z889 u22 22),(R (R Z5231 u20 20) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2102,Z6334,Z2102,Z2102⟩,⟨(R u63 Z3036 63),Z7108,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4454,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1264,Z5539,Z1264,Z1264⟩,⟨Z2348,Z6607,Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z7251 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4877,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1420 u20 20),Z5867,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2541,(R Z6761 u82 82),Z2541,Z2541⟩,⟨Z3460,Z7445,Z3460,Z3460⟩⟩,⟨⟨Z704,(R (R Z5061 u20 20) u84 84),Z704,Z704⟩,⟨(R u100 (R u99 Z1796 99) 100),Z6156,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R u86 Z2788 86),(R Z6912 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3686,(R Z7684 u58 58),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R Z5253 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u42 Z2147 42),Z6444,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3124,(R Z7145 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z341 79),Z4694,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1296,Z5587,Z1296,Z1296⟩,⟨(R u102 Z2383 102),(R Z6643 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3270 63),(R Z7279 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z567,(R Z4910 u76 76),Z567,Z567⟩,⟨Z1473,(R Z5988 u94 94),Z1473,Z1473⟩,⟨(R u49 Z2598 49),Z6819,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R Z7578 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z734 15),Z5111,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1864 100),(R Z6194 u82 82),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z2840 127),Z6977,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3733,(R (R Z7713 u94 94) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4186,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R (R Z5290 u20 20) u84 84) u124 124),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2242,(R (R Z6508 u94 94) u104 104),Z2242,Z2242⟩,⟨Z3186,(R (R Z7191 u82 82) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u88 Z396 88),Z4757,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1345,Z5727,Z1345,Z1345⟩,⟨Z2454,Z6684,Z2454,Z2454⟩,⟨Z3322,(R Z7336 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1513,Z6050,Z1513,Z1513⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6838 u58 58) u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3575,(R Z7629 u58 58),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z754 79),Z5166,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1956 102),(R Z6228 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u88 Z2892 88),(R Z7016 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3773,(R Z7741 u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R Z7750 u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z5178,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1968 102),Z6242,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2927 49),(R (R Z7021 u58 58) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4201 u20 20) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z5301 u20 20) u84 84) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2249,(R Z6522 u94 94),Z2249,Z2249⟩,⟨(R Z3200 u58 58),(R Z7215 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4769 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z5747,Z1364,Z1364⟩,⟨Z2478,(R Z6698 u58 58),Z2478,Z2478⟩,⟨Z3328,(R (R Z7346 u94 94) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z633 15),(R Z4973 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1524 u22 22),Z6063,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6856 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3587,(R Z7637 u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3861,(R Z7801 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5217 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,(R Z6292 u58 58),Z2038,Z2038⟩,⟨(R Z3013 u124 124),(R Z7057 u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4242 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5509,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2326,Z6552,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z471,Z4821,Z471,Z471⟩,⟨Z1397,Z5836,Z1397,Z1397⟩,⟨(R u113 Z2525 113),Z6736,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7426,Z3418,Z3418⟩⟩,⟨⟨Z680,(R Z5033 u76 76),Z680,Z680⟩,⟨(R u88 Z1649 88),Z6124,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2744 113),(R Z6890 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z7669 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R (R Z7831 u58 58) u104 104),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R (R Z5236 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6404,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),Z7116,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4498,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1282,Z5562,Z1282,Z1282⟩,⟨(R u42 Z2355 42),Z6624,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3258 127),(R (R Z7256 u58 58) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4894,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5887 u82 82),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2548 49),Z6783,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R Z7467 u58 58),Z3488,Z3488⟩⟩,⟨⟨Z719,(R (R Z5069 u20 20) u84 84),Z719,Z719⟩,⟨(R u100 (R u99 Z1801 99) 100),(R Z6168 u58 58),(R u100 (R u99 Z1801 99) 100),(R u100 (R u99 Z1801 99) 100)⟩,⟨(R u86 Z2797 86),(R Z6925 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3696,(R Z7692 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R Z4078 u76 76),Z141,Z141⟩,⟨(R u86 Z1051 86),(R (R Z5260 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 Z2158 42),Z6454,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3151 127),(R (R Z7157 u58 58) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z353,(R (R (R Z4734 u20 20) u76 76) u84 84),Z353,Z353⟩,⟨(R Z1311 u58 58),Z5607,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u102 Z2394 102),Z6660,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3292 127),(R Z7290 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z577,(R Z4920 u76 76),Z577,Z577⟩,⟨(R Z1495 u94 94),Z6008,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2624 113),Z6825,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3525,Z7589,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z743 79),(R Z5125 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R (R Z6206 u82 82) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z6985 u94 94) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3749,(R Z7720 u94 94),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,Z7754,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z5186,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6256,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2943 113),(R Z7030 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4206 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5305 u20 20) u84 84) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2258 42),(R (R Z6531 u58 58) u94 94),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3211,(R Z7222 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4773 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z5752 u124 124),Z1375,Z1375⟩,⟨(R Z2501 u104 104),(R Z6708 u58 58),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3357,Z7356,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4977 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6088,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6864 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3598,(R Z7641 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7819 u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5221 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6306 u94 94),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7071 u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4247 u20 20) u84 84) u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1248,Z5528,Z1248,Z1248⟩,⟨Z2331,Z6562,Z2331,Z2331⟩,⟨(R u63 Z3242 63),(R (R Z7243 u82 82) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4827,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1404,Z5856,Z1404,Z1404⟩,⟨(R u113 Z2530 113),(R Z6749 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,Z7431,Z3439,Z3439⟩⟩,⟨⟨Z690,(R (R Z5045 u76 76) u124 124),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R Z6902 u82 82),Z2755,Z2755⟩,⟨Z3661,Z7675,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3903,(R Z7841 u58 58),(R u1 Z89 1)⟩,⟨(R Z964 u84 84),(R (R Z5243 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2135 u97 97),Z6412,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3091,(R Z7123 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z314 15),Z4530,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1287,Z5573,Z1287,Z1287⟩,⟨Z2364,(R Z6632 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4900,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1455,Z5960,Z1455,Z1455⟩,⟨(R u113 Z2570 113),Z6806,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R (R Z7473 u58 58) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z723 u94 94),Z5088,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 (R u99 Z1848 99) 100),(R Z6176 u82 82),(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R u63 Z2808 63),Z6959,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3713,(R (R Z7696 u58 58) u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4123 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1058 86),(R (R Z5265 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2212,Z6474,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z7169 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z366,(R Z4743 u76 76),Z366,Z366⟩,⟨Z1330,Z5660,Z1330,Z1330⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6670 u58 58),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),Z7297,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z586,(R (R (R Z4925 u20 20) u76 76) u84 84),Z586,Z586⟩,⟨Z1501,(R Z6027 u58 58),Z1501,Z1501⟩,⟨(R u113 Z2635 113),(R Z6829 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,(R Z7605 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z747 79),(R Z5136 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),(R Z6212 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2860,(R (R Z6991 u58 58) u94 94),Z2860,Z2860⟩,⟨Z3760,(R Z7725 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z7765 u58 58),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z5191,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6272,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4229 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R (R Z5309 u20 20) u84 84),Z1167,Z1167⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6540,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3220,(R Z7230 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4780 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5827,Z1383,Z1383⟩,⟨(R Z2505 u104 104),Z6713,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3375,(R Z7379 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4989 u76 76) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z6868 u58 58) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,Z7647,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R Z7823 u104 104),(R u1 Z42 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5227 u20 20) u84 84),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7102,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4406,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1259,Z5536,Z1259,Z1259⟩,⟨Z2344,(R Z6568 u58 58),Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R (R (R Z7247 u58 58) u82 82) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4855,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,Z5863,Z1413,Z1413⟩,⟨(R u113 Z2536 113),(R Z6756 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R Z7439 u94 94),Z3455,Z3455⟩⟩,⟨⟨Z694,(R (R Z5058 u20 20) u84 84),Z694,Z694⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6148,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6907 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3680,Z7679,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3982 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,(R (R Z5247 u20 20) u84 84),Z969,Z969⟩,⟨(R u42 Z2141 42),Z6434,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3095 u58 58),(R Z7130 u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u79 Z331 79),Z4550,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1291,Z5581,Z1291,Z1291⟩,⟨Z2377,(R Z6636 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3267 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4907 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1467,Z5980,Z1467,Z1467⟩,⟨(R Z2593 u82 82),Z6814,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3501,(R Z7571 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z731 15),Z5107,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1858 100),(R Z6188 u82 82),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2826 63),(R Z6971 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3722,(R Z7708 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4170,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5287 u20 20) u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u99 Z2224 99),(R Z6494 u94 94),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u127 Z3166 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4751 u20 20) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5706,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6676,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z7331 u58 58),Z3319,Z3319⟩⟩,⟨⟨Z590,(R (R (R Z4932 u20 20) u76 76) u84 84),Z590,Z590⟩,⟨Z1507,(R Z6036 u82 82),Z1507,Z1507⟩,⟨Z2658,(R Z6835 u94 94),Z2658,Z2658⟩,⟨Z3561,(R Z7616 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z751 79),Z5145,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,(R Z6220 u82 82),Z1913,Z1913⟩,⟨(R Z2883 u24 24),Z6998,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3764,(R Z7730 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7797 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),(R (R Z5210 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u99 Z2015 99),Z6282,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2961,(R Z7048 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z247,(R (R Z4237 u20 20) u84 84),Z247,Z247⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5420,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2316,(R Z6544 u104 104),Z2316,Z2316⟩,⟨(R Z3228 u94 94),(R Z7234 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4814,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z5831,Z1392,Z1392⟩,⟨(R u49 Z2514 49),Z6721,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3394,(R Z7412 u94 94),Z3394,Z3394⟩⟩,⟨⟨Z669,(R (R Z5010 u76 76) u124 124),Z669,Z669⟩,⟨(R Z1628 u24 24),Z6112,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2733 113),Z6876,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R Z7660 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R Z7827 u104 104),(R u65 Z62 65)⟩,⟨Z917,(R (R Z5232 u20 20) u84 84),Z917,Z917⟩,⟨Z2109,Z6336,Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z7110,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4458,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1265,(R Z5540 u124 124),Z1265,Z1265⟩,⟨(R u42 Z2349 42),Z6608,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3254 127),(R Z7252 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4881 u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1421,(R Z5869 u124 124),Z1421,Z1421⟩,⟨(R u49 Z2542 49),(R (R Z6763 u58 58) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R Z7446 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z708,(R (R Z5062 u20 20) u84 84),Z708,Z708⟩,⟨(R u100 (R u99 Z1797 99) 100),Z6162,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6914 u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3688,Z7685,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4038,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1044 u22 22),(R (R Z5254 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2149 42),(R Z6446 u58 58),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3127 63),(R Z7153 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4714 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1299,Z5595,Z1299,Z1299⟩,⟨Z2384,(R Z6647 u104 104),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R (R Z7282 u58 58) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z568,(R Z4913 u76 76),Z568,Z568⟩,⟨Z1490,Z5990,Z1490,Z1490⟩,⟨(R u49 Z2609 49),Z6821,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3519,(R (R Z7581 u94 94) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z735 15),Z5112,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6196 u82 82),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u127 Z2841 127),Z6978,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3735,(R (R Z7714 u94 94) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4194 u20 20) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1129,(R (R Z5291 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u42 Z2243 42),(R Z6510 u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3192,(R Z7194 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R Z401 u104 104),Z4760,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1355,Z5729,Z1355,Z1355⟩,⟨Z2465,(R Z6686 u58 58),Z2465,Z2465⟩,⟨Z3324,Z7338,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1516,Z6052,Z1516,Z1516⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6841 u104 104),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3577,(R Z7631 u58 58),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z755 79),Z5167,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1957 102),(R (R Z6230 u58 58) u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u88 Z2898 88),(R Z7017 u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3774,Z7742,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29093 ok29093)
