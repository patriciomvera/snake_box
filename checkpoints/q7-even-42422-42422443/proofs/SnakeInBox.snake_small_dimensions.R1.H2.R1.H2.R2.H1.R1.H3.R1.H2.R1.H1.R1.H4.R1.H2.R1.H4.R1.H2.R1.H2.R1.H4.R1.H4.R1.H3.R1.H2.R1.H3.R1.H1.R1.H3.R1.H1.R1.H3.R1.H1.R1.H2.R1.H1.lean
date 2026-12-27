import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s20454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565196386356) (lf 57349) (lf 57349)) (node (lf 11745452199) (lf 122608700719172) (lf 11745452199) (lf 11745452199)) (node (lf 68725987057693) (lf 972868784883204134) (lf 68725987057693) (lf 68725987057693)) (lf 3359007)) (node (node (lf 9597722763) (lf 107764958093380) (lf 9597722763) (lf 9597722763)) (node (lf 134152768102564) (lf 134153237332072) (lf 134152768102564) (lf 134152768102564)) (node (lf 24160108649) (lf 909824988512075826) (lf 24160108649) (lf 24160108649)) (lf 3244369)) (node (node (lf 434205) (lf 1004400584444756004) (lf 434205) (lf 434205)) (node (lf 11806492703664705568800) (lf 7231862344203410636812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980549861) (lf 990902974870536252) (lf 16980549861) (lf 16980549861)) (lf 85771570872336)) (node (node (lf 1237135) (lf 1004410480989077554) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 1098955282677858316) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140754468896988) (lf 117658213859356))) (node (node (node (lf 2483101701) (lf 7600923351756606799930) (lf 2483101701) (lf 2483101701)) (node (lf 131954281660560) (lf 122609103142986) (lf 131954281660560) (lf 131954281660560)) (node (lf 1827035) (lf 828755795293700138) (lf 1827035) (lf 1827035)) (lf 3260715)) (node (node (lf 1206980094371930116) (lf 1004411577682149384) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1515577) (lf 738665109706276872) (lf 1515577) (lf 1515577)) (node (lf 200119438647402) (lf 972878680487854136) (lf 200119438647402) (lf 200119438647402)) (lf 3318163)) (node (node (lf 466977) (lf 1004421475165995044) (lf 466977) (lf 466977)) (node (lf 14430101703) (lf 7453286323483111211020) (lf 14430101703) (lf 14430101703)) (node (lf 16577781943) (lf 7248609340) (lf 16577781943) (lf 16577781943)) (lf 138548129792016)) (node (node (lf 15100813469) (lf 1004411580903374904) (lf 15100813469) (lf 15100813469)) (node (lf 120410953375891) (lf 828752496758816804) (lf 120410953375891) (lf 120410953375891)) (lf 1958079) (lf 105565196386356))) (node (node (node (lf 1006706695) (lf 117660629778496) (lf 1006706695) (lf 1006706695)) (node (lf 837769598330101906) (lf 122610311200848) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 942183) (lf 909820588586516522) (lf 942183) (lf 942183)) (lf 3326269)) (node (node (lf 5301723143) (lf 1004396184787566604) (lf 5301723143) (lf 5301723143)) (node (lf 1126004372998013082) (lf 7231952413996934955016) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1974385) (lf 7969903268128231079992) (lf 1974385) (lf 1974385)) (lf 3260777)) (node (node (lf 14698127515) (lf 909832139229970470) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 882782497342455820) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389615731) (lf 990900776921169990) (lf 8389615731) (lf 8389615731)) (lf 131951059927056)) (node (node (lf 56628540137479) (lf 122608700391484) (lf 56628540137479) (lf 56628540137479)) (node (lf 135804116164759) (lf 7748515306650433257508) (lf 135804116164759) (lf 135804116164759)) (lf 17248952545) (lf 138550948364346))) (node (node (node (lf 1122313) (lf 8855401038958056620110) (lf 1122313) (lf 1122313)) (node (lf 33538930286629) (lf 1099000918718709842) (lf 33538930286629) (lf 33538930286629)) (node (lf 7986815079) (lf 9002839868166017318962) (lf 7986815079) (lf 7986815079)) (lf 3211591)) (node (node (lf 9731940489) (lf 972882532268441612) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 7748515291257270468616) (lf 1564735) (lf 1564735)) (node (lf 16846332147) (lf 990893080339775544) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 87971467575436) (lf 122606955495466) (lf 87971467575436) (lf 87971467575436)) (node (lf 14832722061) (lf 909804095912099852) (lf 14832722061) (lf 14832722061)) (node (lf 2072701) (lf 134148204068944) (lf 2072701) (lf 2072701)) (lf 9297969746852769595420)) (node (node (lf 11745452171) (lf 1004411581708681284) (lf 11745452171) (lf 11745452171)) (node (lf 51133398278171) (lf 765703201487142950) (lf 51133398278171) (lf 51133398278171)) (lf 3178765) (lf 2064508)))) (node (node (node (node (lf 155659) (lf 113261777895476) (lf 155659) (lf 155659)) (node (lf 16040452263) (lf 1004413780866187334) (lf 16040452263) (lf 16040452263)) (node (lf 15101305051) (lf 882796791798988838) (lf 15101305051) (lf 15101305051)) (lf 3178789)) (node (node (lf 13624270987) (lf 860277697908342792) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 134148204101727) (lf 65424633258023) (lf 65424633258023)) (node (lf 7449960491) (lf 97863783284786) (lf 7449960491) (lf 7449960491)) (lf 3277139)) (node (node (lf 712727) (lf 122606552842276) (lf 712727) (lf 712727)) (node (lf 21743837188) (lf 747674509326467084) (lf 21743837188) (lf 21743837188)) (node (lf 2023543) (lf 118753162035260) (lf 2023543) (lf 2023543)) (lf 85771570872336)) (node (node (lf 1826959) (lf 122607492530226) (lf 1826959) (lf 1826959)) (node (lf 62128917192721) (lf 6789167521225479897124) (lf 62128917192721) (lf 62128917192721)) (lf 2105591) (lf 138548935098396))) (node (node (node (lf 4630618117) (lf 8265069188806141919290) (lf 4630618117) (lf 4630618117)) (node (lf 11289668611578937106450) (lf 1004423676739420234) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 53332555800657) (lf 828755797172748330) (lf 53332555800657) (lf 53332555800657)) (lf 3162419)) (node (node (lf 1155211) (lf 1004418174752014344) (lf 1155211) (lf 1155211)) (node (lf 12416639157) (lf 765686707470549000) (lf 12416639157) (lf 12416639157)) (node (lf 7449960527) (lf 1098979471933276216) (lf 7449960527) (lf 7449960527)) (lf 3473761)) (node (node (lf 729145) (lf 105014367191076) (lf 729145) (lf 729145)) (node (lf 14430036103) (lf 801717706465624076) (lf 14430036103) (lf 14430036103)) (node (lf 16577667257) (lf 909834882237677636) (lf 16577667257) (lf 16577667257)) (lf 8264979093723850162192)) (node (node (lf 1008911880453062800) (lf 122607895183416) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 133055269986450) (lf 828752498637864996) (lf 133055269986450) (lf 133055269986450)) (lf 8658067553) (lf 138550545711156))) (node (node (node (lf 4764917767) (lf 138551351017536) (lf 4764917767) (lf 4764917767)) (node (lf 1089973376620322962) (lf 7248535632) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1925349) (lf 93465468338218) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 13892722831) (lf 1004403881369075724) (lf 13892722831) (lf 13892722831)) (node (lf 33539064504349) (lf 828737105475076104) (lf 33539064504349) (lf 33539064504349)) (node (lf 70926084186193) (lf 945857082321141816) (lf 70926084186193) (lf 70926084186193)) (lf 3195245)) (node (node (lf 14698111115) (lf 1004418176765280294) (lf 14698111115) (lf 14698111115)) (node (lf 1486237360290619402) (lf 972854491232043020) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8255266907) (lf 111057922818122) (lf 8255266907) (lf 8255266907)) (lf 102265050841116)) (node (node (lf 127005875364007) (lf 6375997500) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798002144061472918) (lf 909817290051633188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3219847) (lf 123158187999296))) (node (node (node (lf 9731907717) (lf 119861129461846) (lf 9731907717) (lf 9731907717)) (node (lf 7852204085) (lf 118760074477656) (lf 7852204085) (lf 7852204085)) (node (lf 7986798631) (lf 990889780730888242) (lf 7986798631) (lf 7986798631)) (lf 3342663)) (node (node (lf 417811) (lf 122604942589964) (lf 417811) (lf 417811)) (node (lf 516143) (lf 909801896888844296) (lf 516143) (lf 516143)) (node (lf 16846315731) (lf 909834881834975292) (lf 16846315731) (lf 16846315731)) (lf 3449251)) (node (node (lf 120956816408716) (lf 93464864358442) (lf 120956816408716) (lf 120956816408716)) (node (lf 14765605004) (lf 972854491232206860) (lf 14765605004) (lf 14765605004)) (node (lf 68727329366109) (lf 118754504409176) (lf 68727329366109) (lf 68727329366109)) (lf 8264979100320919928860)) (node (node (lf 15771984011) (lf 107758515519556) (lf 15771984011) (lf 15771984011)) (node (lf 104576584825608357357895706) (lf 9002812839971183280166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293453) (lf 9297969756748374245422)))) (node (node (node (node (lf 1204357) (lf 131953475846196) (lf 1204357) (lf 1204357)) (node (lf 1581231) (lf 1004421477447696454) (lf 1581231) (lf 1581231)) (node (lf 16980353181) (lf 972868785957175334) (lf 16980353181) (lf 16980353181)) (lf 3309861)) (node (node (lf 7453250302387237781643) (lf 860285394489851912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 630578718649188360) (lf 101717107957911) (lf 101717107957911)) (node (lf 16846250187) (lf 990889781536456754) (lf 16846250187) (lf 16846250187)) (lf 3539287)) (node (node (lf 14429642899) (lf 909832139095752740) (lf 14429642899) (lf 14429642899)) (node (lf 1613957) (lf 7453250294686092181516) (lf 1613957) (lf 1613957)) (node (lf 7986667575) (lf 134148203872316) (lf 7986667575) (lf 7986667575)) (lf 98965710602256)) (node (node (lf 6509830173) (lf 105015306682418) (lf 6509830173) (lf 6509830173)) (node (lf 63228026216531) (lf 6789203550022498926628) (lf 63228026216531) (lf 63228026216531)) (lf 2056439) (lf 8855446047466539712540))) (node (node (node (lf 9463472261) (lf 138550948364346) (lf 9463472261) (lf 9463472261)) (node (lf 102816619602099) (lf 122609103372362) (lf 102816619602099) (lf 102816619602099)) (node (lf 106390194929471084095471648) (lf 972870983906459690) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424567)) (node (node (lf 10537279629) (lf 122604674187272) (lf 10537279629) (lf 10537279629)) (node (lf 33539064487979) (lf 765686710423339016) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175194319) (lf 882806689282687032) (lf 16175194319) (lf 16175194319)) (lf 3162467)) (node (node (lf 6107144219) (lf 860280998456541222) (lf 6107144219) (lf 6107144219)) (node (lf 13356277897) (lf 7231952416195958210572) (lf 13356277897) (lf 13356277897)) (node (lf 17248755897) (lf 107759119499332) (lf 17248755897) (lf 17248755897)) (lf 8265006115321614434320)) (node (node (lf 160532187619332) (lf 105015709335608) (lf 160532187619332) (lf 160532187619332)) (node (lf 48934106587207) (lf 909817289648865316) (lf 48934106587207) (lf 48934106587207)) (lf 8657838145) (lf 1490998))) (node (node (node (lf 11208302727) (lf 9298239982621621616704) (lf 11208302727) (lf 11208302727)) (node (lf 3825639475) (lf 1004421478253002834) (lf 3825639475) (lf 3825639475)) (node (lf 1990891) (lf 9003001993354556440618) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 13892706439) (lf 1004410478438940684) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311925) (lf 909801896486076424) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990771) (lf 101162318168120) (lf 1990771) (lf 1990771)) (lf 3342701)) (node (node (lf 4093911069) (lf 105014501408806) (lf 4093911069) (lf 4093911069)) (node (lf 15772278987) (lf 1098955282677465100) (lf 15772278987) (lf 15772278987)) (node (lf 16980599003) (lf 972892974139195472) (lf 16980599003) (lf 16980599003)) (lf 123155772080156)) (node (node (lf 126455515504774) (lf 122610042732604) (lf 126455515504774) (lf 126455515504774)) (node (lf 189122443157590) (lf 90166933454884) (lf 189122443157590) (lf 189122443157590)) (lf 3318163) (lf 119860592590926))) (node (node (node (lf 1812045835) (lf 131956025983066) (lf 1812045835) (lf 1812045835)) (node (lf 7852171301) (lf 120953259155548) (lf 7852171301) (lf 7852171301)) (node (lf 16577781959) (lf 882803388868755506) (lf 16577781959) (lf 16577781959)) (lf 3260747)) (node (node (lf 5570453523) (lf 1098983321835044876) (lf 5570453523) (lf 5570453523)) (node (lf 1564847) (lf 74773770665992) (lf 1564847) (lf 1564847)) (node (lf 2007157) (lf 1098986069003108412) (lf 2007157) (lf 2007157)) (lf 3391869)) (node (node (lf 1319063) (lf 105014769811498) (lf 1319063) (lf 1319063)) (node (lf 61028331806791) (lf 1098955282677628940) (lf 61028331806791) (lf 61028331806791)) (lf 114852675792889672658288700) (lf 105563585773596)) (node (node (lf 11476967565) (lf 972885284470063172) (lf 11476967565) (lf 11476967565)) (node (lf 9224371956933029675210) (lf 7453313359374526644262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490065) (lf 6863008549512073887796)))) (node (node (node (node (lf 80273610948740) (lf 113261912113206) (lf 80273610948740) (lf 80273610948740)) (node (lf 1581201) (lf 122608834936902) (lf 1581201) (lf 1581201)) (node (lf 778331) (lf 828755793951522858) (lf 778331) (lf 778331)) (lf 3309863)) (node (node (lf 9887580933094851559428) (lf 105012487749640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925158) (lf 8117197971152999383048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68727060930667) (lf 1098976173398786098) (lf 68727060930667) (lf 68727060930667)) (lf 3539291)) (node (node (lf 963870385950048390) (lf 122606553006116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 56630687883271) (lf 9002776796880513089548) (lf 56630687883271) (lf 56630687883271)) (node (lf 2023607) (lf 1098997064119550012) (lf 2023607) (lf 2023607)) (lf 113259361976336)) (node (node (lf 6509830161) (lf 105015708975160) (lf 6509830161) (lf 6509830161)) (node (lf 1522266157846519826) (lf 828752495416639524) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 2023663) (lf 102266258800686))) (node (node (node (lf 13221601413) (lf 113262583201856) (lf 13221601413) (lf 13221601413)) (node (lf 133603213615283) (lf 118760074313808) (lf 133603213615283) (lf 133603213615283)) (node (lf 9445746397716005191840) (lf 7453367404769078444074) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506491)) (node (node (lf 1286285) (lf 1004392886252634124) (lf 1286285) (lf 1286285)) (node (lf 138001260109995) (lf 8117369107938839773192) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911055) (lf 891813888269008952) (lf 16040911055) (lf 16040911055)) (lf 3342691)) (node (node (lf 85232590957988797898440714) (lf 1004403883113906214) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 13289160840) (lf 7969822179145682452492) (lf 13289160840) (lf 13289160840)) (node (lf 135256306548920) (lf 1098986069003436100) (lf 135256306548920) (lf 135256306548920)) (lf 8855364976076177129488)) (node (node (lf 1368103) (lf 1098983324787834936) (lf 1368103) (lf 1368103)) (node (lf 119311441748167) (lf 90166933291044) (lf 119311441748167) (lf 119311441748167)) (lf 17249050817) (lf 105565599039546))) (node (node (node (lf 11208417415) (lf 131955220676686) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299827) (lf 122609640210514) (lf 64325524299827) (lf 64325524299827)) (node (lf 15369543845) (lf 7305739413381651562546) (lf 15369543845) (lf 15369543845)) (lf 3260741)) (node (node (lf 44531361882121) (lf 76972189941772) (lf 44531361882121) (lf 44531361882121)) (node (lf 11658900736126696767540) (lf 74773770502152) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8255332435) (lf 8117540271112959230008) (lf 8255332435) (lf 8255332435)) (lf 3506545)) (node (node (lf 51131384569869) (lf 860285396771553322) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314800843) (lf 9002893890470824935436) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250203) (lf 120953259130960) (lf 16846250203) (lf 16846250203)) (lf 7084360458003596869660)) (node (node (lf 1342130966965370923) (lf 12818677820) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1843417) (lf 972867686445547556) (lf 1843417) (lf 1843417)) (lf 3211529) (lf 1753174))) (node (node (node (lf 5033287691) (lf 138554572243056) (lf 5033287691) (lf 5033287691)) (node (lf 134702591025317) (lf 1098999263142862940) (lf 134702591025317) (lf 134702591025317)) (node (lf 197919610052710) (lf 891810590002561074) (lf 197919610052710) (lf 197919610052710)) (lf 3490127)) (node (node (lf 14161240211) (lf 1004393987374891044) (lf 14161240211) (lf 14161240211)) (node (lf 11806208975238779568160) (lf 74774039298056) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1675407238955417652) (lf 108858631045180) (lf 1675407238955417652) (lf 1675407238955417652)) (lf 3383707)) (node (node (lf 1269911) (lf 1004403883919212594) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 990868891083964428) (lf 131405532717255) (lf 131405532717255)) (lf 140754468946164) (lf 113260167282716)) (node (node (lf 25841409253391) (lf 107759119622212) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810525) (lf 828753597881057318) (lf 1810525) (lf 1810525)) (lf 3424537) (lf 8264979113515059462196))))) (node (node (node (node (node (lf 90117) (lf 8265006135112823734324) (lf 90117) (lf 90117)) (node (lf 11745452175) (lf 1098986074036666436) (lf 11745452175) (lf 11745452175)) (node (lf 1567320846489067610) (lf 990883183661121574) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3408159)) (node (node (lf 11476770955) (lf 122608834625599) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 134148204068959) (lf 1499191) (lf 1499191)) (node (lf 1925227) (lf 972875381953134642) (lf 1925227) (lf 1925227)) (lf 3342673)) (node (node (lf 1243022086335774724) (lf 860288694903832612) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 12953526433) (lf 738667310071709708) (lf 12953526433) (lf 12953526433)) (node (lf 16980549813) (lf 111057654333500) (lf 16980549813) (lf 16980549813)) (lf 6862891436130552741904)) (node (node (lf 1564823) (lf 1004411580500721714) (lf 1564823) (lf 1564823)) (node (lf 62128917192783) (lf 6789149506826970382372) (lf 62128917192783) (lf 62128917192783)) (lf 1007735) (lf 119857237147676))) (node (node (node (lf 4630585349) (lf 105565599039546) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 1004418179181199434) (lf 1466419) (lf 1466419)) (node (lf 1827031) (lf 7969822195638356869162) (lf 1827031) (lf 1827031)) (lf 3309867)) (node (node (lf 9731940491) (lf 1004413776705437704) (lf 9731940491) (lf 9731940491)) (node (lf 3825655861) (lf 738665111048454152) (lf 3825655861) (lf 3825655861)) (node (lf 200119438671981) (lf 990893079265771576) (lf 200119438671981) (lf 200119438671981)) (lf 3375457)) (node (node (lf 729121) (lf 1004423674189283364) (lf 729121) (lf 729121)) (node (lf 15503843527) (lf 801717704855011340) (lf 15503843527) (lf 15503843527)) (node (lf 16577650871) (lf 134148204068924) (lf 16577650871) (lf 16577650871)) (lf 98965710602256)) (node (node (lf 12953329809) (lf 909832140437930040) (lf 12953329809) (lf 12953329809)) (node (lf 133605092909203) (lf 7748461263454904713252) (lf 133605092909203) (lf 133605092909203)) (lf 9445859000902036996286) (lf 1474612))) (node (node (node (lf 2617319431) (lf 119859653066816) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620331187) (lf 12818645072) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 942187) (lf 909820590197129258) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 5301985295) (lf 860285394758287372) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026805) (lf 828737103596027912) (lf 35738222026805) (lf 35738222026805)) (node (lf 62129856946281) (lf 909828286778523704) (lf 62129856946281) (lf 62129856946281)) (lf 3309929)) (node (node (lf 12550627475) (lf 1004413778718703654) (lf 12550627475) (lf 12550627475)) (node (lf 50033081278475) (lf 891789696731414540) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389615723) (lf 108858899759174) (lf 8389615723) (lf 8389615723)) (lf 95667980976156)) (node (node (lf 1324114368627269638) (lf 122608834625596) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 9076798002144061571270) (lf 882795694166409252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17248821441) (lf 113262583201856))) (node (node (node (lf 1140924423) (lf 8265123242996786741326) (lf 1140924423) (lf 1140924423)) (node (lf 4094107701) (lf 990910678095855704) (lf 4094107701) (lf 4094107701)) (node (lf 7047274567) (lf 909824986230259762) (lf 7047274567) (lf 7047274567)) (lf 3227975)) (node (node (lf 10805715081) (lf 1004421473555382284) (lf 10805715081) (lf 10805715081)) (node (lf 532543) (lf 882780300735184904) (lf 532543) (lf 532543)) (node (lf 16443662547) (lf 101162318364728) (lf 16443662547) (lf 16443662547)) (lf 3309941)) (node (node (lf 990879889489084556) (lf 882810541734133802) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14832672909) (lf 909804097522712588) (lf 14832672909) (lf 14832672909)) (node (lf 68727732084845) (lf 134148204101712) (lf 68727732084845) (lf 68727732084845)) (lf 7084369465202851627036)) (node (node (lf 15772016811) (lf 909834889686761540) (lf 15772016811) (lf 15772016811)) (node (lf 67626072694859) (lf 6789203551122010554406) (lf 67626072694859) (lf 67626072694859)) (lf 3195149) (lf 123159932829786)))) (node (node (node (node (lf 1161938600137375748) (lf 8855364995867386429492) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16040452239) (lf 108858027147334) (lf 16040452239) (lf 16040452239)) (node (lf 14832853149) (lf 7969885243834116915238) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 11476885643) (lf 1004392885984198664) (lf 11476885643) (lf 11476885643)) (node (lf 93694038668630720082395158) (lf 134155384815724) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7181262891) (lf 1098976173398556722) (lf 7181262891) (lf 7181262891)) (lf 3293523)) (node (node (lf 3691175955) (lf 882810541331480612) (lf 3691175955) (lf 3691175955)) (node (lf 21743837188) (lf 8117315066942334484492) (lf 21743837188) (lf 21743837188)) (node (lf 7986896983) (lf 120952453726268) (lf 7986896983) (lf 7986896983)) (lf 8264843985735028801552)) (node (node (lf 8191210140627507527822) (lf 1004418177570586674) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513271053890756686) (lf 765702100633337892) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2105583) (lf 8265105201110486532124))) (node (node (node (lf 303109) (lf 8855364999165921312826) (lf 303109) (lf 303109)) (node (lf 11289920815357227335731) (lf 111057654505546) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 70925010313297) (lf 882798990016872490) (lf 70925010313297) (lf 70925010313297)) (lf 3227955)) (node (node (lf 9731940485) (lf 1004423672310235144) (lf 9731940485) (lf 9731940485)) (node (lf 12953526453) (lf 7231889363602151653384) (lf 12953526453) (lf 12953526453)) (node (lf 7449731119) (lf 882806687403638840) (lf 7449731119) (lf 7449731119)) (lf 3490145)) (node (node (lf 10330573028833030750216) (lf 122606553235492) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 127008023109831) (lf 801717706734059532) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248985305) (lf 945863679390908484) (lf 17248985305) (lf 17248985305)) (lf 9297996761853464100880)) (node (node (lf 1351717) (lf 1004418177973239864) (lf 1351717) (lf 1351717)) (node (lf 133055538421906) (lf 9002839860469435924516) (lf 133055538421906) (lf 133055538421906)) (lf 8658067521) (lf 102266795671606))) (node (node (node (lf 4765048839) (lf 8265105220901695832128) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 14966161488) (lf 1482805) (lf 1482805)) (node (lf 1990885) (lf 93465736773674) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 11745222795) (lf 105012756185100) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860085) (lf 9002839845076273135624) (lf 68723570860085) (lf 68723570860085)) (node (lf 13577380161132323242064) (lf 972878680488017976) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3244397)) (node (node (lf 14698373275) (lf 1004421475300212774) (lf 14698373275) (lf 14698373275)) (node (lf 1486246156383641610) (lf 990868890009960460) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 8255135803) (lf 1098989367538090058) (lf 8255135803) (lf 8255135803)) (lf 105563585773596)) (node (node (lf 127005875298439) (lf 14965932092) (lf 127005875298439) (lf 127005875298439)) (node (lf 9076798001593970114710) (lf 945846087204864036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3252619) (lf 131954281152576))) (node (node (node (lf 79174032212100) (lf 123159664394326) (lf 79174032212100) (lf 79174032212100)) (node (lf 4094074917) (lf 118754504335448) (lf 4094074917) (lf 4094074917)) (node (lf 6912794663) (lf 97863514685490) (lf 6912794663) (lf 6912794663)) (lf 3162443)) (node (node (lf 679955) (lf 105012756578316) (lf 679955) (lf 679955)) (node (lf 1581247) (lf 909801898767892488) (lf 1581247) (lf 1581247)) (node (lf 16846315699) (lf 107757508788284) (lf 16846315699) (lf 16846315699)) (lf 3187075)) (node (node (lf 120957017759884) (lf 1004418177033715754) (lf 120957017759884) (lf 120957017759884)) (node (lf 14765555852) (lf 990868890010124300) (lf 14765555852) (lf 14765555852)) (node (lf 68727329366077) (lf 1098997064119713880) (lf 68727329366077) (lf 68727329366077)) (lf 8855274910680699322396)) (node (node (lf 1053944579064422538) (lf 122608700489796) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510733439179) (lf 828753594928267302) (lf 121510733439179) (lf 121510733439179)) (lf 3326221) (lf 105564793733166)))) (node (node (node (node (lf 1138823) (lf 8855446060660679245876) (lf 1138823) (lf 1138823)) (node (lf 1433745) (lf 1004423676470984774) (lf 1433745) (lf 1433745)) (node (lf 1135030266232520860) (lf 6789203553321033809962) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326245)) (node (node (lf 1155085) (lf 1004400582565707784) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 7231754255613330292744) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846250155) (lf 990889781804892210) (lf 16846250155) (lf 16846250155)) (lf 3277145)) (node (node (lf 12282159239) (lf 1004413778584485924) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 765688907835981836) (lf 1630279) (lf 1630279)) (node (lf 2023667) (lf 990910671452045372) (lf 2023667) (lf 2023667)) (lf 100065222246416)) (node (node (lf 532513) (lf 122607492726834) (lf 532513) (lf 532513)) (node (lf 50033618214931) (lf 801730897652367396) (lf 50033618214931) (lf 50033618214931)) (lf 2056431) (lf 9298167905236374257692))) (node (node (node (lf 11074084997) (lf 8855446063959214129210) (lf 11074084997) (lf 11074084997)) (node (lf 100617462112403) (lf 1098989367538212938) (lf 100617462112403) (lf 100617462112403)) (node (lf 106390194929471083827036192) (lf 990885382684377130) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3506487)) (node (node (lf 1187981) (lf 1098953083654496264) (lf 1187981) (lf 1187981)) (node (lf 33539064487963) (lf 9002776794681489833992) (lf 33539064487963) (lf 33539064487963)) (node (lf 16175194287) (lf 7453376419664914595896) (lf 16175194287) (lf 16175194287)) (lf 3195235)) (node (node (lf 3959644179) (lf 860285396503117862) (lf 3959644179) (lf 3959644179)) (node (lf 14564253833) (lf 7305739392490930634764) (lf 14564253833) (lf 14564253833)) (node (lf 140753999134936) (lf 107759387934788) (lf 140753999134936) (lf 140753999134936)) (lf 8855301925681393827856)) (node (node (lf 12148056197) (lf 122607895380024) (lf 12148056197) (lf 12148056197)) (node (lf 65426781003847) (lf 90165322678308) (lf 65426781003847) (lf 65426781003847)) (lf 2105597) (lf 123157516910646))) (node (node (node (lf 13355786375) (lf 117661569302606) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 1004423677276291154) (lf 64325255864371) (lf 64325255864371)) (node (lf 133056612319460) (lf 1098971775352242218) (lf 133056612319460) (lf 133056612319460)) (lf 3178821)) (node (node (lf 13892968591) (lf 1004411577950584844) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311901) (lf 74772159889416) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852679251) (lf 1098979471933440056) (lf 7852679251) (lf 7852679251)) (lf 3285391)) (node (node (lf 4093878285) (lf 122606687453222) (lf 4093878285) (lf 4093878285)) (node (lf 13893197963) (lf 882782498147827724) (lf 13893197963) (lf 13893197963)) (node (lf 16980598971) (lf 115455700910160) (lf 16980598971) (lf 16980598971)) (lf 138548935098396)) (node (node (lf 126456052375686) (lf 122610311200828) (lf 126456052375686) (lf 126456052375686)) (node (lf 15101272279) (lf 90167201890340) (lf 15101272279) (lf 15101272279)) (lf 3326211) (lf 123159127523406))) (node (node (node (lf 2885787659) (lf 138553095848026) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740197) (lf 122610311299164) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577781927) (lf 882803390479368242) (lf 16577781927) (lf 16577781927)) (lf 3293515)) (node (node (lf 12013723795) (lf 1098955282677751820) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 74774039101448) (lf 1581121) (lf 1581121)) (node (lf 204517485224050) (lf 108857020432444) (lf 204517485224050) (lf 204517485224050)) (lf 3416479)) (node (node (lf 1319055) (lf 122606955855914) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929465358) (lf 8117540246923703418892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 114852675792889672121417788) (lf 8265006121918684200988)) (node (node (lf 1351821) (lf 1004421477313478724) (lf 1351821) (lf 1351821)) (node (lf 9224371956933029675162) (lf 828753596270444582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277077) (lf 7084369478396991160372)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (node (lf 1974465) (lf 1098987168514957382) (lf 1974465) (lf 1974465)) (node (lf 778327) (lf 7231952432688632627242) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 1206973497100812292) (lf 122604673794056) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651925142) (lf 630578721601978376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1639378441600868458) (lf 882806686598266936) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3244381)) (node (node (lf 188425) (lf 945860936114782244) (lf 188425) (lf 188425)) (node (lf 1468229559387799623) (lf 801717703512834060) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16577880279) (lf 120953259130940) (lf 16577880279) (lf 16577880279)) (lf 1179664)) (node (node (lf 6510092321) (lf 122607895019576) (lf 6510092321) (lf 6510092321)) (node (lf 1522279351986053138) (lf 7231952429390097743908) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 2023647) (lf 1425454))) (node (node (node (lf 13221798021) (lf 8265069192104676802624) (lf 13221798021) (lf 13221798021)) (node (lf 133603213631667) (lf 118753631862864) (lf 133603213631667) (lf 133603213631667)) (node (lf 1153045214564941984) (lf 882798990822244394) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522875)) (node (node (lf 3154255887) (lf 860278797688422412) (lf 3154255887) (lf 3154255887)) (node (lf 855786745484361882) (lf 801715507710803976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911023) (lf 891813888537444408) (lf 16040911023) (lf 16040911023)) (lf 3178857)) (node (node (lf 10537361555) (lf 105014501015590) (lf 10537361555) (lf 10537361555)) (node (lf 14497136776) (lf 828739304229896204) (lf 14497136776) (lf 14497136776)) (node (lf 140753998905528) (lf 909835983628353606) (lf 140753998905528) (lf 140753998905528)) (lf 117657408552976)) (node (node (lf 30239724199943) (lf 1099000916973879352) (lf 30239724199943) (lf 30239724199943)) (node (lf 119311441748119) (lf 90167201726500) (lf 119311441748119) (lf 119311441748119)) (lf 2105585) (lf 113262180548666))) (node (node (node (lf 13355901063) (lf 138552290541646) (lf 13355901063) (lf 13355901063)) (node (lf 3557187621) (lf 115455969452114) (lf 3557187621) (lf 3557187621)) (node (lf 134155788124324) (lf 828760193340211250) (lf 134155788124324) (lf 134155788124324)) (lf 3293509)) (node (node (lf 10035389081661512728588) (lf 122604942393356) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11658900736126696767516) (lf 74774038937608) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8255332403) (lf 972878681561825336) (lf 8255332403) (lf 8255332403)) (lf 3539313)) (node (node (lf 85837127663781805736280076) (lf 1004400584847409194) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173398212746) (lf 891789697402585100) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250171) (lf 120953527566416) (lf 16846250171) (lf 16846250171)) (lf 98966515908636)) (node (node (lf 1342130966160039946) (lf 14966161468) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1794139) (lf 972867686713983012) (lf 1794139) (lf 1794139)) (lf 3227913) (lf 1785946))) (node (node (node (lf 2885902347) (lf 8265123247394833252438) (lf 2885902347) (lf 2885902347)) (node (lf 101167217918116) (lf 12818677864) (lf 101167217918116) (lf 101167217918116)) (node (lf 197919610052710) (lf 9002902918560800620594) (lf 197919610052710) (lf 197919610052710)) (lf 3539279)) (node (node (lf 14161436819) (lf 860280998322323492) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705601592) (lf 1098953083654602760) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 204517485223988) (lf 1098987168514752572) (lf 204517485223988) (lf 204517485223988)) (lf 3441023)) (node (node (lf 1269903) (lf 105015306321970) (lf 1269903) (lf 1269903)) (node (lf 1071978770998051014) (lf 9003001976861882023948) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1153060609606975708) (lf 7896134290838605381660)) (node (node (lf 61026049810471) (lf 122608700686404) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725987057755) (lf 828753598149492774) (lf 68725987057755) (lf 68725987057755)) (lf 3490073) (lf 8855274923874838855732))))) (node (node (node (node (node (lf 155653) (lf 8855301945472603127860) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 1098986069003329604) (lf 16040452267) (lf 16040452267)) (node (lf 1567305453124927516) (lf 91266444918822) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3490079)) (node (node (lf 13624254603) (lf 14966128703) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 134155384815720) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315742795) (lf 990889780731052082) (lf 7315742795) (lf 7315742795)) (lf 3162451)) (node (node (lf 1237015) (lf 1004403882979688484) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119008) (lf 6789149493632830849036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547829) (lf 111057922768956) (lf 16443547829) (lf 16443547829)) (lf 7084252365015470014480)) (node (node (lf 1826967) (lf 1004413779524010034) (lf 1826967) (lf 1826967)) (node (lf 53331750412305) (lf 747687702123823140) (lf 53331750412305) (lf 53331750412305)) (lf 115457138689183988937637950) (lf 123155772080156))) (node (node (node (lf 106501) (lf 8265006138411358617658) (lf 106501) (lf 106501)) (node (lf 32439150206995) (lf 972888583004946506) (lf 32439150206995) (lf 32439150206995)) (node (lf 1827023) (lf 8117396148228301717546) (lf 1827023) (lf 1827023)) (lf 3359023)) (node (node (lf 10537246859) (lf 74773166686216) (lf 10537246859) (lf 10537246859)) (node (lf 4362543159) (lf 6789149491433807593480) (lf 4362543159) (lf 4362543159)) (node (lf 7584211023) (lf 101162049568824) (lf 7584211023) (lf 7584211023)) (lf 3408225)) (node (node (lf 466953) (lf 105014367158308) (lf 466953) (lf 466953)) (node (lf 13893165191) (lf 7969795157547918180364) (lf 13893165191) (lf 13893165191)) (node (lf 16577896665) (lf 134148204101692) (lf 16577896665) (lf 16577896665)) (lf 8855247882485865283600)) (node (node (lf 15100813457) (lf 1004413779926663224) (lf 15100813457) (lf 15100813457)) (node (lf 133055538446547) (lf 7969822192339821985828) (lf 133055538446547) (lf 133055538446547)) (lf 2105473) (lf 117659824472116))) (node (node (node (lf 4764803079) (lf 123158187999296) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177462849682) (lf 6980100176) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 194621209395302) (lf 909820590465564714) (lf 194621209395302) (lf 194621209395302)) (lf 3375425)) (node (node (lf 9731956875) (lf 1004400582834143244) (lf 9731956875) (lf 9731956875)) (node (lf 35738222026781) (lf 7969822176946659196936) (lf 35738222026781) (lf 35738222026781)) (node (lf 70926084186217) (lf 909828287046959160) (lf 70926084186217) (lf 70926084186217)) (lf 3342697)) (node (node (lf 14698111123) (lf 105014501179430) (lf 14698111123) (lf 14698111123)) (node (lf 58829979607051) (lf 909804095509331980) (lf 58829979607051) (lf 58829979607051)) (node (lf 8389615707) (lf 1098987168515063878) (lf 8389615707) (lf 8389615707)) (lf 98966515908636)) (node (node (lf 1324114369164140550) (lf 122609103093820) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8191327264458147414166) (lf 9002893903664964468772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371) (lf 1572928))) (node (node (node (lf 1188959098322862084) (lf 8855419053356566134862) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3825639461) (lf 1004423677678944344) (lf 3825639461) (lf 3825639461)) (node (lf 7047274535) (lf 97861904072754) (lf 7047274535) (lf 7047274535)) (lf 3260743)) (node (node (lf 720655664502898824) (lf 1004423672578670604) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 882780301003620360) (lf 516155) (lf 516155)) (node (lf 16443662515) (lf 1098979471933636664) (lf 16443662515) (lf 16443662515)) (lf 3342709)) (node (node (lf 120957017759898) (lf 1004410480452206634) (lf 120957017759898) (lf 120957017759898)) (node (lf 14765605060) (lf 909804097791148044) (lf 14765605060) (lf 14765605060)) (node (lf 68727732019261) (lf 990910672257384536) (lf 68727732019261) (lf 68727732019261)) (lf 100066027552796)) (node (node (lf 12550758539) (lf 1004413780731969604) (lf 12550758539) (lf 12550758539)) (node (lf 50033349713947) (lf 801731997163995174) (lf 50033349713947) (lf 50033349713947)) (lf 3244301) (lf 131956428636256)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 122608834707526) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980386013) (lf 972868784883367974) (lf 16980386013) (lf 16980386013)) (lf 3227941)) (node (node (lf 13624369291) (lf 1004393985495842824) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 6567671468958578475016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040943819) (lf 945853785531105330) (lf 16040943819) (lf 16040943819)) (lf 3424599)) (node (node (lf 5838921751) (lf 1004410480049553444) (lf 5838921751) (lf 5838921751)) (node (lf 21743837188) (lf 9002758782482003574796) (lf 21743837188) (lf 21743837188)) (node (lf 7986896951) (lf 6979977276) (lf 7986896951) (lf 7986896951)) (lf 8855139796094808195088)) (node (node (lf 270365) (lf 972882534818578482) (lf 270365) (lf 270365)) (node (lf 1513271052884099088) (lf 7453250307880231714852) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2105567) (lf 8855401011470265925660))) (node (node (node (lf 565253) (lf 123157785346106) (lf 565253) (lf 565253)) (node (lf 11289920813158069854226) (lf 122609103339594) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 106389051217826615441096736) (lf 909820588183748650) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3277107)) (node (node (lf 9731940485) (lf 105012488110088) (lf 9731940485) (lf 9731940485)) (node (lf 105565532897460) (lf 7453250292487068925960) (lf 105565532897460) (lf 105565532897460)) (node (lf 16175194347) (lf 7969876246530466807864) (lf 16175194347) (lf 16175194347)) (lf 3514795)) (node (node (lf 1269787) (lf 1098983323445657636) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442438) (lf 9002812825677532119052) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 17248985273) (lf 972885277557784644) (lf 17248985273) (lf 17248985273)) (lf 7600923328666862616592)) (node (node (lf 19596214309) (lf 972882535221231672) (lf 19596214309) (lf 19596214309)) (node (lf 1089990970954113170) (lf 882795691481989156) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8657969249) (lf 105565330604086))) (node (node (node (lf 9597689991) (lf 8855446067257749012544) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286643) (lf 134148203995216) (lf 33538930286643) (lf 33538930286643)) (node (lf 1925351) (lf 1098971775352045610) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 13892706443) (lf 122604942229516) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 882780298319200264) (lf 68723570860061) (lf 68723570860061)) (node (lf 13577380161132323209296) (lf 990893079265935416) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3260781)) (node (node (lf 8043618171440365453450) (lf 1004423674323501094) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1486246157188947978) (lf 76972793757708) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16980599027) (lf 972888577434910794) (lf 16980599027) (lf 16980599027)) (lf 113260167282716)) (node (node (lf 100067236438150) (lf 122609640030268) (lf 100067236438150) (lf 100067236438150)) (node (lf 1777753) (lf 972867685371740196) (lf 1777753) (lf 1777753)) (lf 3285391) (lf 138551351017536))) (node (node (node (lf 1138699) (lf 131955757547606) (lf 1138699) (lf 1138699)) (node (lf 64325524299813) (lf 122610042896472) (lf 64325524299813) (lf 64325524299813)) (node (lf 16040911047) (lf 97863783120946) (lf 16040911047) (lf 16040911047)) (lf 3195211)) (node (node (lf 3422740499) (lf 76973062479884) (lf 3422740499) (lf 3422740499)) (node (lf 1564859) (lf 972852292208951304) (lf 1564859) (lf 1564859)) (node (lf 16309182643) (lf 107759119401020) (lf 16309182643) (lf 16309182643)) (lf 3219847)) (node (node (lf 86441664369572614215221262) (lf 972882534281707562) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 76972793921548) (lf 1695823) (lf 1695823)) (node (lf 68727329235005) (lf 120953527664732) (lf 68727329235005) (lf 68727329235005)) (lf 9297996768450533867548)) (node (node (lf 1400997) (lf 945863686705791044) (lf 1400997) (lf 1400997)) (node (lf 138003542139083) (lf 7231952430489609371686) (lf 138003542139083) (lf 138003542139083)) (lf 3375377) (lf 8265006131814288850990)))) (node (node (node (node (lf 1204359) (lf 7084387493895012302902) (lf 1204359) (lf 1204359)) (node (lf 1974447) (lf 122608834904134) (lf 1974447) (lf 1974447)) (node (lf 1826911) (lf 801734196187250730) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 15944059559947) (lf 860288693024784392) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617327796375) (lf 7453115184498247565320) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772246187) (lf 97863783481394) (lf 15772246187) (lf 15772246187)) (lf 3359067)) (node (node (lf 14429642887) (lf 105014366961700) (lf 14429642887) (lf 14429642887)) (node (lf 56630687948871) (lf 765688909446594572) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023655) (lf 118754235842620) (lf 2023655) (lf 2023655)) (lf 102264245534736)) (node (node (lf 794657) (lf 105015306715186) (lf 794657) (lf 794657)) (node (lf 63227757748243) (lf 7969795170742057713700) (lf 63227757748243) (lf 63227757748243)) (lf 2056415) (lf 9298239962830412316700))) (node (node (node (lf 13221568645) (lf 9298167921729048674362) (lf 13221568645) (lf 13221568645)) (node (lf 133602945179827) (lf 115455096930384) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709890961569) (lf 93465468174378) (lf 123709890961569) (lf 123709890961569)) (lf 3359035)) (node (node (lf 10537246853) (lf 1099000913752653832) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124558541550665754) (lf 801715504489578504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040943823) (lf 891813886658396216) (lf 16040943823) (lf 16040943823)) (lf 3228003)) (node (node (lf 6107127819) (lf 1004400584578973734) (lf 6107127819) (lf 6107127819)) (node (lf 14564237449) (lf 7453313345080875483148) (lf 14564237449) (lf 14564237449)) (node (lf 140753999134904) (lf 1098986069003206724) (lf 140753999134904) (lf 140753999134904)) (lf 9298023783451228373008)) (node (node (lf 15369412773) (lf 105015709368376) (lf 15369412773) (lf 15369412773)) (node (lf 103367511432038939215151126) (lf 972867685371576356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050865) (lf 131953610063926))) (node (node (node (lf 11208351879) (lf 119860592590926) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834789) (lf 115461539561554) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443547845) (lf 1098971775352274986) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 7600842263877932630150) (lf 909832137485139980) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570810909) (lf 972852292208787464) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852679219) (lf 945857083797553208) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 6241361933) (lf 1098983323579875366) (lf 6241361933) (lf 6241361933)) (node (lf 14698504331) (lf 882782499758440460) (lf 14698504331) (lf 14698504331)) (node (lf 16846315739) (lf 990910671452045392) (lf 16846315739) (lf 16846315739)) (lf 6715425576528734748700)) (node (node (lf 1400875) (lf 12818645052) (lf 1400875) (lf 1400875)) (node (lf 15101272279) (lf 1098968476817162276) (lf 15101272279) (lf 15101272279)) (lf 3350935) (lf 131955220676686))) (node (node (node (lf 5033271307) (lf 131956428636256) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025331) (lf 120953527591004) (lf 134702591025331) (lf 134702591025331)) (node (lf 15503777959) (lf 882803390747803698) (lf 15503777959) (lf 15503777959)) (lf 3342667)) (node (node (lf 14161207443) (lf 1099000914021089292) (lf 14161207443) (lf 14161207443)) (node (lf 35738222010401) (lf 1098953083654373384) (lf 35738222010401) (lf 35738222010401)) (node (lf 1675407238955417652) (lf 972886377069330492) (lf 1675407238955417652) (lf 1675407238955417652)) (lf 3539325)) (node (node (lf 1564833) (lf 105014769844266) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929432590) (lf 972854492574449676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139105067245789) (lf 8855301932278463594524)) (node (node (lf 11409850508) (lf 1004423676336767044) (lf 11409850508) (lf 11409850508)) (node (lf 9224371956933029609626) (lf 7748461264554416341030) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293461) (lf 9297978767246163886132)))) (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (node (lf 1974417) (lf 1099000917913403462) (lf 1974417) (lf 1974417)) (node (lf 778319) (lf 7305739408983605051434) (lf 778319) (lf 778319)) (lf 3162411)) (node (node (lf 1206980094371930122) (lf 882810539452432392) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653869361651826838) (lf 630578721870413832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1639378441600868458) (lf 891813885987225656) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277149)) (node (node (lf 466967) (lf 1004418176631062564) (lf 466967) (lf 466967)) (node (lf 1468229558850871302) (lf 7231925394598193938444) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16577880247) (lf 120953527566396) (lf 16577880247) (lf 16577880247)) (lf 123154966773776)) (node (node (lf 10805813393) (lf 882810542673657912) (lf 10805813393) (lf 10805813393)) (node (lf 1522279352254488594) (lf 7305739405685070168100) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 2023615) (lf 100067638165556))) (node (node (node (lf 882795696314450053) (lf 8855365002464456196160) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 133602945163411) (lf 122610042732624) (lf 133602945163411) (lf 133602945163411)) (node (lf 1153045214564909216) (lf 9002893906963499352106) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178813)) (node (node (lf 5301739535) (lf 1004393985764278284) (lf 5301739535) (lf 5301739535)) (node (lf 1126004372998078634) (lf 9002812823478508863496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040714415) (lf 9002902921859335503928) (lf 16040714415) (lf 16040714415)) (lf 3211625)) (node (node (lf 10537361547) (lf 1004410480183771174) (lf 10537361547) (lf 10537361547)) (node (lf 14497120392) (lf 828739304498331660) (lf 14497120392) (lf 14497120392)) (node (lf 140753864687800) (lf 108858899562566) (lf 140753864687800) (lf 140753864687800)) (lf 119856431841296)) (node (node (lf 56628540203047) (lf 107764957872188) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441649815) (lf 1098968476816998436) (lf 119311441649815) (lf 119311441649815)) (lf 2105569) (lf 1523770))) (node (node (node (lf 13356032135) (lf 8043744299713359953998) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 122609640243282) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892455) (lf 828760194950823986) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 10035389081661512728584) (lf 945860934504169484) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11658900734477227950108) (lf 1098953083654209544) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7718199347) (lf 972878681830260792) (lf 7718199347) (lf 7718199347)) (lf 3178869)) (node (node (lf 121506572230797) (lf 860288695306485802) (lf 121506572230797) (lf 121506572230797)) (node (lf 14832722117) (lf 891789699281633292) (lf 14832722117) (lf 14832722117)) (node (lf 16846119099) (lf 1098999263142838352) (lf 16846119099) (lf 16846119099)) (lf 8264952078723155656732)) (node (node (lf 1342130966965346314) (lf 134155384815676) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51133398278219) (lf 6789167522324991524902) (lf 51133398278219) (lf 51133398278219)) (lf 3293449) (lf 1835104))) (node (node (node (lf 5033385995) (lf 8855446081551400173658) (lf 5033385995) (lf 5033385995)) (node (lf 134152768102578) (lf 7248609375) (lf 134152768102578) (lf 134152768102578)) (node (lf 197919610052710) (lf 909824986633027634) (lf 197919610052710) (lf 197919610052710)) (lf 3178833)) (node (node (lf 945853788618670227) (lf 1004396186398179364) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 96718788228421268288241696) (lf 6789140486433576091660) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980549875) (lf 111056043720764) (lf 16980549875) (lf 16980549875)) (lf 3506559)) (node (node (lf 1564827) (lf 122607492366386) (lf 1564827) (lf 1564827)) (node (lf 999912930287337614) (lf 76973062553612) (lf 999912930287337614) (lf 999912930287337614)) (lf 140754468946140) (lf 8265069172313467502620)) (node (node (lf 11142328850567594852366) (lf 107764958199876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555816989) (lf 882796790993616934) (lf 53332555816989) (lf 53332555816989)) (lf 3277083) (lf 9297996781644673400884))))) (node (node (node (node (node (lf 90119) (lf 9298023803242437673012) (lf 90119) (lf 90119)) (node (lf 11745419407) (lf 1099000917779185732) (lf 11745419407) (lf 11745419407)) (node (lf 1567320846489067548) (lf 91266713354278) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3522847)) (node (node (lf 11476787339) (lf 1004379691844468744) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 134153237332076) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315742763) (lf 97863514849330) (lf 7315742763) (lf 7315742763)) (lf 3227987)) (node (node (lf 450583) (lf 105014366797860) (lf 450583) (lf 450583)) (node (lf 1613893) (lf 7231871351402665394188) (lf 1613893) (lf 1613893)) (node (lf 1135041812513980596) (lf 1098989367538040892) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 7600761199080276983824)) (node (node (lf 1564815) (lf 97862910869554) (lf 1564815) (lf 1564815)) (node (lf 62127843434513) (lf 747687703466000420) (lf 62127843434513) (lf 62127843434513)) (lf 2105595) (lf 131951865233436))) (node (node (node (lf 2483134469) (lf 8855301948771138011194) (lf 2483134469) (lf 2483134469)) (node (lf 63225878454323) (lf 1004421477716131914) (lf 63225878454323) (lf 63225878454323)) (node (lf 1843297) (lf 828755796904312874) (lf 1843297) (lf 1843297)) (lf 3506479)) (node (node (lf 10537246859) (lf 122604673957896) (lf 10537246859) (lf 10537246859)) (node (lf 4362543157) (lf 747672310303211528) (lf 4362543157) (lf 4362543157)) (node (lf 7584210991) (lf 101162318004280) (lf 7584210991) (lf 7584210991)) (lf 3440993)) (node (node (lf 729097) (lf 122606553202724) (lf 729097) (lf 729097)) (node (lf 15503909063) (lf 8117369110137863028748) (lf 15503909063) (lf 15503909063)) (node (lf 16577896633) (lf 891820483728162884) (lf 16577896633) (lf 16577896633)) (lf 7084387473004291375120)) (node (node (lf 15101075617) (lf 105015709139000) (lf 15101075617) (lf 15101075617)) (node (lf 119861130453138) (lf 828752498369429540) (lf 119861130453138) (lf 119861130453138)) (lf 8658067569) (lf 123157382692916))) (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (node (lf 1089973376486105234) (lf 14966128720) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1892581) (lf 9002920928561263624234) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 9731956871) (lf 860288693293219852) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311931) (lf 828737105206640648) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129722695761) (lf 9002920936257845018680) (lf 62129722695761) (lf 62129722695761)) (lf 3178861)) (node (node (lf 12550627467) (lf 122606687223846) (lf 12550627467) (lf 12550627467)) (node (lf 1486246157188972619) (lf 76971183144972) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8389615675) (lf 111057654382666) (lf 8389615675) (lf 8389615675)) (lf 100066027552796)) (node (node (lf 100617059360903) (lf 12818448444) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798002144061571222) (lf 891802891542118436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075) (lf 117660629778496))) (node (node (node (lf 9731907719) (lf 8855446074954330406990) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864357) (lf 122610042863704) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449927751) (lf 972875381952970802) (lf 7449927751) (lf 7449927751)) (lf 3293511)) (node (node (lf 1204243) (lf 105012756545548) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 891787498379329544) (lf 516151) (lf 516151)) (node (lf 16577880243) (lf 891820483057057852) (lf 16577880243) (lf 16577880243)) (lf 3252619)) (node (node (lf 990879889489084556) (lf 1004411579963850794) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13557596300) (lf 9002920912068589207564) (lf 13557596300) (lf 13557596300)) (node (lf 70926889492541) (lf 990910672525819992) (lf 70926889492541) (lf 70926889492541)) (lf 7084387479601361141788)) (node (node (lf 15772115115) (lf 107757508788287) (lf 15772115115) (lf 15772115115)) (node (lf 67626072694811) (lf 801732000385220646) (lf 67626072694811) (lf 67626072694811)) (lf 3260685) (lf 138553498501216)))) (node (node (node (node (lf 1138821) (lf 123157382692916) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 1004418178912763974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101304989) (lf 91266713518118) (lf 15101304989) (lf 15101304989)) (lf 3260709)) (node (node (lf 13624500363) (lf 860280996443275272) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 6789032397843495747592) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040943787) (lf 972875383295377458) (lf 16040943787) (lf 16040943787)) (lf 3490135)) (node (node (lf 12282159251) (lf 1004411579561197604) (lf 12282159251) (lf 12282159251)) (node (lf 1876165) (lf 6789167508031340363788) (lf 1876165) (lf 1876165)) (node (lf 7986798647) (lf 7248412732) (lf 7986798647) (lf 7986798647)) (lf 9297861653864642740240)) (node (node (lf 4362346525) (lf 1004423675128807474) (lf 4362346525) (lf 4362346525)) (node (lf 1728595) (lf 765702101975515172) (lf 1728595) (lf 1728595)) (lf 2105535) (lf 8265123215508996046876))) (node (node (node (lf 4630814725) (lf 131953878499386) (lf 4630814725) (lf 4630814725)) (node (lf 11289920815357093109778) (lf 111057922941002) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 106390194929471084095537184) (lf 93463857561642) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326259)) (node (node (lf 10537279629) (lf 122604674154504) (lf 10537279629) (lf 10537279629)) (node (lf 1531963) (lf 765686708812726280) (lf 1531963) (lf 1531963)) (node (lf 16175194343) (lf 882806689014251576) (lf 16175194343) (lf 16175194343)) (lf 3539297)) (node (node (lf 3959660571) (lf 1099000915631702052) (lf 3959660571) (lf 3959660571)) (node (lf 14564253893) (lf 828739301277106188) (lf 14564253893) (lf 14564253893)) (node (lf 16443449529) (lf 990899676335702084) (lf 16443449529) (lf 16443449529)) (lf 105562780467216)) (node (node (lf 19596091396) (lf 1004421476508172344) (lf 19596091396) (lf 19596091396)) (node (lf 1761367) (lf 891802890870947876) (lf 1761367) (lf 1761367)) (lf 8657969217) (lf 113261912113206))) (node (node (node (lf 10134560903) (lf 9298167925027583557696) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 972892981051457618) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990887) (lf 990885383758381098) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 11745222791) (lf 882810539720867852) (lf 11745222791) (lf 11745222791)) (node (lf 35738221977629) (lf 891787497708158984) (lf 35738221977629) (lf 35738221977629)) (node (lf 17181843694) (lf 101162049732664) (lf 17181843694) (lf 17181843694)) (lf 3309933)) (node (node (lf 1286173) (lf 105014501376038) (lf 1286173) (lf 1286173)) (node (lf 14698537163) (lf 76973062193164) (lf 14698537163) (lf 14698537163)) (node (lf 16980599019) (lf 111057923014730) (lf 16980599019) (lf 16980599019)) (lf 1277980)) (node (node (lf 126456052433063) (lf 118760074313788) (lf 126456052433063) (lf 126456052433063)) (node (lf 6510288983) (lf 990882084149657636) (lf 6510288983) (lf 6510288983)) (lf 3293443) (lf 1687630))) (node (node (node (lf 1006739467) (lf 123159932829786) (lf 1006739467) (lf 1006739467)) (node (lf 7852236853) (lf 1098997069152944216) (lf 7852236853) (lf 7852236853)) (node (lf 16040911015) (lf 1098976173398392882) (lf 16040911015) (lf 16040911015)) (lf 3244363)) (node (node (lf 3422773267) (lf 122604942622732) (lf 3422773267) (lf 3422773267)) (node (lf 1564855) (lf 990866690986868744) (lf 1564855) (lf 1564855)) (node (lf 9224480056519836713138) (lf 107759387836476) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485)) (node (node (lf 1319067) (lf 1004423674591936554) (lf 1319067) (lf 1319067)) (node (lf 44535523139655) (lf 76973062357004) (lf 44535523139655) (lf 44535523139655)) (lf 68726792364093) (lf 7600923335263932383260)) (node (node (lf 1400973) (lf 1004418178778546244) (lf 1400973) (lf 1400973)) (node (lf 121510733373595) (lf 7305739406784581795878) (lf 121510733373595) (lf 121510733373595)) (lf 3457297) (lf 119858445107246)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (node (lf 12953444497) (lf 108858899685446) (lf 12953444497) (lf 12953444497)) (node (lf 794719) (lf 9002812842170206535722) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 9887580933094851559428) (lf 1004403881100640264) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 630578719991365640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126030764498567338) (lf 1098976173398753330) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391835)) (node (node (lf 14429905047) (lf 90166329475108) (lf 14429905047) (lf 14429905047)) (node (lf 47834057990151) (lf 765688909715030028) (lf 47834057990151) (lf 47834057990151)) (node (lf 2023639) (lf 118754504278076) (lf 2023639) (lf 2023639)) (lf 105562780467216)) (node (node (lf 4362346513) (lf 1099000916571226162) (lf 4362346513) (lf 4362346513)) (node (lf 1522279352254513235) (lf 9002812838871671652388) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 2056383) (lf 98967723868206))) (node (node (node (lf 11074117765) (lf 9298239979323086733370) (lf 11074117765) (lf 11074117765)) (node (lf 102816485367955) (lf 122609640030288) (lf 102816485367955) (lf 102816485367955)) (node (lf 1153045214564942040) (lf 1098971775351881770) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391803)) (node (node (lf 1155205) (lf 860277698176778252) (lf 1155205) (lf 1155205)) (node (lf 94905178124558541550600218) (lf 7453286321284087955464) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040943791) (lf 7969885253729721565240) (lf 16040943791) (lf 16040943791)) (lf 3309923)) (node (node (lf 6107389979) (lf 860288695038050342) (lf 6107389979) (lf 6107389979)) (node (lf 14497136836) (lf 828739302619283468) (lf 14497136836) (lf 14497136836)) (node (lf 1153056760913395896) (lf 9002956971651933814852) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 113259361976336)) (node (node (lf 125356406513796) (lf 122607895412792) (lf 125356406513796) (lf 125356406513796)) (node (lf 103367511432038939215052822) (lf 990882084149493796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249050849) (lf 138550679928886))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (node (lf 4094074931) (lf 115455701016658) (lf 4094074931) (lf 4094074931)) (node (lf 16443547813) (lf 7231952437086679138354) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 1187857) (lf 1004413776973873164) (lf 1187857) (lf 1187857)) (node (lf 11658630518499585720348) (lf 990866690986704904) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7986896947) (lf 945857084065988664) (lf 7986896947) (lf 7986896947)) (lf 3482023)) (node (node (lf 6241624093) (lf 1099000915765919782) (lf 6241624093) (lf 6241624093)) (node (lf 15772246155) (lf 882782500026875916) (lf 15772246155) (lf 15772246155)) (node (lf 16846315707) (lf 1098997064119550032) (lf 16846315707) (lf 16846315707)) (lf 6862999529118679597084)) (node (node (lf 58827831894059) (lf 14966128700) (lf 58827831894059) (lf 58827831894059)) (node (lf 1777879) (lf 9002956954059747770404) (lf 1777879) (lf 1777879)) (lf 3178761) (lf 138552290541646))) (node (node (node (lf 2885804043) (lf 138553498501216) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573477) (lf 122610311331932) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108016365720617126) (lf 9002893911361545863218) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457359)) (node (node (lf 12013756563) (lf 860278799299035172) (lf 12013756563) (lf 12013756563)) (node (lf 70922862567481) (lf 990866692060708872) (lf 70922862567481) (lf 70922862567481)) (node (lf 204517015437364) (lf 990900775847247932) (lf 204517015437364) (lf 204517015437364)) (lf 3359103)) (node (node (lf 1826977) (lf 1099000916034355242) (lf 1826977) (lf 1826977)) (node (lf 100949364644899552838074382) (lf 990868890815528972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1153060609606975708) (lf 9298023790048298139676)) (node (node (lf 1433647) (lf 107764958167108) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 7969822193439333613606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326229) (lf 102266661453876)))) (node (node (node (node (lf 73733) (lf 138550679928886) (lf 73733) (lf 73733)) (node (lf 16174817425) (lf 111057050402890) (lf 16174817425) (lf 16174817425)) (node (lf 1843423) (lf 7453313361573549899818) (lf 1843423) (lf 1843423)) (lf 3244331)) (node (node (lf 1206980094170578948) (lf 1004410478170505224) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653868811560468630) (lf 9002641686692668473352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 200118633341034) (lf 101160438956088) (lf 200118633341034) (lf 200118633341034)) (lf 3293533)) (node (node (lf 270345) (lf 972882533879054372) (lf 270345) (lf 270345)) (node (lf 1468229559387742214) (lf 7305712370893166362636) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781975) (lf 1098999263142838332) (lf 16577781975) (lf 16577781975)) (lf 131951059927056)) (node (node (lf 12953329821) (lf 1004410481391730744) (lf 12953329821) (lf 12953329821)) (node (lf 133605361377491) (lf 7453313358275015016484) (lf 133605361377491) (lf 133605361377491)) (lf 1958111) (lf 102266661453876))) (node (node (node (lf 1105927) (lf 9298086860234290741312) (lf 1105927) (lf 1105927)) (node (lf 133603213598867) (lf 120952655151184) (lf 133603213598867) (lf 133603213598867)) (node (lf 876647) (lf 7453376411968333201450) (lf 876647) (lf 876647)) (lf 3277117)) (node (node (lf 5301723147) (lf 860280996711710732) (lf 5301723147) (lf 5301723147)) (node (lf 1126004372998078618) (lf 828737102253850632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8855513644349823500462) (lf 909828285167910968) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228009)) (node (node (lf 12550643867) (lf 1004411579695415334) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 9002839847275296391180) (lf 1663051) (lf 1663051)) (node (lf 2056315) (lf 972886378143219782) (lf 2056315) (lf 2056315)) (lf 123154966773776)) (node (node (lf 56628003266567) (lf 107758515421244) (lf 56628003266567) (lf 56628003266567)) (node (lf 118211661586583) (lf 882795692287361060) (lf 118211661586583) (lf 118211661586583)) (lf 2105537) (lf 123157785346106))) (node (node (node (lf 7305658333200028598407) (lf 8265105228598277226574) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852171315) (lf 1098993770618060882) (lf 7852171315) (lf 7852171315)) (node (lf 7449944167) (lf 828760195219259442) (lf 7449944167) (lf 7449944167)) (lf 3162439)) (node (node (lf 9731956873) (lf 1004418175020449804) (lf 9731956873) (lf 9731956873)) (node (lf 11658900736126696718364) (lf 882780299124572168) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16577896691) (lf 990893080071340088) (lf 16577896691) (lf 16577896691)) (lf 3228021)) (node (node (lf 121506840682637) (lf 105014769451050) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713357) (lf 9002902897670079692812) (lf 13624713357) (lf 13624713357)) (node (lf 9298289549712696230074) (lf 7248609360) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 8855247889082935050268)) (node (node (lf 12550791339) (lf 891820491177246788) (lf 12550791339) (lf 12550791339)) (node (lf 67626206978131) (lf 7453250308979743342630) (lf 67626206978131) (lf 67626206978131)) (lf 3326217) (lf 1966192))) (node (node (node (lf 5033517067) (lf 122606687084582) (lf 5033517067) (lf 5033517067)) (node (lf 134152566751396) (lf 14966161512) (lf 134152566751396) (lf 134152566751396)) (node (lf 24160051302) (lf 909824988243640370) (lf 24160051302) (lf 24160051302)) (lf 3211601)) (node (node (lf 434195) (lf 860285396368900132) (lf 434195) (lf 434195)) (node (lf 11806492703664705601568) (lf 738667308729532428) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443662517) (lf 972888576092618812) (lf 16443662517) (lf 16443662517)) (lf 3539327)) (node (node (lf 1826971) (lf 882810542271004722) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 1098955282677825548) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139105000128732) (lf 8855364982673246896156)) (node (node (lf 11142328850567594819598) (lf 107759388057668) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718605853) (lf 91264834306086) (lf 68725718605853) (lf 68725718605853)) (lf 3391773) (lf 7600923348458071916596))))))
set_option maxRecDepth 524288 in
private def p20454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x372374c0fb09da091a085c2ed021508f6177823c8dcf00846ea46e1804a367a36bc2e31bc91ab61768e348d4310847124679891637ea328c02b1b4910c60168ddc86030b8c18041fd85d207f2173c41708610a36173828c83ff0ba40ff428b85ce0a2a17ec2e305f90bee17182fa85f30b8c17c43e988320fa21b9c41d06e517f632885fc8c9f1944327463b8ca218ea0b6c6ad02d9190e35686788be31ab42f845fb8d5a17ea005c6430015190632186408c27190c30945eb8c8617aa2efc6430bbd18be321862e8b9f1a842e7469f8d421a7a2f4c6a10bd11a2e350868a8dab1b5c36a46778dae19da346c6e90d191b4e37986f08d2f1bcc34b46378de618da303c6f90c0d174e37c85d28d2b1be434a46358df218d209cc6d302711ae636986e08d3b1b4c34e46938da61a4a31fc6d30c7d1a6e373869a8d031b9c340466f8dce19ba2f2c6e70bc919fe376867e8b8b1bac2e246858dd61a122c2c6ff0b091ade37e85848d671bec2c246078dee1612222c6b30889181635c84448c031adc222416d8c0a05b22fec60702d9174e300816c827317f409c400b8ba6002a2e7c5cf001517162e2800a856b0b9415a42b785ca0ada1dac41b07690ede20d83b686ef10741bb4375883a0dd2217c417085d10b620b842c9c53066c714430585d60c12703c1991c0d37862d88de08c4b122c3124df789da37da6efc2e51bbd083e178820e87e310841f8437d884a0df21bdc42506f50e06212838085330bbc14c429d85de0a7214fc2ef053d0af617682bc85770bb415d43cb88460f2a1e4c42307910f1e21183c6852f0bbc14b429b85de0a6a1e1c42307850f1621183c48873107c21c43f788420fda1f9c42107e50fd621083f4886f107c21b443b883e10ea6d1c4231b4536b61778dac9c731a9c2fcc6e90bf137c623a8df09c6f040c2f7c5ef06111a3e31986ad0d1d18c637486308b0316041164e3583be0aea719c13f02c138c627b83091c5f185c3714e2d8bea1b8a715c05d08ea0cb2067c5530a9a0922065c0cf01960062714c4170b6210ba713ce23099d38960a480c5031538660cd8e188867105c2194e23895e12b42294a9b95b2054c54d4e1b89da386a710c13d014a058270fc5b50af13876211851f064e0f2270dc0fb0751386620b85b1085e378c17f4e17892a114a585cb0b02a6300a15fc2ed057d3856019805100d5384e00a806a9c2301440e945dd8842108c1d245b988e611bc2d143058b720c122eac6c308d31a842ee428988d2135c1448445038a175435c42c185da0b02707c2ed0aa60b02706cd731c1512ee25d84b708a5382e03981dc9ae736442f046b58b22161c29d430d80520c3232dc2ed09c2139415e462580fe077230fc48700e600a40ee861d8c3a0c3230bc6a10cb517de22c803b036d17d635085f48bdf19742e1c6430bed14fe2c98587099d143623a8d72834f0bac2e181a70609042e1c481990b5a105c25382e901760abc35186a90df21b5c30086250dee17bc36a8e0903fe036c06e84cb099a0754232804300e6007424381dd0c46187c35086e70b9e1ad430b800b088a0714085850d02da1614096853f0581382625382e9017607f2703c4170b5a0e242184e0580e63732701c56b0941380624380731b82076c6ffcd910c1137f62128423065910f62e1843c9bf701fc0ed46298dd618a221ec41f034e10f26fcc0c901c937de07d83ac8a7b14f432a4de185c637826fac023061537ce02b80d3065937c602e8def8412074211ec0191aea08f414d43a1874221526f6c6451bd71be431246a582ea061c07245ff8d4a1bcc2ff4de98a9e15342294de785d60c121bfc42501a60dfa6f2c417033637842188de38c9a1aae35686aa9bc3066c1804ddf8a9604dc15a416b89da03ec122416982d205bc0b546b1888a1ac42504ddd84be376e07481029bb311ac025831e9baf022c22681eb028600626eac1af0bb30194305853d8dda176229cc53d0b1214e26e9cdb10c1937462b484c70945373e2b484a09b9b007406c809a8d97195c2e5c4c70b961b2c24f4dcb8cbe194a6e4c4c708c6127c6e3c4450d631b1c37586b09b8b076c0fb81d08b8f171c35884449b8715a427c4dc1804e06c26dfc4c71b7b121424f45d19b52196c2e88611005e36926ddc26d036136e6243849e9b6f15ac2514db5861612846d9c6571b631b9c3654dab8ad613e230ecdab0c3936be32d85d10c2206ba6d6c523022e0a6a6d5c6eb0ca536a6016830c9b4f03ac0814da584e206c26d1c523022e0f1a6d0c1030c1e17ce36985f28c070fa40b686970de6180a335c66b0dd617826cfc1550141367620f843c9b3712142504d99887e11f22c0c6290dd61b721bfc4bd06fd15fe2bf85870b01365e0018d888c3710941bf45d58baa186a333c6a10ccd36066c0861c9b2b1bac335465f8b8e197a6c9c65f0dd61aea6c8c6eb0c39363e330866c8d13121c0ed45cd8b9a1a226c6c0010d7b118c18e45c98b921af26c5c47f088213ca316c5cd0c5919862e486609b1312141a54d8783da2c4a6c2c4a11b0719ac6c0c6eb0d8d35fe2d384cc9afb07cc5a646738ba219ca30ac6eb0c2918ae31586e70c3d35ee232847e9af31aa436b85ee9aef044408a80189aeb044c08780189ae701740e942ff85c60bfa6b8c087040607aa6b7cca5098e329a17ec19b05f9) (ReplayFast.packedGroup 6 0x201c49449b98b2e163c2bc48dd91ba3ad2403c02d05da0bac137856b1b561ff440386e3058a3b4a46ec9b91e163b044fb824b11ba07cc4658dab1e33185c37148dd83e623724dcc9b91e2f0bb417784e504ee090a785c1f311d5295630a81c293ef07cc46749b983e623c23f8c9f71e163b0452a87f1005e2a0478889b90ea9185e30b8da893730bb4177824b04ca090c27289b89e2b010c3734a5f81ce297a789c4d309ed1fc613887f10ca13c4617682ef09ca09d412149f79e1627da3f8c4d30fe13c3e0f789629e1b121c25082cd0c4936ae2698daa81070bb417880829e173a6c1118f0b049609c475d4f0b9e1606b223dc46508f53c2e2e584651cd1374e17882eb0441365e6e9849e9b1f01146cb45cb8b9616842c784cf05e20bac6c74f0988c63c1e263847c9e0b01942ea847c9b2f0dbc18e4d8f816608826c6c36f1b2e363c6c648d5917e3b6c46a4f0388c611f2780c463098e11f472f849e9dff363c1a545cb8b963a7c2d0858f1dfb0bc417586a51df7133c1104ef99d4e188e31185e91d6d3bde1858ef59dda1952779c1531d6d25462b789509de30ac44b14889805e008c4444a5f81d60bb41778ec10492139452f49e380e601d44b18edb13c5199e33386009ddf13547184eed8b9211ea775c3eb07493aae755879c9dd309544de4ee78bc2025a772c0291dc70c2c73e8eb69dc3172449b4ebb85da0bbc5018ebb12fd020e04181ea9dbf01cc04d4edd8ca60c2a76dc2ed05e23b6624a808f03d53a0e741847e9daf399c23e4ed5890e171a769c5f502053b46245834a9d63097c75846658b9a1992767ce6903613b3620e80c302d93b2e304865f0d791a2e34586109d9313742e349518362374c6cd494f893e1b4430981ac928b1824308860d1b2a17a46d8834b01360e1c24f4931805e1d5670781b08637118c18d45cb928a25444988755129e172c3064ec7898e127a762c02b061523de03a809e91770b1416988308eab22ec47b802b117623dc3aa824b03613b0e2c7859d0a693b0617682ef1d7f03ec276824892ab1ae427b49418d7213d2498c487128224c249dcdb1093924ce30885e9013522ee0f988bb02ea05f40f6893b02c224c40a98ebf127625443aa859705da163c1758767056224cc13b89550af215ac3bb4ebf92761d542cb82ed0b1e1d2415882c712661d4c13b85789d7b15ac15887c09d7713941214eb9858a1ff275bc073013d250617682f1090612140f5808f12813a9e1588ea5890e382a74ac5e50c191a3e3478e948ec305840a987598eb21d5c16387609d43118c022831e926f118c23f47f389ba03c41cd475585de24dc3aa89331d421e723f8c4f70d72183a3aacea711ee0bbc1758ea5126e24ec17782eb0fe60bb43f885970b1e0b1c16287f50eaa10442be4ea7926e0bb41778eb512663a9c3f881ed12760ac44984eb585da0bbc121824108963ace00881b6926f0bbc17582ad126d3ac626a84f69d5f13dc756c6e50c2606c249bcea705d624dc755c2a50f413aa617782eb05593a961278ea49d4f3a8449982ef05d60944752c2ad126d3a8e0198457036d3a8617682ef0486090422584e5002206dc4aa827111ed3a7e17782f11d3b01440e6454785ca151c3034e8b82e605ec7454e9b805e36be6d78da889cf0e8c1e544ab89d6139a044c0c309550206044808106cd19de0cc80bd0cee10ca74cc14b0aba0fca063c0c5018e00620d0c5bd034138ee71d8300887304bc2a382b48343068421c4e97834a3672738c199070a39c274ac511021a0a320adc40102b53a4e20087e09c7335d400c82330535377e11b82be8ddf0ffc43b4695832a38e207cc195025503d607c80f5031518ee09f82c084a715142d8813707d21a6434a864f0c761bbc17e8ddf04a615c2748c4bd01a60e02724c13d019a392231bc6370c8d3a3e73d830a9c6b066c71a4d799af2036a746c1df05811bee20b83cf02121bec21946a98086071233bc3730cee1aa2745c0b902c13a2608b83c89d0f0d3c2c3858b07ea05ec30d4e8582f60fd2741c5c908893a06014830b1cff026c73ec5eb0cb939ee23f8e798b9219522adc55b03ce0b0273bc6f900d539d6192837c9ce738ec6f04e71817a036a707ce5d0611059e0ef8e0e827704ec09e8018828305040b34e6f8bd61b42736c0b902d139ae28d85a2895712ac1b944e789ce168a0fec4ab03f939a623f8e678b92182a732c49303d5398e2e28609036139461698e509cc310042d482e681570b4c055457385fe15cc369c6d30c8d37ee0cd8dfa9c7310cc71c812a9cbf17243644e5d8c26197272dcd79086539666ba829c8157063c2008e54814702ac05180189caf144408683b69cab0e246fd4de5894a37922a5c1370a960ada729c05103a112ce25984ce9ca316ac17f4e4f82f60392726c13107fe15141f44e4b9ba61282724c3530121391e1a7837e9c8b0684207843a9c870c841be4e4186420e042cc83c89c7f063c71ec5af05fd38ee2f8864c9c6b16c417f4e25806606da6fdc5b105fe378c1734de5817a0dca266c6d509993776059836a8db7193c36d4dd58b8a194a2fdc5fb0c991b6617386ab0db136962e686589b3f381c6bc80dc8dff185c30046fd86d60d9c1a784128df7174c35146f9809a013c0c546f78b9e1802379c16d0d6d1bc625884ce8ddb0c841e446eb817a)) (q (ReplayFast.packedGroup 6 0x16c41808de31c510f7e4548331141d0ece1b788548727108c212846508c6250c7158a0886e30e1405e81991cb603721a1c423084a11942318341927a38ac4f04319884610944a58e2b14210c5e211842512ae38ac50e4315884610942328463129a38ac509421f9b2a3b7209ac2b10c49048e73e8308808f011c09a8a72808f011c4fd8363024504de2818412824723a40918a6713ae107c211817702fe05840a9807c826b13cc02389fb1e56296420f84230246299c09388af066228541d88a47085221aa091c04713f613cc19a88af0a5e04944d9404787ca011a03ec781079e1e12024c7c5054a1ec2023c4f31e56296407581230612194c1a08343142a13cc21183cd0d0a3cac52c8421084a011c42a8869073a02fc18b84d90b8a012409a807b00fa0e4a09ac4f31e562964210842310d20ecc084842510aa065444284150bfa291c1b8842b0b090126210842310d204242128855032a221420a8a73009217f4357842d1c520e141c188430e7a087c438404980e201f447483611459011e09183090ca60d0c50a84f31e562964023813706823cec0ca86850cbe13cc7958a59110a105405f81350736110418f831509b20124301431588460fe41fe8f330f0104d61c88314808f048c184865306820d0c50a819509e6108c32b8db10cbe19747958a59110a167c2c68415084a214c08483b3148e011c2e2831d026a10fc2338319145a3d044b9807300ee29fc26788e902da21641b084c914e60f7c35b4319826a06542798f2b14b2221420a83e3132617f42c28a7f0b5a16a424d404789e63cac52c84250846214c1d98391021206544428415008e0c642e381370bfa05b434c83e1090a29fa1f0c549110a105451683e91e8210ac4b984890d6d04de1f0813714e50e4e7a28a2c86ef012c235831c868713cc29789b3066604944574341883e1f7218ac421084a0c5c18a85c50b8e01b41a1848306b628b2091c3090cba17ac329830709e63cac52c8885083e108c20a8421084a299c42d886f10d6215c084839307220ec405f81231e6a113422e85c7068212a4516837706b619ec03680850bfa23a4098809e90b7299c1e784230fb115de2698e2d1b4d13ce27989fb1e8e0d8c5398a850b3e16542c6841f084a291c53f8577099e15a443b885b070621e27a3c4f313f616342cd8f471e930cd42994f479e8e22bc474818902ee291c07280d90b3e163420f873f0706133c3a04f47915e23a40c48177084a291c07280d90e6d249e337897a89e713cc1f2c029124e23a209bc3e5026e28b47a0836112e629fc30f88e89e8b3d044b9499380f2011c00544f3950a264c26983090cb21ae42798a7f0ad6275a4c9ca850612196435c8423084229646fb8eb1132537f60298dfc9e6b108c2128a67093a3cd27a1c41f08421e2443983fd10ed3d0621084251e7f023c24a835a9e7b1394123470981b21c2279dc36f148d03061e68f2e817f02fc06085c49e73108c2108df69c5b38b427c4f378b2a16342be4f3587622852799c17702fe05920fec0c303f9249e01781f3124d3cc62d784a5032e0e1c18084cd899a192a369c6d30ae13cbe2c6859b0a653cb613581bc9e57138c2ee4f2991a638ac45e4f278f121e0e1fd87829e4b15740a582c08ae716ac2a285729e473bd46d44e4f82de393a315c22f0c563a924a2c075090a25122f9c1030be6179a790c5bb0a663c7e2cc84ce9e3b09bc0a98da69e3715b43c44f1984d6054c6d0cda103613c3e28b83c29e173c24769ce67035d3ad62dd84ce9b1f018c04b4d8981b2028252fc075013527de73481ae92f701d46c448ff88c6011418e48dd88c6363a46ac26f1b56054c37185f51b4d1e7e14781d28eb711943544565851e091224ec32d00a60cf216cc075090a36141a5428783ca051c15d4255845e10c416684f8837b00bc0d841398106090409c89bd12f6096c01785cb13aa06ee2328ece8273020c1208139119e230c017825501d206c430486110c1a182c31485f51b6217240dd822f088211fc47341bb81d2040c15888d5059a366c47541518b960bb417881bd037618142e2848300da07aa09cc08304821d6c09c824112fe095417681ef0f3e258a09cc02b12fe0954440827b13fa06c4304860f0c1a36443148db11e1e18fc15080e90b960b84158848702a208bc11481d903ba159c2b284d7050e07ec0fc807b0d6e05b40c6813882a303a42e582e10562121c0ec81dd045e0b6416e8229093a07ec0fc807b09ae136c2d78151050e1bca3adc02f0eb6092c3aa48b7801208ba09cc2b10c7e0b5c0c985ab06021934322816d0c0e03bc03d854502711fde12589308eb70bb4175826b0fee200416280b90eb518be24384a08107090447f890b116e18bc483825712160bb446e890704ae03a404148dd91f61e7e158879e900f1ae4366462f8c5e23fa31ec6290c7918be074824b0c5e110c49489f7120d18be483824b01d2020c47d82b1005a08bc31788068107020c494848313ed201e32e83088fe318a411642418fe2237448588b70482092c4038a5f120e07bc47d8929090e27de01682ed05d60c2432e86570b8636c408184a105a6246e1668822900f1fc446e89290fe23b0446e891b0482092c4858f191b56241a120cec105da0bbc120824301ce139440346178c2e1b3c2504807925a246c48589071372) (ReplayFast.packedGroup 6 0x1e42cf858d083e108c2128f2b06860d8c1ae8317099e0ec4436885310d60e0c4c4894709ca059c283434388aa3cac03c825b04d6092c1a184e50a0e0edc1d889cc876f107c211886b02ce2534214894682cf092c0bf8051051e090c0b381cc875b073410082c0842f0144147806b039a085c1564343883e108c0bb817f131e262c1d88343130a0d7c0b188c502aa1e2c21489888687108c210842507ba21741b78988868309ac4e8431986320c4c19c4319871e06140bf859b006601441c989a11d46270414d898101fa092c0e684dd003207840f9896511a21224500431791be288c51b84c914b904de0b08412824315e4209408581b20dbc263873880f30c6409b83ad010a228403b83410676048409288f9138614bc18b85f7076e09bc13984f700f20d0c36e43418682021420a88a0863302144508319068210566fa86550b920f8a1f2c279036d0f8e03b847e86332284197812706310eb6211842507c50d062118425068104de09b831907ca1052090c0eb01d20eb409084ed00f1105604288a1004206c430786b9024a23e42978317076e13da1f2c137063209c413283170a5e23e20edc021035d04de0428127114102161f28a0d07ca270c1f281db010a23a40128153026e243c4d08079143207b477c8966826f04dc2278414810b0f9409b844d03e602144878a09143236fc3688613005609ac0d84415875a0f9e0158f18875b108c21080e701d60eb409043e588461094715894707ca131c4a943e5884a108c7158331127a00b418486550b9201dc23c41db8b1a166c18b83b703b60ccc29943b78846108426984d5024237dc03c41db862e076c487827109ee1b9418ac6130ca1076e18b8137088e38940ed831511f10d0e31485c7045e0ac44b38f411412121450c4315826e111c712827300f203a426a824b13863ac436e86df0c5236c411783150562259a0edc24b062e0a8413e8f390242134c27b86dd0dbe36c44e181db062b3d045048a19090a380a0edc07712ce3b5450c41378b1a166c6fe81db00f204dc18a890f134214d218ac1db00f204dc47c8dfd062a076c03c81371bfa24c44f0858d0b360cd429d41db9bfa24fc02881850b36088c0ed829b03a5076e6fe893f1c22394c0ed890f07260c5c12f839306860c5a1c9c2791d450d0e49f84d513ae18a436e84f683b700ac12d81f7127e0d0c474820112ce01cc0d886091b2218a40ed844313ad0d0e018893f017f0144457407788ba11942318077114237f405f41379bfa26ca05fc46508c601dc45080bf0496117449f834307ca3894751844b062e09a412f88f9026e01e21a1c25b04ca01e44c988f880ef049c03b4137927e03fe1478245002a1e7a03bc46508c615dc18b80bf04be01e479c8121063204dc1a180230612194c342844101fe0e7408f846308ca0c6409b83430aee0c5c05f826f01fe01dc43f811b082a118422080230612194c342825f00f23ce4090839b076e1a442fe868d0caa172422f83e70d6610ac262848080f3108c212893880ef008c18486530082171403b807907263d044b0457788c6119418c852f08c6119409288f8826f02fc125846308ca04dc47c82650bee0f9218ac261138504de197846308ca27ec05f846304de270a05fc46308ca04dc18c888306860cd4450846308ca285418b8441003e02fc75783e4817f118c2328a15062e117409b831911060d0c197893f017e270c51681210aee287418a86cf06c617d478e88e8945b17dc2118421074e005415481d2943b285450e457782ae15b42bb4a1d91060d0c2318465062e04dc18c843f065e270c701842a942b118c2328137063214bc05f4a0f84f217da441c0bf08c6119409b8319110627ee297831693af0a0c147898301d208b2441c02d088238c243fc423084a220c715887e826f166c1e6858d026e14ca4d9c93f132701443cf413788c6119409b8f2b024104de20f8423026e203c1e7880c826f04dc05f846308ca09e41f280eb0056049c4508331006a24fc4e180511e3201ac07088e892e7167c2c684ce826f0d0c2208137062a110420f80eb005a0c24329865d0d0a170c1cd839d02060f3c40785030ddd04de20f842101d600b418486530cba1a142e1839b02060f3c0a78137101d24e64c18e2b126902fe05f859b0b1a14ea05fc46508c623e405f89728243108c21289491c56283a05fc58d0b3614d449c84631326119447c83350686383c79c84630666283c4c980eb11060f342308441082a0c24329865d0242047434285c3073a0e6c08183b702621a442fe80bf136609dc0d883e49367109440449a188ae09dc7124993805a0cd41a1493988ca118c47c8939127e06142cd829b08ba3844232846311f225ce09288a09273119421184251c560ccc092888c9143108c21288a11c56223247cc423084a2684715893891d3108c2128f2887cb108c21283e4915f03840354885851e090a042c421084a02141ad46cb8d960c2a42dce791e0d1ec635d84788e7b28c41ee8a5c8d6f131c06c87408d330ffc200886e8cf7121c780442b8846109423284630855180e32e85eb1dbd161604981f48a933b5c0d744f386de0dda26cce7d013d13266df836f0d8e36544bd44a98662243a244c2b10c55119e0f682c088572864715895287d316342cd853487cb119423183e391f238ac48743e18336))) (q (q (ReplayFast.packedGroup 6 0x23e66bb83c8911b0f2444683c291d30fdc0bc83ca918b08c46d648bd822e0a7a450c58b0b3222822ffc5ff085d22861ec853285fb100416982fc911b04441d543f187ea0fc40a283a89107118c767486d879e21b243fc04501423c0a43ec0f70315158e2b1860690cf045c14e486594aa1822430c93b0c191a5e0b883c88c8f1a5c3234859804e216476f485d804e027442cce95035d204e01581ae901711fc73c8da88e4b202c392838510251c7e1fc836a8e331c7c38c884d87061c723dac7cb054a1ed2420c6e9053d20f602e81d09033010c29e4801907a0e1442647b1908e0bf443a45d78bae01923c6c52f08b51756028804f053d0bf67148de305f902862ea8064813b0284001809c8a7b008c032853d1be91e1e09f82be8f0306740b0477b805a3bba117c4d501d208ba3bcc1030012027a37dc0e902cd0a3e2258447051e1e7c00a824884a70b441294691832a1bea28dc51b0d211d760138f0a8e8309bc6d5473d803a362233bc3850ced056e0c8815a89bb066426e4739804e06ba222c02b08890c5e12f83168e13009478e46ef85d23b3236ec3fd0ddd1b5e0cc8e5489cf146c2734439859a10e2359c18f1ca11a6e0c88e6085fb16c417e468980e61a22348cd7700320ca41e4468f86a603341be46878a463a22330c1df1e4917f62cc859309de388a246c48d06b5015e02b818a8bbb09ac12b8b948b0312ac12345778d361a1a288c7710202200227bc2c3058a1d7225ac4b508a510ee204834f1d0e10ec0b7817307ea164c30d44dd81760e246bc8e0688c316c436b43e98b6614ca1dbc19d016237e21d9c19f1bcd0c663bd83830f1908b6357864f1bc1059e26a822c82c709c412f8900821b01e40bb817f021a0c641d9816711c60edc0b18a6502aa167c2c6841f084a1e143bc8a3d099e0e0c3c343b78b3e1634212835d144e29b42678341876e28f20b3c3191e5601e42cf858d084a0d040b38a5306ba288c52e84cf146e0ede1b784c710b1059e03c810d06320d041d883070626163420f84230b361094429886b12e60cec43685ad070614ec1508a0f0dae24644208167055620321a0c07907660d041d883f9084605dc0bf83b702c61e021dbc3b1083e108c1f483fd10d50d061fc83b31e56107c0bb817f11be05540b18341146d0ece18c8f2b076601e41b1835f0b3e16342118425099e0edc5208a53145229dc22fc4c706de0ec443043b78b3e1634267841f084a117c39e846114460edc51b446188460ec41ee886d098e288222fc3e90b3e1634267841f0842297451b84c7085221f21f4c42308420ec443443b386320d8c1af8f2b021a01e42108425144e299452883dd12e629b451e84c706de21921d6c3b10fe50e4607580e913150c66086807906260cda086c3ad072228041d6839113d60eb418c8391121a01e478486c50c26043401584450362267c12d83e913010e4603c859f0b1a107c2128461008a007c1c884cf07663c2426386c310b221d4234838500c90ece092852f13510e4623083351e56292c03c818902ee05fc1d980e509ba0dbc22f835d02c623bc1c88a7688bf117c46b44dd80ee107c21288ff10ae1cdc32f83890f610ece210842506c60d7c53b8a310e7a0eca230c33500f2229c4588973098e229c0c4841f02ee109442c887506de0e14451874106be039218cc319066a283c4b98461114e107c21284c58f9e1f741c187de88c306240bb8125135207cc46480e508bf036438d4319875a3cac086807913de03ac18c442b9e4e1e121d6c461075a10ac26e81ab005a03ac09283090ca619742e185eb08be2684262445f9136117c44344dd88c20eb4215802d01d60c2432e85c30c26111448488b908bf098c22f44618a5e1182262c0eb005a131445c8909076a117a262c62900ee07b4262897d13b6258426e8ed4898b03ac01684c509ba095c11781030562054c46044c5805a2314779895a88c30eb4215859502fe232401280eb061219742e18461120a115c4cd81530206092c12b81b712f20044244c4e508ce091a230c42b119200941d680eb1e32266a22fc15302050eb62158f2b021a237c01283090ca619746c8861308be26ac79583ad123a3cb44e643ad84f20eb40f6898b14ba2734753896a88bf0094184865d0c26170c01281251152111448e8ea31342092c4e6898b02a6376a222c265036110ae03c8307021a0c4c05f833887cb115c1f243e984ea0eb21dac3b5120209ac4be43b584b6095c48443ad8b2a05fc272828f048a090c00a83ac817f00c405f434590b221d41c28740821b01e4086893d005a0d0e1848ee10ca90436086894908560d0c4a58079066a22344a3801f076a0d144a143b5928e22340c4817702fe0d741af894d02c622f4072839182aa1c221a2c04500ee108c210842506de214c42a88ff072219a4330800b068a1112086c34300f20614211859b084210941c78df7053e251c79585dd074e0fa4228801705420d6c4a1836f10a62064288810d0d1e0ed2215c423084203ac07489491bee24d21dbc429098e0dbc433434392a601e421180c11e5625244b983b1128e131c436434188521e1218bc0e909aa160475842178ca237fc33c416784e209ac4ee826502ce0cd4297899e82cf096c132824b0682059c49e899f13020a3c27282450022085a0b3c26504d6266c22a825b0496) (ReplayFast.packedGroup 6 0x10ec43446ed8296157415f43c58dea193c17f439f8a2e0f5c376432b8b16162471d4133826616f409987e306560d662048436826728bc20d841714ae04cc517832b0836105c1e24133945e1f8c19581330836105c52b841b082e21ac1cf8358878b0f144354a57864221aa519c14500310d6625a837b07020d640c08e5508a50f161e283c3030216641c049bf8a2e0f1a3f1c9bf06561f8c20e841914660c8442a4a339bbe05c46ff4a178b7a3a5a474c58b0a651f8e20b84190fc50f2e1bd837d0b3206041e5485f86f60df42c98e8490af25146e0432b8266217c50b8a33083a106420b885710de0c8419588e9073e12d2519ca171437106c20b886a942f107420d83d5142e10ec4294a1787aa285a195c37b0c360ee4195817b0ab30fdc2aac5550ab2114a42fc41b082e107450d834f14660f6442f4a3394360d3c1ea8a2f883a105c42b4a2b81920e0250dca170832105c1ea886e942f106420b841b07b221ea502c6130e7127fe100883c93f3084c41e49bf8832106c43444058d3a1012479c5bd086d22ce3408662843f00a410f88b291db09b4498467f883a106420d841710f60c84431466d8cfe19b2349c4b11d6904ce187813287a315a41e843498d8e366a099c34913fe04cc20e841713f2131c1c5867f0d9236dc4df4683801e01aa1e8ca83090a36121a4c1330d260d24016844b0cfa0f4418586530caa197c33f831b0d06296c50b8a6b07720e9420e841b06ca0d3c4294683883a105c74343d18836105c1e8830886931a4c099844b083a105c1a480290d0619f418586530caa197c6ca867f063622cc1c584c714b6285c5178a6b07d60ee41d2434982660d241cb85cd0cb236a21a4c69307f2112c20e841b082e0d2418d86831b52195433f838b098e296c5358a1707720e94204886a8d07106c20b83d11b510d2620e8419082e198c32f86810cde194c1c5830b098e000c1a486829167107420c8edc8d2704cc53e8da90ca619646ca86850d3a2a0c1cb84031456295c53883eb083a106420d841710aa21a4437832107a60cda341ca7511da0d8451743978832106c26983968aef106420d84d3080615dc1cb44038832105c201467d8832106c269867d0611100e2b484028cfb36941cb41338266281420e8419143622cc349867d0d0636542f58a8911e6036453c8edd146529e61ae86e114f12a265448a8306be28ca541c41d083212141a34a1b95061a4c33e865f0266281418d833114350c6e20e841b06351a4e7448a8287a3196434983d08267107420b8da90caa19fc1c5813315113b7603a83489da33694766c419083603ac1cc4e89883a105c5448e87898e0e2a722c5bd1c8904ce2638a8280f7364403d81dd02661712208c4110afd0d36242834c9cfb00740324e7988ca39ea731c5ad05cd398671284471ca5396e17785190b45395628f83c889c31a0432b44df89c2137c2d149af857e03f42ae8557074926b64d789ad0315144e28a851308a539462df82ab0765132e2528387099538460cb8e109c770c843768181070138a652f866b12f5384671d80dc886716b40cc83890865383e2518e6f013937fe28b83c89bf316f41ec843688e311c42d141a1881e0682411c2cb05a2208a6f7c19705fd378e27183a49bc305ec05787809083045c3438da3107a2102313c2f3044102260fe80890c86189a086c10d008d377e2de8d9c9bb7010c7314dad858e1d226d5c08f1db2377c00c42cd8ede2084166883e92371d2c48d87cc92a70fec3ed4795858e1e523c9c79312a535ce1068d729b1316b42d4885091ab009446a4c0b83ca302a6bcc021036124e62de8938927f155c49f48678a46219a41ec4751079139e08884e690eb104473646038c060c2a2ffc5ff1b4521b643688748bf721143b883fd108504ae09585fb05f135ce0288a58842f30ac10b8ce89817051c1604b958bd61b442514aed88de073a36cc5ad0db2132a542c1531df129fe3d582c50e8d1b6e36d8a1494e7162c2c985030af1176602285d894cf38146b986888db71b6c5044a6580fe3b4252cc46f03a129560178ece94a311bc6f74a4b804638c2523c845070620e2518c50307d128b602185d8935700b471844ed89da26aa0cac193032928862c9858b0af913362d784cd1c7d287667a8d091a2a345c5a4875d17691fee6b78c9e832b06543fd4a158b5e0c02504c5af0995066e0cd85b10866378c71a49fb8a0614d241ac171030203923c9c793058e0b4c3b44793906a0b143c949d781660d9a39ac1df0c751c9e22582468e0b1c0c39a41c580960712381c7030e0a0b34393477785920b2c3bb4703858e0b4c38149b3833610ca4d5c0fb07551a5e34b8d9c9327164c2c5857893171214358496b95da049466548e98b261664474496784620a1a4adc1e50121254e3b98825059a213a145c10705152536236832c9297164c2c5852f0af109162728244900b03241be475f8ebe201441382c90ee9176601085d90361252624781ea928f21443ba82cd104d1db616182cf05a21db24a1c46518151fee0c687728ebf250c3af82c50ff5250e16782c30ed517fe08b88ff053d04c6098816c82b710042ff815a927f08e43c3449d893a0cda25fc44f08a212fa377c12f0ddd18f631e82dc92770a6c14c811303a124e61ec8e96896b12e425a493584720afa47fc4ed08a5)) (q (ReplayFast.packedGroup 6 0x16ac2b848378c6e10e214cc51905311db609f82ba8a6f14dc3b646f38042365c0d7415b8b52056a14bc23105320a5c2c886f2838b11ac0e248158b2215e236cc19907121b6206dc27101b50a4e14981d28d2b0f3c34a47ff87b210323fec23103f513a627483a48a6f0b4c29b476d8a6e1db475c47f78fee09b406d47f784ae09bc5cb44e189c20e323fac5050a711fa60a3895a85470a9c15187ac8e030bf438045ff864e148c2ff47e589c6141a3eac5b30a751e761f584128f2b141422d476b928e1e543b582d3106d1e5616287948f331f541c287e48eef15ec07d8da28ecf36c425147638b32162c29d476189fa140422947598b9211ea3abc08f06cd0f1e196844d06b50e8e0a9809c82230c9c08883c70746114a2dbc029086f119477b440d8b6e103421b4709856222dc0ee46db927201aa311c4b112990ff60c883fd05cd15f61c187fe8af7148c45e44ed9cf637d2250c3eb09d90dce3118ea4831f1154283413189c60fac1d540db84b609ac6374095817a063c171841d142a1934098864b0daa193432185f10b5e065c26584a5017a0dcc06d8485012a12846c1834c82cb0b1471f4123854a1b6a078c9cf01e203b40ba817d02a2048c0a9815711c20d8c531415182ca0d8c0b0412382461d140a8826b04ae247c78b898c8a6f1d643b687770ecd054609182ed05de0bc4537826f0a6e247c01589b90362182430786130d7229a42b587410ffa1fd43f48a4f1d82263407484d50562054229bca6f0b2e163c2bc826f03e6048c176817502fa0bac3b088e0837f165c2c7857c82a305444b64123939e048c5318537131a165c2c7817502fa055c0b281bf123e3c5c537857b1e3506fe29b898d1d82293c0918a63139e055c075824b00563682091c9cf037e29bc29b898d1d82293c125858f0b3a29a42b5812309a61742091c123123d06fe29b898d049603c407683631e2e238448f835d14d206fc51245d180563ab427c45378a6e247c0f989cf02ea05f4470816102a6174453789cf0b2e163c53485790ad61d4a2e8c9cf11c2054c0ba817d02c214dc48f85cb03060bb40c382ef05d609e44d6828514fe1d8a29bc5370ba206ac07880ed0c3f0d8c0fa45d194c605d44e7853712da0ac40be816502ae284a29bc537004e07bc470453785e20bb476c8a2514d2273c12589510362298c30885e901e203b41b188e100ea25ba0dfc2e11471048e139853681e329a417682ef01e229bc091898d1e2e139448f87f70485048e09181bf0246024c18381ab0271048e4708029024625b42e88153139d174677c89ce8247048c014802f11c207c448f4123939e0bc41768ed9144a0c1c091809303e204e2091c8e100ea054c091809e8383360475341678ad612146da40f185da0bc4078896d1db228942e888e100520c3403a86530cb21ae40b3826f139d059e24285cb02ce26347608f13149d059e31484d501d2171c2e281c102cd17460f889cf11da247a078c5d101e2293a2e8c61f0ba2238230fcec1131a187c15889ce8ba317440dfc1f3123d03c62e8891f0e12263426a80f1037e0c340f988e0837f121c2e586531b22171c0f988e100e61a240df80290b891c2624383070b963b041208a4f005201cc18680eb09a6194c2e28d910b8e06fc34446f5884639aa255c4ab0491081e10381d087cf03ac1f346f382f20afa2abc3d90879136e2ab893489af0c8440242f7888e113c2834097804e06c474a809685eb048c04e42e1804e215a126c687107a219a115c2ef021e21f40fdc519053507e6119829681df04ec0b040ed937a03bc12580ed121607e44b181ef119e37044f186110bd225ba0fcc0ef049603b448585cb05da0bbc0fc82b112fe3afc12089ed13c6009c0fd8a031e22267407581b11bb6182444e85c5009604a44ef833313e107ee07681f9056225fc120890b004e0bbc1768ebf13da36ec30885f50e1107e60fc80ed121607ec013813883f703bc12580ed0362242a0fcc60903f236440768e0b027107e624389fc81df03bc076890b1dd203bc2e582ef1d522674142879c81df03b448582ed05de25fc75d82410486009c26886f481db23944bf87991102172c17682e105de0bac3ab899d050a07cc46781ed13a626f44fe8963102a093475382f505ee07ec0fc86210c5a08a411580ef01da136c26b86f28eaf23944bf80e90eae092c13c8a0309aa27d2509c2ed0e9127d6472897f03da07cc4e989fd12c618ac467475791ca25fc176817502fa07cc4e989bd02c2233c12b81530ead1e663cc88e512fe274e0f68ef11379239612089fd11ca26f23ccc2ed05e21e624b7c02502a6027a491cd970e71239617682ef1d7e3c5c4f688d5140500060008923008e29040f681f314ee274c4b788e51157054c24380251d8e1af67378eb6887701cc2e24001808e000452084c714ed000621d8e9b13ea0d7c514807708fa1aec362865f0c2606bc0ed800111560cc450986bd06de2902341c0130d05263e1c487d28877239421d83e713a5219673f8df48fc70ec4750443b81d603a421d46f584e23aba21dc98f1e72294a0a2c14501f90f5643281ae826704cc1ec83d4826704cc20e841910aa0f542de83588293052451943d5945e04ce09983d5065610ec50d413387aa14ac099443b8b7a0f5620b87dd08760f546ce817102e6390221dc4190836) (q (ReplayFast.packedGroup 6 0xdc18c888b121a008c03c830b0ca619546ca85c9051e0e1c23e428f806e0a3a18cc151126201dc0a8889f1af2182c2e48f0714010a3e53281ef11f901e603c853c83e307c414789f3147a00dc490869900020c64471838f06ba289a1c7c15105c229b218cc28f13e61a641b18000851f00dc49081511261094630585c91e0507c6093816382c622d401b888b02a2011c08680771af63b3c362802f0c2607c444f4163806e222c015825109aa134c0b14251806e222c0a88eae83e300dc44581510d3200041b18dc1110d04de01b890500b6225a090c58d0b360f3429d40378b1a00dc2cd8535008e00dc09086990002167c0c4858d02ee04dc0f8899f06c623244d480e5099e1adc4db41f1824a04da0bfc27713f504de09080770d3200047958151031205dc44f88a906c60d744b988a301ca229c45884c7090a1c9423e82770d763b24449412180ee202a01bc5950b1a048401b83e50af21a64000841f084202e42094121826e14bc090413783e204dc4f880470b1a166c29982791e560f94006800f002205fc1c881ed04a20c640a884230842109418489e9051e194c0a983c70cbe221c46988e30fc6237a18cc981140223445428964851f054418489e90ca6195c0a98d911b6223bc4608f0d11ad094603b889b09da27020bfc59502fe12220f8c58d0b3600dc1f28532826f16542c68a0f0af207cc0bb86990002107c0bf8421026d04860bb817f02c21a6400085950b1a107c210812082c7108c21088931bee22a20a8c15104d60944086804702a20a3c4ed802b02c627040c2ce790611058e34c800106c60cc446689c30eba272a0a8c1f1030a0944147852f1242058c48e8047071e242434c80010b3e163420f842302ee05fc212836302a212a445c83b11232133c0a9831910d50e3e4958077121a00b418486550b923c1c48c428f83e20a3c44d826b11150a3e093828f04a20614135852f13a10a3e12881f1030a14bc490405b808e01dc02d425183e20944497826b13b9094613781f104e224220b1c38f1e56058a0f8c3b503e209447958f39132d09460f88185076a092c12889970726224c02384150bee2602128c59502fe07b4160825103e2092c14785f7004a054c238804708ce29844bb88b5140e03ac03980791baa37d2238c18504960e4c2fb89771dc6281a147c1f1030a0a3c1c981f311e90a3e2ca817f03da0b040f8824b0bee011c03b81850496119c47a8977116a281c01b8df5051e2a2c32989570c2a3b5435484d10506090a233c24b08ae11c2128c1ed03e2277422b824b0b2a05fc160847083e309bc3f988cd03e22584210842304a237dc13787f3119a276c4e680eb09a6011c03b84671daa181432985711136007c03c8df50016270403f835f138915c6210842304a237dc13789cd09a6011c12585f71c4a270422385711bfa270a3f9c421084609446fb826f139a134c0238077049607b44b084670b8e194c2fb830d1381119e24389da84a30ed4137897c830b09440c289bb04de266a0c2c7f304a20ed44bc84e50496166c0c2810d03720a74121859502fe119a1dac2570446094412f899b076a27741c9852f13050946134826304a204344ee425184c609a44ee89f504a2098c12581b9054225f44fdc59b030a0a742ca817f09ca119c12149f585421fca4f8c02d003e227a3f9c7f304ca09ac4cd47f3920a098c48446658762278c33287f293db03ac4f4c02d1c6d278e1d88dd893a7281433449cf81b22192392c41f084a1c920b1c4210846058c6fb89ce931327947a089649203134c26a89011239261627c84431c0506f672e81bc92033ce448049839136049c4e846998d320fe479b4785930a26241b789828f0739e46fa469993a63d0c4e9841f08421a643c187848d33107c210869893bf00ac76749d387f23cca4e7ca6104e224720b1c163132e096c49740798086011403c49c989a613544f78f39130126f61e7838310a526e60188e768abb141427f8452873703ac1cd405b9cd2076a02bc05b00ad052e0a5855d1d32386c15f49b3977a097c5c949ad81a200624cec3890332367a426c3871099199e333831c931b15442bc46958b32162c29a428f84e60a3c0db44719d663cf2236c46d08e116c608485b10d29261e2218dce8b6b16d4267497f9cbe11e2474c34f11c904ae0c9812a832323a41b3415b8322056a45ec5ab117914de17985368ffb0aa43fe41f9821e07e24b6c5b11b1104ce09989e8914b04cc4524969826629124b1c133147d245e099891691b304cc46c495b826629224a6c133143d251e0998a34926b04cc526491f8266282a485c1331475094e1fd8252847b147411e48e986d6102c1ad48e58192186a312c13312d10ade0998986856b38d46f681fe83af0ad40eb82b6869304cc4e4419f8c4a36441a441418172067c0a042899d3633b20ebc1d705112386070833506cd233e0cb8a14917b0b1c6f7487d894a0e0c50444b7896e083a2d4c87d0a7214641564401831a10e420086390d5604a42d4452b8b76389a292c5250a56168a391c80f07121c8a369c59911d1145628a847685f716ac36982fa916f2d1c0aa8d0a913b1f743a787c505fa1f82440ce4f02c121f62dd8532845b16c411641a38b7e068c6f348578b6627ea37fc519053916a62d4842e845b08b44d945719b52118c37f45458a8a) (ReplayFast.packedGroup 6 0x38e20acc56f02b2383a290ca170a41228e53984770b192136263876a819f033c29245878b22161c29947f38fe63b62414cd1719ea2d241c68cfe8a4314841b547f38dda3cfa2cfc3670b3e0daa3d7c7af054a1f0a3ccc7bd0f8a0b1c3f0479180d61fcc22940fb81f63afc0f280188e5f1cbc1f0873e8eff0e241c388288e1b1dfc38683850f211c6638c87990e3221344c7489f896a0e02301c0290c05226e118851a8393072422948978022384a449c17102c101de13580769117097c3bd41238326048a18cc02d0631221e1c38de4812b0e1c04a486580462192091c4a702451be60a189ae8bff17fc343415f86fe20f20aec46513bd03560af815d0389020604080d4847f050c11f45f98df20d9a0adc7dd0fc2056c3a7442d8f4e04043a840f9885a1a9c2fc80f8847f08fc16040f781ee025a401ca5f1cde36f23fcc5bb0a691da6443886a89ef1da427b88030592209227bc4f7059e1fe23b4c77309ee1da2443c8bb123521ae3a98dad0e95215e11b82ba857f21dc41682c7108908fe0f3823f057d17be76c84db1c2d14de29b891a818317bc06048538ad62bd2420c83d06711fce02885148fd7067405880e485eb00a417a422b85de08aa3f2c073010919ce25684af0ce50f6e1ed827e8fc712b4257855d0d290fd626786f1091908e611c823b05590ca6193832907e91e16749874e8ef305e40488d748eef0bbc6ba8019012e03dc14f476187c220743aac107025504863e482a50f65046609081188b9f147c2e7472588260daa391c7610af11c4e2c785a1099d1bee2c48f1e856b00bc21b40c381860ad237cc35b07de0daa37ac08d02920d6a270c4e10615137e279836f09bd19b6245807f06de3bfc279438d86de25ec336838c8d6f022c00c46a9857216520fec7eb03fa20e228dc51d0535044628d811109cd1a662c884970a391a2e228844d066a0e6a344c47708a5016602c81cc874b0fc41d246738da61d8c2ae82ac8cd3146415488568c3316cc0a84605854a1c4a300c2a50f6d043608681d28beb011423186f68bdf1bd428f84528b9f0c9c23b45b98ec21a522d1c36708163cfa2cfc3eb1e7d155607a83a88a431e741b3451d8a42147422943f58aaa05241fa459b8a4e14b406045958a5214c4060458d9bd21492081ce2d02050ef619c83bd06791606292859110ad15c62a98524852711cc14945258a06148e2d9857889df16442c3853489db1c8c40844df91660e3208cc119012d12ae1388ca8847f08fc22944a984e23442248cbb106de2eba244cef50619120e02184651e0909a61348bbc88e311543f2446d9c1a3b7a233c4ef09750f7601285f50bd21de21edc0f302310ec62b7856d1ac50bf61e782fc87330ec41ee8398873b110c241839d07b60d6a1cccd950d0a0d34004839888bf3b7c21d85e0886300942f9809c875b370434583ac884b12441ad44238ade128a210cccd193e15bc668441f97a62f3c2b78bb2882b01d404243e586de38a21f1c14906aa02421efcbcd04b6320a1dacadd01b2344206dc0db13650e6e70b83668723032c107405980b2015404b438f89a60e6a1a5c023139d0d0612f86fa863317bc21842e18116025a106c20d12910a3e28b83d70a7508ae291811710821ddc00c80c7028e025a02bc7d107f61f5a000c00100ad07c60008e76838b00044dc41bd800211b20c5c0010a49062600084aa82ff00041154177800216020b1c00109bd05460008e5a81eb000407a412180021be2086c0010b71030600085a2812f00040c540798fba0f3c3ec405b806222ba023c43f069500de2638db880030004016830b0caa17241f18046800300dc0008f2e806f016c19a803680ef054c04b405b806e01e44f9833313c227ac02d89e50002281c4e48a01090a0dbc02380770c02199c33980070695016e7a089651402121c0008a0701821b1c02d40c19e82259450084870002281c14788d1006e01e44f9833313c227246c885c70d12117423581f71ca624f2042cdc1004e24ca03cc0c10003000429780848003000403c88d1051e279401b812113e60ccc4f08047021a01dc4f5847f1b2613ca03cc079010b00040238077006e05442c6859b0a76277c1c9890c80f30004042802500f1021603a8073131101e6795800113de03ac01b833313c20434025852f133e06e42e285cf0c12186422281c5121a0a140bf898080031a640008f2b006e109419a833106c60d74023810d12e601e40b18085142229b41a08a2682c700dc03083df144628dc52e84f306de249c3314085806e0cc40238973083e108c0428a0d143204de263886c810b00dc34c80011e560cd4198836306ba011c4b9807901d600940868151084610944f1804b07621994334800b10a620343c2807504ea04a44d240798846109447188ef11ae236c46f845f11a500de01b816280b7380c4e04037824a00dc34c80010b3e06242c68177084a07c403c805b111622e409b890d065e0d74023890f122624ac48c80e5099e021209bc03700b6222c0f8813702a214bc49789011495016e02d807902a21a640008887037a227c1ae88a311620b8445341bd80f2221c0a881bd061901e603c869900020d8c01b8151008e01dc4f58a55123101e603c828f114600dc489869900020d8c14789e5004605443aa428f8d320d8400040798d3200041b1804700ee))))) (q (q (q (ReplayFast.packedGroup 6 0x8842978527066e00d422a806b019613fc27288b8819701ac0288897019612ec2cd820f09261e42045c01b0542022c06782ad09da04642dd85a90a7e0f3419a83d90f1a04b470f8150825b133c25988970d06388c0fa8949047617f437683a68233033c08c83d91165046608c801b0116088474880cf055a13b428c82a100c204b40b783e903be01e40ad8bb5068a2f320adc71903121e92096c01b066e0466067808b066a14c41e6801b04423a44156868305420464246898d025a054605c889c825b07d41b5820507da054208cc0cf01160cd43c68531079a006c11082ad0a32225c1508367006202fc0f7806b019604642ea84b7089e13ac11c872301260884748806101720d940d483f9038a0dc4096815a832312a45d9418984d634220b7c8970a95033e067808b0d06006c1eb85171e1e23e46ff80350775053645d886a823312ec10781e30a3a1a2206acd0d176605745ff40cf8116225c00d80cf07b2046413f82a901a904661fe833681ab0f646ef816f0b7a088445085871d1a0622067c08b112e035413f82a9019d0356045801b01aa046401a833500d61b4c028804d07023c841108e6d041e077c38c876900f2342208cc0d5003639b41508337079a227206ac27f0116092c00d80d5006a0cd41b1835d07fa01ac369837b1c36014438c849d00f234245b48d5711aa354206ac27f0552092c045801b05420cdc29880d5066e14c41e683f90d060a8410a84cf0de2116c74e84ad0a56134411c81eb03ea02e41b08119118224c43b48cea823305343c983e1059a0e1438240d5866e0f3444b868304423a4408c80d503ea064422d868a823307dc1fc80610352104c33081890492081410584d102320fbc1b887651262085a1b8c79312da0f8416683710e09152e01a833500d6032c3698051041d0d1615f873706890ff619a8f2087b7397c25140f98ec20f6c07c884485f317ec17c864d0d561d3c34d83fd10e513b61eb8686893b303c6af815d17a50f9e41c8383108d0f6e52387b0879f26f443640fb87ae37fa045c06900ce038c06f83c701160ab428c86b7022e025c6ba808f01160ab403480e301be019c1e385190d6e03ec08bc179053e08046eb8e5281f7019c1e380df01c601a404582ad0d6e006c1be8939043a0a8404b811701b6018440487a48117038c06f83c700d2019c00d87f70032022c04b82a907b60f5c78780fb04fd0f1e07081f485230dac129c3e3082505360a6893119ce33a45fe866d185505365d78b8b170a19b45d8401b80a605340358031112e006c29683330662094c1e382ad03ea08040f181df040a3cf42cd81630af60dac14888cd0abd0f1e02983310666006c0a6806b0062094c29687950a0613fc25d859b03ea078c0ef855f08a60c9c148c367078e0daa129c52d044207d426786f10ce6188c2cf8da2840701a4077414d842620f40a680df01c60ab403480e10662014c1f3414d81c2006c13a84ff06621e5410981f5116a114c19187f306cd006e19980531e42161c00d82ad0a321cec03582210062053439a8203022e368c3748253053d080e1998f210e7608842c3814d0e6a014c03580310da6006c15686190a3222cc150820304a727fc0fa420380a601ac0188221112e0ccc19880610f6a0a7c123844f09da37cc24e820f06fe075419f816907f20f3c1018079101d080e2058203071221e4438884704a620ba101c877108a21bc41682bf117a18dc2a5414d8666006c459873b0352014c03580311e42088444b8683055a0cc422d82a103ea080410181e303be17fc39f8291048e025c227814d1c8e0cb239fc33108b60ccc110805300d600c40fa820103c617fc06d806109d91cee109883d01c6006c156805300d2037c070833107cf07d43ab877680370aa440b801a879f1cec39f83cf0e5d006e19985871e421494029806b0062006c110889704961b4c19881f504fe080c0ef8ebf0492062422784d10b7a206c0a783e703520c8440e43e7903e24c47578cf11a6e0f9c5ac481f8eca23043c9876b0e6f0e0c39b481d912e1a0c199833102321274723814c9037206c49881ad1d5e18441ee8b5890371d9440d8bc317822f1446a8b00903738c44f68bd6902f038c06f80e1066201a402981f50fee1d5c00c47f781e609fa3b2cbad13562ef206dc7f701b51d562fd86dd0eaa21bc1e7886885fb206c40f881705fa207203ec76500fa1d543b84217842e33c21e3c355069e0f1a35bc29101e61adc04b480f9a5a3a6c5e643f587ea0d9a406c32306a2114a3dac17911251ebe0a483f68eef14643bb47278a521ddc15645b182421ed41c187ae89db203440784ed0b611a6628c829f05521c9c71244bf8b3a163c29943bf8b321a620bbc247097e05da07bc01901e703cc07b43bb877e0eec19b48ef8b3a163c29d48e3974e096c62e45358b6614d246fce2508ae14e246dc7dd0fbe0e2438d448d884a12340a848d7896a28aa469c3eb074d11b6243846c878f0cdc1e3849d07da06f2468c19d1c651e963d287a70b6316c43d048119da635ea404c809101e0e0c408410d80a235cc08648cd8aea161a086c151021923266c98d7a91832f544d58bbe9173175415648b58926123c2cd48b3914216f429c858711630544156473787121cda457cd0b02a62daa454c15316e5180630087cc8393078c0e448a78a32) (ReplayFast.packedGroup 6 0xc9e15488a681a3034473a40a7814e3922192c51f064d07f624a81fc83af160c0eb41118896044217ec44d07350be62d9872285370c941ea426982f2060417c42038e1a080c1c4870d05fa080a131c3e5115d079e0f3829a8107020c132826304d1020e041826b04de2eaa060c58901810d9601484d885930d943e082c90ea50c9e19383c287df1c14381872b058a1c3a1f6ccf71a0230cc3368c02827b0c8c25c837a812304f404843b5876a2d421ddc37f107a0eea1f4c4b50c350f9e012802b16050f960ab88b687bf00442b2844f0f3d0f56066838086e30dc439943c989aa09742e843c182e636721b8c3710e610ef61c4838510550eee1be837b01a229621d3c17b02e605821b2c2d506c90dc61c183890e590d961658748868b0e1c41d40cd819a26b2196c58b08ed0bf61c1870685f7067444042f9812235da170c46507a90b360a98b7685870e4411042bd95fe03645d9429d90462124161883085231e143ee424d8fba08b43e2423980522c0a101c70d0e160e1c3be40c18b2216642ce80c081a73a4428680d283230644135826f17a907f604782b903d50716101849e83131acc3e1416f890e1214616415f9bd215e207cce570f8d021e04382e0816f0f6419e40818ee2210c1ff8848800300041ec80f880030204000821704360542000c0010103085437f81710a3216ec04080a9016e3962040c6f1010100060af8001043607cc0fe400180023ad425684af0b71000675a84b102de000434a416f817207140fa408d8f920b443f3400182be085c2608189043608542dd821d03521da40b78eb50b2612c404681ef00020af40a1824484571c8438b82c70e29085e3f18eb48417181438b416f8e2e1c743808720811b05bc04642059b72080e6d9830a83fb1c7c10e84c1011a05bc39741e783021de20b7c1e702de036456085b7154905be5478b31004605bc58241e7958e036459d416f88ca2cec77b8b30811b333c6558bf30b6e2cda040c4cf095a0d9c000808d0bf1000619c8713043a05bc00083bd0102025a0e2c5a306d506266528abf19362fac0c1c023086d05be26783390002188a0afc3cd01f102d610a883c814b02d40528e5882bb079c229415b80ba39620a8c2a31d5505360ac8ca0828b21840d7412b995a3a6c5d24115824e2b0a082c3c10aa903e63b18eb481e3147414e40d3897a034c10740ad81e6092201ec311015a00f206ac15f1c55032e25a88e4811709340e6883d039e045472a408389562e6203ec0f3048d013625a837a8037006c1c9804d097e0f6402685a105e20534033804d05de0bc42d0814d079a006c15682730b2e149419a8082809b0134071808b01be006c0f981ed072600cc03380d50b0e01f40a483e3003203d41f9835d07ed01f602680d50662022c00d8393042617dc15481ed006609cc071806703e603bc09682a101c6377c0ca8e9d0b0e0af410e8061082601f428b83c9111a032c299810509a201b42d2876901e217ec09587dd08520be2078ccf71a3a300c6198c691696346c231804b090e03a401286f680fb104c030876901e201f43aa82fc81e3344c6858d1d026e346a06ac04d00ce038c045821301be006c0f981ed006603c41548e251cc2111c19b822b0eee0cb41a980d481e3006c156804d01be038c0458067006607cc139812d03da03c40a480971bbe0f8c6bb8079010503c60778ddf0e49022e19a808a81ab005c01987790fd21a62045c01b00660134071806703e6022c06f82131cc21c9c07782ad12720f340f682a100c20a441b3836b1296186404683f90aa6025c08280d50256144206ac4f707c21442045c01b009a084c1548e9d0a520ccc0da88a304e60f3403389390107006c01980e303e603bc0ca80df043a07b4150806105220d9c1b5801907f2022c3ce8413028a0d3c082876901f1013600d81ed0726013419a816f1e420882026c01b006601ac0298337003600cc035804f00a6385444b868303e607b4298804d055a389434c84491e4a0d9c1fa835b1d220882026c3d70a52006c019806b009a014c70a81f303da0e4c13981b5112e1a0c1b3836b11a6020c11085fd0299020e748820f022e119a00dc01b05de0ab412581830b1e0544788852f0a0603c40ad80e11d2e020c1988dff00f1020e06b82f101aa020a0adc5a10b1e0bc477d4151803616842c7859d05e2053407081f51db63d244eb408381da24c4041860311f5053675a8220825b140c2c38524823336341f2411786d60d9c1f6842481ab0dac4eb8ed90fe60d3c46884128197145c78788f9006a1482045c8d11e4a104a00dc0cb0116006c10e852f0a4e14b419b803508aa01ac267852b0ce613942ea40cf9a2e033c68a40cb819601a403380e301be0384045801b054224e42978527023204b445a820301aa0ab427686b7022e025c6ba808f03ca0384030807906d20fe440280d7029a0f7c3d2414d82a217743af84f707c215f206ac1d50a5e0cdc22a893901be038406b84f10542092c28184ff04ea0aa42ae889f0fe63a741b4845d07f2104c376814d01aa06543c9876b1cc611843518deb03f905360a6815b02ba131c23c86bf1b62127c25188470a860bea0aecd03169a10545dc415b9776301c0ae8d20829b1e4c0a683e682a320a468b84c71a2904b61e380ca8233084c06540cf898e3422065c08b0036)) (q (ReplayFast.packedGroup 6 0x3dc0868cbb19a22fec66288c909e5043606f80e301ee035c0868cbf00ea07b408ccba1004e24cc39c410d81be038c07b80e101ae07b408640f79db6023c07b410d812e009c39c875d128a32ca077cb3b1666231c59e8b05098e03cc26f8019011e2cd2075c0271021020603e808b01c2038c06f80d7078e03bc0758c2717f232e46718ca508d6121c4d08ce5010215ac36386b10cbe134c6ec8cd5075e386a075c0e10116035c06f80e300fa03bc0758b33161e19ec59e40eb81c2022c06b80df01c601f407780eb1852307460c84c7071a056460f8c250116306406b815305ea0d7460d40eb81c2022c06b80df01c601f40778073021a32ec5fd804b004a026c22f85e10cbe37641d780eb1c36335a086c073006e1b3c2f48025013503be6688bf3196a269c59b8ccf184211940258073090e009404d845f0bc2197c2e38dd909a20e541d785551991020e2618afc8103380c7638ce480fb01f422782131ca501f6041806900ce1b6c04580e101c6037c10e80d704263a7441e817f09da006403680ef00fa0a1c0408ed9082a23842148097010a2ce409b8b3c812f2ea457e8b9d02322e7a040c0e101de07d203ec06900ce038c06f80e104263a740bf80191ca6111c1cd81a30db63a7c0dc808b043a0a5404b80870d42051c09d807d0cd2094c3b4808081df01a403380e301be084c74e817f003220f42768e53088e0e6c0d186db1cc207b42c0896701dd02060408ca281df06e407080df00ce01a4077825306d60cd41f181d88107084c0338e9d1ca6111c2278519049639845288e9f08b60cd4041818b05ee15d46ee41018e9e04043d1408b8432022a082c18d0ddd022e07080ef046a0a84086853902ee13fc09688ef0ec61ad407180e1042601a403386db01be104c0a4809704a20cc41ae87af0aaa041447c8269011607a42ae4251854204b420981490d6a084c1b38dab025a094211ac0e106d60a8406f80e3046a05fc024423581c201a408682a102ee1fd41b4876301be0cc41c080670db605a429c84ff025a1ad4109801918160d541ab83ab0a26114c192853b065a06e40ecc21d03b212742158d131aca359c4268d5483b308743b4886d0102347468584c71a3505de150810d01c60384034806701be237c0a8817f003205dc0fa808f06d105de150810d0d6a1d8c0a8806900ce038c06f817f0c32038410985190a721b6c00c823503ca38cc129410d81c60384109806900ce1b6c15080df043a0ccc19a81d902a20bbc28c817f00320dac710827b0b6614d427e8ea30a0215d444f81f5021a07940bb829884f71d5c129423585ee3cf449d41d985420cd4199806900ce1b6c07080df01de076427f827d046a01220ecc2a10b02084c0ec81ed04a30dac12983270091076615081f50f2a09ec44f82fd06ce07f437a8daa807f001c01f8dc48143028455680e1162231046228c43098e035c0ec8331187e30b423184790d8617a41d141d981422ab407083668143310c0ec86c3014235ec5ef41d9803e02845ef804301ae11a403240a1988202845c68c4503e62c444fc8c3f008a035c73e85df0d8a3c2462140a183b22ab40508bdf04a2011401080d700ca177c3628937188509464fc8c3e814302840ecc1d91d3630e2050caad1886008402180d708ca02820eccc4318820cc40708c3f16221d7462240db896e2e5c01584b7172e325c06d8be908ca15246458c97098e32620a2c0d91031036e64b84b7172e036c55e802104a2080460b81f7042a08440ed86091932364424381d918de12e43e582c70289036e64c8251042601441008c1703ee036c630806b096e2e5c0188b2d04ca3802128cc9704a212e464c4251992e12dc5cb8251157a136425f4251992e12dc5cb80bf107a2cb463d82510e71036e028801b096e2e5c10c806b01b600d44988c7689b309440ed44c384a2204a25fc83d18f512f62f48dcc897714f400388648973131c645449581b2125225bcc99192e31bc0f981ed165a305c01281531d6e17ac368803719150b5639c89230c1610fc77642d185a20b5416987a085a31d14168874a89673a9c15886210c7e0b72258ccad19ba336c0f981ef174a308c01784870d96332a052c519014a1ed437f419d819a390a077c19d00d2019c07744ab8b122052161c1ed05850f4e75b8e6f0c5d03fe225844701fd0cae255832a8783077c069410389aa03a4081432b87a60c8419583c1070112ae190858b0b320f4c34b41dd890e0772254c2190035097e3f387bf0ea220dc359422f84be08ba23bc477128634fa07ec17b01f90926354824881f303e43d6449d893a055c454449d9692055468940b181620bea24ac4c7090512360a98b5688ef118c2358c108143028423f446797b2131c5ed445b8a721f54283415f88b6057a11bc2370df110a659b80851741109614287aa81cb028c07240c3898a0932040c42b0dba1fbc438885510de020425380c2882b2e9c59d841519850fc62a883f0880f09ac49843ff82aa101a1fec4c30ac503f60c080fd01990fd65b781531a1d0dc6190804c868b0dc4400838906890fce2cc857b053e044c311429b801a005414d426984d237fa1f2c77f10650cb62c4832c8397072c71c408d811a1e9a045c08b0b9d0d961b2830c87ab156420943c38b7a0f6429d439b8646227a000c339107a000217ec45105f9) (q (ReplayFast.packedGroup 6 0x4dc0bb806904e6092c03f8b1d16ae03ce2b5810280ff04dc1398279049601fc0798c7501d234cc06dc0d9086101fe09b806904e6092c03f8ae304a634c204bc48500ea380c737896e80ff04dc0bb80690ad60f4c46a80ed06ce0cf419c836b04f62b84555859f07d60ee41bc84e90b2901a6139827901b60a5400f806903e601fc6788d3916b2054c0e0407f84f20a540f98da90cba17ac03f8b51044e344203fc27904e6036c074829503e636a432e807f0bd6007c04b8153001601cc0a3873d04a1025e6d486550b92007c5c081dd16e101fe2f58d2316fe054c39e8d6080d309e403f806903e62e02034c27900fe358c13c807f1a4a0a5413980db01b2049c6b5832f1a8a0114034814680ff0a54139827901b605fc112815303e6050c5bf835d16e22d9c2638097161a11ec35d8d9103da01fc58c409784f22d9c5b88459007609cc06d8dbf0d8e364432f807f11ba2c645af832f00ba20f428680d50526078404b81c8844b07cc13c8d2302fe0a5400f813716a2055468f835d1a220ed468384c7100505fe13c817f03e62d4414a801f04e6036c0748137076a049c68c832f19f6011422f822482ff07cc15a8295003e09cc13c80db03da05fc1ae8b7b1df231420bfc2cf050e0ad414a801f04e609e406d81ed059a05fc06c8ef91006311a0bfcb1902fe36e41ae86c716ce364403f42cf850e0a5400f827304f2036c12581ed059a128c36786d10bd2190439e82dd05622c62143c295003e09cc13c80db03da0b34263828716fd0b365b88ef918990ad613c83f90ade15fc14cc1f302d21d4a128cb711df2094214ac279026e2bec56e827301b607cc54f802502a63be40f68ab2850f3be462941c19df2070213dc01f0ad60f4c13481ed187509a62638b950e7909560f68ab084a731cc26a856b0e7a25042f3425183da31320eec4c71b321b2a03fc2b100fe077211ac4651015089e702822583da30da107ccf7008a117c0f68c32840f081c0ab815316f1081e5a781551a3907fe2b584d509f21d9c36f41e98ad613540ab846503d205246978361131634a20f4c56b098e0f6c783400b8bd6363c00541d998da054c59541c183da30f20d1c1a302ae05545a641a3859a346a0cfcb25024e2a320bbc02502ed06361de83e482ff2de42b58b7a82ef007c0168a9282b308840f6820e806700cc19b414996a6054c675414783da31520a1c15702a62dea0a0c56b1309043608684430c2d04ee07484d504a904de155801a806700cc08cc0530223000c035410d89f238bc18640f58ad6121c31786c71b2218a407a40f78562067a07ac4d50e1103ce55d8afb06322b92077c02b003e2a8a071c4a703fd038615486fe80fb011403e40df82aa054c00e81ed186a348468d80df06ba343468180d91c520dbc67c832f024e345206fc07302a633b41a58d0c814315ac27d409788a2044202ac055040d023e0a188568117109c1e7408988160502042c2d10f9a1ea4167875281070aac11040818d6a1d8c24b407d80ea007406c80470bad01b626380679b32248a025c0d90905011e6ca865f008a0dbc023831c80130f5c4df40038952020403e808b01c2035c001833100122cf462f8bfb1976012c03381ed194e30a4034c073004a03a40a9843b1dcd019e5fd8b3d19c603ac5d4400980060cc419a808100fa022c07080e301be019c03480830012316c62e8be318b2131c3ae813b172236e40f68c128013020c06b8089001207b4047806d183a32740e0803680db0214036408f984e03bc652408581ae131c1c68097014230640ac835d184901b65fc867b17b9002606b808f00da01cc0798bf91706131c2318085004e0024113846c81e701cc0258097174e009c042845f044a11b204bc4c7028d023e65c8bef173a131c2328ed70e7101b606b806d0b962fe45c18bdd17ee131c1c68bf1011e006407a8bf504b60eb2036c0d7012e2e9c66d88e3136202146e0806d0c12006432f80f513c6335204bc75d12062e945c48097011e006407a8665174502265f98ccf196a012c0798ba10232009c42c82e10e7201d40448eca81e707b464f8c2101df0ac4012846c81072cdc5998b3b098e2c1409d8db9161e07b4041400380fa022c070800316762cdc59e8b051662131c15a8afd03da2c3c01682048013121c6e38db88007022c040807d00ce01a406b80ef01e6000c07b830b0cba17ac04e800902a61fea004c0e301be03bc079806d003201d408680f5000600240f6830b0cae36c4329868501ae04dc6d78ba717422ea45d18ec709c20db41ce413799862fc415a8b9e821b3b6c4d140f780fa020404580ef195e2fb40f680eb173503ce06b8e81195e2fb409b846501e6026c77685e281e7009c0f68b9a81df035c0778e81195632c462b8c1b195e00dc3638d911d4e326a077c00300e630846138bdd183630a4232885b0615020603e808b01c2038c06f806700d2035c040833101de03dc086806d003203cc463807312b9043608681371d022cec59b84c7167904de6558cb1098e32ba086c13702922fcc667810d195505267408cb1183632bc5f68147806e04ee232897e826f2cec5828b31021b119479140ef81c2020419883668103020403e808b01c2038c06f806700d2035c08680ef166d043606f80e301ee04346678bf91972330c0f684f313a62e9a086c0df01c6) (ReplayFast.packedGroup 6 0x92c38980cd0056172c6e980d7037628b445640af81aa02bc0398363037d02be06a871305de0bac7548dd302a202bc042899881b70bbc17582a281ab16842c78efd019b1c4c0018dd28137172c2328f070d8a1afc3098db1035a36fc488407381da01cc04d80cd13aa29ec456802301aa07cc0f68f1711ce25c4542899081ab03b42e58139028a290a066c0ed00e6026c06680ed111206142e540cd9e2e03340058ea8819b07b40f980db03da033444a80d501ae12ea066c5cb0f06223c44c80df1121026e03980ed01363c5c1c980cc81bf0ac406f40cd83da07cc066897111ce275453d899100522a12066c17502fa07cc0b081ed01b600a406680e713b2121c36589c681cf0bb417580e7132a054c1e985610ed1039e15880df150a26d206fc5cb05da0bbc21240db8b960bb417788cb118622fc463828505621eaa066c5cb05de257c4ac895d050a054c3a3409b82720bc4176809303ea3b641b3407380e6090409c858f0b2e15e417681f303da232c46188eb11e23af445f407381da0bb417880731db207b404d8929150e23b44ec409b81da00a474d8911120e059c496407380e6026c7614073812607d4076858f0b2e15e4066807300520bb417580d512e22a044ea856b07a6053c3b440d58052172c0dc85a1030e0bac21b84c102b101ce2c785970af20bb417589d912ea01cc3b4814f06c9033604986a481370bac00d40998702080a03fc3d7067501a600585f6809703341be404789ca063a020c56b0562047a005c24b00d2002c02080471b52196435c86571b620502023c273049604dc034800b00821dec55a8c6b005a0c1c19c8c65098e10dc5f2883d03da07dc60a8a6703e62c6a020c24b04e6002c03480410ef631b2020c00b1b52196435c865d0b86194c342862900d20c1c09b8273049604ec64a8abb0082055c0ec8c93046a0d845f3833d067203541d783b9071e3232020cda90cb21ae432e85c30ca618a409d802d13d2049c6d380e7191e32344d584d107ae0ea2005c27900160fe42bf8069008e15b4020404783e6011c09b8adb04e631b4074800b07f2092c10380db169d011e13c800b07f215fc0348273049615a402381f302d21e240aa81a3163613546e186df1b6237445a3404780d215a413c83f90afe01060ab8298801707cc09b800b00822a6c02380df1699011e0d1806904e6054c5aa8b29008e2df2020c00b00d209cc12580410096054c2b5807f01360d7404c8b231642131c242849b0d9a1ae427d409982a601a412581ed01ea0264589409b82a62dac5938099898e07fa03fc153026e09cc58e804100d207a419c8b0705521432025c00b008204dc0258177159a050c5a0404b826e012c0e48a90809701a409b827300fe012c56b835d15a1012e04c84c7004a0364025809b06ba07b40b78c2d1d8e027e7378e04813700946348b0b01d2026c197820e81370cec2868283062d0266685835d19f901fe0128099065e01fc0938ab515a63ac44038dbe8133121404c8ab515a62b3c26a8dc8813301d42428025012e319467980e909aa17d204bc4c702fd01fe68481c115a90106034813704e6081c0ec804119de2d3c56d835d004a0fd468280d900ea026c0ee85e6808301a413981d909aa081c09b848d02a60d745b7819f1539002e03f814700d209cc005804116522df45bb80478ad60d745b180f703da2c52020c137004a010457c8d5f1ada03641ae8d4f024e01d46b48099065e17840238d42808301a4139824b012e010404f81030bce1ae4079410380d215ac01283d3026e1cf412a40f38ad6135427a409f99220d7463f40419a8e0d746ac400b828e01a409b827304960a840798025001615ac04b804104d2040c642835d18f9010604b856b004a010426a809f09e9047e31e822e813f1b8c37286df0bd219046d8809f013a0b7c251806f0b5e131c708404195720d7455b400b804a04dc139824b00162aec57b80e906ba2bac03a85f3004a027a005c95b004a01a413980411912356c074835d1a9201d400586e51d610106012827301b20104649835d190201d404c85e1008e31e41978127191d010606c802500d20a8407481270082047c1ae8d67065e350402281ed08be313a08fc0d91a9a0cbc69d804503da117c6224041823e046c074802500ea002c04c86c50bc218a42e2822f0682010c02082e5056605b4319828d0a1e11fa079c069026e09cc0798b2b153a2de45b784d506ba067e5b2819f16ba0cbc0938b74833f0114231836f0cce07b42458b1681e704dc139819f06ba2c9c0798a98833f01a40a3856b026e09cc0cf8a97152a2a34263848509361b340eec6b91d61067e03481470ad609cc0cf8b2316c203dc6c3419f80d2051c2b5813704e6131c0798b21090a126c363865f11ba2c7c197819e81e7051c034824b003e03ca0a3c137028e2a445a78b4d03932d2c1ae8b47168a36fc363865f11ba049c5a1832f1691051e09b82730496051c6368adb01d2036e06d8d0e828f04dc0a3835d15ae346c685873d098e178c2f585c90da211e421f8ec6828f009409b81471a1a2b6468180d900ea026409385e11a2a011c1978cf88383033c0bfc0d91005051e034827304960f7436786e31d6231946df8c6280ff01fc5a08ced19de04dc566817702870ce467584c701b2120c5fe883d03ee299c0f68c2a80ff)))) (q (q (ReplayFast.packedGroup 6 0x386412f418788a208ec0f5416584ca24c2073c00b01ce00341ef40f381e6227a07cc6b30c8e3932066c21d0fbe02cc1fc838301f2059405980cd073e1f3a0b2c5ad0432065403c842f0d5e193c3e780c90432000c72781870f8a063c0b287bd0aa6156c17c41878e960f8415082a70b021d1207cc3f9082603e43e7834f09ad03e62d68219032a01e421786a70d5e1a343278187069e03e20c3c7d703121d3207cc0b30432061c40288e90626000c2cc85931c9e20d41fb8e1b0dda0a7c3b48e3d01f105fe0bf8d1080fb2cfc03e8aca833b2fac6528abf194e026c64f418f888e063a0aac00d02a9063e227839a830f0d3c1dd405b89e2169c0c3805a831704fc11886ac830f1424299417782e6379a0b4c10b1c0d056e0fd8048829b056c3dc4115861e0cda017c115005e009c5a9411584722efa029c51707ae23e40298018821b138c1d240fd88aa1394711406b8b560f142a2404f88c627da002c00503e600141988335009e342467a8d151a2e2d24035835d099233fa035cb49004a345c067849d02ee07b4618404f809e0cd40018035029a03f40b48763042e1604479806b05360a4408640fd800a053401a80fd022a0cd421e804f0006044c44b81ed04421d8c1c84115809e085a07ec04f029a085c01a804f000a11641ae81150662053413e80fd00061c640948c9e82fb0efc0f3414d8bee001208ac00508b23894002804f066a09dc29c40fd809a0df427184e501f90016002804f866a04540348331000600d403588970036013c07d821b00f205320b7c05102210536684871900960d7c50e4115887a006a086cd0b00061c62002c331066a000c01a806b009e0144002853908aa092c27f87631d6a01b407d811508a601e42ab8df902fa187a002c003006a01ac028804f112e0cc419a85391bfe1d8c37f810d048a01e4002411588ee34544ef8bb480db1d8c28a400580da34246008cf51a2a345c5da8c67022a3c24785824f050a110c35d80050fe104ae1a8804c822b342467a8d151e02345a086c5bd081a04340c741138006385207fc96b01fe0452070c6ff02a1025e0b7866280db01b40708cd880db328466e8097174a15bc0158097174a01b40f78c2319ba121c05640e181c20d8c03640e1896201b604b8ba51672009c0368ac501c20cc409540e199b6337404b8ba5196e3c2c66540979996336c0f981ed19ba2ce461188ab194101b666d8cdd00c2332c19e84c700da2ce400e80d9012e0384660406d83e633746658061067a2e9403681db167218346d88dbf06be3302070c35d029a3362051c0e1022607e40518834830b00ac135895082ff343c2b48d0a82fb078c11041778d7a36e20b7c4850d0219bc6d8838b068e0fec24d416d81b21ce43738611000e12f20b5cd5b0ad635720b3ce1b10ce05aa0b1c02b04e21944767860f088225520adc2a50f550556009815a80b7016c1fe413380b605b2098c05b0ba503d602d860681c7333467084c719bd016e071891f00b60554197813280b7016c07a81311216245c0b189470772386c15b825b1261016e02d88a481eb07cc07a41639da237d20aac90b0263055402dc13100a6016c07a4155824e2292098c91f01c704c432f865302aa04cc07180f482ab03d44b4831b06be198c4ad816f129904c618d896881eb23640aa80290832105c07a896302ce0c2207ac15501ea05dc4a384e311b2107420c896902c6247c10f894d02623bac19083a082c723640aa802902c505de46c81551d9a173432c830c82eb19ac47b415591b204cc0ba817712c6055407a8455083a106420d8417062237e43be878f0f160d3c194885e82ef107420b817702fa1df40a9834882fb0d7407a845514360c841bd83cb09c612d20bbc419083610240bb832b10d105de20e841910a905d60b480f508aa107420c841b082e0d74205840f0622218c43d867f033a139c1b8416f8cde2a0a07ac16f01ea23640ba8363026505d60b7895b01ea23640ba8917005e0c243298d9515060d844a6417581ea07cc46c416f926a256c07a88d912c605bc09984030d3a1964071cec501c505be4b1895b126a03d446c835f07a2253207ac93512b603d44b1816f04de0d220b7c569082e0ffc34e86cd0d3e1b8c4c38dc281eb24d44ad816f128e03d448b81750266087c4a684a1056e0974498417586ba05d44a640f5926a256c0b78947083a0d242b582d9129a128415b825901ea07b43124175883a25ec18a867482df05bc0998175129a15dc1ae896282eb10744bd86710b9a0e5a0b7c0290cf9058e0b1830a82cf19640aa840482c7372c18d40e383e6245a039c0df05020aa4039407b894e02ec24c841709ba2674703801d0d4637ac31a8e0901c60dcc75b80430a8e178403d81d682c307ec0a84147803a3be20a2c2cb0f79050e25287ce807b000c01e40ad9c9606ba03eccd3198e01f465e407380e602b20a0c073049101660398058827701cc0f8413980e606f208fc073031504360398162810f01cc04381ea820720f452c8a2a81ff04a44b540f788e6072a079c80d07d103b6137856b0219039e00580ff036d037e13f800b04f9036e0058e2480db01b4733873881ab187433c40cd800620d2057c5f703e9026e00e849480e701cc06a81f3015e2454066892512520d7c04d40cd81aa092c0f980af1d52036c48140af815e) (ReplayFast.packedGroup 6 0x303a032c0530d9217247818331178d014e5e984a31b7a2f241ae841e8003014c10a8065042e17dc000406580a61bec0328ea30ff1019610b805380a601a4008801f07ea07b47728c4a80a701a4008801f005208542608053072607b4102801118922abc0c1884117c1014e00f8069002200a426081ed040a31340768c2e803f014c5b480670a5e019c5b68065166e007c0898b0908ca11fc35d862902262c2475189a1049607b45a38b23162603a414282b10451007e59b8b0302ca007a033c06500ce001c00d821b00f5019e5b6801f00ca2cdc0338b03022608d45844067803e2dc4133893080cb01dc0388b7100ca2db400f8da91116195459185c91af6039c584406580da2a5a029c05316e204a459b806500cd01de5818e9b003d019600f83931606101c5a34053879a007c1838053160601940198a9680cb2dbc00f8df50cb2195435c85c916da01dc6c5405380a609b45a340539262007e5a9806516d2007c5b880531606194430585c9024e2a5c1988b6d126e2d6a029c06516d2014c5a940778ad62d1a00fc06516d22d4c00f805380a6019a00fcb03168e09ac00f406596a601dc19a8065152d01de5a980771606014c54b806900d901de5b6816316e101c654b806700ca2da2036c125166d019e0938a96803f2d4c00f8067152e0cc45b6888316b5019e032812716d10196092852f166d007e1f3801f00a62a5a00bc7dd0f9e0e1438d400f802e003c097404386862f1a003c0b3000d009669e883d181d001e036806700060094077821301ae001c197883d00e206bc308846900ca010c0938c0c80e3000c1098007107a01b401280ef15e22044553400780da000c01280ef000e2a5c57387390c16172449b8af0800f035c0d7861108d20194003804516b601dc679406d80ce000c01280ef01ae2c0c03685db0bca297c3708bc906ba2f3a036c0031546035c0328045024e2f1c1978bcc80cf000c01280ef01ae0044185865d0bd600ec5818067013900ee74d8010804b000c7278781004a098c3a74025817e0044001806906ba393c2fb8781043a1f7c22c803b03da084c10c80ff065e036c3a5874301ba09dc2c0875300da00940928cd0804b009403840dd82fa1d1c1528123193e2b0c59b8c21028e316a06dc0bf0022000c03488350bee07b410c83f5021e009413b815a804b049401240bf800607b410c8e4f01ae00b417d8da90cba17ac06e80db1b52195c6d8865d0bd600b40f680d7017e3b7c243862f1c0615841688b710ed209dc15d40dd81ae2dbc76f8c4a81b730bc1d18b12817f00b46d4865d0bd63b7c5a340998c020b1c0a6408181f601e203ecd0d0ad63582038cc9f0ad601f2037c1ef188101761d8816a80a3014402e833a80db2bcc4298ad280cf054c5d9404f830e0574123402595a62abc57a8a97004a054c03640419d6a03f47904035806a05ba008c0411a62004461d8bbf03de33ac5a987390c12184430a85e9009e07dc1008c0908ca070c003896e809f34cc0208bbf002230ec0f78b530e72183c31f86110bd233ac4f383671db20abc0278567029209ac4b7809d05ae01bc03882f3032e020409981310c9a17b40338300809f004461d81ef06ce3b6415780990292013a04cc041177e004461d81ef16a6052442e404f81ae01045df8011187607bc5a987390c1e18fc675804f0c4e0b6a033c12501b9013e0208011187607bc0178bbf1a6206bc30585c909822d4c0338d32802334cc008804f021632aa027c01115be01045df81db090e049c696860d1b6233ac701852f1a6900460088041177e00ac675826b036218246c88ea516a600c408c8041177e00ac027401180822efc0088d35013232ac13381ad0c1a36c42438e0319d502660088d3501b60abc04c8d2b0dd20aa475f409980822efc328860f0d721d04675401181b60abc0208bbf09ca34c40158099195609d44428247048630240088015050606bc30486150eb6044456f40999a6202645a98041177e111430585c9021602fc6bd8c0881b731c41588cea813301040ea85848103047408d8cab00362b7a020c1f303da2d4c6998ceb187600940a480411a6a01b62b583d280830104638827709ca115c0f9814916a600940f68c3b1a660dcc1578eb3048d01060f9814916a607b461d8ceb1a66095c75382b1008203a425986211a6a18ac2b0862d0c7e115c268850704520b5c00582a51955013e693804f1a61014e22c80db00a60cd429c40539d46140c0f984590076000c341889701b60cd409d816903da044c198876309fe3ad4036805308a605640408e5106ba0a4403c849d013235520b4c1ed0226116401d8003066a036c21e816902761d8c0db815882d31ffc19a81a1087a11640dd865b0a0d05163d182a70f8904be0f08390821f2cdc0a98c9e81cb05c40c0810f01c9042e0928ade817710d40d4408987b228c203dc5570fba022415585bf051e1c6c2ab807b0fbe08443cd874f01760ba41c485ad00f21f642198691025e042c3de4089820201ee38d87df037e3944108879b0f4601ec43a87e080f7129c2d6814f01121f6c1fd86d902d2051403d41bf8aae1f720dec00b03e906ee29b800483530c0c0d441b78b820f6410b84cf055219ca0d1c3870dd505ee0548368827705ec0b9813a833f0d7c1bd400d801a004c0e38e58832b12942d686768313)) (q (ReplayFast.packedGroup 6 0x20d40a8816101c2005417d8003008213b41098e4f1272386c01b89d706d2011c20984ef07ed00de27680031db23cfc0a5835d0671005602082131272032402a818f02061a3c00a804f061e1bf2019c00305f500a602880451272000c0598e4f002600a41b5833913f21e0401d84131e4a1da2014c0b30052004e0f680128053000c0598e4f00a20114014833b0d6a27e4160878100bd00a618880030166092c06b832f007a1fac01b802900662cec61387e5174d00ce0198006806f000c727800700ba1da40298ca718320064597809f006d00f600180b30426393c0b980c5007a016402e8de100bf1da401d4059816607d202ac003076d01460228051019224e400180b3076e1bf418780f309fe14e434a832f1455014649c8007000602cc1098835043a16c402087fd03f601fc19c8081044608cc18880c70fd6014414887690311014602880550ede20fc200882080ab001c10e838300c21dd4200882680a320ec42788250ee6212c3f684390212041431c40458b0200fe43a8100807b015407b80588077000c02240298006035c5648ba90bb232ea00cc019154200a403485f70076085c3ef402995b600845668ad3003200a4550403b95a600842638ada805307cc54880290d96121c0f68aa880330084569801915b6131c0f782d5152100ce263803a80332b6c5548ad3090e0084263849f0da2184c40940138026084c00c89f903ea019400182a9039a2bb400a833b0a5e050406f40198026019400c821d0fbe001c0198021098e2eec60380eb169d00ce10c80031c9e1e04019855b08a60c3c3ca40338ed204b42c6830f0f19006600980651272006422e8003106a393c3c08007043a092c3ef8e1d00f204b423382910fba277c0668d64803307d415080030426086441a8019079a111c10e8ed90196030a00cc1e50a5e14c41eb800301be00f411b82b9018e006409c805e8027004c03280331272000c223844d106a03c410c8e4f0f021604223803f0646014201fc8d700a100ce0fa8013089a111c0018213043220d47278781000e27e42378a2b0066069419c833b06220a042c0811f00a2146c07b8231044607f40bd80cd007d0146148821d0fbe001c2d887dd019a038a019c08711360162009c0030026028c03282130432393c3c081f500a2114c249803280a314141404033843a1f7c2c0800708a617bc065855b091e0a043b4811f1ade285c2d840138006084c41a81cf03a21ff400981f5041a3994019805080cb01940018e4f09b6084c0fa8ed906d1019622780030426114472784db03ea20d404381a51db2112c3c0858d09fe037c47f83d480c3001c10e88510706213a02ec2c1057609dc2774045833a2cba020c51902aa000c4fc80e50dfd00fe12f87c8807708743ef4033823e0a02018c4f10ad215fc3c44027804e2ed400281271541009e0028aa1004e2bfc5d9836306be2eec5db832f0042131c5d88baf0922025c46e402797762ecc0108093000a2a8404d8b8503ea2bfc5d982bd004e27fc5d74027898e007443f402180420014013402b80620462010cd21004e00ac1af8033177200fc56c8021035e18246ca80410fbe00ac6028d0d1a0601141c38a65007501160198f15177100ae019802a807f009c0198bb900822b640108d0d0fbe01140f78c35090e06bc3048d911b2a00fc373838714ca0d7c681404580662ee4686816d1699009e0198026807f011401f847519f101066908ad900662ee40208b4d03de30d424384c10de501060198093005500ce02e8d21008200cc0208d0d19da0ccc67c81ed186a07cc2438b4d0052180c18681c5070e194c32f837702263012020cced0082343456c8df50cba17ac7028d7c80a701845dc8053000a2b6406b86e71e2a011460289f919f10186029805d800a01a4652812515b1014e67680d700a63014001881915b1014e0018ad919da008c0308339061619742f580b31a1a2d3470289ff186901060f68c34807707bc61a402b9a1a2d345dc8027000a05b456c402785122ee200fc1991ce61baa000c01f00022f44686826b003e009c0008d5f1892121c5e884c1129d009e00f8d5f00022f440f78066804b01740bf401f804e007c013803b004e00ac0d7860d1b62010401284c106be36f46dc8c40808307bc013801f803e009426082d4804f010400f800100ca2a8c00e80250982009c0e2843f0911009e00880010982009c0294041804a00040f78b8f098236e4013c6c90b9200042608f0308f62f1c05a8b86804b00040128bd2800307cc0004025804a3a6c008833515e600840d584c1035e182c2e4847b00da303a012c4c10082007c10a8065004e2bcc0d784d9004a182a020ce9b0022130424080410d7607bc1af8c891b22312c68781351a9101b65e984c1016a136469e406780ca3a6c008801f00ce1bec2608eb50b7612bc25687390c161724240806d1ac215743d1406d8e72182c2e484810c1e1ae42788f130a66354c197807f1c36321c03e83c880cf09ac00f87390c16172410a84c100ce20f4686847b17fd019e03284c119e6343426c8ad2804b1d6401240658002085400f84c100ca00a40338e9b17a6071421f8ef680cf3a6c5e84065898200440328bd11abe248c39c84850c1a351c6d8835d1ab2108c002406580ca009c0d7860d0c1636c42e4847b08fa10fc22e849f1ca6) (q (ReplayFast.packedGroup 6 0x180408380950059001e001800b010a1da401481df000a00243e28193008e0b4c3a382a5142a0f043a683870055000e3a7800b0f8a000400487e1008e064c71e80290b7a0f646fc835907f2001c0018193008e00340a18022801b192c36a8047002e1f42003c047070e1f3c001c37f067e03e43ed4001801600043ee87c500060a9c15287a300121f140c980470b5e0e2414882e70dae1a8c3b48deb005e00143db80ab0e8d001611887fd02f20aea001c7c50326011c50a864d0d56009400440018f8a002c0238003000a001c04682bf0172000446786490c8a18c46f5802f0eda18ec0fa808f044608c42c981b300761ecc0dc828a800304fc2ad893f0542000409040058006002c023800500f21f840048799004e004c4a940058f8a00dc03280b90006002c11682a1054e1e8c1d380050036026428c800d001e0804052400f8172011c0fa81b3064e029c0488355067e065402b87d700221eea002c7c5054e1e8c005803d03160102000c967052e00fc0004003808e005400183890011000e00a8003000a003c03c4005808e005405c80070042033c2638005169e036400c401580620934018814f001601e402387c5032638f432586d5002a00743f38007002e1f4a00ec047032616bc00e8009003e1f3a018c1290f8a066c3ee402f83aa077c704879a8037077c00d40258522381a00bc0170049004616386d6801f0f5c008835306420cdc03081150622003a016c0d30fad00ae00b8f30804f0e243e284610dae0a840a28049058e23143de4025894a35fa00ac3210029008e16982e30ae601ac01186b2803704fc02e81f4802f02f425285af032e0b8c32686450c9617c432186d503460dd4265806308c61264741847f0a821aec07a865f0a160c7a008c39f0302390a002c01b066a005c0088e9b004a07cc002401b866a005c00883331d36006c5e88bc7000a118c0178e8e80370cd40f98367067e011c1e680090f9e06541ec87dc802f005c02f801b0052069c01b402580be00a400d8333066a069c012838102e63a2c18286fc804b069c2c583b30dfa01a44c9401b80a6006a00bc3d9000500567488064800b0054199800517a10056015833706c62f3c5d9841f02ae1f8443a874e800b0014008802d00850016002801506c62f4c1af8bcf17922f341988bc7126e1aec32f83991796138c00b83af1bc604341f88471026e1ad200bcdd9006a2e1a002cbd117aa005c0088bd306622f1c49b86c10d72001200bcbd51b52196435c8bd3032213ec2b58bb2800b00140c880a0802b005419a81f301de0cd400a835f06c6009c00b8af315de2ba40c28018802f009c00b832f002a0d7c1b1852f0062009409284208063049464f4027802a005c19a8aa3024a14bc5d04025804a357c69e8cd108c609847674025815a1214243806e802f005400b835f1a960d8c6ae8d6303e601645ea401783e600541b1801717a62f3c1b1802702ae02e40184017802a0d8c13886510c1e1ae401284fa802b0f640018017042200e41b1835f03de0c3c05c804d07b20cbc049819f027a012c1dd859314420a4411f83ed0592011400a401780720d8c1af81ef061e02e41ec832f0006067c09e804b0b26288400b8291047e00ca026c32f009e0f640058003061e02e405481ef06be0d8c01c819f027a012c02680d10b260a4411f823d03a600ce01983ec809f0cbc1af81a70006067c1be858b02ed008e266805b0c89000600080228027000400940178002005a00ec0010039011e00087de808b0004027403b8002011a01bc001006d00a60008028802b00043ef8797002a13743d3403380021dac3c983890075000610d86fb00020f0c00085c10036133c0db88a1006602da000c693000100ce00d853f0a5e00cc19d400180060002019c033055a03f46f883f2807f06cc0da80f708a500ce2dd88b0804700a410080b903e9004e3308028801f030447c400b807e160401f8137001e006403484ab14620f342d9800b00a2057c29180670afe0fe42b8899305560a8412585b506720c8c2088013002224c45514013808a00cc1f082c50025003e01f80690b66002c028815f0a46019c2a78993131a04dc15485b50672013c286832303ee003c1ad811703de1314008802300a9014601f8581007e01a4291857f0ae215342a788750b0e002c1b1805103ea35c403940538436014a034c8750a060402033c59101110196000802880c31124228812a80270634009405f86663a4200ec7df05fe193432585f10c861b543e780091bf639c4443887d003a1f8403a83fb02ea0d3202cc1851a2101560088e9b171e03545e44017841200a2001c003002d014e001807a80a3000c05d404f8006020a023c0030585011600183448083000c105403d800608aa01dc00307dd00de00188da8067000c10140298006088200ac0030e21004e00187288013000c38d40078e3a000e00180b3000e040400981bc8007000c0584007843202cc0038003042620d4014800901c202bc4204009800e00a4057803306d60fe4001802912720cf41e6851107c210b2003c029000e01540804007808a00a400a82131272001c10e803d13fe00243f989d7065e00ec35a8809010a1e1c14e4009802a000c41a8167001200da01ec04500520054001883501f600de49c8007043a00cc288842d01160a441f040158006) (ReplayFast.packedGroup 0 0x14c0008e4500121f1400580470052000c042876903be001400387530f6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20454 : (runProg 6 (evenMask 217) (s20454,get4 s20454 0) p20454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h10 h20 h36 h38 h42 h50 h76 h84 h86 h88 h94 h104 h106 h116 h118 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u12 := (R (R (R (R (R Z4930 u20 20) u42 42) u76 76) u84 84) u106 106)
  have u100 := (R (R (R (R (R Z5270 u20 20) u36 36) u42 42) u84 84) u106 106)
  have u102 := (R (R (R (R (R Z5278 u20 20) u38 38) u42 42) u84 84) u106 106)
  have good : Claims4 f s20454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5535 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1156 88),(R Z6564 u118 118),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2364,(R Z7348 u94 94),Z2364,Z2364⟩,Z3460⟩,⟨⟨(R u65 Z221 65),Z5915,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z6706 u116 116),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60),(R Z7610 u118 118),(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60),(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60)⟩,Z3691⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z6184,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,⟨(R Z1631 u24 24),Z6907,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u124 Z3002 124),(R Z7708 u94 94),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u79 Z751 79),Z6412,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2028 u104 104),(R Z7036 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z3229 u94 94) u118 118),(R (R Z5172 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5655,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z6604 u104 104),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7427 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3522⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5996,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1394,(R Z6753 u94 94),Z1394,Z1394⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),(R Z7638 u94 94),(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩,Z3756⟩,⟨⟨(R u12 (R u10 Z577 10) 12),Z6216,(R u12 (R u10 Z577 10) 12),(R u12 (R u10 Z577 10) 12)⟩,⟨(R u100 Z1796 100),Z6963,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z3062 127),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4783 u20 20) u84 84)⟩,⟨⟨(R u79 Z788 79),Z6460,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2122,(R Z7231 u104 104),Z2122,Z2122⟩,(R u127 Z3261 127),(R (R Z5224 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5732 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1282 u81 81),(R Z6640 u104 104),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u49 Z2515 49),(R Z7461 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3604⟩,⟨⟨(R u15 Z318 15),Z6044,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1497 u94 94),Z6819,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2859,Z7662,Z2859,Z2859⟩,Z3797⟩,⟨⟨(R u79 Z648 79),Z6262,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,(R Z6982 u94 94),Z1885,Z1885⟩,⟨(R u63 Z3125 63),(R Z7792 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4886 u42 42) u106 106)⟩,⟨⟨Z937,(R Z6496 u94 94),Z937,Z937⟩,⟨Z2231,Z7251,Z2231,Z2231⟩,(R u127 Z3298 127),(R (R Z5257 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z5825,Z141,Z141⟩,⟨Z1299,Z6672,Z1299,Z1299⟩,⟨(R u49 Z2596 49),Z7577,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3644⟩,⟨⟨(R u88 Z391 88),Z6082,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1553,Z6842,Z1553,Z1553⟩,⟨(R u113 Z2943 113),(R Z7683 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z6308 u94 94),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u102 Z1959 102),(R Z7009 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3177,(R (R Z7831 u104 104) u116 116),Z3177,Z3177⟩,Z5114⟩,⟨⟨(R u86 Z1052 86),Z6536,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2302,(R Z7300 u104 104),Z2302,Z2302⟩,Z3372,(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5559 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),Z6572,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u102 Z2376 102),(R Z7355 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3488⟩,⟨⟨(R u65 Z233 65),Z5962,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R Z6711 u118 118),Z1356,Z1356⟩,⟨(R u49 Z2713 49),(R (R Z7616 u104 104) u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3703⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z6192 u94 94),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R Z6925 u104 104),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,⟨Z3018,(R (R Z7713 u94 94) u104 104),Z3018,Z3018⟩,(R (R Z4761 u42 42) u106 106)⟩,⟨⟨(R u79 Z755 79),(R Z6424 u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2050,Z7190,Z2050,Z2050⟩,(R u127 Z3249 127),(R (R Z5177 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1256 u17 17),Z6616,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2465,(R Z7432 u118 118),Z2465,Z2465⟩,Z3553⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z6008,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u124 Z1424 124),(R Z6782 u94 94),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u63 Z2820 63),(R Z7642 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3761⟩,⟨⟨(R u12 (R u10 Z581 10) 12),(R Z6226 u118 118),(R u12 (R u10 Z581 10) 12),(R u12 (R u10 Z581 10) 12)⟩,⟨(R u100 Z1800 100),(R Z6968 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u124 Z3107 124),(R Z7741 u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩,Z4845⟩,⟨⟨(R Z810 u76 76),(R Z6468 u104 104),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7236 u118 118),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u63 Z3267 63),(R (R Z5234 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5737 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1287 u81 81),(R (R Z6647 u104 104) u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2526 113),(R (R Z7471 u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616⟩,⟨⟨(R u79 Z335 79),Z6056,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1506,(R Z6827 u118 118),Z1506,Z1506⟩,⟨Z2873,(R Z7667 u104 104),Z2873,Z2873⟩,Z3811⟩,⟨⟨(R u79 Z659 79),Z6272,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6987 u94 94),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u63 Z3138 63),(R (R Z7801 u104 104) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z961,(R (R Z6507 u94 94) u104 104),Z961,Z961⟩,⟨Z2240,(R Z7265 u104 104),Z2240,Z2240⟩,Z3320,(R (R Z5264 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5838 u42 42) u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u10 Z1304 10),(R Z6682 u118 118),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨(R u49 Z2609 49),(R Z7584 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3651⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R Z6092 u116 116),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6856 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2955 113),(R Z7689 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z6323 u104 104),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7017 u104 104),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z3194,(R (R Z7846 u116 116) u118 118),Z3194,Z3194⟩,Z5134⟩,⟨⟨(R u86 Z1059 86),(R Z6543 u104 104),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2319,Z7331,Z2319,Z2319⟩,Z3378,Z5430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5569 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z6584,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u102 Z2394 102),(R Z7389 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3495⟩,⟨⟨Z244,Z5978,Z244,Z244⟩,⟨Z1370,(R Z6720 u94 94),Z1370,Z1370⟩,⟨(R u113 Z2743 113),(R Z7627 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3724⟩,⟨⟨(R u79 Z551 79),Z6202,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6938,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z3037 63),(R (R Z7717 u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R u15 Z762 15),(R Z6438 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2095,Z7215,Z2095,Z2095⟩,(R u127 Z3253 127),Z5187⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5692 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1262,(R Z6624 u118 118),Z1262,Z1262⟩,⟨Z2478,(R Z7439 u94 94),Z2478,Z2478⟩,Z3575⟩,⟨⟨(R u102 Z288 102),(R Z6024 u118 118),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1452,(R Z6790 u116 116),Z1452,Z1452⟩,⟨(R u127 Z2840 127),(R Z7650 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩,⟨⟨(R u15 Z622 15),Z6234,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1848 100),Z6972,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u124 Z3116 124),(R (R Z7751 u104 104) u116 116),(R u124 Z3116 124),(R u124 Z3116 124)⟩,Z4855⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u50 50),(R Z6482 u116 116),(R (R (R Z889 u17 17) u22 22) u50 50),(R (R (R Z889 u17 17) u22 22) u50 50)⟩,⟨Z2191,(R Z7240 u94 94),Z2191,Z2191⟩,(R u63 Z3274 63),(R (R (R (R Z5240 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5751,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u10 Z1291 10),Z6656,(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R u113 Z2534 113),Z7485,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620⟩,⟨⟨(R u79 Z344 79),Z6064,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1513,(R Z6831 u94 94),Z1513,Z1513⟩,⟨Z2912,(R (R Z7671 u104 104) u118 118),Z2912,Z2912⟩,Z3817⟩,⟨⟨(R u10 Z683 10),(R Z6286 u118 118),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u102 Z1900 102),(R Z6991 u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3153 127),(R Z7818 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6516 u94 94),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R Z7275 u104 104) u116 116),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,Z3326,(R (R Z5287 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5844 u42 42) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u10 Z1308 10),(R Z6691 u116 116),(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨(R u113 Z2634 113),(R Z7590 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3666⟩,⟨⟨(R u1 Z426 1),Z6098,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6866 u104 104) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2965,(R Z7696 u94 94),Z2965,Z2965⟩,Z3874⟩,⟨⟨(R u79 Z743 79),(R Z6338 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1983,(R Z7021 u104 104),Z1983,Z1983⟩,Z3200,(R (R Z5141 u42 42) u106 106)⟩,⟨⟨(R u86 Z1108 86),Z6550,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2342,Z7335,Z2342,Z2342⟩,Z3397,Z5509⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5625 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z6596 u118 118),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7423 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3505⟩,⟨⟨(R Z269 u38 38),(R Z5986 u94 94),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1389,Z6727,Z1389,Z1389⟩,⟨Z2755,(R Z7632 u118 118),Z2755,Z2755⟩,Z3741⟩,⟨⟨(R Z562 u76 76),(R Z6208 u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1785,Z6945,Z1785,Z1785⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7726 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R u15 Z767 15),(R Z6450 u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z7227 u94 94),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,(R u127 Z3257 127),(R (R Z5210 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5725 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1268,(R Z6634 u104 104),Z1268,Z1268⟩,⟨Z2503,Z7445,Z2503,Z2503⟩,Z3595⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z6036,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1491,Z6814,Z1491,Z1491⟩,⟨(R u127 Z2849 127),(R Z7657 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3774⟩,⟨⟨Z643,Z6248,Z643,Z643⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6977,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7768 u118 118),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩,Z4880⟩,⟨⟨Z917,Z6490,Z917,Z917⟩,⟨Z2217,(R (R Z7245 u94 94) u116 116),Z2217,Z2217⟩,(R u127 Z3294 127),(R (R Z5247 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5820 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1295,(R Z6664 u116 116),Z1295,Z1295⟩,⟨(R u113 Z2577 113),Z7569,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3637⟩,⟨⟨Z366,(R Z6075 u104 104),Z366,Z366⟩,⟨(R Z1522 u22 22),(R (R Z6836 u94 94) u116 116),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2929 49),Z7678,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3831⟩,⟨⟨Z691,Z6298,Z691,Z691⟩,⟨Z1911,Z7000,Z1911,Z1911⟩,⟨(R u127 Z3164 127),(R (R Z7827 u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z5104⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R (R Z6526 u94 94) u118 118),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z7284 u116 116),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3352,(R (R (R (R Z5292 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5851 u42 42) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1329,Z6699,Z1329,Z1329⟩,⟨(R (R (R Z2668 u36 36) u50 50) u60 60),(R Z7603 u118 118),(R (R (R Z2668 u36 36) u50 50) u60 60),(R (R (R Z2668 u36 36) u50 50) u60 60)⟩,Z3686⟩,⟨⟨(R u65 Z450 65),Z6172,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1627 u24 24),(R (R Z6881 u116 116) u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2990 u42 42) u50 50),(R (R Z7702 u94 94) u116 116),(R (R Z2990 u42 42) u50 50),(R (R Z2990 u42 42) u50 50)⟩,Z3881⟩,⟨⟨(R u79 Z747 79),Z6404,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,(R Z7032 u118 118),Z2015,Z2015⟩,(R (R Z3225 u94 94) u118 118),(R (R Z5165 u42 42) u106 106)⟩,⟨⟨Z1141,(R Z6559 u116 116),Z1141,Z1141⟩,⟨Z2348,(R Z7340 u116 116),Z2348,Z2348⟩,Z3434,Z5528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5538,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1158 88),Z6566,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7349 u94 94),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3462⟩,⟨⟨(R u65 Z226 65),Z5918,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R Z6707 u116 116),Z1341,Z1341⟩,⟨Z2700,(R Z7613 u104 104),Z2700,Z2700⟩,Z3696⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z6186,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,⟨(R u88 Z1649 88),(R Z6910 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u124 Z3004 124),(R (R Z7709 u94 94) u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4756⟩,⟨⟨(R u79 Z752 79),Z6416,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2038,Z7176,Z2038,Z2038⟩,(R u63 Z3237 63),(R (R Z5173 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5656 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z6608,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7429,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3524⟩,⟨⟨(R u86 Z276 86),Z6000,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u12 Z1397 12),(R Z6757 u104 104),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z7639 u94 94),(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩,Z3758⟩,⟨⟨(R u12 (R u10 Z578 10) 12),Z6220,(R u12 (R u10 Z578 10) 12),(R u12 (R u10 Z578 10) 12)⟩,⟨(R u100 Z1797 100),(R Z6964 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z3063 127),(R (R Z7731 u94 94) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4819 u42 42) u106 106)⟩,⟨⟨(R u79 Z792 79),Z6462,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2125,Z7232,Z2125,Z2125⟩,(R u127 Z3263 127),(R (R (R (R Z5228 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5733 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1283 u81 81),(R (R Z6642 u104 104) u116 116),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u49 Z2518 49),(R Z7465 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613⟩,⟨⟨(R u15 Z320 15),Z6050,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1501,(R Z6822 u104 104),Z1501,Z1501⟩,⟨Z2860,(R Z7664 u116 116),Z2860,Z2860⟩,Z3799⟩,⟨⟨(R u79 Z656 79),Z6264,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1886,(R Z6983 u94 94),Z1886,Z1886⟩,⟨(R u63 Z3126 63),(R (R Z7794 u116 116) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6500 u94 94),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2236,(R Z7255 u118 118),Z2236,Z2236⟩,(R u127 Z3300 127),(R (R Z5260 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z5828,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u10 Z1300 10),Z6674,(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R u49 Z2597 49),(R Z7580 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3645⟩,⟨⟨(R u88 Z396 88),Z6084,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6845 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2946 113),(R (R Z7685 u116 116) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3848⟩,⟨⟨(R Z719 u74 74),Z6310,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u102 Z1968 102),(R Z7013 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3182,(R (R Z7832 u104 104) u118 118),Z3182,Z3182⟩,Z5116⟩,⟨⟨(R u86 Z1053 86),Z6538,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2312,Z7320,Z2312,Z2312⟩,Z3373,(R (R Z5303 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5563,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1165 88),(R Z6575 u104 104),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u102 Z2383 102),Z7365,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3489⟩,⟨⟨(R u65 Z237 65),Z5964,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1362,(R Z6712 u118 118),Z1362,Z1362⟩,⟨(R u49 Z2719 49),(R Z7617 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3704⟩,⟨⟨(R u15 Z524 15),Z6194,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R (R Z1735 u33 33) u36 36) u38 38) u50 50),Z6928,(R (R (R (R Z1735 u33 33) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u33 33) u36 36) u38 38) u50 50)⟩,⟨(R u63 Z3030 63),(R (R Z7714 u94 94) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4764⟩,⟨⟨(R u79 Z757 79),Z6428,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7191 u94 94),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3250 127),Z5179⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5684,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1257 u17 17),(R Z6619 u116 116),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2468,(R Z7434 u94 94),Z2468,Z2468⟩,Z3557⟩,⟨⟨(R u86 Z285 86),Z6016,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u124 Z1433 124),Z6783,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u63 Z2826 63),(R Z7645 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩,⟨⟨(R u12 Z590 12),(R Z6228 u118 118),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1808,(R Z6969 u118 118),Z1808,Z1808⟩,⟨(R u124 Z3109 124),(R Z7748 u104 104),(R u124 Z3109 124),(R u124 Z3109 124)⟩,Z4848⟩,⟨⟨Z864,Z6472,Z864,Z864⟩,⟨(R (R Z2134 u97 97) u106 106),Z7237,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u63 Z3268 63),(R (R Z5235 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1288,(R (R Z6648 u104 104) u118 118),Z1288,Z1288⟩,⟨(R u113 Z2527 113),(R (R Z7472 u104 104) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3617⟩,⟨⟨(R u79 Z340 79),(R Z6058 u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1507,Z6828,Z1507,Z1507⟩,⟨(R Z2883 u24 24),(R Z7668 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3813⟩,⟨⟨(R u79 Z660 79),Z6276,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6988 u94 94),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u63 Z3140 63),(R Z7802 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z963,(R (R Z6508 u94 94) u104 104),Z963,Z963⟩,⟨Z2241,(R Z7272 u104 104),Z2241,Z2241⟩,Z3322,(R (R Z5265 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5839 u42 42) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u10 Z1305 10),(R Z6683 u118 118),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R u49 Z2610 49),(R (R Z7585 u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3661⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z6094 u118 118),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6861 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2956 113),(R (R Z7690 u94 94) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z6328,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7018 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z3195,(R Z7848 u118 118),Z3195,Z3195⟩,Z5135⟩,⟨⟨(R Z1075 u81 81),(R Z6544 u104 104),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2326,(R Z7332 u94 94),Z2326,Z2326⟩,Z3380,(R (R Z5457 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z6588,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2397 u106 106),Z7411,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3496⟩,⟨⟨Z247,Z5980,Z247,Z247⟩,⟨Z1376,Z6721,Z1376,Z1376⟩,⟨(R u113 Z2744 113),(R Z7628 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3729⟩,⟨⟨(R u79 Z555 79),Z6204,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z6939 u104 104),Z1765,Z1765⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7723 u94 94),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z6440 u116 116),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2096,(R Z7216 u94 94),Z2096,Z2096⟩,(R u127 Z3254 127),Z5189⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5702,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1264,Z6627,Z1264,Z1264⟩,⟨Z2479,(R Z7440 u94 94),Z2479,Z2479⟩,Z3578⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z6027,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1453,Z6792,Z1453,Z1453⟩,⟨(R u127 Z2841 127),Z7652,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3767⟩,⟨⟨(R u15 Z630 15),Z6242,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1853 100),Z6973,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z7752 u104 104) u118 118),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩,Z4856⟩,⟨⟨(R u86 Z907 86),(R Z6484 u116 116),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2203,(R (R Z7241 u94 94) u104 104),Z2203,Z2203⟩,(R u127 (R u124 Z3291 124) 127),(R (R Z5243 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5817 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,Z6660,Z1292,Z1292⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7487 u116 116),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3632⟩,⟨⟨(R u79 Z346 79),Z6068,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1516,(R (R Z6832 u94 94) u104 104),Z1516,Z1516⟩,⟨(R u49 Z2920 49),(R Z7672 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3823⟩,⟨⟨(R u10 Z688 10),(R Z6288 u118 118),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u102 Z1901 102),(R Z6994 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3154 127),(R (R Z7820 u104 104) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6520 u94 94),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u100 Z2273 100),(R (R Z7276 u104 104) u118 118),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3327,(R (R Z5288 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5846 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1316,(R Z6692 u116 116),Z1316,Z1316⟩,⟨(R u113 Z2635 113),(R Z7594 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3668⟩,⟨⟨(R u65 Z446 65),Z6099,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1606,(R (R Z6867 u104 104) u118 118),Z1606,Z1606⟩,⟨(R (R (R Z2986 u42 42) u50 50) u60 60),(R (R Z7698 u94 94) u104 104),(R (R (R Z2986 u42 42) u50 50) u60 60),(R (R (R Z2986 u42 42) u50 50) u60 60)⟩,Z3875⟩,⟨⟨(R u79 Z744 79),(R Z6340 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2001,Z7027,Z2001,Z2001⟩,Z3201,Z5144⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z6552,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2344,(R Z7336 u104 104),Z2344,Z2344⟩,Z3417,Z5510⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5632 u42 42) u106 106),Z35,Z35⟩,⟨(R u88 (R u86 Z1223 86) 88),Z6599,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7424,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3506⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5988 u94 94),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1390,(R Z6728 u116 116),Z1390,Z1390⟩,⟨(R (R Z2774 u38 38) u50 50),(R Z7633 u94 94),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,Z3745⟩,⟨⟨(R u12 (R u10 Z567 10) 12),Z6210,(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6960 u94 94),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u127 Z3056 127),(R (R Z7727 u94 94) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u15 Z768 15),(R Z6452 u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2107 u33 33) u42 42),Z7228,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u127 Z3258 127),(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5728,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1274,(R Z6635 u104 104),Z1274,Z1274⟩,⟨(R Z2504 u104 104),(R Z7446 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3596⟩,⟨⟨(R u15 Z308 15),Z6038,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1494 u94 94),(R Z6816 u118 118),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 Z2850 127),(R Z7658 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3793⟩,⟨⟨(R u79 Z645 79),(R Z6250 u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6979 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z7774 u118 118),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩,(R (R Z4883 u42 42) u106 106)⟩,⟨⟨Z934,Z6492,Z934,Z934⟩,⟨Z2219,(R (R Z7246 u94 94) u118 118),Z2219,Z2219⟩,(R u127 (R u124 Z3295 124) 127),(R (R Z5250 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5822 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u10 Z1296 10),(R Z6667 u118 118),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z7571 u104 104),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3639⟩,⟨⟨(R Z377 u24 24),(R Z6076 u104 104),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1524 u22 22),(R (R Z6837 u94 94) u118 118),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2930 49),(R Z7679 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3832⟩,⟨⟨Z695,Z6300,Z695,Z695⟩,⟨(R Z1923 u97 97),(R Z7002 u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z3165 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z5108 u42 42) u106 106)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z6528 u94 94) u118 118),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2295,(R Z7285 u118 118),Z2295,Z2295⟩,Z3353,(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5853,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z6702 u116 116) u118 118),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R (R (R Z2669 u20 20) u50 50) u60 60),Z7604,(R (R (R Z2669 u20 20) u50 50) u60 60),(R (R (R Z2669 u20 20) u50 50) u60 60)⟩,Z3688⟩,⟨⟨(R u65 Z452 65),Z6174,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1628 u24 24),(R Z6883 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R (R Z2991 u42 42) u50 50) u60 60),(R Z7704 u94 94),(R (R (R Z2991 u42 42) u50 50) u60 60),(R (R (R Z2991 u42 42) u50 50) u60 60)⟩,Z3883⟩,⟨⟨(R u79 Z748 79),(R Z6406 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2024 u104 104),Z7033,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3226 u94 94),Z5166⟩,⟨⟨Z1142,(R Z6560 u116 116),Z1142,Z1142⟩,⟨Z2351,(R Z7341 u118 118),Z2351,Z2351⟩,Z3437,Z5529⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5539,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),Z6567,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z7350 u94 94) u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3465⟩,⟨⟨(R u65 Z227 65),(R Z5942 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z6708 u116 116),Z1343,Z1343⟩,⟨(R u49 Z2706 49),(R Z7614 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩,⟨⟨Z512,Z6188,Z512,Z512⟩,⟨(R Z1655 u94 94),Z6920,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u124 Z3006 124),(R (R Z7710 u94 94) u118 118),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4757⟩,⟨⟨(R u79 Z753 79),Z6420,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2039,(R Z7177 u94 94),Z2039,Z2039⟩,(R u63 Z3247 63),(R (R Z5174 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5659,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1241,Z6610,Z1241,Z1241⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7430,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3536⟩,⟨⟨(R u86 Z281 86),(R Z6003 u104 104),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u12 Z1400 12),Z6767,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u63 Z2814 63),(R (R Z7640 u94 94) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩,⟨⟨(R u12 (R u10 Z579 10) 12),(R Z6222 u116 116),(R u12 (R u10 Z579 10) 12),(R u12 (R u10 Z579 10) 12)⟩,⟨(R u100 Z1798 100),Z6966,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u124 Z3100 124),(R (R Z7732 u94 94) u118 118),(R u124 Z3100 124),(R u124 Z3100 124)⟩,Z4823⟩,⟨⟨(R u79 Z793 79),Z6464,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7233,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3264,(R (R Z5229 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5734 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1285 u81 81),(R (R Z6643 u104 104) u116 116),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),(R Z7466 u118 118),(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50)⟩,Z3614⟩,⟨⟨(R u79 Z328 79),Z6052,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1503,Z6824,Z1503,Z1503⟩,⟨Z2870,(R Z7665 u118 118),Z2870,Z2870⟩,Z3800⟩,⟨⟨(R u79 Z657 79),(R Z6266 u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1891,(R Z6984 u94 94),Z1891,Z1891⟩,⟨(R u63 Z3127 63),(R Z7796 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6504 u94 94),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2237,Z7256,Z2237,Z2237⟩,Z3317,(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5829,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u10 Z1302 10),Z6676,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u49 Z2598 49),(R (R Z7581 u94 94) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3647⟩,⟨⟨(R Z401 u104 104),Z6088,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6846 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2947 113),(R Z7686 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3849⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z6312,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z7014 u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z3186,(R Z7843 u116 116),Z3186,Z3186⟩,(R (R Z5120 u42 42) u106 106)⟩,⟨⟨(R u86 Z1057 86),Z6540,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2313,(R Z7321 u94 94),Z2313,Z2313⟩,Z3375,(R (R Z5307 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5566 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R Z6576 u104 104),Z1168,Z1168⟩,⟨(R u102 Z2388 102),(R Z7378 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3491⟩,⟨⟨(R u65 Z238 65),Z5968,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z6718,Z1366,Z1366⟩,⟨(R u113 Z2738 113),(R Z7621 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩,⟨⟨(R u15 Z531 15),Z6196,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R (R Z1737 u33 33) u38 38) u42 42) u50 50),Z6931,(R (R (R (R Z1737 u33 33) u38 38) u42 42) u50 50),(R (R (R (R Z1737 u33 33) u38 38) u42 42) u50 50)⟩,⟨(R u63 Z3031 63),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4765⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6430,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7194,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3251 127),Z5180⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z5689 u42 42) u106 106),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1259 u17 17),(R Z6620 u116 116),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2476,(R Z7436 u94 94),Z2476,Z2476⟩,Z3559⟩,⟨⟨(R u102 Z286 102),(R Z6018 u116 116),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6785,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 Z2834 127),Z7647,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩,⟨⟨Z618,Z6230,Z618,Z618⟩,⟨(R Z1817 u97 97),Z6970,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u124 Z3110 124),(R Z7749 u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩,Z4851⟩,⟨⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u50 50),Z6474,(R (R (R (R Z886 u17 17) u20 20) u22 22) u50 50),(R (R (R (R Z886 u17 17) u20 20) u22 22) u50 50)⟩,⟨(R Z2135 u97 97),(R Z7238 u94 94),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3272 63),(R (R Z5236 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5747,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1289,(R Z6651 u104 104),Z1289,Z1289⟩,⟨(R u113 Z2530 113),(R Z7473 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3618⟩,⟨⟨(R u79 Z341 79),(R Z6060 u94 94),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,(R Z6829 u94 94),Z1510,Z1510⟩,⟨(R Z2884 u24 24),(R Z7669 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3814⟩,⟨⟨Z669,Z6280,Z669,Z669⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6989 u94 94) u116 116),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z3151 127),(R Z7810 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6512 u94 94),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2242,(R Z7273 u104 104),Z2242,Z2242⟩,Z3324,(R (R Z5267 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5840 u42 42) u106 106),Z194,Z194⟩,⟨Z1306,(R Z6684 u118 118),Z1306,Z1306⟩,⟨(R u113 Z2632 113),(R (R Z7586 u94 94) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3663⟩,⟨⟨(R u1 Z420 1),(R Z6095 u118 118),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6864 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2958 113),(R (R Z7694 u94 94) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩,⟨⟨(R u15 Z741 15),Z6330,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R (R Z7019 u104 104) u116 116),Z1977,Z1977⟩,⟨Z3196,(R (R Z7849 u116 116) u118 118),Z3196,Z3196⟩,Z5137⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z6546,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2329,Z7333,Z2329,Z2329⟩,Z3392,Z5460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5587,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z6592 u116 116),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2401,(R Z7412 u94 94),Z2401,Z2401⟩,Z3498⟩,⟨⟨Z249,Z5982,Z249,Z249⟩,⟨Z1381,Z6723,Z1381,Z1381⟩,⟨(R u113 Z2745 113),(R (R Z7630 u116 116) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩,⟨⟨(R u79 Z556 79),(R Z6206 u104 104),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1782,(R Z6943 u116 116),Z1782,Z1782⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7724 u94 94) u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R (R Z4772 u20 20) u84 84)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z6442 u118 118),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2099,Z7222,Z2099,Z2099⟩,(R u127 Z3255 127),Z5191⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5704,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1265,(R Z6631 u104 104),Z1265,Z1265⟩,⟨Z2493,(R (R Z7441 u94 94) u116 116),Z2493,Z2493⟩,Z3589⟩,⟨⟨(R u86 Z290 86),Z6028,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1470,(R Z6807 u94 94),Z1470,Z1470⟩,⟨(R u127 Z2846 127),(R Z7653 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3769⟩,⟨⟨(R u15 Z633 15),Z6244,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u100 Z1859 100),Z6974,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7753 u104 104),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,Z4858⟩,⟨⟨(R u86 Z908 86),(R Z6486 u118 118),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2212,(R Z7243 u94 94),Z2212,Z2212⟩,(R u127 Z3292 127),(R (R Z5244 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5818 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,(R Z6662 u116 116),Z1293,Z1293⟩,⟨(R u113 Z2575 113),(R Z7488 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3633⟩,⟨⟨Z349,Z6070,Z349,Z349⟩,⟨Z1519,(R Z6834 u94 94),Z1519,Z1519⟩,⟨(R u49 Z2921 49),(R Z7675 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨(R u10 Z689 10),Z6290,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u102 Z1906 102),(R Z6998 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3162 127),(R Z7823 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z5102⟩,⟨⟨Z1023,(R (R Z6522 u94 94) u116 116),Z1023,Z1023⟩,⟨(R u124 Z2274 124),(R Z7277 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3328,(R (R Z5289 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5847 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1318,(R Z6695 u118 118),Z1318,Z1318⟩,⟨(R u113 Z2636 113),(R Z7595 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3670⟩,⟨⟨(R u65 Z447 65),Z6100,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1618,(R Z6868 u104 104),Z1618,Z1618⟩,⟨(R (R Z2987 u50 50) u60 60),(R Z7700 u94 94),(R (R Z2987 u50 50) u60 60),(R (R Z2987 u50 50) u60 60)⟩,Z3879⟩,⟨⟨(R u79 Z745 79),(R Z6342 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2002,(R Z7029 u118 118),Z2002,Z2002⟩,Z3209,Z5145⟩,⟨⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z6556,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z2345,Z7337,Z2345,Z2345⟩,Z3418,Z5520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5634 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z6600,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7425,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3517⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5990,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1392,(R Z6729 u118 118),Z1392,Z1392⟩,⟨(R (R Z2775 u22 22) u50 50),(R Z7634 u94 94),(R (R Z2775 u22 22) u50 50),(R (R Z2775 u22 22) u50 50)⟩,Z3746⟩,⟨⟨(R u12 (R u10 Z568 10) 12),Z6212,(R u12 (R u10 Z568 10) 12),(R u12 (R u10 Z568 10) 12)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6961,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u127 Z3057 127),(R (R Z7728 u94 94) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4780 u20 20) u84 84)⟩,⟨⟨(R u79 Z786 79),Z6454,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2108 u33 33) u42 42),Z7229,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,(R u127 Z3259 127),(R (R Z5222 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5729,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1277,(R Z6636 u104 104),Z1277,Z1277⟩,⟨(R Z2505 u104 104),Z7452,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3598⟩,⟨⟨(R u15 Z309 15),Z6040,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1495 u94 94),Z6817,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 Z2852 127),Z7659,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩,⟨⟨(R u79 Z646 79),Z6256,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6980 u118 118),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u124 (R Z3123 u116 116) 124),(R (R Z7780 u104 104) u118 118),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩,(R (R Z4884 u42 42) u106 106)⟩,⟨⟨Z935,(R Z6494 u94 94),Z935,Z935⟩,⟨Z2224,(R Z7247 u94 94),Z2224,Z2224⟩,(R u127 (R u124 Z3296 124) 127),(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1297,(R Z6668 u118 118),Z1297,Z1297⟩,⟨Z2594,(R Z7575 u116 116),Z2594,Z2594⟩,Z3641⟩,⟨⟨(R Z378 u24 24),Z6078,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1525 u22 22),(R Z6838 u94 94),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2932 49),(R Z7680 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3842⟩,⟨⟨Z706,Z6302,Z706,Z706⟩,⟨(R u102 Z1955 102),(R Z7007 u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3166 127),(R Z7829 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z5111⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z6532 u94 94),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2300,Z7295,Z2300,Z2300⟩,Z3357,(R (R (R (R Z5294 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5863,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z6703 u116 116) u118 118),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u50 50),(R Z7605 u104 104),(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R Z2670 u20 20) u36 36) u50 50)⟩,Z3689⟩,⟨⟨(R Z455 u74 74),Z6176,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1629,Z6905,Z1629,Z1629⟩,⟨(R u124 Z2992 124),(R (R Z7705 u94 94) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z3885⟩,⟨⟨(R u79 Z749 79),(R Z6408 u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2025 u104 104),(R (R Z7034 u116 116) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3227 u94 94) u118 118),Z5168⟩,⟨⟨(R Z1153 u24 24),(R Z6562 u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2352,(R Z7343 u94 94),Z2352,Z2352⟩,Z3446,Z5531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5541,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1161 88),Z6568,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z7351 u94 94) u118 118),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3467⟩,⟨⟨(R u65 Z232 65),Z5956,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z6710 u118 118),Z1355,Z1355⟩,⟨(R u49 Z2707 49),(R (R Z7615 u104 104) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3701⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z6190 u94 94),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1712,Z6922,Z1712,Z1712⟩,⟨(R Z3016 u106 106),(R Z7711 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4760⟩,⟨⟨(R u79 Z754 79),(R Z6423 u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2040,(R Z7181 u104 104),Z2040,Z2040⟩,(R u127 Z3248 127),(R (R Z5175 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5660,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1242,Z6612,Z1242,Z1242⟩,⟨Z2454,(R Z7431 u116 116),Z2454,Z2454⟩,Z3542⟩,⟨⟨(R u102 Z282 102),(R Z6004 u104 104),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u12 Z1406 12),(R Z6772 u104 104),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u63 Z2815 63),(R (R Z7641 u94 94) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3760⟩,⟨⟨(R u12 (R u10 Z580 10) 12),(R Z6224 u116 116),(R u12 (R u10 Z580 10) 12),(R u12 (R u10 Z580 10) 12)⟩,⟨(R u100 Z1799 100),Z6967,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u124 Z3101 124),(R Z7734 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4838⟩,⟨⟨(R u79 Z794 79),(R Z6466 u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7235 u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u63 Z3266 63),(R (R Z5231 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5735 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1286 u81 81),(R (R Z6644 u104 104) u116 116),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u113 Z2525 113),Z7467,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3615⟩,⟨⟨(R u79 Z331 79),Z6054,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1504,(R Z6826 u116 116),Z1504,Z1504⟩,⟨Z2871,Z7666,Z2871,Z2871⟩,Z3810⟩,⟨⟨(R u79 Z658 79),(R Z6268 u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z6985 u94 94) u104 104),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u63 Z3128 63),(R (R Z7800 u104 104) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z960,(R (R Z6506 u94 94) u104 104),Z960,Z960⟩,⟨Z2238,(R Z7258 u104 104),Z2238,Z2238⟩,Z3318,(R (R Z5262 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5832,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1303,(R Z6680 u116 116),Z1303,Z1303⟩,⟨(R u49 Z2606 49),(R Z7583 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3649⟩,⟨⟨Z406,(R Z6090 u116 116),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6849 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2953 113),(R Z7688 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩,⟨⟨(R Z721 u94 94),Z6316,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7015,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z3192,(R Z7844 u118 118),Z3192,Z3192⟩,Z5127⟩,⟨⟨(R u86 Z1058 86),(R Z6541 u104 104),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2314,(R Z7330 u118 118),Z2314,Z2314⟩,Z3376,(R (R Z5309 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5568 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,Z6580,Z1181,Z1181⟩,⟨(R u102 Z2389 102),(R (R Z7381 u104 104) u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3493⟩,⟨⟨(R u65 Z239 65),Z5970,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,Z6719,Z1369,Z1369⟩,⟨(R u113 Z2739 113),(R Z7625 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩,⟨⟨(R u79 Z550 79),Z6200,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6934,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u63 Z3036 63),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4767⟩,⟨⟨(R u15 Z761 15),Z6436,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2083,(R Z7195 u104 104),Z2083,Z2083⟩,(R u127 Z3252 127),Z5183⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5690 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1260 u17 17),(R Z6623 u118 118),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2477,(R (R Z7437 u94 94) u104 104),Z2477,Z2477⟩,Z3561⟩,⟨⟨(R u86 Z287 86),(R Z6020 u116 116),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1447,(R Z6786 u104 104),Z1447,Z1447⟩,⟨(R u127 Z2837 127),(R Z7649 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩,⟨⟨(R u15 Z621 15),Z6232,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1846 100),(R Z6971 u94 94),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u124 Z3113 124),(R Z7750 u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R (R Z4852 u42 42) u106 106)⟩,⟨⟨(R (R (R (R Z887 u17 17) u20 20) u22 22) u50 50),Z6476,(R (R (R (R Z887 u17 17) u20 20) u22 22) u50 50),(R (R (R (R Z887 u17 17) u20 20) u22 22) u50 50)⟩,⟨Z2189,(R Z7239 u94 94),Z2189,Z2189⟩,(R u63 Z3273 63),(R (R Z5239 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5749,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1290,Z6654,Z1290,Z1290⟩,⟨(R u113 Z2531 113),(R Z7484 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3619⟩,⟨⟨(R u79 Z343 79),Z6062,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1512,(R Z6830 u94 94),Z1512,Z1512⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z7670 u104 104) u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3816⟩,⟨⟨Z671,(R Z6282 u116 116),Z671,Z671⟩,⟨(R u102 Z1899 102),(R (R Z6990 u94 94) u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3152 127),(R (R Z7815 u116 116) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6514 u94 94),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u12 Z2249 12),(R Z7274 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3325,(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5843 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u10 Z1307 10),Z6686,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u113 Z2633 113),(R Z7587 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3665⟩,⟨⟨(R u1 Z423 1),(R Z6096 u118 118),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6865 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2961,(R (R Z7695 u94 94) u118 118),Z2961,Z2961⟩,Z3873⟩,⟨⟨(R u79 Z742 79),Z6336,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1978,(R (R Z7020 u104 104) u118 118),Z1978,Z1978⟩,Z3197,Z5140⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6548,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2330,Z7334,Z2330,Z2330⟩,Z3395,(R (R Z5489 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5601 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1216 88),(R Z6595 u118 118),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7422,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3501⟩,⟨⟨(R Z268 u22 22),Z5984,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1388,(R Z6724 u104 104),Z1388,Z1388⟩,⟨(R Z2750 u118 118),(R Z7631 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3735⟩,⟨⟨(R u79 Z557 79),(R Z6207 u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1783,(R Z6944 u118 118),Z1783,Z1783⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7725 u94 94) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R u15 Z766 15),Z6448,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2104 u33 33) u42 42),Z7226,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R u127 Z3256 127),(R (R Z5208 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5706,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1267,(R Z6632 u104 104),Z1267,Z1267⟩,⟨(R Z2501 u104 104),(R Z7443 u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3591⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z6034,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1471,Z6810,Z1471,Z1471⟩,⟨(R u127 Z2847 127),Z7655,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3773⟩,⟨⟨(R u15 Z634 15),Z6246,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6975 u104 104),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u124 Z3120 124),Z7758,(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R (R Z4876 u42 42) u106 106)⟩,⟨⟨(R (R Z914 u81 81) u84 84),(R Z6488 u118 118),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z2214,(R Z7244 u94 94),Z2214,Z2214⟩,(R u127 Z3293 127),(R (R Z5246 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5819 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u10 Z1294 10),(R Z6663 u116 116),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨(R u113 Z2576 113),Z7568,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3635⟩,⟨⟨Z353,Z6072,Z353,Z353⟩,⟨(R Z1521 u22 22),(R Z6835 u94 94),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2927 49),(R Z7676 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3830⟩,⟨⟨(R u10 Z690 10),Z6292,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u102 Z1907 102),(R Z6999 u118 118),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z3163 127),(R Z7826 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z5103⟩,⟨⟨Z1038,(R (R Z6524 u94 94) u116 116),Z1038,Z1038⟩,⟨(R u124 (R u100 Z2276 100) 124),Z7282,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3351,(R (R Z5291 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5849 u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1323,(R Z6696 u118 118),Z1323,Z1323⟩,⟨(R Z2645 u116 116),Z7596,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3684⟩,⟨⟨(R u65 Z449 65),Z6170,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1619,(R Z6879 u118 118),Z1619,Z1619⟩,⟨(R (R (R Z2989 u42 42) u50 50) u60 60),(R Z7701 u94 94),(R (R (R Z2989 u42 42) u50 50) u60 60),(R (R (R Z2989 u42 42) u50 50) u60 60)⟩,Z3880⟩,⟨⟨(R u79 Z746 79),Z6348,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2003,(R Z7031 u116 116),Z2003,Z2003⟩,(R Z3224 u118 118),Z5147⟩,⟨⟨Z1129,(R Z6558 u116 116),Z1129,Z1129⟩,⟨Z2347,Z7338,Z2347,Z2347⟩,Z3420,(R (R Z5525 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z5637 u42 42) u106 106),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u88 Z1228 88),(R Z6603 u104 104),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7426,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3521⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5992,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1393,Z6730,Z1393,Z1393⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R Z7636 u94 94) u104 104),(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩,Z3747⟩,⟨⟨(R u12 (R u10 Z576 10) 12),Z6214,(R u12 (R u10 Z576 10) 12),(R u12 (R u10 Z576 10) 12)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6962,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u127 Z3061 127),(R Z7729 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R u79 Z787 79),Z6456,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2121,Z7230,Z2121,Z2121⟩,(R u127 Z3260 127),(R (R Z5223 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5731,Z88,Z88⟩,⟨Z1280,(R Z6639 u104 104),Z1280,Z1280⟩,⟨(R u49 Z2514 49),Z7453,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3602⟩,⟨⟨(R u15 Z315 15),Z6042,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1496 u94 94),(R Z6818 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2855,(R Z7660 u104 104),Z2855,Z2855⟩,Z3795⟩,⟨⟨(R u79 Z647 79),Z6260,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,Z6981,Z1871,Z1871⟩,⟨Z3124,(R Z7788 u116 116),Z3124,Z3124⟩,(R (R Z4885 u42 42) u106 106)⟩,⟨⟨Z936,(R Z6495 u94 94),Z936,Z936⟩,⟨Z2230,(R Z7250 u104 104),Z2230,Z2230⟩,(R u127 (R u124 Z3297 124) 127),(R (R Z5254 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,Z5824,Z139,Z139⟩,⟨(R u10 Z1298 10),Z6670,(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨(R u49 Z2595 49),(R Z7576 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3642⟩,⟨⟨(R u88 Z385 88),Z6080,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1526 u22 22),(R Z6841 u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2940 113),(R Z7682 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3845⟩,⟨⟨Z712,(R Z6306 u94 94),Z712,Z712⟩,⟨(R u102 Z1957 102),Z7008,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3175,(R (R (R Z7830 u104 104) u116 116) u118 118),Z3175,Z3175⟩,Z5112⟩,⟨⟨(R u86 Z1051 86),Z6534,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2301,Z7299,Z2301,Z2301⟩,Z3359,(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5890,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z6704 u116 116) u118 118),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60),(R Z7609 u116 116),(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60),(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60)⟩,Z3690⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z6182,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,⟨(R Z1630 u24 24),(R Z6906 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u124 Z2995 124),(R Z7707 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z3886⟩,⟨⟨(R u79 Z750 79),Z6410,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),(R Z7035 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z3228 u94 94) u118 118),Z5169⟩,⟨⟨(R Z1154 u24 24),(R Z6563 u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2358,(R (R Z7346 u94 94) u104 104),Z2358,Z2358⟩,Z3452,Z5534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20454 ok20454)
