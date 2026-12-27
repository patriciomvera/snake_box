import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s28562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 9002893903664964468772) (lf 57349)) (node (lf 8486322024707295297670) (lf 8043744265628499492880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100948774286038799349235726) (lf 107758515421192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742795) (lf 828752495148040200) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3277173) (lf 882803390747803698) (lf 13624270987)) (node (lf 11611226276) (lf 11274879016) (lf 11611226276) (lf 11611226276)) (node (lf 8929206032956583854226) (lf 134155384815628) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 1098992666072973320) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295474325) (lf 13087637548) (lf 8117477227315245695044) (lf 14295474325)) (node (lf 16711622825) (lf 8265096202707324796972) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 122606955888682) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 909830483788398604) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319063) (lf 1080981571400237142) (lf 990907373990936658) (lf 1319063)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 141302345474257) (lf 1098989367538212938) (lf 141302345474257) (lf 141302345474257)) (node (lf 8657969249) (lf 7453313349478921994260) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204363) (lf 3457353) (lf 9002947946860493013028) (lf 1204363)) (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125265038) (lf 12818677768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389500973) (lf 891806189405683720) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956875) (lf 3441023) (lf 7231970454783723536440) (lf 9731956875)) (node (lf 7583686701) (lf 1116985074618269736) (lf 7583686701) (lf 7583686701)) (node (lf 14832804051) (lf 105013293416468) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576213) (lf 891794094777597964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376981) (lf 107214061240366) (lf 1098986069003403332) (lf 12416376981)) (node (lf 9224227824150619963546) (lf 11677532206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817045) (lf 105015709368376) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 108858899480588) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830173) (lf 8264843985735028801552) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874311) (lf 963883575726948424) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 120953259155548) (lf 1990887) (lf 1990887)) (node (lf 3457287) (lf 9002893894868871446548) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 882796793409601574) (lf 13221666949)) (node (lf 129204361732267) (lf 954848888547246108) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965201) (lf 122606955347980) (lf 7583965201) (lf 7583965201)) (node (lf 16040911055) (lf 1098979471933243400) (lf 16040911055) (lf 16040911055))) (node (node (lf 114359947894926) (lf 1008895936393117712) (lf 945857083797553208) (lf 114359947894926)) (node (lf 11289920813158002606098) (lf 8264925065921484406828) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206549) (lf 990896932388569124) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 945846087204503564) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 16107462768) (lf 990900776652734534) (lf 12550627475)) (node (lf 138551150198940) (lf 8855392014166615818286) (lf 138551150198940) (lf 138551150198940)) (node (lf 8389369885) (lf 107764958167108) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609204125884) (lf 1098993765584617484) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1400995) (lf 7895981161854204739600) (lf 1400995) (lf 1400995)) (node (lf 6107521035) (lf 8265105231896812109908) (lf 6107521035) (lf 6107521035)) (node (lf 7852564517) (lf 81365202731016) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 9002947938064399990804) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 7453367404769078444074) (lf 13356032135)) (node (lf 59926403964965) (lf 774711499716657192) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834460741651) (lf 122609103093772) (lf 47834460741651) (lf 47834460741651)) (node (lf 140753663541456) (lf 1098986069003108360) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013756563) (lf 878301994170105896) (lf 936852083566051388) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 7896026213243641315372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 1004418176765280294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 93465468026892) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506840682645) (lf 123156241842248) (lf 990902975944425546) (lf 121506840682645)) (node (lf 1728707) (lf 138550948364346) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 108864469794886) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 9002749779680795328532) (lf 2056415) (lf 2056415))) (node (node (lf 1026915284114751620) (lf 119856431841296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241738765) (lf 107764958093380) (lf 6241738765) (lf 6241738765)) (node (lf 1108016365720617126) (lf 738671705165299720) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162411) (lf 7305676355290286866468) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 891802893152731172) (lf 155659)) (node (lf 22542605918217) (lf 8265123208911926280208) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 122608834625544) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 936838887815544840) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957195) (lf 3424633) (lf 7748542335944778924082) (lf 1140957195)) (node (lf 3154468903) (lf 119858042454056) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045651) (lf 860288693830090772) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867123) (lf 1098993765584617480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838659603) (lf 107213927022636) (lf 8117504248913009967172) (lf 5838659603)) (node (lf 11585104750433446281242) (lf 8855401020266358947884) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 138003542139083) (lf 1004410480989077554) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 103361341259788) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269911) (lf 1080983770423492698) (lf 1098993765584830546) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 131956428636256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 114356457824336) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 7453331363877431509012) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3408207) (lf 990882084955062308) (lf 1089541)) (node (lf 57728185999369) (lf 8855220867485170778140) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223439) (lf 134148203995144) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 882803388063301640) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 1597475) (lf 7674728341350577111096) (lf 11745222795)) (node (lf 925743) (lf 9298113868637915480104) (lf 925743) (lf 925743)) (node (lf 121510330785989) (lf 1004393987374891044) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 990873288056143884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515669) (lf 1008913530592428078) (lf 8117477228414757322822) (lf 1515669)) (node (lf 4094124061) (lf 119858445107246) (lf 4094124061) (lf 4094124061)) (node (lf 51133398294557) (lf 891820484734795844) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 990902974870536204) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319069) (lf 92368640737296) (lf 1319069) (lf 1319069)) (node (lf 44535120437257) (lf 981901273039798344) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 122610311331932) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 8117459186528457113620) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 8117477210822571278374) (lf 1006706695)) (node (lf 129205167055019) (lf 1116978477548503068) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353743) (lf 101161445556236) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 936852081955274760) (lf 1974385) (lf 1974385))) (node (node (lf 13959954577) (lf 13087506460) (lf 101162318364728) (lf 13959954577)) (node (lf 133602945163411) (lf 102266124582956) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 105014367191076) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 1098968476816801804) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 16644595832) (lf 1098987168515031110) (lf 8043618171440365453450)) (node (lf 1564847) (lf 9298276001523035996206) (lf 1564847) (lf 1564847)) (node (lf 139103053766869) (lf 107759388057668) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 7248609292) (lf 1007735) (lf 1007735))) (node (node (lf 10773348923201055662114) (lf 9150359758868735950864) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 981897982089117834) (lf 8855446078252865290324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15369543845) (lf 97859890413576) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 9002956945263654748180) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 891806191956049962) (lf 40134926016521)) (node (lf 3020201997) (lf 8855211866882985787432) (lf 3020201997) (lf 3020201997)) (node (lf 50033618214931) (lf 122609640030220) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 108858899480584) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 954870334661230632) (lf 990895279094595644) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9297978762848117375020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950551) (lf 122606687453222) (lf 16711950551) (lf 16711950551)) (node (lf 16712130745) (lf 891810587452260364) (lf 16712130745) (lf 16712130745))) (node (node (lf 990879889489084564) (lf 954876383787122766) (lf 1098989367538319434) (lf 990879889489084564)) (node (lf 97926681115941660810297348) (lf 16643981384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 122608834936902) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 747678909252026388) (lf 2023615) (lf 2023615))) (node (node (lf 88859811084653856798556166) (lf 138548129792016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383245) (lf 14965374984) (lf 5436383245) (lf 5436383245)) (node (lf 57731273269289) (lf 846758097832804360) (lf 57731273269289) (lf 57731273269289)) (node (lf 3211569) (lf 7748434241857140441124) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8117477209723059650596) (lf 1138821)) (node (lf 31338833174537) (lf 92369446043676) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967695) (lf 122609505796104) (lf 131405666967695) (lf 131405666967695)) (node (lf 1126030764498567338) (lf 1098968476816801800) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3020038157) (lf 3187075) (lf 7748569357542543196210) (lf 3020038157)) (node (lf 131403384971407) (lf 138549740404776) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 909832138022010900) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 7248609288) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 1080958479508570156) (lf 8117513256112264724548) (lf 1237127)) (node (lf 138001394393267) (lf 8855419034664868462636) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 945860937054306354) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 936856480001851404) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237135) (lf 1117015865977405536) (lf 134148204101736) (lf 1237135)) (node (lf 1035945575865442498) (lf 138554572243056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 876611) (lf 990907373118521426) (lf 876611) (lf 876611)) (node (lf 3162371) (lf 9002857866071852417044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 1098968476817358884) (lf 4630585349)) (node (lf 101166412513444) (lf 10469572636) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535523123217) (lf 122605478772748) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449731119) (lf 1098976173398310920) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 878297594512916496) (lf 9002893914660080746552) (lf 13892968591)) (node (lf 925741) (lf 9298167911833444024360) (lf 925741) (lf 925741)) (node (lf 14832804037) (lf 882795693293994020) (lf 14832804037) (lf 14832804037)) (node (lf 1117027414004498644) (lf 747687700647411724) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959660571) (lf 13087752250) (lf 8117504250012521594950) (lf 3959660571)) (node (lf 8389107757) (lf 138550143057966) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1004413780731969604) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719037) (lf 945870276460675084) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1843361) (lf 8855193839290336739344) (lf 1843361) (lf 1843361)) (node (lf 12101424440460528091144) (lf 1008923970718318664) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315726437) (lf 12818677864) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 7674755343157132083220) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 990883184735125542) (lf 4764852231)) (node (lf 8633913990596238000266) (lf 8043744272225569259548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131956429430990) (lf 107764957872140) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695761) (lf 1098981670956531720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570256915) (lf 1135014318951071772) (lf 7674728343549600366652) (lf 5570256915)) (node (lf 1089971177395601554) (lf 117659287601196) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248573974) (lf 1098968476817285156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 990883183660941324) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 1080971125167358006) (lf 936859780147445834) (lf 33537050976269)) (node (lf 1441222253529727008) (lf 119858981978166) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 139103053717661) (lf 1099000917779185732) (lf 139103053717661) (lf 139103053717661)) (node (lf 14093889000144529899614) (lf 6936714443421567451156) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 95119098552453) (lf 7822203192758487072784) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436432453) (lf 9150566962934502342742) (lf 5436432453) (lf 5436432453)) (node (lf 7047274567) (lf 108856348868616) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 81371109064724) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083120300038) (lf 3342697) (lf 93465736970282) (lf 9740205152083120300038)) (node (lf 7315234829) (lf 783718698971414568) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222074355730) (lf 12818645004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 990902974870536200) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 1080971124227833896) (lf 7453376426261984362564) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1080958476085690412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040021) (lf 882798991828877354) (lf 2040021) (lf 2040021)) (node (lf 17249018041) (lf 846777889042399244) (lf 17249018041) (lf 17249018041))) (node (node (lf 990895282853224596) (lf 1080977173353726030) (lf 9002956978249003581520) (lf 990895282853224596)) (node (lf 125357547602052) (lf 136353267253326) (lf 125357547602052) (lf 125357547602052)) (node (lf 1843297) (lf 945866978798223434) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 7305712375291212873748) (lf 2105473) (lf 2105473))) (node (node (lf 127005338443943) (lf 963849490866438160) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628101) (lf 105014366601224) (lf 7315628101) (lf 7315628101)) (node (lf 66527500509225) (lf 936830091722391560) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359031) (lf 828752498369429540) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 7748569349845961801764) (lf 1138823)) (node (lf 2751766537) (lf 8264898035527627112476) (lf 2751766537) (lf 2751766537)) (node (lf 131405532684431) (lf 120952655151112) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389533805) (lf 91266444738568) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973579) (lf 3506557) (lf 945853785262669874) (lf 1140973579)) (node (lf 1071961176664227982) (lf 927833887450136616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 1004417076045676564) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 747678904554258444) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 1116999921515298860) (lf 990899677141106756) (lf 14429642899)) (node (lf 138001260109995) (lf 9150666019036560490540) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 882810542673657912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 1098986069003108364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826959) (lf 6198808649475800924176) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 9150666024534118629430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990885) (lf 115455969452114) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 7748515297854340235284) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 828753597881057318) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 131951865233436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965257) (lf 105014500835340) (lf 7583965257) (lf 7583965257)) (node (lf 16175194319) (lf 936849882931986440) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 107212047974416) (lf 8117477220718175928376) (lf 44531361882121)) (node (lf 925713) (lf 7600842279266732589100) (lf 925713) (lf 925713)) (node (lf 14295802005) (lf 909832139095752740) (lf 14295802005) (lf 14295802005)) (node (lf 8121147495) (lf 882795691481792524) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 14362894422) (lf 8117513257211776352326) (lf 10537361555)) (node (lf 139100906021021) (lf 1008901980485648430) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321693) (lf 945863680263340100) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975676) (lf 1098992666072973324) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 352291) (lf 6715389541134645952528) (lf 352291) (lf 352291)) (node (lf 6107553867) (lf 1117024657037197384) (lf 6107553867) (lf 6107553867)) (node (lf 7852630117) (lf 134148204068959) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 9002920916466635718676) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 7231952432688632627242) (lf 11208351879)) (node (lf 4094009387) (lf 9298140883638609985564) (lf 4094009387) (lf 4094009387)) (node (lf 131956429430928) (lf 108858027065356) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584161873) (lf 945863679390810120) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 11274616867) (lf 882808888305942588) (lf 12013707411)) (node (lf 31339772796967) (lf 136350985551916) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650887) (lf 1004410480183771174) (lf 16577650887) (lf 16577650887)) (node (lf 70926621122665) (lf 846770192460890124) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736230924) (lf 1135014320964337722) (lf 945866979402203210) (lf 85837127663781805736230924)) (node (lf 680003) (lf 12482838586) (lf 680003) (lf 680003)) (node (lf 1135030266232520860) (lf 1004418178912763974) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 7748371182666264117268) (lf 2105567) (lf 2105567))) (node (node (lf 774711505958748292) (lf 9664266256) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6241738821) (lf 9150666042126304673878) (lf 6241738821) (lf 6241738821)) (node (lf 16040911015) (lf 120952453169160) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 7231871364596804927524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885787659) (lf 3244399) (lf 7453367409167124955186) (lf 2885787659)) (node (lf 59927477723149) (lf 8855220874082240544808) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 7248535564) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 945870276460675080) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678521843716) (lf 878297596391964716) (lf 891820485607211076) (lf 1243039678521843716)) (node (lf 8120639529) (lf 8265069181109560524844) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278219) (lf 990896932791222314) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 990893079265738764) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 1008922877850550356) (lf 114356457898064) (lf 221207)) (node (lf 56630151028807) (lf 136353669906516) (lf 56630151028807) (lf 56630151028807)) (node (lf 106390194929471084095471648) (lf 122609103339594) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056893) (lf 801722104512135188) (lf 1056893) (lf 1056893))) (node (node (lf 6715398561535624495238) (lf 1134986279256653840) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285802479684) (lf 105014769303560) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 108807751488355205353373736) (lf 81371108376584) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359035) (lf 7453367401470543560740) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 7453376408669798318116) (lf 155653)) (node (lf 1384489) (lf 8265105194513416765456) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 122608700391432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 882795691481792520) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3309941) (lf 7453376416366379712562) (lf 11476885643)) (node (lf 12617883818) (lf 113260972589096) (lf 12617883818) (lf 12617883818)) (node (lf 8929206034056095482002) (lf 860277698713649172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 990907372917112840) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408773) (lf 878301994438541356) (lf 909834883848290372) (lf 14295408773)) (node (lf 136351858475176) (lf 8855392013067104190508) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733439179) (lf 1098983323848310826) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 945859281344233484) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319055) (lf 1117010368419266646) (lf 9003002015344788996178) (lf 1319055)) (node (lf 56630687883271) (lf 123159932829786) (lf 56630687883271) (lf 56630687883271)) (node (lf 17248821457) (lf 945870277333106768) (lf 17248821457) (lf 17248821457)) (node (lf 1056865) (lf 828743702544842772) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1597579) (lf 3162443) (lf 8117513238520078680100) (lf 1597579)) (node (lf 3825541129) (lf 94568469331996) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092016033906830) (lf 7248535560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 990885382684229640) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956871) (lf 3473791) (lf 846777892263657528) (lf 9731956871)) (node (lf 385065) (lf 1134999473396187176) (lf 385065) (lf 385065)) (node (lf 14295916741) (lf 105013293449236) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028069) (lf 909808493555515404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237141) (lf 927848737299611694) (lf 1098986069003436100) (lf 1237141)) (node (lf 9224227823600260169882) (lf 113261375242286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321755) (lf 1098983324787834936) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672121417788) (lf 1098987168514752524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270353) (lf 9297861653864642740240) (lf 270353) (lf 270353)) (node (lf 44535120453641) (lf 1008919572671742024) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 122610311299164) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 7453376399873705295892) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 882796793678037030) (lf 13221798021)) (node (lf 102815948431499) (lf 963856087936204828) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750363153) (lf 105015306240012) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 882808885621522440) (lf 16040911023) (lf 16040911023))) (node (node (lf 13959831694) (lf 1008913528579162128) (lf 990893080071340088) (lf 13959831694)) (node (lf 11289920815357025861650) (lf 8855220876281263800364) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470204565) (lf 990882084351082532) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 990882084149297164) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 16107044931) (lf 990900776921169990) (lf 14698111123)) (node (lf 138551150084252) (lf 8855419035764380090414) (lf 138551150084252) (lf 138551150084252)) (node (lf 123709890978005) (lf 107759119622212) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056891) (lf 120953259130892) (lf 1056891) (lf 1056891))) (node (node (lf 1466531) (lf 8043555114444149587984) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 8855401042256591503444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6778560549) (lf 90162369495048) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 8117513229723985657876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 891803995751956615) (lf 3228003) (lf 882798992432857130) (lf 891803995751956615)) (node (lf 59927477723179) (lf 7600833269868454576168) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026200147) (lf 114355585286156) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663541456) (lf 936857579513495560) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161240211) (lf 878304193193394216) (lf 945859282820808764) (lf 14161240211)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255893) (lf 1004423674323501094) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710125199416) (lf 93465736462348) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121508719763613) (lf 123158389325896) (lf 9003002010946742485066) (lf 121508719763613)) (node (lf 1613893) (lf 14227767368) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 108858631249990) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 7231871355800711905300) (lf 2056383) (lf 2056383))) (node (node (lf 1368103) (lf 123154966773776) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 12818677855) (lf 7315480589) (lf 7315480589)) (node (lf 66528037642343) (lf 765693303332175880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 765702103586127908) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 891802893421166628) (lf 548875)) (node (lf 57727112241189) (lf 8855419019271705673744) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 111063492804616) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 990882084149297160) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946263563) (lf 3449251) (lf 8117477217419641045042) (lf 1946263563)) (node (lf 11142328842320922066958) (lf 123156577386536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 51132995624981) (lf 882786897200971796) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306159701) (lf 120953259130888) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838659591) (lf 1008900885470511148) (lf 936856481612562500) (lf 5838659591)) (node (lf 11585104750433446215706) (lf 9150548925446248644652) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733373595) (lf 891817741525762098) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 1098981670956531724) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269903) (lf 1135026965952036954) (lf 120953527664732) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 136354475212896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876647) (lf 122609506025552) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 7674692292762348781588) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 872488965) (lf 3440975) (lf 990882085223497764) (lf 872488965)) (node (lf 101716168335525) (lf 9150368772665060474908) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965263) (lf 134155384815624) (lf 7583965263) (lf 7583965263)) (node (lf 7584210991) (lf 909824986230177800) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 756694357259911184) (lf 8117450199120411656248) (lf 13892706443)) (node (lf 7583686673) (lf 8265123222106065813544) (lf 7583686673) (lf 7583686673)) (node (lf 134705007206611) (lf 860280998322323492) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 81370839941132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515681) (lf 1080971124630487086) (lf 909835983359918150) (lf 1515681)) (node (lf 8389107771) (lf 123156980039726) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 1004411581708681284) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245757) (lf 111057654333452) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10805813393) (lf 756683907067609104) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 1008922871206674504) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1098999268176199772) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 891794097059708948) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 8117504232420335550502) (lf 1543577607)) (node (lf 6862972516324592599178) (lf 1134992876326420508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573265) (lf 122607894986764) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 990895278289027080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 878304192388087836) (lf 1098979471933669432) (lf 1204243)) (node (lf 133603213598867) (lf 11543314476) (lf 133603213598867) (lf 133603213598867)) (node (lf 47834326425623) (lf 90167202013220) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 828753594659684364) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 16913031292) (lf 1098987168515063878) (lf 1286173)) (node (lf 499769) (lf 12214403126) (lf 499769) (lf 499769)) (node (lf 121510733455517) (lf 122608700719172) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 134148204068876) (lf 1007727) (lf 1007727))) (node (node (lf 88255274378863047984037892) (lf 9297933711458680799248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 9298167936022699835476) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892455) (lf 101158827950088) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 990873288862040084) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3178857) (lf 9002920928561263624234) (lf 9740061023700435124228)) (node (lf 7315234853) (lf 9150359772062875484200) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020456222141603906) (lf 120959097602060) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 1098987168514752520) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 963877533915988008) (lf 990895279363031100) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 927836086473392172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843415) (lf 1099000915765919782) (lf 1843415) (lf 1843415)) (node (lf 17249018101) (lf 936846584397053964) (lf 17249018101) (lf 17249018101))) (node (node (lf 8117414157133615939732) (lf 963883583041880142) (lf 8117513262709334491216) (lf 8117414157133615939732)) (node (lf 125908377182341) (lf 16912449608) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827035) (lf 1098987168514957382) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 9002758786880050085908) (lf 1958111) (lf 1958111))) (node (node (lf 88859811120682653817520134) (lf 819734301850910736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628113) (lf 105013292728328) (lf 7315628113) (lf 7315628113)) (node (lf 66527500738633) (lf 882786895388639240) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 8117369123332002562084) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 909817291662245924) (lf 1204357)) (node (lf 57728185999399) (lf 756690504137375772) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717255) (lf 115455096930312) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194667) (lf 828753594659684360) (lf 7584194667) (lf 7584194667))) (node (node (lf 3020136461) (lf 3219847) (lf 8117504239017405317170) (lf 3020136461)) (node (lf 855780147877691534) (lf 819747495990444072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 909808494965243924) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329300565) (lf 134148204068872) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1499287) (lf 1080958476085649452) (lf 945863680867319876) (lf 1499287)) (node (lf 103916399583387) (lf 8855446056262632734764) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407790235) (lf 1004423675128807474) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 990899676335603724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564823) (lf 1135030264486920288) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 138555109113976) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 106994141370981130044981282) (lf 1004423677276291154) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 7305793440084505690132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 1098968476817391652) (lf 1409392645)) (node (lf 12349415590) (lf 113260167282716) (lf 12349415590) (lf 12349415590)) (node (lf 53331750412305) (lf 105014366601228) (lf 53331750412305) (lf 53331750412305)) (node (lf 110620845065368920025317422) (lf 882806686598234120) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842263877932630150) (lf 13087408144) (lf 7674737348549831868472) (lf 7600842263877932630150)) (node (lf 7583670289) (lf 95669054717996) (lf 7583670289) (lf 7583670289)) (node (lf 16443482325) (lf 1004410480049553444) (lf 16443482325) (lf 16443482325)) (node (lf 1135041812513980628) (lf 765702099425329164) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107144219) (lf 1597512) (lf 936857581124190278) (lf 6107144219)) (node (lf 8389107741) (lf 8855256906177794457646) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057749) (lf 936856487451033668) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 990906273405468684) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100813457) (lf 9297915697060171284496) (lf 15100813457) (lf 15100813457)) (node (lf 12101532530700077023240) (lf 1117010363385823304) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7852597349) (lf 7248609375) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 8117477200926966628372) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 91266713714726) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 8265105201110486532124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123159329751184) (lf 107758515421196) (lf 123159329751184) (lf 123159329751184)) (node (lf 7584194665) (lf 891820483057057800) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 774711505823563816) (lf 7748515319844572790844) (lf 5570453523)) (node (lf 1089973376418857106) (lf 119858310889516) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430134471) (lf 1099000915631702052) (lf 14430134471) (lf 14430134471)) (node (lf 9150697582724241866934) (lf 91266444738572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 1116999922186387510) (lf 936859780415881290) (lf 51129237020685)) (node (lf 565315) (lf 123157516910646) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 909835989198389318) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105595) (lf 7305649324896429572116) (lf 2105595) (lf 2105595))) (node (node (lf 125905692598437) (lf 8855220860888101011472) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241787979) (lf 9298140915524447191126) (lf 6241787979) (lf 6241787979)) (node (lf 7047274535) (lf 111055640559624) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 1098959680724336660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152083120300036) (lf 3178861) (lf 1098971775352274986) (lf 9740205152083120300036)) (node (lf 33538124849165) (lf 7600842277067709333544) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953392339) (lf 6980100108) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 111057654333448) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039678521843730) (lf 1116999921246863400) (lf 7674737355146901635140) (lf 1243039678521843730)) (node (lf 1515577) (lf 1116987273641525292) (lf 1515577) (lf 1515577)) (node (lf 2040033) (lf 1004410480452206634) (lf 2040033) (lf 2040033)) (node (lf 1153058410315284664) (lf 882806686598234124) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270359) (lf 1117005970372755534) (lf 990906274210873424) (lf 270359)) (node (lf 1026937276495052932) (lf 138552290541646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12987084341976450695248) (lf 990902975072010314) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067577) (lf 7453286327881157722132) (lf 8658067577) (lf 8658067577))) (node (node (lf 100616656707719) (lf 1008885487811231760) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241689613) (lf 122606552645640) (lf 6241689613) (lf 6241689613)) (node (lf 108807751488355205487820840) (lf 945837291111350280) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408183) (lf 828752498637864996) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 8117504231320823922724) (lf 1204359)) (node (lf 7046766629) (lf 8855193845887406506012) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297862) (lf 122610311200776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194605) (lf 91266713174024) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301739535) (lf 3359103) (lf 990889781536456754) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 981877083783888936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879364) (lf 945837291984273428) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936101522781798484) (lf 801722100888010764) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 13087653934) (lf 990899677409542212) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 9298239971626505338924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 891817741928415288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 936857579513495564) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627507527822) (lf 6346382602065745772560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120453701) (lf 1008908577555415098) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 122609640243282) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 7453367402570055188518) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 136349911810076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436416017) (lf 122606686879756) (lf 5436416017) (lf 5436416017)) (node (lf 16175194287) (lf 990893079265738760) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 927848735286345744) (lf 909828287046959160) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 7822203208151649861676) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 16443416725) (lf 909817291058266148) (lf 16443416725) (lf 16443416725)) (node (lf 8121147479) (lf 891802890870751244) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 14631329882) (lf 945864780378947654) (lf 10537361547)) (node (lf 139100905906333) (lf 1080959575597318190) (lf 139100905906333) (lf 139100905906333)) (node (lf 68725987057693) (lf 1004418178778546244) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 990907372917112844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 417827) (lf 774698305577123856) (lf 417827) (lf 417827)) (node (lf 7181295691) (lf 8043744299713359953998) (lf 7181295691) (lf 7181295691)) (node (lf 7315693637) (lf 134153237332076) (lf 7315693637) (lf 7315693637)) (node (lf 3227925) (lf 8117504222524730900500) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 7305739408983605051434) (lf 13355835527)) (node (lf 3020251149) (lf 9150666010240467468316) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 122608834625548) (lf 1728595) (lf 1728595)) (node (lf 140753663541456) (lf 990899676335603720) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 11275624488) (lf 9002893916859104002108) (lf 14161191059)) (node (lf 11437512781245968695334) (lf 138550008840236) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14430036119) (lf 1004411579695415334) (lf 14430036119) (lf 14430036119)) (node (lf 66528306077753) (lf 882798990016725004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186389) (lf 113262784528456) (lf 945866979670638666) (lf 103914386186389)) (node (lf 1614019) (lf 116560715481146) (lf 1614019) (lf 1614019)) (node (lf 1135028616763703452) (lf 990900782491205702) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105535) (lf 8117306064141126238228) (lf 2105535) (lf 2105535))) (node (node (lf 1026915284316102818) (lf 113259361976336) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7315480645) (lf 8855446081551400173658) (lf 7315480645) (lf 7315480645)) (node (lf 16577781959) (lf 6979420168) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 8117315080136474017828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033271307) (lf 3285391) (lf 7674728338052042227762) (lf 5033271307)) (node (lf 103915460059301) (lf 9297942731852075089960) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929206034056162730178) (lf 14966161420) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 990906273405468680) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 11543085091) (lf 9002902928456405270596) (lf 10537312403)) (node (lf 12416639145) (lf 8855364991469339918380) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 1004423674591936554) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 101162049536012) (lf 8389615675) (lf 8389615675))) (node (node (lf 188431) (lf 1080980471888609364) (lf 1098992666073170000) (lf 188431)) (node (lf 43435608825863) (lf 138552693194836) (lf 43435608825863) (lf 43435608825863)) (node (lf 12987084341976450596896) (lf 111063493083210) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034801) (lf 801722104780570644) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486322024707362447522) (lf 8265069165716397735952) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249052440094292082700) (lf 105015306240008) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1925227) (lf 1098959680723648520) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 7674728330355460833316) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 7674737337554715590692) (lf 90119)) (node (lf 2751782949) (lf 8855401004873196158992) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929432590) (lf 108864469516296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7181262891) (lf 891802890870751240) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3252619) (lf 7748524321546269409330) (lf 13624369291)) (node (lf 12617883812) (lf 116559507521576) (lf 12617883812) (lf 12617883812)) (node (lf 1744981) (lf 1004392886789505044) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 115455700910088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 878304193461829676) (lf 909834884116725828) (lf 954848892909928580)) (node (lf 1531963) (lf 8043744281021662281772) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 860288695843356722) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 990895278289027084) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564833) (lf 1008926169741606947) (lf 115455969525842) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 136354072559706) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101206689) (lf 990906273606893648) (lf 15101206689) (lf 15101206689)) (node (lf 17249050873) (lf 7231970434992514236436) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3391821) (lf 945846088949710884) (lf 1597587)) (node (lf 7046897705) (lf 95667980976156) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 14966161416) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 93465468026888) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3506559) (lf 7305793459875714990136) (lf 11745239183)) (node (lf 7583686697) (lf 8265096200508301541416) (lf 7583686697) (lf 7583686697)) (node (lf 16443416787) (lf 81371108990996) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 936830091722391564) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1515671) (lf 963877534318641198) (lf 7674755370644922777670) (lf 1515671)) (node (lf 1548349) (lf 116559910174766) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 882808887433527356) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 936859778536783884) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509830161) (lf 6346436645261274316816) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 1080977167783411784) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 120959097733212) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 7674737328758622568468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 107763146588293) (lf 3473751) (lf 9002893904764476096550) (lf 107763146588293)) (node (lf 129205167038635) (lf 981870486714122268) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843385361) (lf 97862910623756) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040714415) (lf 891816085010481160) (lf 16040714415) (lf 16040714415))) (node (node (lf 114359947894926) (lf 1080971122617221136) (lf 990893080339775544) (lf 114359947894926)) (node (lf 102816619585683) (lf 9150368781461153497132) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 1004423674189283364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 90166933094412) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 16107724912) (lf 9003002008747719229510) (lf 14698111115)) (node (lf 1564859) (lf 9150566940944269787182) (lf 1564859) (lf 1564859)) (node (lf 139103322218715) (lf 122608700686404) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 120953527566348) (lf 1056879) (lf 1056879))) (node (node (lf 1351717) (lf 8264916043329066860560) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 8265123246295321624660) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547845) (lf 91262015340552) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 945837292588253204) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133315338247) (lf 3260771) (lf 882798992701292586) (lf 40133315338247)) (node (lf 59926403964941) (lf 7895981175048344272936) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033483997203) (lf 122609505796108) (lf 50033483997203) (lf 50033483997203)) (node (lf 17181843664) (lf 945864778902454280) (lf 17181843664) (lf 17181843664))) (node (node (lf 14161436819) (lf 107213658587176) (lf 945859283089244220) (lf 14161436819)) (node (lf 135802102669491) (lf 8855256905078282829868) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711868629) (lf 105014501376038) (lf 16711868629) (lf 16711868629)) (node (lf 16712130805) (lf 1098971775351734284) (lf 16712130805) (lf 16712130805))) (node (node (lf 121508719730837) (lf 131954482479176) (lf 111057923014730) (lf 121508719730837)) (node (lf 5704851525) (lf 15033172040) (lf 5704851525) (lf 5704851525)) (node (lf 778327) (lf 108864469827654) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 7748380189865518874644) (lf 2023663) (lf 2023663))) (node (node (lf 56628003266567) (lf 131951059927056) (lf 56628003266567) (lf 56628003266567)) (node (lf 6241787973) (lf 12817891336) (lf 6241787973) (lf 6241787973)) (node (lf 66527500755017) (lf 801722100888010760) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326251) (lf 765702103854563364) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 9002902910864219226148) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 9298167898639304491024) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967751) (lf 111057050353672) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 90166933094408) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957189) (lf 3506553) (lf 909824988243640370) (lf 1140957189)) (node (lf 96218744414351) (lf 131952670539816) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 1004410478975811604) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415253) (lf 120953527566344) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838921751) (lf 1008913530458210348) (lf 936856481880997956) (lf 5838921751)) (node (lf 103916399648939) (lf 9298122878036193493036) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139035) (lf 1004411580500721714) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250203) (lf 891820483057057804) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564827) (lf 1080987066810892384) (lf 1098999263142936668) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 138553498501216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 1098992671106433104) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 846758100785922068) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 9003001990056021557284) (lf 1409359877)) (node (lf 101166412513444) (lf 9297942725255005323292) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436465169) (lf 105013292728332) (lf 5436465169) (lf 5436465169)) (node (lf 7449927759) (lf 945853783786012680) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222791) (lf 878294295977984016) (lf 882806689014251576) (lf 11745222791)) (node (lf 368681) (lf 9298140890235679752232) (lf 368681) (lf 368681)) (node (lf 121510330785941) (lf 1004400584444756004) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863588) (lf 81371108376588) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165808402580) (lf 1116999921649516590) (lf 9002920943954426413126) (lf 101165808402580)) (node (lf 68723570860061) (lf 131953073193006) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869853) (lf 909834889686761540) (lf 6241869853) (lf 6241869853)) (node (lf 139105067049149) (lf 111057922768908) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15100813469) (lf 7822176171160722800656) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874249) (lf 1135023662652096584) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1098999263142862940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 891794097328144404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 9002956955159259398182) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 8265096193911231774748) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 132505178595473) (lf 103360468844556) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211049) (lf 103361072824328) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 7305793462074738245692) (lf 3422724115)) (node (lf 837769598262853778) (lf 113261241024556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104422856248672326) (lf 122606553235492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880247) (lf 891803990382395404) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944730714125) (lf 927848737836482614) (lf 7748569370736682729546) (lf 15944730714125)) (node (lf 466977) (lf 116560447045686) (lf 466977) (lf 466977)) (node (lf 139103053766813) (lf 1098986074036666436) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 134148204101644) (lf 974959) (lf 974959))) (node (node (lf 10773348921001831055364) (lf 95667175669776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 8265123247394833252438) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449944167) (lf 103358119641096) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 990873289130475540) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 936842188229836842) (lf 79791760605864921497911300)) (node (lf 4094009357) (lf 9297933724652820332584) (lf 4094009357) (lf 4094009357)) (node (lf 102158438002440724053245970) (lf 120952655151116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 936859778536783880) (lf 7986896979) (lf 7986896979))) (node (node (lf 46731190509573) (lf 981891932425502760) (lf 103361341620284) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 963864884029227052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040023) (lf 860288695306485802) (lf 2040023) (lf 2040023)) (node (lf 141303956283577) (lf 97863514603532) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 990895282853224602) (lf 981897981551394894) (lf 945870277937086544) (lf 990895282853224602)) (node (lf 125358554259650) (lf 123159127523406) (lf 125358554259650) (lf 125358554259650)) (node (lf 1827031) (lf 1099000917913403462) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 8117333085738890510356) (lf 1958079) (lf 1958079))) (node (node (lf 100617059377319) (lf 927820693310603280) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241787917) (lf 81370235961352) (lf 6241787917) (lf 6241787917)) (node (lf 66528037642313) (lf 891794094777597960) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 6936804524210208047140) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 909817291930681380) (lf 1335429)) (node (lf 57727112241161) (lf 7822176177757792567324) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 122609640030216) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501035) (lf 882796790993436680) (lf 8389501035) (lf 8389501035))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 9002947954557074407474) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 837761894499958824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 1004413777510744084) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 134148204101640) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1761431) (lf 1080971124496269356) (lf 945863681135755332) (lf 1761431)) (node (lf 138001394393259) (lf 9150593961442522431532) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675210) (lf 122607492759602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 107759119400972) (lf 2072701) (lf 2072701))) (node (node (lf 1826967) (lf 1117024662070427760) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 1116992771199664182) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 115461539561554) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 7453367392674450538516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 7231925408891845099558) (lf 2483134469)) (node (lf 12349415588) (lf 116558702215196) (lf 12349415588) (lf 12349415588)) (node (lf 62127843434513) (lf 90166329114636) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 891813885987192840) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 878301992559493136) (lf 8117459206319666413624) (lf 1187857)) (node (lf 335889) (lf 6715398563727063498796) (lf 335889) (lf 335889)) (node (lf 14832803989) (lf 891817740586237988) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461982748884) (lf 828752495148040204) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107127819) (lf 13826023502) (lf 936857581392625734) (lf 6107127819)) (node (lf 103916399599773) (lf 927837185985019950) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555767837) (lf 936856481008582724) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 114356189265932) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 303139) (lf 6420241635954756255760) (lf 303139) (lf 303139)) (node (lf 12101532530700077006856) (lf 1008926169741606984) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047258181) (lf 14966161512) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 909808495569223700) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 1098969576329019430) (lf 4765048839)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 131955422773392) (lf 122608700391436) (lf 131955422773392) (lf 131955422773392)) (node (lf 7584194641) (lf 909834881834975240) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 878296496611885096) (lf 8117450201319434911804) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 123156845821996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650899) (lf 1004400584578973734) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 91266713174028) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 107214866546746) (lf 9002947967751213940810) (lf 85837127663781805736280084)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 909835982755938374) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 7453223277486374420500) (lf 2105591) (lf 2105591))) (node (node (lf 125905424130181) (lf 100065222246416) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315529803) (lf 8855446079352376918102) (lf 7315529803) (lf 7315529803)) (node (lf 6912794663) (lf 114354578096136) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 1098959680724369428) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3195245) (lf 7231952437086679138354) (lf 1138699)) (node (lf 59927477723173) (lf 7822203205952626606120) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361377491) (lf 14966128652) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 111057922768904) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243039678052057092) (lf 1134999476013858856) (lf 8117459212916736180292) (lf 1243039678052057092)) (node (lf 3825655849) (lf 7896134299634698403884) (lf 3825655849) (lf 3825655849)) (node (lf 136354475983060) (lf 891817740988891178) (lf 136354475983060) (lf 136354475983060)) (node (lf 2056315) (lf 909828284765110284) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 1008922871206674467) (lf 990906274479308880) (lf 270351)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600452128) (lf 1004423676739420234) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067569) (lf 7674647256766074994708) (lf 8658067569) (lf 8658067569))) (node (node (lf 127004935774343) (lf 1080943082922901520) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315431437) (lf 105014500835336) (lf 7315431437) (lf 7315431437)) (node (lf 108807456308923179341512744) (lf 990873288056143880) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 846766897147379748) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 936838889426518052) (lf 1335431)) (node (lf 31338833158153) (lf 9150341751067296202780) (lf 31338833158153) (lf 31338833158153)) (node (lf 8191291231262545068174) (lf 12818645000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501029) (lf 1098969576328445960) (lf 8389501029) (lf 8389501029))) (node (node (lf 3154239495) (lf 3383707) (lf 9003001997752602951730) (lf 3154239495)) (node (lf 385069) (lf 1008898681950765096) (lf 385069) (lf 385069)) (node (lf 12544200348022960848916) (lf 990873288258060308) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028083) (lf 846758097832804364) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 9003002007648207601732) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 100067235512366) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 909832140437930040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 990900775847247884) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830097) (lf 85771570872336) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 8043744288718243676218) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 1098993770618060882) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 882786897804951572) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 7748515307749944885286) (lf 4630814725)) (node (lf 102816082665643) (lf 138548935098396) (lf 102816082665643) (lf 102816082665643)) (node (lf 7584096337) (lf 105014769303564) (lf 7584096337) (lf 7584096337)) (node (lf 16040943823) (lf 101162049536008) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907356971112272592904) (lf 963877532305375248) (lf 936849884542795832) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 7895990184446622285868) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 945846088077295652) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 909817289648668684) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 15033983072) (lf 945864780647383110) (lf 12550643867)) (node (lf 103916332482716) (lf 1135002771931070510) (lf 103916332482716) (lf 103916332482716)) (node (lf 8389369941) (lf 990899676537126980) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606779068) (lf 115455700910092) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1351843) (lf 7600833256674315042832) (lf 1351843) (lf 1351843)) (node (lf 5302214667) (lf 9298122896727891165262) (lf 5302214667) (lf 5302214667)) (node (lf 7315693605) (lf 134148204101727) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 936830093333495828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 846770195682263082) (lf 11208417415)) (node (lf 7315234859) (lf 6420241649148895789096) (lf 7315234859) (lf 7315234859)) (node (lf 50033618231379) (lf 111063492804620) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181843694) (lf 107759119400968) (lf 17181843694) (lf 17181843694))) (node (node (lf 12013723795) (lf 11274838056) (lf 891816087292264508) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 819749695013699628) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804116164807) (lf 1004413778718703654) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515496) (lf 891806189405683724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506572230805) (lf 116553870278691) (lf 9002956974950468698186) (lf 121506572230805)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471708) (lf 990900776048754758) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056439) (lf 738671709728833556) (lf 2056439) (lf 2056439))) (node (node (lf 8412490009117514285188) (lf 116557896908816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5033730061) (lf 9298239996915272777818) (lf 5033730061) (lf 5033730061)) (node (lf 16577781927) (lf 7247855624) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 747687705076613156) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5033517067) (lf 3482023) (lf 8117450195821876772914) (lf 5033517067)) (node (lf 103365704237220) (lf 100066832859176) (lf 103365704237220) (lf 103365704237220)) (node (lf 8043744303020015894674) (lf 134153237331980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 114356189265928) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 11544059948) (lf 7674755369545411149892) (lf 14295408787)) (node (lf 136901614297257) (lf 9150512896649229615148) (lf 136901614297257) (lf 136901614297257)) (node (lf 50033349713947) (lf 105014769811498) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266907) (lf 101162317971468) (lf 8255266907) (lf 8255266907))) (node (node (lf 10551960966120767406094) (lf 1135023667417153620) (lf 1098992666073202768) (lf 10551960966120767406094)) (node (lf 56630687899719) (lf 123159664394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101305041) (lf 111057922941002) (lf 15101305041) (lf 15101305041)) (node (lf 8658034785) (lf 9002812830075578630164) (lf 8658034785) (lf 8658034785))) (node (node (lf 8486285992611741450374) (lf 8265096187314162008080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124504285802430476) (lf 105015708942344) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7449976939) (lf 747687700647411720) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 882795693897973796) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 8117459195324550135844) (lf 155655)) (node (lf 31338833174565) (lf 9298122862643030704144) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 108858027065352) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 909817289648668680) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3375481) (lf 8117459203021131530290) (lf 13624500363)) (node (lf 1433647) (lf 117659019165736) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 860280997248581652) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 115455969345544) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 94568939323436) (lf 9002920942854914785348) (lf 1237015)) (node (lf 33539064487979) (lf 8265105209906579554348) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 882803389875388466) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 103361072824332) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826977) (lf 1008926176385433690) (lf 1098993765584797778) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 138553095848026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445746397716005126304) (lf 1004423677142073424) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050865) (lf 7305757411287486660628) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 9002956954059747770404) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 783712101901647900) (lf 7046766601) (lf 7046766601)) (node (lf 5436465225) (lf 134153237331976) (lf 5436465225) (lf 5436465225)) (node (lf 7584211051) (lf 93465736462344) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3539327) (lf 7453367412465659838520) (lf 13892722831)) (node (lf 385041) (lf 8855392010868080934952) (lf 385041) (lf 385041)) (node (lf 14295916693) (lf 122605479493652) (lf 14295916693) (lf 14295916693)) (node (lf 136905641205973) (lf 945837291111350284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319061) (lf 981891932828155950) (lf 7748542346939895201862) (lf 1319061)) (node (lf 4094124077) (lf 117659421818926) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 891820491177246788) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792886373586534460) (lf 945866977925742604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 794657) (lf 6420223621556246741008) (lf 794657) (lf 794657)) (node (lf 57729796874309) (lf 963886874261880904) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 120953527591004) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 7748524305053594992660) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3359067) (lf 891803992932794406) (lf 1105927)) (node (lf 102816082649227) (lf 1008892084880998428) (lf 102816082649227) (lf 102816082649227)) (node (lf 101553901350691461298454544) (lf 122607492284428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8855513644349823500462) (lf 909830483788398600) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114359947894926) (lf 1116999919636250640) (lf 9003002001051137835064) (lf 114359947894926)) (node (lf 133603213631667) (lf 100067101294636) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 105014367158308) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 90167201529868) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 16644333688) (lf 108858899759174) (lf 14698373275)) (node (lf 1564855) (lf 8855446057362144362542) (lf 1564855) (lf 1564855)) (node (lf 123709890977949) (lf 107764958199876) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 1098999263142838284) (lf 1056863) (lf 1056863))) (node (node (lf 10773096719422698307588) (lf 8855211853688846254096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053962173398212802) (lf 8855419056655101018196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443547813) (lf 93461307031560) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 945837292856688660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133315338245) (lf 3309923) (lf 891806191687614506) (lf 40133315338245)) (node (lf 4094009381) (lf 8264916056523206393896) (lf 4094009381) (lf 4094009381)) (node (lf 63228026216531) (lf 115455096930316) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 108858631045128) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 927848736896958504) (lf 9002956967253887303740) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9150404810258172526636) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761493) (lf 105014501408806) (lf 1761493) (lf 1761493)) (node (lf 136905775554745) (lf 882803388063301644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 846764701413228692) (lf 136352529055816) (lf 1098989367538286666) (lf 846764701413228692)) (node (lf 4899512325) (lf 16107044936) (lf 4899512325) (lf 4899512325)) (node (lf 778319) (lf 108858899685446) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 8117315071340380995604) (lf 2023647) (lf 2023647))) (node (node (lf 88859811120685952419553314) (lf 136349106503696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315529797) (lf 6375440392) (lf 7315529797) (lf 7315529797)) (node (lf 66527500754985) (lf 828743699054886920) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 7453286336677250744356) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 7748542328248197529636) (lf 1106053)) (node (lf 7046766631) (lf 6420223628153316507676) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 122609103093768) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 90167201529864) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 3539321) (lf 909824988512075826) (lf 1946296333)) (node (lf 131403384971431) (lf 136350717116456) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 891817739512496148) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867109) (lf 1098999263142838280) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237139) (lf 1080958476085461027) (lf 9002947964452679057476) (lf 1237139)) (node (lf 103916399648923) (lf 8265123224305089069100) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 909832140035276850) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 909834881834975244) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826971) (lf 1080987068958376032) (lf 1098999263142969436) (lf 1826971)) (node (lf 127008023109831) (lf 136355548954736) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 1098992666073096272) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 846758101054357524) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 90167202086948) (lf 2483101701)) (node (lf 11342758052) (lf 102265050841116) (lf 11342758052) (lf 11342758052)) (node (lf 53331750412361) (lf 81370235961356) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 990889780730806280) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706439) (lf 878296495001272336) (lf 882806689282687032) (lf 13892706439)) (node (lf 368657) (lf 8855446054063609479208) (lf 368657) (lf 368657)) (node (lf 134704470319253) (lf 882810541331480612) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863572) (lf 1098959680723648524) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269787) (lf 13087719478) (lf 7748569368537659473990) (lf 1269787)) (node (lf 4094009373) (lf 136351119769646) (lf 4094009373) (lf 4094009373)) (node (lf 68725718605853) (lf 909834883244310596) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 1098989367538040844) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319057) (lf 8264898028930557345808) (lf 1319057) (lf 1319057)) (node (lf 12101532530700077023300) (lf 981902372551442504) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1876069) (lf 1099000919389798492) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 9002902902068126203924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 990883184466690086) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 9150539909450900865052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353681) (lf 122608163454988) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186217) (lf 103361341259784) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 7453367414664683094076) (lf 5570207763)) (node (lf 1089973376620322978) (lf 116559775957036) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248672278) (lf 1098983323445657636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 936839987327189004) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 1008913531129298998) (lf 8117504252211544850506) (lf 18143888187405)) (node (lf 1056825) (lf 117659958689846) (lf 1056825) (lf 1056825)) (node (lf 139103322218653) (lf 1098986069003329604) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 6567779561946705330196) (lf 974943) (lf 974943))) (node (node (lf 10773348923200854310916) (lf 783705504831881232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 8855419057754612645974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986815079) (lf 107756703023112) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 9003001981259928535060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 990885383758381098) (lf 9740205152082650513412)) (node (lf 7315365933) (lf 95668786282536) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020455122562727954) (lf 122610311200780) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 945866977925742600) (lf 8255332435) (lf 8255332435))) (node (node (lf 1243008891726479364) (lf 1008913530189774888) (lf 1098981670956924988) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 1008900880974020652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843413) (lf 882810541734133802) (lf 1843413) (lf 1843413)) (node (lf 16712114361) (lf 1098976173398310924) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282651873428) (lf 1008919579315667022) (lf 945870278205522000) (lf 990895282651873428)) (node (lf 116561454579844) (lf 131955220676686) (lf 116561454579844) (lf 116561454579844)) (node (lf 1827023) (lf 936859779543466058) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 765693307761541140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 96218610196615) (lf 954842291477479440) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315529741) (lf 122605478772744) (lf 7315529741) (lf 7315529741)) (node (lf 62129453998121) (lf 909808493555515400) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 8117396144929766834212) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 9002920925262728740900) (lf 1597573)) (node (lf 3825541157) (lf 8043537106642709839900) (lf 3825541157) (lf 3825541157)) (node (lf 131405532717199) (lf 120959097602056) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792478765) (lf 990883183660941320) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 3416479) (lf 8117513246216660074546) (lf 1171471)) (node (lf 1071961176664260750) (lf 8264979106917989695528) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 936853735786283028) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 738671705165299724) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 1116987276527599660) (lf 9002956971651933814852) (lf 12282159251)) (node (lf 102816351084699) (lf 9298167914032467279916) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 1098983324385181746) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 107759387836428) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1564815) (lf 1135043458626453624) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 8043744286519220420662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 115455701016658) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 7674728321559367811092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 7231952430489609371686) (lf 4630618117)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 122606552645644) (lf 6510223433) (lf 6510223433)) (node (lf 16175194343) (lf 909828284765110280) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 878304191582781456) (lf 891813888269008952) (lf 1140957193)) (node (lf 925737) (lf 783720897994670124) (lf 925737) (lf 925737)) (node (lf 16443416773) (lf 1004411579561197604) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 846766893925957644) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 14228676692) (lf 9002947965552190685254) (lf 6107389979)) (node (lf 139100906021037) (lf 954858784151896110) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389402717) (lf 1004417079266902084) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 114356457701388) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 319523) (lf 94567664025616) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1080987063388209224) (lf 1663051) (lf 1663051)) (node (lf 7047258149) (lf 134153237332072) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 909808495837659156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79187223900077411688054791) (lf 3473761) (lf 7231925411090868355114) (lf 79187223900077411688054791)) (node (lf 3020251173) (lf 9298122869240100470812) (lf 3020251173) (lf 3020251173)) (node (lf 1080987069898670224) (lf 108864469516300) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8657969257) (lf 936856480001851400) (lf 8657969257) (lf 8657969257))) (node (node (lf 10403094675) (lf 878297596123529256) (lf 882808888037507132) (lf 10403094675)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 882796792805621798) (lf 14430134423) (lf 14430134423)) (node (lf 66528440393833) (lf 1098969576328445964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280076) (lf 1008913531397734458) (lf 8117513259410799607882) (lf 85837127663781805736280076)) (node (lf 614467) (lf 136351656640566) (lf 614467) (lf 614467)) (node (lf 9298167940976811344028) (lf 945864779774967878) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105583) (lf 7674584206371291693076) (lf 2105583) (lf 2105583))) (node (node (lf 125905692565637) (lf 102264245534736) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436432397) (lf 9298167937122211463254) (lf 5436432397) (lf 5436432397)) (node (lf 16040911047) (lf 115454223941640) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 6789149506826970382372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006739467) (lf 3244397) (lf 7305793456577180106802) (lf 1006739467)) (node (lf 59926403915789) (lf 7895990182247599030312) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953375891) (lf 12818677772) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 1098989367538040840) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 783720904101576748) (lf 891820485338775620) (lf 10182981046450943836164)) (node (lf 8120639543) (lf 8043708252224643252268) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 909832139498405930) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 936849882931986444) (lf 8389615723) (lf 8389615723))) (node (node (lf 778273) (lf 1008922875703066708) (lf 9003002014245277368400) (lf 778273)) (node (lf 47834058006599) (lf 131955623329876) (lf 47834058006599) (lf 47834058006599)) (node (lf 12987084341976450695200) (lf 111057654505546) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 8117369114535909539860) (lf 8658067553) (lf 8658067553))) (node (node (lf 100617059360903) (lf 1116971880478736400) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628045) (lf 122606686879752) (lf 7315628045) (lf 7315628045)) (node (lf 108807751456828358694338600) (lf 81370839941128) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522871) (lf 7305793448880598712356) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 936838889694953508) (lf 1597575)) (node (lf 57728185999397) (lf 9297915703657241051164) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297806) (lf 6980100104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693613) (lf 882798990016725000) (lf 7315693613) (lf 7315693613))) (node (node (lf 5301985295) (lf 3408255) (lf 1098976173398786098) (lf 5301985295)) (node (lf 3154485265) (lf 1080956277062434856) (lf 3154485265) (lf 3154485265)) (node (lf 12544308438262509764628) (lf 1004423673115541524) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641320661) (lf 882786895388639244) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429905047) (lf 878304193596047406) (lf 107759388131396) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 102266258800686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 945860937456959544) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 108858631045132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270365) (lf 702640711539064848) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 8265123232001670463546) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 120959097700444) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 882786898073387028) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 8117450189224807006246) (lf 11074183301)) (node (lf 96218878664843) (lf 819740898920677404) (lf 96218878664843) (lf 96218878664843)) (node (lf 6510223377) (lf 93464864047116) (lf 6510223377) (lf 6510223377)) (node (lf 16040943791) (lf 101162317971464) (lf 16040943791) (lf 16040943791))) (node (node (lf 10738606222) (lf 981891930814890000) (lf 936849884811231288) (lf 10738606222)) (node (lf 63225878437907) (lf 8043564137036567134252) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510330671253) (lf 1004418176631062564) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 936838887815544844) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698127515) (lf 16107044899) (lf 9002956972751445442630) (lf 14698127515)) (node (lf 138551150198956) (lf 9150512897748741242926) (lf 138551150198956) (lf 138551150198956)) (node (lf 6241820701) (lf 1004423676336767044) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 115455969345548) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368227) (lf 7822194185559232315408) (lf 1368227) (lf 1368227)) (node (lf 7181393995) (lf 9150666037728258162766) (lf 7181393995) (lf 7181393995)) (node (lf 7852564549) (lf 134155384815724) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 936830093601931284) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 7305793452179133595690) (lf 13355901063)) (node (lf 24741897609229) (lf 94569274638376) (lf 24741897609229) (lf 24741897609229)) (node (lf 63227757764691) (lf 111057050353676) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175186128) (lf 107759387836424) (lf 16175186128) (lf 16175186128))) (node (node (lf 14161207443) (lf 13087604776) (lf 909830486070214716) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 7600878308063751618604) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135804116066455) (lf 1004417077253636134) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 936842186350477324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730843) (lf 119859854393416) (lf 990902975675990090) (lf 121508719730843)) (node (lf 1663171) (lf 136351925076026) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 1004423676470984774) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 738671709997269012) (lf 2056431) (lf 2056431))) (node (node (lf 1026913085091496068) (lf 117657408552976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315628107) (lf 9298240000213807661152) (lf 7315628107) (lf 7315628107)) (node (lf 15503777959) (lf 134148203315208) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 747687705345048612) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11476787339) (lf 3178869) (lf 882803390479368242) (lf 11476787339)) (node (lf 103365704237220) (lf 102265856147496) (lf 103365704237220) (lf 103365704237220)) (node (lf 8929188018558074372242) (lf 134148203995148) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 114356457701384) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 11543273516) (lf 7748542345840383574084) (lf 10537312389)) (node (lf 16711622839) (lf 9298086849239174463532) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 105014769844266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 882808885621522444) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 1008923977362178134) (lf 990907373722501202) (lf 1319067)) (node (lf 47833655336967) (lf 131955757547606) (lf 47833655336967) (lf 47833655336967)) (node (lf 17248821469) (lf 122609103372362) (lf 17248821469) (lf 17248821469)) (node (lf 1056889) (lf 7231952420594004721684) (lf 1056889) (lf 1056889))) (node (node (lf 8486322021408760414342) (lf 8855391997673941401616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 107764957872136) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 765702099425329160) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 882795694166409252) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p28562 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ac28e45198ad6146228bc56b0a2d146e2b5851aa36b0d7c8da45878ad2161a946c35d25194a2617f9288a4db0d8493652578382495a954c5c7244548fe0de923ea403070c90051e5868e47921b9c04106e54a9e0ad819aa54b12ec35752a3819e436a950c5a10d591fd644587f4a53f01640cd529d8c76197294dc23d06354a660d780c6a52f04f40b3529583f207ec007859503bd4a4e34c83691022220a7b5c0cd21b53d8e7b18f6aa5231efc441528f8bba1bca946c0610bbe0e62945c0ad0152009a1b4c35306d14a261a386c902260bb281ec5610f0615da7b2c7050a9a1cea23fc36108fd3d8e7b18f65093240f27b1c491091a3d8a943c349014a4752942c59503b905560cf832902620552941c491222105160a280a1033521063be8565250611744238849113a225c42888410aee05cc26747c78efa14d493c81a110ba055440487c6a50704dc37f845d09fd4a060d7812c8af715842bd527f8ada15a427a527d8c6e18d42d642e9868e044c174527b90aa22264458888a4f315840d085350aed49de1ed83f51e5d48c62e49230a4673f3c88e848f2305439e3aa875d0e6d436e1a9803b01ea48cc1b4447f8d0611fa822c7870e713dae7b5904d091e41127c8cf9121ce123c86d447f81ca11fa93ac787240a49ac2d6431f868a0c7a939c17f031204b23f2c7ff0fc949c60c38195025949be06d8480a4db15ac2b6847aa4d717742ec876ea4d308f418e42c183760b02933c1a902594996383831ea40b1e1c902526386c211fa930c5d1009e17dc037925f90de1eae42787aaa4bb044c1774321868a0c8292dc3450e0e0c8292cc13d02d9495e307808704a13b8e0d580c485330d2414c41e1837a171c0f04ed984b23b6412e8f0884b309bc12c8ee2a0bb09b482e52558b6a17da927c2950c87190c31f85ac847706e403c823aa49b49349278f1307b63d12927d24d249e0f6478b5253875616d41b45251837a08ac1768200a49f0f7c926cf2d1e520fc4787524b87da0fa41eb9100a493089c1068ed2a48f386c1078e90a48b0d1433a86790645490e1f083dd223549060dc807d047520464278810a47f172402181dea47b171c356523b819e00e424891df2473476407a47bf909e1efa91bc735246b12cc357523390261f063ff87c0a463010c0ee522fa45e125c2458e88a45f3a0c2488e8e8e27167c2d087128d6b177c35a522d8ef20d42915c5bd0c0606e403c91eb04721f843e7522981921eda913c7010f0a1dba912c35d0ade15b41cc5215836648523f6c07d0471032644887ec818703240c180c2a44706f401f81dea00340042e085bd224540067ff85b9200148860728482a43f0b8c35a521d804e045c16482eca43704fc09d83c88fcf22743f35219830a065c060521790a61f0e44b87c28e031c0c38085aca42b029406352138c0e191a0eec1bd03b907f60df81fc8d6b06fc35a520fa2a6443490790fca2a7454c1ee83db1e6d454e8a983f51e494846382854d0e79483e1f183db1e21107e2b780b1083d483672b8e7f07ea3752905d20b221a0fcc79b520b87e20fdc78852099e6645d41fa9108a40f201442cc85b10b11c3e1a2870f240b18d43b752038ad60d14388876ea4031a0c07282d082e319cc2d686c50d6105be0b7817f02e147fe2db81cca3fb01b48fdc7d10f4b224c3d246618c7619828fcc04f00dd156e0a5855aa3ef1c1c3b751f58f0e1cda8f9c221234d47c63c9880aa3df166c2ca8394a3db1c6424b869aa3d706d401a8277039d47a6189819a90ef221443b51e78e361a6a8f2c6d1023e0bb28f1c64908a90dc6011801106e1072e01b81b904be170c0e551e18922033c07b51df8b82073a8eec3590cd2033c23751db81ee47663ea87bd90f61ef28ebc6390cc1475631d8298a3a7474c13582691bb9474e6e182711c1d19961af91d28cbf197c3ab8664a3a7183c04383ca81ab035c06a819a8fb7474c3ed441f8c8a107a14bc349052d1d062b7864508451cfe39f87530e8142e60e190b8904715bc20f481b909e206a40ac89110451e4e3c98814a3a72244435437386b60dca3f0c8910fc1418608a819a906b180c30090608f371e6c41a486d8ba20e223cbc79710d9205e3cb8816a3a30d6c25c836ea39f0d6c2e483708fbb224c3ee43738b8a130c1b9429386920a4a8e6c35b06e547068e08ec4a39722443ed51c98b92440a8e3c35b06e147160de81e0a387036c2538104a383172478a51bf90ae1ed643e87b4a37b06ac0b4411d8232047401341178236045c01351bb8222043c01351b98e0a04fc28c46b580c207fa357c6b50b321aba8dbc26b04d2095c771505d84e2096c82e50b981b219e416850a7a14e42ac1ee90b8a14f0f841f990a6a36b04ec09f83cca17746d485d83f5214d46d61f183dd215d46ce1f183dd21b146c609e813b234146be3ad875902ba05840cd51ad837e007c2d18200a357060c0c5816ca35346a478483f321d546a61fa83f11e09469e0da81caa34b06fc2d082c70401468e3ad8753027a0c7a8ced19d12560a9c46251a181b2009c2d582d2a33f467c4fd8bb7087e27d24fdc4370876109c4fd519f887210f42158ba2a33b0aa415c88b0a3371d6c3ac919980b201740cd519784560a128cad195232e00ac0178e96a32f46546f080351b81465601680330072370a8c9c1a706a1) (q (ReplayFast.packedGroup 6 0x1bfc1dc8500a5e7045c17752f1a5a24bb45c752ef813e1012976c2a925d72cbc973c0a5259d4b8e0d88586a5a34b445c742e185c20d0a90ac7110a390b8690a8b8b24d248541708b8f25c60d0492e8b2f25d22da49738b71014e4a62974c425089a2da45b892e794762e4c5c5853b03421ddc2bc8851104e18c404f8403080a0edc1dc8377170a2e04388814725cb147428d84730ab94b8e1708b8f14762e4c90a8b8b0a761ddc0d0832513ce0d0421f808f0af20a9c429885d165e1f0c403863b02b248b496080e905e64b860c192df832204b296ec37725b71b0408684d0a5b304c429d81a110a61f0c047815685c328ec5c9921505c22e2a967c1af017d2d5e08982ec85c314ec3bb81a124c20c9421e86190af2215442987f511021c8c3a486f50df21bec5c28b5f0ad6051c1a282a905722cbc4f3823d014a0c8c14982bd03c607b45ab82e1035e4b3a90ad21525af1e3c96a89e7255b0a9c95652d5889e197a165c70b02820b2c19152c1847a0a5a90acb8f06864b0496882a9242a2cba960cb9314760d0496092d18572279a960d261064a112c5b892b3170a1c440a382a9165e029411e8293064615f40f692010a314ace30c87750a8204cc37c83b90e464b0428052af88762da294dc425018a029c5b8842716d1498695792610f0e4aca934c43716d14986934929b1716069c5c98777255e2a3c19285370af2214c42e82ad05460ad4440880715b22cbc4f3922d24c218ec0528225042e0d045af829725a21bec13d823f0482113439183cb20260f8c76252cf820e066a934d26925364b3c5c552d384a60a02968c2a3056a2cbc4f38ee3814a3b8a967c425087e10a44f38b71014e3b8a91dd23b0af14a6e957878f25354b360d6854f0b0d4b2e2128b69084e475c5b852c9827e146a963c62908054b162ef83968183062c06052c38df21402960c7ff11314afe21c8b68a57b06a40808168a55f4abc54752bb8a6e15ca402c80510b215ea95cc0a5052d4ade0529252a56b481c2bc52b3951e0adc5c782a3255b4a74597521782ae485c2bc529b951e4ab494d52b186ee1012957c2b7171d4ab654782b7171e113c33082a3165d4a6e15a89e6a4d30d0c9348340a4eb04cc37c845d09fd49a65479261856e0ad41518b8f13ce2cbc92ec0a5047a494e31d8296a4a3191414b524f8f36203a921c6f909fd48ee391922b9102214a90ec85920791f963f287caa41705f443352098c721082902c7770a764aaa8ffcde1092238428f6c63b0529479e072868305a5477e007801b020946c60df9274a34349440fe48a7868e4872420c6bb108122961a3925c91470d2492748a1874a498212cc26d04b115de3be8576913f16e48f6489d8b82479a44dd20b2411225e0e191b0912b070c8d04893868a4a6a0a2c56b028922461f19242911700c492948858e06481243ec34924d121b60da923a90b709dc91547ed8c0a1fb2427c35510d9213601c91de901306d48ff41c7836a071a11cc1b904710f0e1ab83c28af315842bc438586aa0e121c5c355071507ae0db81ea83cf06dc0f341e9836e07a20e6c1b5039907260da81c8839f06d40e742c383760b0a236c35908d90e1e1aa838687130d541c4438d86aa0e32235c35908d511c61ac84708a03158c28044038ace100a3d0c8090f41201e40488068fef20243fb417d90b605f23e2c85b0f891ffe42d884c801b1ffc00647d98ffe1f623d6c7ff0f591e76427879c8f67213c3d94837909e20da02bc87d00ad20b643e882c904321f4410483d911620f2421c88b1085207e445881e9103225c44a4849912e212241dc8971075209644b88248ff7225c3fd4863913a218a3cfc89d0f3d211e44e8846907f227441f4827913a209a3fcc89d0ff11fc644e87f090f721ec4404633910a18ca417c885105d1fae44287ea8f6322143d847e991261fa23e6c8910f991e46448879090632244418475191461d4243cc8a70ea121a644f875090cf22943a8486591421d42431c89b0ea118ce43c86328b2721942c9486190c6164a42fc8610b251f3642f85928f9721a42c947c990ce164a0bec7cb02f91e863e6817c8f3f1f240be40578f42015a006c79f00191e763ce800c8f331e6400647958f2a00323c8c791001913fe2b184fe899b159426644cf8aca133a268c56509a110062b38400880b159c202446f86b211ba955c5610aed15ce2b085728aeb15842ba503d834e40f2932c34524c949be1b0926ea43f177c90f52418c0a490290dc35f243548863419220a3d716f48f551d5869247528dcc54d2371474602091d0852b0d2414a429b86920a6a0efc1bd03bd07660de81d883b706f40ed44238ade108a125c1c10495093e0e0824e849b070412645158ad614521b7c35b06dd0db61ad836c879f0d7c1e743c986be0f221e3c35f078d10762b7841c883715bc20d44218ade1082175c34705d50bbe1a382ee85e30d1c178447b86c211ea191c34506450c761a2831c86370d1418d41ff837e07fa0fdc1bf03f508060df820084a3070412842cd83860b32168c1c305a1120e1b0848288fb0d8423e41f9837e07e21cbc35d072d13862b684e085db0d1c17642d583860b52167c1c3059d0b4e0e182d284a70704129439986ba0e621cac35d07290e461ae839087270d741c943cb86be0f2a1e6c35f079912061b084808a3b) (ReplayFast.packedGroup 6 0x4d4637d886296b30cac5ac44798b420e5423c534f838206fc14a447988f2138298bc78b0cb91a0634093168e471bec391534d8afa114a3fcc02725161fe29a5c039038d0676047819d02ad4d2614b8299048207c42d653478d761b729a2c7910f6e03d298cc09f263121163aa883f8eca19723a2c09b108a20fc4168851080a1d1499d5343828e1c4428c48798eee21e29a0c0a10146009a92dc33724b54cfe36782f0a67b1e0c99d519b8eae466c14c533b834a110c2bd53398d82043416f53378fb21f2a915d22b0e4d4cd699a822704323fc299ace3d04363802999c6bd05bd4cc6138826b1d894cbe81782691e91050e92b81c10a3a020c0a182510b52009a996c11f09c14cae37c923aa6531aec36f53278272059a071d24d112244041fa916081bf038c06f819a94b314dc29c852314b14c960b6925902760942991c345027a066a990c13d0641469627791cc85cf4694173531f8c8a02c421042dd821a0b724a4c339129119f606c867d05a527b6214843f086e27b298ec13d24c94bee33c86b0820704f497d40fd81fa040c01352d7a5ae050c1665305809a07aa0b5c10102d549a63229268a607064417852d7a4024b5c16752ed8c1a0942975c1a1087a4aba974c6f90e454b5e3408518a59b20b442b4879a55648ac39047f78fee21e291dc77724754afe9458298a55b0d841af8516a4d302c414c42dd8d820b720acc1591055480e0c588228ffb1d543ab92028f8b1f143fe47f9847e0a5a3cfc7f90f3e0c2408382bd05d949460c5851aa36707b414a82930eca46ca901c1ed053246ce0c882ee971f08f45c5c0b124a104ce5c98b8f02664b5c5c54133a4d204ca5c9d2bf02652e1609f819a9703165c2d386b093cf165c127413393ce2e3c099865e96f3090c99049e7a5da279a5b8c84310a92da64248852965f4ab41b449e793ce04cc15c865f171d2b663c492cc947706a40b34155a5ba20fc428857a826704cc0aa8ad9053a4baa0aac133147606ac0aa8b2f16bf029405f415582664c7c2278b8b02aa1e0c0d38a3b263a15e4428882710aa20f40d5844d16e22da4318809f24064c6c2018405170a0edc1ba8377027e152c5c0816716f203a41b2849d08b614743ae8a8f822a138251dc133263e113c5c581a70f0628ec29c857910a21fe45478b2f0c76029492e829716be08dc098832906161bec9814a8f82664c7c2278b8b0f06069c51d85390af2214c44087c310a2209c2268b71054618c404f931b151e100c5c28a3b02aa46cc199832917262d7c3c38705028e0c7c14290450e7a19e40e985490d6146ce0aa8b6925d21e1c38282850e7a074c0e88549238e2de48d983651dfd4ba62278b8b147614e40d3878317264ba45af93050df60f8c3915321858a009a98fcb8f05522cbc9738132a5f708f492d42e182620b82968c1390276009a930c23d05050b8619682e085cf0b9c168520382aa49640b68b5f025e04fc5c2931b25ea20a64248828929304f492d413393ce4bec4f392d1054e2cbc31d81331726251e3c3865c82672e2c09992d10f06279c0d182af15b20ad454782a7165e4c742bc88510ff205544a4894724c2480c5af5261a4c2060c98f520386921bec1958283050a4a7411b823f03a21d64185812f035246ec901819aa63f04f4449823d24c2059c06c827d007e4a2a98ec1550a6e148c5c98b850f0e484298dc3b9263318c420153178cfa1dba98ac03f23894c4e2fb93118f2e1f42987c66b0f994c368da8422a4c304f4930530b8c1a094a099c9e725f604ca984c78f25394c1e11e92c10316496a982c1310652055a96cc32d25b104ce51d8b8b0a72279c047819d08b21e0c2bc82a7165e0abc0999303a5fe2e4a099cad910a61f0c0ce815506664b640ab8b5f025e04cc11e8b850e220c82978c03f02594abe29d87770af14a6e11e87530eae0c840c592c0a4c308f4960875f06410b8637d830a82ab055417081ab253649849788155255e2e4c19d8ad9053a4bfc5975301834e1e0c2bd50618ada418297fc78725394abe19282e125e2113c5c58783034e14dc2bc885d100e464c17981551292251c96792df0142028c97b42e193ce4abc4f392fb05c14bf64408802a5f74bc41538b2f0c764bc497cc78f0cb90b860aa81a905c24982410c82110ad498632f92f085c30b840aa89e717160abc56c833b17260cd45af86fb25e20a9c5978783034a49844a489470a6e15e442887f90c760c9490191d5052e07bc11b823f061604bc0b492f781fe03ec01352038162114a170c9e717160abc56c82a7165e1e0c0d292f10a3e15e442887f90cbe114c0aa815f06762e4c19a8b5f0df64bc431d8349064a15bc058819b052e08dc1858115026e2e142a584f482b3210c2684155a5ee05545c592f925aa2e3a0aad2691476068497b815515b20b8419292f9171e1e1c19e87830a72024c2bc829d10aa214c42e8b2f10861f0c403863b014a05640ab919301d205e409982f3170a06bc0969203018e045435b844d170213445b4837716e14be60aa82b115b118fe14982990c7e094297bc15515b20abc4f352cb839a4ab63ec881282ab4bc495689e702aa4b545c5415585c24bc43c392cb14760b8419b92ad13ce14e43c18b5f033e0c942bc885310ba1f0c4038155232603a417992df835e4b7c96752ad85c24bc43c392aca5eb))) (q (q (ReplayFast.packedGroup 6 0xd1c1a4842b252921be045879088572f94610937f18ba1db40cb875b030a10ac32e8d650ca602fc62b8667816e2792215c19318e2074c1018c5d17ca32bc0cb81850cce02fc2158c428ccf2f946578c5d0406064c0e981bb00624dfc0ee887106d2065c0c280bf0856199c4374871806230f2333c04f0ba200c41a9848517f21b54358866700de1e8c3d687930f9a21c41c483bb0bea0ffc32989fa97f300c4450486f98fa1b6c450442b809e1744018937f03ba21bc92a85f50daa1b6c324806f0f461eb43c9881307120da41ff848508560fd41f983dd13f636346888daa93f70d1c1a486b10b42169c1008019183921be01889fb10dd2f9662e937f1a4e2ffc02783a504521da45f2886f0f5631440158cf48ed306fc1a383492529064e62e8caf26fe331c5fc82030456064c6938bff009e0e945f2886f0f561da4014806e8ed333bc68c876d0eb61da40f08d4d0de61b6c6a3865d0ca6097458c4be5a6fe349c5ff83a50ba2080c65785f50ca6351a0c9d37f03ba064c5fc8be50062080c8fc8073016e315a5fcc347069207e40078c0497cb331c5fc8197030a0d245f280bf04b634864db82a7156530161a38349250a07ea0eec39d075630120c9c7ad10e2064c9bf8347069216542e381fb040608ac0e58d2107ea36ec0ee8d649a43315c63e81dd8db64d820e5cd211a3617440e5419383ba08ac8e28193030a4bc20eec347069207e400781dc998f0d141a38349049a4dec1254caf995e35042dd8db0995f16c42da8d46808f07240238cc70b6e16d46574cc79a82170c66340478392011c5fa4d17854e2972688c57d08ad340e32485f499ff140c23d4cfd89323daa67cc6db026533d605b806c999f169c3564cc98cee12be06d84af24c5330698885f2996b2cbc0e64c878c261f32638c345068e0d2416782cd0b42006c1004047808e31766a08db107ea31c2023c04718422ffa619c039182d308661083f517c9072e68d839d1941011e02382211865011e9bf81cb1a4e32d46b2804707b6354a023c3ab007a4dfc6608cf504c2469c3eb87d10f561e5c3298347069217d42e58201008e01ba0e5c1cb186732bc66483f518652fee2cf820093f7013c4fd41cb8ba20e94027937f0eda065c01781cb1a8e31745fd87cf0fae1f4467787930f561e5c660884f00da17d421180b50c9210d422a8d3298bb469c13b8c50987b013c64341cb805e0e9462e81cb07ea30b48d38261187930b61d2804f1859072e01783a5009e33fc61681cb18ed31762e88c5d198235ec1ee8c7699830d141a48cab8c1e021c1294c5d87ea0f6c655808718b932ae1a28349049609548d387d10f2e328632985f4990f204c641c7ad00dd2fee027826117e330b48d349fb8f5601ba41bc83708d90b56017880883932fd49bf89fb0b5e17242e28349068e16540fd820304020d142cb801904a6166400d82d50392011c007836f17f62fc46b284b12702356c1e683df1aa52fee6638db71b6233f425184b904c236544368ca097e30d141a4825317f632ac6818cff097212c40178bf1190e33e44049359113d2fee2e88355037234446678cc917e212e430187cd19062fec6604d1183720e942e88355005e344468b8dbb0946180c1308d9d234e19c499b4d11837217441aa8bf110121f3c3c987cd109e181430183ff183b0f2c6bd4bfb90fe227a5f8c66b0cd2128c68841c9984e30846028c1d17e22fe45fd860306aa17440da82610cd61f343e781c89a1f180c3e64d0b8456488a65cc0132399302e2cf83ca93f72fd44fd836d1816471a64bc0cf0cd211b2647c5b726262022616d1fb00dd305e0669366981712149bf8345068e0d240078011002600a4020804303f20804101859f0b42172c12982d5185a302c6b08cf5191e32d468585b704be03348d387d70f7e03dc0a984b11ab5302e1a2834904a6302c6508c9717d6320c64385b7074a013c12f91a70f9e1f5c3e887930f561e5c1c4806d0bea0ffc05a91e298170d141a382d50692094c2428c0b17e22fe45fd825f019a071c3eb87bf01ee054c2588c1698170d141a382d50692094c9c083cd18160f8403d8cc119720e942588d9e997306d40278355068a0d1c16a8cb90f261e441c580cf019a131c2418d10998312c46604c2d868a0d241298c7118ae2f946198c2d074a013c1e5880907fe1f3c3c9884e99ef11bc41bc8370fad32e63d187cf00da02449a549fb93f60db2605cc911aa633dc6058cb91a1e0d540dc825f00f2013c0669219269530b66388c2d18ae310c62e8be5186630f41aa81bb019a013c03e880924331e743eb49fb884a065c3b6937f08421d6c0c2921913da12c42c349ed93da27ec5d1842d13e54e063b1818d094612c428c537f868e0d249bec5df00c208029bdc59f003208029bcc041097e0dba9bbc4d3072d4dd62038664870b17441c253738b8a0db29b8c6530c4512f625e836ca6df21dc31140c7889a031a673c0430b924732672c0f525221a6261cc2a716592fd661c8ce70eda065c3ad818517ea02fc672865d016e4db632989e4a6d728f41948b60a6b74d6c0e65369945e0cac51e4b938bda2e4a9b3c0f523b220229b2c3a50ba2013c1c5536380724d7a9b0c39d0ba249529afd23903994d760e7935b8d324d6643d87d4a6af1efc07a53558326061409653538b8e077a904c44d2411) (ReplayFast.packedGroup 6 0x1e8c3e7806d0122469a30bc5d10f261f346bd83bb07fe0f2c7db4613844219a41cb84c7106e3dec30986170f9e3edc4188871079920de110866901a620dc16a4617844219a430987cf0faa20c443d846b07ae0f8427b8fbf0c2e3f3234ac2d105c63e0a30bc69b0e2a3462309d1a704e6097c7c78f6f061a0b4a1c4c5990b2e16bc2ca83ef0712184c7b08f570c2e3d4c67a83e31ea9185e33483590ba20e944ae83e307ee3d547ad83cd079613dc1ff8d7b1032205c43d879b10be11ac30a84c70d2a2eb436a854509e9184e1f7822104ee469c3e787930c263f041f18fb90796101c1ff8d7b1f5d184e1108277234e1f443cb87cf036a0d64334861707c6184c334822104ee469c3ea887b113a1f3c41883ef1f123e8c7d88397098e11ac27b83f71f6615f4427c5530aaa0ce416946178cd2088413b91a70faa21ec3e788310f260fbc1e683cb09ee0ffc237846b000e131c1cb884f1f4a185c2be83f71f51185e27a86d50d310e262cb85af0c2e1f3c1c482210c090e261f78f571e9e0f8c7aa83cd0796101c27b83ff1ea630f42e883a5009e20cc40b83888c2f165c2ca83591062185c7b08f4f0cd206ec0698c3d08da13dc26383cd072e3d547a9807b009e1e4230bc8310b2e185c7be8c3d07c613dc1e68fb88c2f16bc2cb86168c2717441d287cd0c2617d230bc66904ee08848d387d510f620c41f7869b0d321c5438c86d50c2e3dd47bb857d09ea154c263887189ee11aa30bc83101a630f423683e309ee131c1e68fb31f6215f427a442b8b32165c6fc8de11bf6370433491eb0f9e1f543f0883110f622746f4842b1bca30f427b83cd07c637ba215c2d3060a0c343dc8de28117165c2d785950052004400780cf011619a421586171c1e370c438883910621f0443f8e0f0cd2478434d889f02961c54705855d0afa0fbc704487188de13dc1e683e31c0d185e33480cf06b206d44388ddd0c2e11b423784c709ee0e5c1e68dd11ba6174430084f90b26376443d87bd0d3647842adc7150ab5185e0da88390f3620c43ec887f1012213434d86990bce185c2c94871836a21c441c87c10fb24784049884c90e334740da8669019e0d64236846f098e13dc1cb83cd1cd239d42e884f91d1a0f5c1df8e7f0b2615f43de88710aa910ae06785af0b2a356c6a985970b5e16542154d7b8ba20e940278388885719a406782271af6220c2154d7b819e4d5a3dcc60304ca08ea215c6990daa2fd433480cf08da11bc26384f7072e0f3427a80f50f721e946bd842b201535ee44f83ef1af60e94802857d200d35ee8fc83e3200535962e993049ab7089c33480cf01ea1edc3dc87bd10621e943ea846d1012131c1cb842b1d75022e2d780290116356c6ef4d618ba20e942fb4d5b819e3b246a9c22126bd348e1d686510be9022e06785af0052022c8198e9504424d7c819408b8b32165c01480130022022c70891eb0f9e20c46918e31187a13dc1e68d4d87c639da691c0cf1c2247ac3eb87bf01ee054c74781511ca209dc0a58acf05a60f8c1f7808f066e39dc74089dd0aba112c1e5408b87de033c2cb85af005200441ac8d2320420f8c80b83cb19ea0ffc80685d1074a013c1c4895d103a1f04006808b01e1348e067802904ee088491c91a69a3f0b8c168484f874a213a68dc5af1a36347c8c890311e96033c0148d109a3f033c2cb8595005200440078d1f205e3a447a48bf50cd2033c0148011001e11b423784c709ee0e5c1e6914722ca013c03d8d229a3f19a406785970b2a347c8e08ddb1a9a348c5fa846f09ee0f341e08f2a9a9b033c0278f1f072e131c5fa846c9a4706d406783592689347e68e8669019e0f8c80983cd09ee11bc5facbf51071347613b886c9a373f447e98f5d1d5619a48f587d510f61a6c34c8d1b0e321b542638fcb09ea15f41f78fbc9a3719a48f587cf0faa20c443d846b0d3613dc38a871907de3f2c7de8d198afa154a688d23923d53416368932c99eb165c2ca8407072a33b600c83ca995f00f40e74c8983d20aec3f587de98bb31740e64c7d8a0649ba638c351111e1b7a62ec0c90f9d315e37792369887052c0774c3d81a619c42374c21819a03ba60ecac90652288a602c2ab03d12ffe3eb87bf01dd2ff637786b0911f201c4474bf58f8203d25f2c5970b4e1aaa4fdc4f908dd21c60a591e08ed3101c22a460584ee469a21ac3ad0ba2013c2fa806d086a0e22215c3a523f10afe2e88651074217d20eec06d24be17d20e5c5d10be9072633b9262832702dc035404783922fd49bf83470692011c6578c5d032609542158769040608ac68c8bfd1a3631c41a981dd0ba2013c68281bb03961e4c1c584c7057e17ec2cf85a70f9a080433586710036348c68f84af894a498a15fd37f1a362ff402787930716131c0dd8d1900620d4c1a3834910e2348c15f807500321e4410080d30b42347c25780cd19110afe68d879307120ffc3f081bb068a0d241298605079633b43e68d1d00fa490415f879090e34dfc68d8bfd009e1e4c1c581bb1a3200c41a9866b10e232243e68605098e06ec5fe937f1a36013c68c803106a60d1c1a480750032008410085a10f22034c68f84a724c5072e43581ca90e319ac0dd8353019a12641b4880b0f261f343c880750c0b0d141a482531a3633b41c4860507fe0f2c68e47e58c0a1f94920442b837e)) (q (ReplayFast.packedGroup 6 0x1ba4720821f0bee17cc1bf864f0f22219c03b817c800b003c00880130052002424584910096033c2cb85af0b2a001c7a68ec91e8e088413091a70f9e1f5c3e8879310621eac3cb84351e460e541cb83ff098e0c64002847109ee0f3479783d51e7215f42a9855508cb0cec1424005892216bc2458f470442469c3e787930fae1eac3e88797086a3c8c3e988770f7e2054067858f0b1a118c6918f3919ea15f479783c3000a03bc035814b016a157422c87150c92188a18cc45b092216bc2458f471d9208842cb8261234e1f3c3c987d70f561f443cb84351e4616541ca881508ca163c2c684630ce23bbc6918f3907fe165c67a8f2f078601f4772825106320c5c28e8ad288cb3d1c1108261234e1f3c3c987d70f561f443cb84351e460e5c26387bf1062033c23884f7079a3cbc1ea8f390afa310c2aa4435886a119479c4261819e095413082751dca3c2c1288305061a184c7774007801e004400980290012122c248804b000e40cc816859707c6405c1e583ff044e16bc30b8cf50afa40342e883a5009e35ec40e87930f5a21ac03685f5016a17e230bc3ef204110ae2be8450800f003c008801300520024248804b0b2e16bc2ca82210856001c8b483cb07fe185c8d387cf0fae1e4c3d58d7b2296101c8be83ad017201ca30bc0cf0052004412a827304be43bc8398251060a0c3484f86138ce23174161400784d201ec248848b231e08840da80cf0052003c1ac91a70f9e1f5c40a88310f221eac3d9804f22960e541cb84c7000e02dc039400787fe01ec1d6806522fa02542be814b0aaa13dc003858f078510ae0078011002600a40048491009608842d78277234e1f3c3eb87d30f2620c43df87ab0f661fac43b842a8bf3192422c44fb8c46193c32588668857124424585970b5e165421583cb07fe35ec05b8597079613ec061865f26d913ee0678cf5081610248a2857d09f64b3c22c44fb8cba1e1c621855c885713ec21583e322c513ee061865f016e0f8c8aa8653075a27d2215c465016e15f41f1912d072e131c32983e305760a1c215814b012a01e48358253049e0cd4142442b8aba155438a80070b1e188a025d19120623d2c74991eb0fae1eac10c80b70856012c1f19166809700a467a804b229110ae7a5919107de45ea0c9c0a7259d00260048fd11eba37dc75591eb0fae1eac10c8eab07c63ed41f78fbd19ea3eac02781928097013c035400986b200246fc8de11bf637040da8669091237d48f587cf0fa21e5c10d804b07c610ac6f7404b8b2e0f8c6f783cd0796142c025442b8b5e19446f88cf51bda1744643404b97de2fac2d783ef1be233d42058ded0ba217cc36d8de7009304ac092819a801316642cb85af0b2a0024024804b08563d847dc822104ee0f2c8d383ff0f9e1e4c6bd8faf080e0fbc7e0442b8b2e16bc2ca842b1eaa0f2c11383ff07de3d5c67a8f53074a013c6bd8c83103910ae1108277234e1f3c3eb87d30fa21eac43b8797085613ec1f78fb089f712247d988310f2615f42328fa3072a0e5c206840f098e136c26c80b70ca613ea003c4f708e2001c03544fd8aa604fc2ae44fb9f66324464a845b09f61dbc3b884fd0c461c542f1c5530aba143609f851c89fb324464a8c930cd2162c2fe85ff0be61b6c27e44fb9f66324464a8c930cd21bd427d86230b1617f42f986db0db213f636b8f8110ce04ac3ff806b0336001c097850108e113ee6488c950e2a1c6c2a9855d1f1214340b1819a88cb0e940278d7b00da0ffc05a934c8857088413b91a70fa21e5c3ea887b0fae1ecc3e788310f26122433483cd079613dc1ff8d7b0856001400383ef08e2131c1cb8fa91f4a15f427a86d508ca15740a58095016a019422c86490bf1119636a87150d2d10ae1108277234e1f5c3d5819280973f547af8fb70cd2088416a83cd07961f3c3eb84f707fe1e4c41887ab1af63eb41cb8407098e3efc23883ad0172001c036404986b201ec1f18fd51ebe19a40da82d50f9e20c4024858b00963dec0698791009e3eb41cb84c7077e11c2025cfd51ebe0b543e887970faa21ec3e791cb09123f3411086690096359416b82d080973f541108ca719463da4215804b1ac217dc2f98fad075a19241ca83971f7e136c207857d0aa611642ae81ab1709012e0258f6888573f5438a869700971b6c34a404985aa1f5443d87d70f661f3c40a80c909123f340da8669194a01ec1ac87cd0b9e17342e885d31f5a0e541ff83c309ee119427e84fb07ae1e447df804b009215f42a985550e2a052c2158f7b109e3e3c1398697012a068c3bf920a88570b0434b86db0db21fdc16f40098b2e16bc2ca8ead1d2e3abc11082d509121f3c3eb87d50fa63aa43d5887b10ee00246168ea0801309ac418866904420e541cb84c700123a8c1e6840709ee3a9423883ad0713001c037400987fe20c440a8669036a0d6430087cd07aa3a941c484f70786002423843898afa154c38a86230bc61a5a045c5990b2e16bc2ca80290026004400783591a36022c21583891d5a3a5c75781b50cd20b543e787d50f2620c443d889d1d3a184c75186010f9a17447508397098e20dc2358e9b09ee13e4754884f07aa15f47524613879a0f2c27b83ff08d635ec26383971d410b5611082d4871316642cb85af0b2a0d641c48fd51ebe19a40da82210c263eb41d2804f0c2e) (ReplayFast.packedGroup 6 0x11a46538075199a213c6cd87511a0213e4338856b0ade0f1c2fd85970fee352c01b823b10160da41f9848d1b5236fc2ab87fe847706e411d825526291fde25c862e8f730a2464446718ada15bc2e985d1195108ee1ac87e10f9a08ec3388669060a34546218dbe89f3184c6b483a51849130e30187e10f9a1ee43388669060a34246218d5080eb11a43b587590ad215bc32e8075194e0fbc2288c9880eb1dac3ac865d0c9613e403a862f070236a41f98d4a87030fd41fb8d3e80eb1d440e282811a3a1f3c1348035036a15b42b5856f109e0f241e38075003217ec2cf92250986194c5848b1115f6244c1fb8d930702357a261c7d90b6e06d46d48d9b1ad20fcc1ac85d11a961f2c26186691b7d13e63b587590cba192c25a8d1d0fa621dc3eb87b304d200d42db85690ad615bc1e485550aa60f1c03a814b0e2a17ec04a80b50176115c9b88d8a88d311a462e84b51a3235fc69187610eb21fdc39c84f919b1348e2b4856b1a35346625a83e31a322fba68ec0350b6e09a410d91a6941715b42b58a0a9a3705942aa4d198aae130427c83f51a6133ae2e9804d042a07a2505c9ff141611745024cd987ba352a65cc5b723e532a66b4928d19d1155e0b285690ad613042ab4c1187560e9c60844af895a12ba64ac5d30ba2320e654928d196d317664a83e3194d11a62348c5c98eb15b42b785f897d7128c5f54469990631d425c8bee870311a41c08790995f15b42b785d30ba2328e66c928d1a5532862b6856f19d64a346b64c91816a192422b4bef8eb21d9c5f74c8799c64a346af4c8398ba0dcc63acc7519060f7469f4c8387c231d66ba83f31a61317664f83e11929310e33c8c3d81b20b4a616c5c3195d13e62b48187031e15ac1b984f88bff19a42ff91e098571dac3ac8c278ad215bc32e84508f331e6c3cc4c05a4f61b8235cc69b02961a52325c6b91af2192c6da44a7894e12ba5f7c1290de649fa5f6c4a30ad615b45f5c47d24da2eb62cc8cb8970b12dc1b9895da4e22276377927e911b004c23e487189620db242dc5a105a1213e2b6856b0ade0f241e380210b4e120a35cc6b918e920de06c832306811ffe14181e08fef15a42b585528ea315ac2b780870c1e0f3a2abc7350aad1b5e33c82d28d7336d41fa8d450d7212c431746b987ee368a34bc4b70c5d1a5638a85588c9f010c8e7464b87c631d2317c56b0ade0f241e380110b2e473230bc30d067d11c62b6856b08e1184e2b6856b0ade0e441c9859f00320f3a2ffd2910d35078601f81e085bf223444381e310b21fc416f817382e615ea2fcc3930722003c2ca91c68bef0a240f4458f8ada15ac06580cf019a31a46238683090512be2b6856b095d15de2428499091e320463484fb8cee49b227cc1670aa912be06d847c88e30d8491044358bea3014036438398b64a3461d436b8e22051c1904319837e06f4116430980c24b1215fc5610a661a442bb927b0dbd09863c391f684bf0bec17741e5819a19ac07a92290585034606f84ae8183089c650405782fe0302025c043008200a40088077090a098433480570096378406784b11c16054c0f28e07079a13dc068846e83cb010c0208de10962382c0a980cf0cd2121401481e501a320e43e080f0809700a4130807701a20044436827704be09dc025425f89623a320a6c05503d1034606882610b82015c3348077090a0104014801104d2073c3e7883108de13dc1e68def09f20532068c041019e01dc6fc804109620fdc6fa405784c201dc020805701a2033c6f783e1029b12c46fa40d180ee098402b8669090a010c0208029001e03446f08def036a170403d814d0f9e097a0a6c59f0bf60d6441887cd0f2211b426383830299097e8f58df881a301dc130805700860344130826910d90796242804308de13e415f40d19c0e0f8415f409d84ee213202bc04300ae383c021831880af027415e80290082121430785fb0cd20d640da85c100ae097c06780d10f9e1f545f68df91bc61f843e6887b04ee227442d823b0d361a6431786fb0ee61ae443487fb06110276020836b00ae034c0678de480af12142e0800f005219a4307825f0faa21ec34c869b0ee606d42fd83590f9e1f34418859f08de11b42b184c70df20e5c21a83f700ae12c471140578d7e06d403c885b0f2218bc085809d03ca0e0c02b8750886b389c734807907061e4212fd1eb039e097c713436b8086383c18cc3f7057f12c47054261805201046fd80cf0086384403b84851d2a05f40a984b11d1d05f68ed91ea829b0e5c6f64077800e0db2029c15123c101463828514809706d42488669019e054c8f087b70f7a20c43ea846f109a13dc27c825f1cea389c004c60f0799001e02180410052004c008800f06c6116c2ca85af0b2e17141b5808b00121244067804b000a3a5491791ff1852377c13b91eb0f9e1f5c3e987930f7e21dc003858f0b1a19b422f866f07de3a042be83e31cee0f2c20383ff1cd60e34029805101de052c0a7814d0aba05f438a84fa800f47ac3e887970f9e20c406780071d020f5473b83cd079613dc23884c7072e39ac98f82bf0406082c0fe8e1c800f47ac3e887970fae1efc3e78831036a309c6158c29019e0d642be83e31cee0f341e58509080e102427b8e6b08e2174426584c9098e1f3427a85fd0bfe1b54077814b029e05342ae87850ede)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc49974605806a18122f3c48b0bcd09861a28260813b06d404e40538066014a62dc0ad2335313e04f931a988f04dc97a45298a5249d25f5c1bd252909961328bea921f046c4874c41805e32e212fc11304bd040e19b810298770684957488b86a6222a3f6c1b90fd921360da884c98571e0c8c94c1781d2079a604c0a724112ff62b591b897f30cfc5fbc343027a0c8a5f7c015002e49f210bd335042e08947064beb80f2180c11c4bdf8a060f325eec63f04952eb601f8b5182ca04125a7c0d502092d1e2bc92cd08092d0e3c0861924564baa599c13f0a312c4658883ad07423992588d13b07463a12505c05f072511e60c4818102d1046600d811908f127ee30383ce92bb175c1ca491380b6066a487c1f305dd2276111933490eb06ac051819a90e7243c439889d074a21d2439c90f10e6395c1d08e5c921f244c44e890f10e9244e4398e52921f22741d690f290eb21d4885489d875222720f4c5d303d122761d5839f226521d61d683a321ed21ce4398e7d073a398a439c3a70736399a432c68105a5213e2b780a703351fde30780870a9a0f323b0c63d0b591c76042850b07991c663ab875f0e6d19c68dd812c8c271df499442c18cd60b022f3c0cf13f5155e192816689f716d486d44f99856337c61d83ef19d1129e2cc81de89070fd42bb44698b8e2ff21c1c81b0fad03c623484a701e216d438e80430b5e473407885b3194216d42ab40f189f6179c251876109620d6c1c18ca10ce2121427c8469094e079c01680e9247e03c4115927081e3120c66d8ce301e2184c3db8cdd106227ea1c1c5e7096e13ea078c48301e2054c1c145e78e3a0d4c27d84850bcd13ee23484a703ce1c6467384fb0e391c6623484a719ce1c741a985e789f2222c406879707560b6406087f6894f15b42b78c8288d3179c38c8ca1094e1d8427c802f044216dc5f78469090612449af45e789f200bc2db85e7090a129c3b0871919420d6427c802f0fae1efc408888b0e3a12e42f484688fef15b42b78ca88e331c6407487f7090a25723fbc4f90442120c01793668aaf12dc38e44a7894e08ec65044a78ada15ac1b092210aae129c3fb8485093211f49368bad0e391fde27c8221005e305a253c4a708d11c762b6856f19451b6606c81048907033c06684830ec21a0c2ab469997fe073a241c56d0ad6032c06784830ec119c62b6856b0cd219ac3b092210aad173e2f886988b13006c16845578ada15bc3fb42d98ba2174c33884f9071617442e986d91942173c65785890ada15ac016855705b2179c3eb87bf0bd22fac3b045e9819e124407a45578ba6174433885cf195e172c2ab85e919b51b662e78caf0ce212dc44e45e9845648fa2f3c2210399173e2e885d30e3a173c24284fb8932123c65084fb0ec1173e38e85d10ba616242b6856f0bd2173c9468f6b19aa11c495187608b9f1c7401d85890ce217442e985cf19421bbc2f4836910261f6440580c90b1a172c66d86d91ed6343433c82d10266006c2f381ff039a08ac16c46d985ae0b8c68680cd058117a62e885d30bd1173e2e885d30b9e17a61d584f88b9f1c7401d85e905b217442e986710b9e17342c4858d0b9615b42b792930db2179c427839119b5213e01d8369101e21ec34d82f30ada157c2b7928d0456213c43287f51ed6343416d82e314f9213e115856b0df22a222f4c5890b1a17a494983690bce4b2a2f4c5890b1a17942f4935a8fff4d640e647f79a1a4a3466a46718ce21c723b0c56d0ade33849468d588e3b174c2e8871980ea0e0a338c0e924e1155e2b6856f072113e62b6856f18124a345fb43838ada15bc1c144c3a3961e8a257c03d19690e2e094846885b315b42b78c9483cf079c03a8c310252192c0ca87590ece312c1c582ef18760b643798cf919010b662578c690ada15ac26090b9188e0b645a88b4f08ba2d321c5c56f0ada4a3462d8c4b18f6192c3b587590cba194c2e885b1095e31a41ac8199030e2fa405f804f074a03044358793071613e426184b51882282c3a8834b055e3184627860104f6243c3e644f9895e31a42b586691902119c22f84c1178d130e0dc85b11a1d079e03a864b0ec21d642b6818f0ade11a426187150e6e1cf495481e104f6080c12a925b188231ec62186030b62194c623862310e621d48e587970252312c0f38c3b251a316c5f485d1074a03020f3c5d305120b640f344c388d201d426184f90c961dac0cc87590ad215ac6378c7b0e321c746408c4f0b8e078413d8d0b052e310432e8c3b0512194c5a18525168d13e6325876b033206543ac876709f20bbc6378c7b189630ec38c871d1902313c0f090b904f6311c14b8c410cba0b641448653166513e627c92a52552080c2e3856f0ada4a3401f864b0daa12ec8e68c7b18aa2fa462d85b117f113e66408c6f0e3231ea261c0750c961dac3ac865d09f2130c63744f98ad613e45ee44c3898613e63298c7a898715a42918bde88d301d4618423b894a13ea03ac46900ea08ec27c85570962130a2abc62f098513e603a823b07ee327a261c3f519190e0625584fa8477192c03a84690fee08ec25785b10ea215a42b5856f07ea33cc6578d3b037201e41328603096a0d6426183ef0f5e21cc69b85530aaa300c38a814b0056188c648809484771fdc1c0407588d2192c65380750b6a1fdc6a540758c96) (ReplayFast.packedGroup 6 0x2cca0a2c7570ebe3672075cd370c7218ec0a2868b055a03ac3388d370c760ef4345cd370c760de4075868b0ce304cc3ab87650ce11a2e69b80eb0d1618e40d387830ae218ec3128a6314d6027c3718b470a3e3fdc7318a6c8dc713b46b6468b8c761d5c3b28ac514ba19c618086f30b8e08d21ddc377168d0b7e3bb92ba81d734dc31c863b01d605160a2829d166905162b88aea81d703ac15680eb1a6e18ec3b6875f0eae0a741dd81af0d1605145988671100a464c1928b1d05be1ce2338c75f0eae1d9417982f7046a2c742e3873922ce1cda0a2c77d034e15ec4298881035e1b542ce859b0662403429b862105e60bdc9748727046a08cc58e8b29202e07540f98113028a03f4338468b9a6e18ec07583bd853a29ba1ddc0eb053a0abc69b837b8c7627321bcc2a3156503b609f816881d71df469b86390c7616bc3af86250eca069c5658ab3159a23fc47d857b10aa2144429883d1112209c440931925de41ac1db83bb077a0dd41bc837b06ee2b4408a84e109ce116c56786e30a620d9456d849b093a3ed43458a230f9603ac076800c8dc71df4348853309360e7437186dd06961d24390516782262d5c09680d922cd0b7e35e877d0d0e171c36f82df045d466e17d8234a3271d7c3ab876502260bec5ab8235025a171c06c87390e6e459e25a8baca267093c03f92ce966b15c421b8b349f5b18e47d650ef855e273a86fc4e7150d42ee19c8738a0e701fc1274829988e20a4627506b959a40f66278ad2966b2ce42148b34a063027c0acc10d02b1405e80b8132a03b1a4454250178d222c92806c331100905661bb86c102b1402e156829d14e1400e32f8d3694d729ac1518ac49fcb0a8c5604a619fca29827fcc21b040a38627fbc53714cd2bae5758437084e2be27facd95045d2bae577842915d53f961518ab69fc72acc1518a5e9fc3089c10682191fb93ef62e485c7224537868db8de084cf099c64f4fb58a9a4b227d8c2a715810c2e3a1830a9f5b114c32f4fa58efa15ea68bc021003602ca4d2cd17134a0ab415189b4934b345c4d2829d134d345e15a82af1a2d047e08f82f09f071474250855c9f030434267422d83da08b2219c433138d3df66ea8f3507563c420acc15908093dee29d83331a4533a617b8ce89cfb39f4113821b1c111e9603687958f4a1e5273ed01d043239f27b7c783256a30aa7b5c3770d7613426a2c7810af53446180823499b736ac6888cda94d329a46f88d4505462b0a7aec3ab074a3fda6c5cd8b03353d5621788049ea717446474f21809e34640e54e779cee39fa784d0bb1dfa3bcc1ed8ef49e033a4473983e31bb519c62ce859b0ce13b962ea838c8283051c0a084809dc312c48e884a31f96033c8bf4edd89624502764c02f18820e9402791fc9d73047c1774dc79b8e3b741d28ee09d6f00bc01a8ddc9d6739fc8bc83a522693a867a48ddd074a3c82735c4430efa39aa74dce91223e0e7c8a34e97a6de1f4a73bd10d073e44d2735c1a50af646fc05e414d8baa0532733d1651e920f7488f4e658afa4934448916522060fc48af4e638d461c620d9c0bf0366030a534cdf11a8a29a2729c26b04d23c22671cda319c629a415a89c69ca30e5405682929abf37bc030864512b934de6af8d371b6b0ac46da4dab856236aa720c05d03fd38c67188e3d041e384a718c227041a40e2711d02f1c1e0eac7ff4de5a19238fc1d590ae9bc337846f24e1d89620dba6d8c2b11b61328e6518ffe9c2309c475c4da38562368a703c2b11c0d37c61588df09bc70ac46f14e07853a2cea6ffc147064537c6156829d14f137be03081fc9bcf37f41078e0c9bc70ab454f4d8d9bc6363412e8fe3074a3f826f2cfe504b63b1a3edc5d319d61f6c2fa4de39c1e09746ff4de184e209747594d8b8316362c1494dbb9cd63a4c1ce8e609b6f017c26d83969b6b0abc4f24db1855e27d26d5c2af053a274a6d1c2af055a26c26cfc653221906ce0d984509b3b15f439b4d95881a01841ca4d8da05e35a47074d6d94c635b45304821904215ea6c5c313010618fa6bcc31304a135b61bb8a649ad30e948054d658efa30126afcad71a6e343a6add0ad07ea3bea6accd0f05524b9c5594d5386ee13426a2c2a9056e2972402c1a7100934de0d78cf399e634c60c880be9a570e941d590f89a4740f49038c2a900b1e0c4028c2a9a33497c0364d158c8a115a688c2a9057226d2687c2b9136d34361139246980b30142bd4d0b83da097a680c4090cc933ce2cb85950eda32d405f884f014a191a3efc7b10fbd33a635e86e0886710cc57d4ce385720adc4d24ce1a4f615ea66fc0a519293376052829299b7271c66cc2a71585335678083db1dfd32e665c8ff907c63ae265cc3f507b63af2654cca921b132d60bf818b017d32be891916907ba3d32564cadb06562b22654cf0907ba437a653c0310756013467584c300d9328e80a83dd1d8d32860d58166858719ac06682c2993f327c137826d1d8d327e75b82711fe9326601f81d8992b06ac05f42c1819a0b02405c0b70ca6271a21ac04d1016204c40691cb0f5a1e5c21a4c918106093a646c13901cd17fe24885fe82fb00d40be423b806a3442068c23b01a11f961ab87e48ff34d3c3fc4c898c864d22453c5ab114d0afe3b982be818316c40604c838a4a4caa3a2c4310e890b9e02e82e698bb)) (q (ReplayFast.packedGroup 6 0x241e053845084b32e241548b2a82e708d411782fb112d047608680c3259e029c2778450821b030c21292cf014e02840518191012e32d40d780eb0ebe189431b8635089e25741e5810d050a0a0c0de81d103a6094c8e3811d063e13d448b851d04b220ac48380fd02e604ca483c1670ab21312415c679247909663af8757208a12cc39e410d8c6a4b3c05380a10186028c4ae844f0c6e10940c88097196a06bc075876d0c4a1d940868319046a04b411981d104f6074c10091a1023a229c44a85ad24b605cc4b3892d1322260c4b989970eee069c15f4173927a1df449c86bb126a24cc1bb84051056209c421885102e6354a086d2cf0146029c4ae80c3089e18dc21280a10322025c65a81af01d60bcc17d8201045e06f40e881d3023a13d4192810c823b1d9408e410d8c4a139c4028b6d16fa2d4c0ac8b6481d7096407589070c76368c08649158eda1dac14782911b1510ce3b6876b086641cc8f44909801e0044059405b80b60e52483c259134a03ae9738259035e043407580bf0142076c6f08609049d095e6c6825704d641c483483a51c4d1a2e041819a84b3043412c8db525ce1a2a44bd26b04011a2e08682b1053a0964596437b8bb208ca12cc10d04b20abc14e837a84b34b5431d810d0d1603ac31d863522660434061842513860bcc44b8259100a2caa44bc29d02191c5e16982f08dc73784086411d89c20d8431c876d0ed61d9493e811d0232270202bc1ab00ae05a2338c539242d10ce304824c85d715c422842dda0ba3b62086c10d157e0c0416e80eb13863482164c5d71b290afe2178377112e15ea086ca6305ba03ac31282bf021a2b1458c863915fa139c58586e314d62bcc1648ae709de11d458a42c9835e0baa086c2bf09de03ac15f843309ce19c416e82c9035e18e431282eb021a2b045718af9160e2bbc04f80c3084a0562086c6390c4a1df448a81a7021a030c212857b10a2209c38b82f715be2ad404f92b08e2f1aec3be86250ac2069c2bd885110c6215444488430ebe1d5c40286df12320c94343871725ba1ce457f410d8c7224244838add24fa2bac08649158efa158431c875f0eae189457a8aed15c2069c21786bd05ee15ec402885510a20c9444488630dbe1a1c38b89b4912f4b34977467185ba19c415f84e705ba225c4d28a6101861aec48a82f914bd24560d3877d084a30142f88a5e912f29941518abc88670afc53182dd01d62b0c5898a6919b2271c0d78af105d62b9421984e7161110ce48a89110c4a11d457d86410c7a029c2d68433253111d604f842f02b10bae08982fb14b90afe16482bf25aa2882164c2dd1a410afe0998ad514422b3c31b863505ba03ac1758d2111fa2acc48089bd034e0a8c52f82c9158e1af423a82f7057e2b6a23acac701d618d431b89bd05ba2acc3be8639156e14c42b9810d10a22b44413847520d50b260d4876d0ed61d9408982fb05da499c48782c901fe225c4e042eb8efa288456782dd01d62afc6908a230a6a49e442a888905d60bcc4e1ca6d04690bae511877d0ebe1d5c7bd8d2315b60c941758ac70d7a270c36f4abf85ba3f8a510ca6315ad223e0cf8333245a223c5104abb8b42169c32348498ace311c37f8848957308dc191447588ea2ff2175cc1d064a18dc31a875f157226f208dc2ed05d6046c0fe4ab9858e0c74648831e956f18e45754a6da62a4b7a533c11509e9298e16e899a94bb04b498a8234939316a43234869837e070c1754849909221a24e0d3410335266e1548ab28ec319043b04433884a043216ed2e705b904360d3810c85bb191431d89c101d6244448a864305ba1d944cd8d0b15ca139c58484f1163210cc2778b128867271c0d18433021b1e0c17b857b021a21524cdc63b1382271c4e4899a94431dcc34886de9393270416e86450c762bec04d86250eca342c2758ae515e22c24218815893370b744e089c90c761914589843315f6271c04d86250eca342c2768ae513362bc24e4c6450c762c4c21989c716062c640d2877d0af62174403885511121d7c3ab87651a162b9417b8c2b0d7a0afc36f83251636270e343873893834b9c68749bf8a7e1dec348861906661c9c97e8350821b22240868687265126f648088fd0b5926e60f78062936b1ce458649198ebe1d5c40286df064a1a1c38b873915d1245e0e183610d0616b2486c917123216b2485c90b121a16b216ec63b25ce338a086c6c1021a1d7c3b288430fea0b7227fc6ff026e13fa4cdc159161123fe804839f1ff923ee218809b02b122760e081bf19b90b7626782dd08b60af43424217913a085a1dec29d21dd03ae0758425200503ae69b863b11f603ac1de829d0cbe113c59548fb9a6e18ec1de868b853a0abc4e643bd81d60ef469b865f089e2b52338cfe514cd0ef669b865f077a17242e38d370c7603ac338868b134a18e42ca84eb09de15f41c888fb0e3226f44e089bf13960ddc1b2853d21e91b8e4e482a715890ef62ca8d370c7218ec0758671134a1a2c32f8ff50ebe18943b284eb09de15f437188fb136a26f44e089bf013e0ddc0ac836521ea26e4293853f05f62d5c4e183bd133523ee69b86390c761d7c3128765054e2ae455e8abb01360ddc0ac836521ea2ad4293853f05f62d5c55f83bd14411b8e1b78235045e003c17d82008d172adc15389ba8ce33ec44e243bd88fe) (ReplayFast.packedGroup 6 0x1b1638383228d871b1436185ac9a1f18ec98b4a7985fe2292039c6c91a1501c622486390f1e198a000c073000201c24d3c9a714f20a9c4d84a2b8722229c4fdc5db0edd271e2cb85a713f50a2e14589c693eb28ac4fa49a785720aa44d34cc997fa1c14664873699e70c2414c8645114d338607f80fb06924a2c0cd813b25ed27ee38189fa99bb17b45464cd98b2a4732653c11302592ffe01c8bff0399324688c848b22252bc66878ad6937736c44dd82b915e130e62f686e0985b168402d4c2b80820dba5dfc60b078d2ee62a8873e97331d7c3a9865c838f044c17840f98f16198a079c0b704d2071c035400381f2000c07941dd809e194c2d882270ba20e940ee4a0f941e0aa450d4b0b89fa32842ae42e781ba0b9a420c52110811b2e2e18b0a82331b2c08c46058b7a18125cac6d11d712d262ef8dee968f0ce498e4005890a0012549c8a505eb2a4c17c82f4968b17646af42f585ea2e524aec40d12b92d069078b37966e0f9c1f783d51e1d2cfe59f8b4107ce0fbc7794b419dee0fd48544b3fa17e42bc1f48efc9677181c1e34b37966e0f5c1f49104966f3c5c1e88f2c953f2a7c15b82a31675082e1058b36967b0f647924b37a30e123c7e9420b891a126459b820b1f892cde24684991eb12c9e15182b716812c46588916d225e0e9473c4b1b964e2c6c1108209209d2a862ec81fa95272a8417b8a92960f2c1c829902f04123a42583cb071c1e082c70d4b0784422c1a59acdcb07563bca599cdd1073a376a597c3ab073e4522593ce171c16082c7454b239d8a08247694b219b8a082c6ed4b1d9d8a08547584b1ba05208547ed4b19a0463d6c248902c962b3f847fc8de6962729d41548aa6838f47ec0e34b0d985a170c01e8b2e960f3f7c10a902e8427033c24790da842316dc8c842078422081c7068dfd04263802103cb07043e081c70c4b07960e38f2108cb0d0452084410e8fdc961b2c347eb82151fe12c36110820920712c2e2dd85b5205d2c262db85bd0b86447a583c20b1c252c0e10a8ca695ff19ac34d4afd8cd21a6a57dcafb056e0a8c4954afb91e20aa446b4a9f94e20aa454f4a8f951e13d257cd0a91c720eac85e4af395e6393472183a71c912bce57983ad07564342579d0d707524382575c02f23fa0732534c68314d12b96966931894cf299c0964adf8eda1dac4edc0df08f926fe7e1848d1f3524661cf8f1e921f1aec2664321847a04f419a832084ff08f419b827e91f711447714897854e2c8218bc1d104690c3e2588ce6812f03ac3af87650e762b7c31a863915d606c404b891911f60bec0898b57121e20848f389bf05060a0444b8021025a459c27791a5020a2ccc1e380e2812f2bac0d88adf0c72025c075876d0ed61d9447d82fb02262d5c4878ae5004602cc0cd8317061e0a0a47dcadf15d613ac31c89db0c4a0a9c47d49db95d62b7c04b89db15df109432f49db89d618e431289db13aa27344ef903113b126fe2cd873b0b32074c4df828095cf0cec9084ae5858e1cec5728ae724f92bb63be8ce10c252bae04b8fad15bd2ba63038409078d2b7e5158ade8ce310fc3384ae783a60a02410c76d0ed61824129882100fe066a572c2c70e760c344df8ae183a20a1256fc09713e919c60d2867091231a44299887881c74934071889107ee0fcc8824add885222ea338c08f0ce109f60e081bd04f92b468f38d0480ab01540f54ac587824862391c6190e452b0e46182a712512b061538b2a9093149c4244abf8cb219548c84abda21e15f488e4ab7a2fa15f48c74ab5834a3e92536c1a70af529ae440871e936b1db43b589b5253e0802534c0e5090129962a2873691f72c845918b2711f62c72531c13305ee2752530c0551dc92976153892093eb27d44e64a2b857230e24fac2a913c90a2e15c828a938f27d415489ce912f1d9444b82ed138e49f2145c2a7167505ce0b98429086e256a04fc09f0515289e6ad90c89043020c4cb43b390420eca510c77f06a127ee3588736939318648c749c7804a0b4a4e1c3dd1f3d270630c923a937f2de448b8996937b029c20e49b580ba191a4cbc60904a5246600881d125a5245e01082d2914f175c1c84117830234c200ec01d0032003c0f9811700c5225e48788a6906f0a04142833504a51cee0e081bd0501067e141831f04a5043606c810d268105ce4b7842712c505663548718821b16ac1684097835e03ac3b292cf0322028c05080a7021a05cc0de81d1106e009c04b82fb16ae0b1444a812c823b28e41948b5c812f4b3c05180c3021a06bc679817302b232d432382330252059c17980eb03a2029c55d80a1012e047435891cd0e761144275813305d618940cf48378b46272239dc75f0eae10ac39d41738eda1d7c3b5875702e5191e3b6875f0ed61d5c44b4159823a06bc0868cf3259e029c05080a3032232d406180eb0ebe06f40e8827b122e05641bd812d0c8e16a401392f7106d056696780a701d609ec0e880a1012e0bcc17d812902b10bae30383ca82b30c9421281af0ebe18948e682eb04b213ac2be816906820c8c23f851913f6067c0ac82a9168a2cfc5a492b3145505665dc8bbf17b205645cc419f884a265c1548919144e2cdc59e819f137d265e5b38b6f16fe05645aa49198bda399248bc11d259e029c0868abb035e33cc35880c30ebe1d5c39b857d259e))) (q (q (ReplayFast.packedGroup 6 0x31bc0cc8569030e15bc05f85431aea0f5c2298d868abf15b42b7804d009e321a2a1cda907ea1a5c69f44e98756192a26ec5c10ffe2bf2239c26b1b51111e06780cd1a2611c46c94419819e1244334846e882f16dc1108c41262235821cdcb490162177a0bbc6a70d3e16b200ac5650ac6159c00a8177073613ac5dd439b8b9e05dc00a84470ace15942a19373073613a420c8ba0873705dc2a285431c0505de00a8177073612dc223439ba6e6111a0bbc5670ac210645d14015888e005425b84b31bcd005622380150dd6137423981770abe10942e7872f09fa1aac771850309ea1d5c3aa839b082d13760bb8015088e1e343c4857f1bce12dc2e286aa88e711cc2b18561170511ce00a85630aca1e3c275888e82ef005426e87890f1a111c343867908e605dc27186ae82ef1d543a7856302ee1d1c2b28bd317a2167463885650ac60bcc17b8b57172d16762b18565064a0ccc1958a5123462e7226ec56108e6158c21280150eaa1d5c22386770aca2f3420b8bb50b4e1d6c2af843b1412029c41183cd010a06bc60f4473888e11cc26e93731bcd137627785650ac2139c5be4473888e12cc00a84470e5e15942b0847309ba196c3c586ae89bb15fc00a4473802a111c33b87570ea61d542af8425082e3b4c411850b07371cbc3ad857f0736157220bceb108410e6e0d48c1e802b158426e839b088e0054259842523ae17221c7c4b31789005626e80150ac60e6c2b08bc509ce230200ac8c1084a005473184d31cc9005646084dd002a062c20b838f0eba135428c4015878a230422384251eba11cc3ae875f0cea25dc00a859d238e2f824bbc35f088e16b42e28be088e7157c22388c1174e10947ae83c506be11cc2d685c51bcd11ce26e839b0ac211cc4bb4ba78cee14640c4818d1bde19ca239c8c10abe10942398519031206346f7876f09b21082460c4dd0ac215945d988c117a9137622384dd096613ac1cd8565174e2ece21291d689bb1094971439b884a2ecc97184dd17660e6c2b18565084a15148eb888f979e10e45d7482f85ee223a26ec4dd0daa3bda32dc65b17a9173e41785ce979315749a14bb7828e1c4418f44dd89ba2ece1cd85650ac22df2460c5650ac2196e21c8bb08b0f36642478d4889bb0e6c2b2842509ba13cc21c91d717b113762b284f317650e6e2b08563073613ac5da839b17c613ac2b18561180d10666b18bc91a850e6e5f18183090a111c212839b09d2161c2a286ae873710645f1838f09ba029c24284470ac210949b9839b0cb627cc2208bb689bb1d7426e8ed2871f029c0cb81910abe10943b788c106ba0e3c20a85611c323b8c38448c189c2143c20d44198eca2f8c0c8841909c2111c33b8361082e029c27586390ac23b8c4604d63874e0eb46004be3888e12149b98ed909d637f42b0811517c618e47968def176e140c7024be39bfa3b64212842109b22f867098d6317c20f9c5f14e1387ca384a6b1c55f0ede14246b14ef7890a380e35784469bfb10946fe882309d618e42b185611c0537f624284470ac615849b98dfd09a60e6c77b4dfd89d637f27aec641071e1082796c41307370e6c1d383a11a5137f62b18561176a15842b18425022a37bc32d8dfc9def13ac5da4ee58b320db2702cee51c0a3522772c3e70ca2350a771c4470b8a3b6676c8d7d07a2352276cc3d507ce34ba769c18b082a1472603c0a7180d3ae620d841d0eca3ac60c884e0931b062c28e49618e0a1472460c76112c22304222898c9ccb106c20e875f24a1398e28a85170ebe480a71cc1472429389e2738bc49c33258421d88c08e131c2438685ac9c1b18e44114e0189ce0db26b1ce0d1a790e6e6b1839b1a852f0e2df8e00974f2e9c21c8bc29c072ed46fec43917b537be3b2841309c1307e26d841503352f261d48c1e8b932f2421c8baa888f17241f384471bdd301e21d8a08888f111c2e4882f87d60fbc63645c98b92173e6d383ed18f117262e48447888e21c22e4ce031a91111e4178dfd088e17246d983ad184517262e485990b9e365c00383eb1c3a36822e7c4a306de004c60f92630746134c6b145c9875a0e842ca85c90b9e128c1f78c668b9f0dbc0078c0726ee304a2e4c5c90b5e001c1b78e191c3a1214334846b107220c43ec887f07d6173c70fc4b91939173e01c85ce9c3338741f58cc2888f37f470c85c9088e332c1f78c34888f16642238e1f06de004c0038be718ce498c16a87cf0f260e142698c589c3f31e41f584b118d9386e20a805a9c3331cc1f78db2888f159c2b086591a3a02ec2234e17843e07326f3cde71a7a384e1f58d489c1b0f9c6d34e0587ca369a63ec4ad18f938062468e009c070fa463c4e0186d2493c235c5630aca19a423545cf8b9e20226fecde71a9237be1f78c529bcf0fa41f38c78905f36f41f78c7e870b159c2b28384888f111c41787d29ba320743c987d910d6310430d81ca9b63010c2e491c49b471e042bc46238e3616e43114d9d834e3dba6cac69d0d461d82004c0870011177e03085de9b1b1b1c3794d8ba33208026b6d1d102d1357e82f9063074a387a47fcd5f1eba23fa2efc5df0729357e7068e03073a38123e2c31525d90b8609882e10f8a06725b1cb6b1a6e2d8a6adc5c126b9354e4a589371a6f1a44099467b8cfe19ec3b740a981520a5a339c6750ce61dba698c5c70d65) (ReplayFast.packedGroup 6 0x26526fec77b0efa263a6f7c35f06c24ab428a818b0ebe0a5a028c35f06c20142467c43f085a25ba466c8cd0a5e14ec4c348cd919e14944664de786b60d7c2298b409b5f19146d74dd186ee1d1496e4daf86ba0d7c05884229b5336a415a82a3116136a645682a711ad367e8bf848f1f95364e1ae835f0c72108a6c3c5310a4e261a6bac6390835358e3ae8a8e9ac313ac4b54d47827e4ab24c5c53d0a4e262a6a0d1191cb60e9487a4c83834e0cac6414d3f86b60d7c071474181621d02699c5950b421722696c67f08f5349e6158168997306a49914ca39972328a689c39b052d33ee199936881db06a407648918656224267bc23d06820a12557caaf057226ba287c76f0a1e19ec2404cf5854e29c2677ccab01c533ae273855c99cb0cd494b4ccf889a197a063c0a7018d331619b833506264b942ac4c878c1a0c541294c718a6e14c455443b186ca0ec21bcc2ad06f131be54682a914dd31467bd8998988f26a41538a6e987326dc15a8a5e954f30e455389e498730adc15c89a8983f1d4c3424c07a4d20bac6034c1b8b2e333a605c3c91681301e3328294961301fc04086108d972c243658fff0b623ff25f1c69d0d4616b25f0cb89087e279232ac6550cb2367a32ad10b0caa447a553c2b5151927fe4ff82b5154d2f46934866496d31a9c7a486a71e6a1a9c1f38f1493a30a8c15a89d0840b08147ec820f1ff9081610d820520811f262d387c893a70adc15182b513a529e605380a10795217e31d8096895f170c257482d814a0a6203bc07706dd1fa60538639089a208a3f1c1131c81099e1928266823f1b4408f47dd8a0629a23e4c2411145135e06f85030942276c56884d70b4e2f423cec04f0ba20d6401585b1037201e4301885f0f92205c3ce846126c912ae2558b6883d31f8c3f482ba800b00141fa8be1206a29e41f7907b07c641e4714804d0a8607a483b937520ad07a6107882d05121f8c3ee81e897c329e41f183f5000a41e41f7907b174e41dc71485438056150a5e8c71d03352ece305850907992e9e20385de972f00245c583c894f30fd4002907e9077020420583c8897f142c0ae8554800b0fdc41d8005097e30aa002c00510763de225fc4bf213520ee00283e307ee20ec53c91d109623dda41dc5b107ee00143278b9707de0e948e88f751eee3d3c13b82211076374405a8d7b07fe4d325cbc00507de0f8c1fb8b97174e022c84993791ee92e9e7b89379210d2e5e84593791ee5022e67a8407238e003c0088c0b072900161fb83e307de00140458011172e471c2588ba721252e5e00284b1000a0fdc5cb84b721392e5e1fb8e2f07ee0014242804f0c9e3fac5cb8bd0811700142518be3011600141fb8bb281172f84045804f0c9e001424283f7096e12c484e8b971fd5022e00283f7011612c4843408b8116165c8e3800f07ee0f8c002859f072a101c258908a97c700141f783f70962424a5f0c00507ee12c4717408b800a12c41fb808b000a2f46251909681170014242845b019e2f4425b864f01152f462588004976712c484b4ba7a11633d48434b97819e0d6401981b5013a05f443787ce81170f8c1fb908b1fd6427484b83cd0cd2027427b8cf6800b0014009836e800b3b945cb8ce701d20fbc1f183f507ee00145d9836d26e60dbc0459091174e4222002cee5172e0f8c1fb8bb3172e03a41f783e3000a2f441b64bd981121e425e8c5c5174e42542489090974f165c6738cf506de004400383cb213242141ff83a5174d0016673908906da4dcc002836e9767339c93184d31766426c568908c97672ecc1d2908715a2420a5d9c5b124c6131c5d98ad117a23faa5d9c5b11fce2ecc8414bd1a10e2ece1108dd126c92e9e2d88fe9210a08846e88d7a973b1e4c6bd4b9787c60fdc53c4b698cee2b46281848094f30db41b785971c5e38ac008800717be38b2504c1ed053125de3648a7891831aec61c488f95a24792425c2b913b920ee1108ec8905b0a241324403851233aa0bac3b90dfe04dc6238775109605d44168402902319a40678ce481ab03540828123254d1ffe955849f1076214a3c6c52307721dd62bc8b690a011c8e3ba87228d6716542d086b28d17092c03f868a8ed3141423d4751a03a2a423a3c7471e9a3c641f38f388e9f0fb41f58f168e8f1d1c1f483f522f91d1e89183ef221d1a9e35383e907ea45e2353d11f07de442a34fc6db1e451a5e3ae84e08b3b0f9c2ce467584f23ad232dc165050916ee2dd85b50b7e46422e7c3490f1e18ec3b745c9a4fa19720a6cb410afa038a05dcc51008e02ec1078d408177196c6778d470b9209943f187dd008e053469386751a5a1fa42e782550eda1d6c6a0865d0ca602ec15d467587c6351a32dcd47068a0d24655865a8b9f351c1a285cf24ae196e69683e318a1173e6a38cef0b9209741a48ab2817702d405d87691a651726023828919dd16761b1889b07d20f947a2455f8c6240c2239c1b900f21e42223c44708e634fa223c4470c9e33122a1c0b703b9111e2238c1a88e731bc1fa8da8888f31bc01a8473036a15b42b5855f0a8636bc2e084471aea1d4467d80790432469c3e787d71022167469f835309d20da43c88485091a032c23e8d928b3b15ac2b783c70792165c1b844478a8636bc2e08c6f043201ec1ab855f006a11cc0da91a70f9e1e4422380748a87)) (q (ReplayFast.packedGroup 6 0x6760b985ab0b361ac2081c10306c21adc0b9835d1c0a2a3a081c1330ef60aac062835f06c2381416f871f087a040c298857309ee38e45fe896110aa214c465812f11121f0c15e82f3069606743e388b701d24b7a15ec0c502661dec37085ed12a90ac606286dc8207031416f82b10dba04cc3bd8e0505be0314158871f087a0aac6c3857310aa222415482b705721fd437f81730206241407588af11f2235421b882d0aaa078c0f68b4712060af416d41039c0a0b7c062871f02661dec21e82ab1b0e15cc42a888905720aa437f82ab1b0e04cc0b98103086f10dc875868706961b7a081c5550206193238fc5ab0b3616a42d189570e3e0ac4485471f8e0e16ac012833705720adc73188c310fa23ba37fc1730b56166c358861b05be381406281730dba1cfc2aa82b90552193448081038206246a326c0c5116e193448f46dd92620cdc48042df9c0a04cc3bd82ab02e616ac2cd835f06c21aac16f8e391316154c37f8993087a15cc42a8889086e194c6a986dc886f0d6c1b084368dff1a444e442df8b56166c0b986ab02661dec15580c506b60d7c4ab89590a6e1a4430c91692246463c16f85530dea111216dc2f705b503160b985ab0b3603143558d5306b60d7c33646898e3e487444c42df8a6e0f441ed8a6b05bd19b66579277220e0f8c78c46298df6069c44845218a3e351c4c541378a8214fc4be40c58a4204dc4b0818b02fe2c8c0b9835d06c2031454787550eca197472d4521826e0d845fe8521119101be3ca806e8a4304cc3bf8329026e25840978b23127a19c445942ab82e624da0bac51f1a7d04de70281370f0e05cc1ae8361107e2a3a09bc629026605cc1ae835f06c204dc290817512f6263c4c488411302116475c4175826e14846d781750cda24a415588c28cdb1bfc2b18daf0f0204cc1ae835f0a4610f42b988590cda219c3128459083519b635d86bd1cca0aac3444175924e0aac45f41378f0204dc0ba8989057222fa314c66d0a424b9c3144429885235d2314c78d0c5218c4495478d8f0205d44c482a9124d193633688fa82eb1934291842902e919360998173129e21244bc41378e9618a44c78989034e10a409b878c8a431e04099817312d225bc4b8896d0ac2210421e85210dfe25342b986bd10aa216443388890c9a33a2336c17306ba0d843368765151d18b66b184448c571ac4822444586be0d8428e84fd0a2910de8c0911b091a463a0b9c5a90b3616ac0b985a30c5a243421b84ef1322259c315878314da215442181a709ce260c463844511e60adc151899525fe24b2222c445125a025c15f866d12e511166d78e190889231e0b984ef1322231c15c82a7132a38a4496462d82e613bc4c889670c561e0c53688551086139c4c18255055a0a7407588f3125a18b415788c68c5b19b40528a09088b25cc96e895282e705cc273893882e710dc316835d06be13bc0b988cd130e230c22288cf129635844b783b9224a0ddc4b1494b919a05cc69f84ef269a36bc56148cf919e13bc0b98458919f13bc466835b06ba21cc4b1444589de233c4c7844512c5237e1798612919b23340b9843709de237c3c38de7125f18e432e48df86b60d7422c8872919b05cc21b840111722ad442888270c5a257c52e88b91b5e38a44ad8965013638ba200c43f117105ce277835d06be1004212817288031004277893c880310dc200893291531e1c3f2c85f0cb91dce2a884c4880318b449d877d14da1dcc48d8daf126a0ee42004773834e1df41ae82bf126a3024154894488032144413885510863dac1bb817b080119b61ae835f1c8118b62a48050886f10dc4a54173937a05ca315c35d06be1094221842f118e26f44b94437919a16ac01281330ee6139c2778939127a24cc21b891b1b5e24d40d3842f0af6215442192dd125e18ac17982f91c26237a315cdaf126a0ddc0d38773085e15ec428882710aa210c7b5817b08024b744978cfb0aca37bc431862d121e21744038889115209541ae922d15da3014336832b0d1e17c449887e511be08f417d905a886f13bc49e8cfb0ee6139c49c8565126637bc21b82df10a2218c31582a7116537be1af83610df61be44988e39127518ae1ae862b0c622514604893499f70d741b086bb0d7a33ea466c8cd06622402466c8cd12020a7448d48cd81d616ac2cd86ad09de233448082ad055e3ac2466c0230b520d6c1af83610a3e131408088cd1c7209446f74eb1826624f445988df1a46029450482f7125d0afe31882be9c070d746d78c0915f525ae17c8f7a919f10946b088ce929f0d741b086bb0d7a253a4a6c35d06c22534682896a8d130d741b08e028cdb19b434486de9ccb0d741b0891d1a0a2492535ca6b10a5398e49482a9131d396e1ae835f08a21164720c0a7084538be1dc92c69c5b063c3b74cfb925e341449c4b5199f64daa58ec025002e2d4243ec0a5047a21f458e82928bab23ac1bb88e680ab175402a4e2b8de61d7439c4e298cbe15c46d784529c3316ac01282fb1c2707b48d982e9047a0b4a6bac523105125861af836112c135861ae835f1ae92c8e2a28050963b07b416848ed8ac215942b38d6112dd238e4718e3911d925561af836112aa38e44af497f963a0884591494f929e34144bf4e0586b60d7c0a64add9b5e2b72701c8b51a0a22f26fec77d0ae51e066fe89910f02) (ReplayFast.packedGroup 6 0x2b4c56a852515b521f62e08afe8bdf17b42f78a1c81e3013402780f086e315bc2b58371078e21f2447c6690cd634ec2388d0886e30dc443ec87d18f60f846bf487d87ee0f7c63043718b2e15ac2b783c906e221f46a583f718a921f61f883f318f521261b7836d001e47ba420c6c11f0120fe29b8d9c905b051c388836b063e1f249008e388ff314dc2958b828feb070c0df82fb05d10d3e1a7835b0fea0a8c45547f5837a06fc117405f80be244a3f4c76102d11f26043860f049d1f1e0d4927302cd0996057802684b7402c15780a5135505ae2a5816a83d3096c0f482648f87033c23746318e0a1ce204fc631013d1ee644785df17291e7e37c852510c6214401247958eca1d5c379478d867605ba2ebc5d713f5005e00b8be28f03005c699477b802e4afa3b4c0170f9105de00b81768e13005c38445c9802e17223b0c01725a11b0e00b86c28e9b005c670474b802e4bca3a2c0171b291d0e00b8b78803b005c00e4727802e1d82392c0170ff11c7e00b93408e03005c64446ff802e4bda07ec01701f9190e00b86428deb005c93e46e3802e46c236ec01711451aae00b922682e3005c0b84689802e1c02338c0172375009e00b80268b5b005c2d640a98cca2e5c59d80a88c9b0a3c14086e28c5b09a41358f168c570f8c1fa903a831b063471645d9866e4c1a2cec4250b3917563bd88c08b9f16dc70b45ab815a26e22d4c915085d168e33f87688b3712dc9b9457b8ad2173a00ac0151a6915ce00a8d848a4300546314517802a362223ac0151add111600a8d82888700546c74433802e0a1c1ad928a885f1824219410d83860432068c67701a110162ec89b4880342040028ee687fb05bc0b691b501c60dcc39f43b3814e208a1b4c44915b10d3e153835a84fb0d3c13e88fc86c304fc2a592bc82d704fc0d4816a86bf04c4338435d92fe2c846e1435b83820d6c9a781bd0e761b8a1adc73b11ee0d3e0de81c11bc10d3629d8b4285bf1c9c3a18724857f191417542bd89a60c22158c6e50dd61dba155c25d0f71098e2788552844b060c0c581688447460479d83e322ad082e4e989a6840b147428b87050ab906ce5bd8333146906764ff82b9056e26b200fc01f1c860e9486b401f873e0e747264017802e13cc49e801f1b5e067200fc01f0552246a0cec01f126615c43248451040905ce2df836880a30e94852401f928a005c00f878b00a20c04119929d2359007e028819d0416007c4628afb014a380c0d9401f803e05cc45c82051c0a114a00fc017003e168c0ff835d18124a1c1518921123a248c7028929034e1e0c217857b10aa210c27692dd1249082e15a819c840b0d6c1ae8872833b007c02885a303fe23c4470819d115a239400b84ed1c0a23ac4778dd102e6239a0ced28711ae23941ae8c0911ce18c400b84ed09e623ac23a88ee82eb3d8c102820f041505ce1af8daf0fd236a20abce35073a38f20aac39f075642da028c01705fe01441ad835f1e1104be1958722818b13cc22c409388b22d02028c0c51266024c0288daf11da0d3c1a682f3002e0d2c1af8361056a239c27684f309e210c404d85d511d623bc47487451ba215ec47088510d92209c202874d0e961344266817908ba1e7c47140c5802e04bc499809300a236bc1a7834d115a22ec27684f3044a088c45e88c306ee2b741d940939c0a01446d7812f069e0d3449980170126467c06282b912e213b40398154818b36bc499919f002e22ec46188c509da01cc6a288bd02ae22d2049c0511b5e04bc062801680a304bc00b8933233a05cc45884ed09e624945618051267a214441381751246026c1bb84050c4a024a0bac143002d05ce097919d069e0d3400b8933054e13b427988bd11860afc0a188ba82ab25444c781551301055e5b892dc825f4b9c48d801709e613b41a7834d055204ba0a1c639262d04de3c586f2825f0d744998945127a24e448d8c09057e24d2081c3ab20cd031631d809388a603e2028c443080100963bb92aa8047133c0bc9242802f005c1ad835f166d005e1558173004a008c01280170556031409981730b56166c1ad835f06c2024c35580510aa638e4222895712b21bd43be86910d1249dc8834093802e040c15580c502e616ac2cd835b06be0d843588051012643fc88384911f2a24c458e864d1e1e433c136890081270aac00b859b0b5605cc358835f06c2024c79383f522b5024e1ad835f091a19b2028c35b06be0d848809157091a458a012c017055605cc2d5859b02ea0144358802480a30d6c1af836100a215f4880848d22ad01461ad835f06c243f4246914c804b0d7c8aa857d22c5005e70282ab02e6005c011c51f1b0e014409b4017855603141af8361004613dc71c8957004a005c1b28954802f0d841af8e39018a2ff446581a112c204bc38281330efa15cc42988250f86005c2cd85ab02e6040c12a82b10c55005e1b0835f1c72232c00f835b002e24140a180931db60ff41318156804b0d84011817306ba18b2011c2df02e6008c2a98d3e8047040c6c9818b06ba36bc0b985ab004a008c2d48361033a1484383864d049e0c8c15e82d08c9b1c1c19b90448a43040c1ae8c091b5e031445b82a7123d0b7e16f8934886f1af417b86de87731e1c38390ba85bf0ee449d41038206251209bc1370a7a148446842dba14e3be215ecd0509e9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0a06fc0df24c522de399818e916b270c7db48af9d3e3ab41ed8ea2914741541388ed6910b15ac1ca46f18de23e746fb839f1f551bc637883ab073a37b2378cdeb074a3e4a366c6cf0d9a16b2376c60b031d1ba65c585df04ad18b662e91d3075618b47088e228dcf169c36942dd8dce1bb40c742b3850e0d6c1468247110909be21e89e284db0c4c02442678dd21bc40c7425b84b60acc12a8267201648c446a425b84ce0954159923104da0b7445191d504de096a451c25504ce0acc13692311186228c6f142dd84da099c12a82b3246222bc16e88c31146222c6678665116922be136826704aa0acc9188de315e6007c5d388b684db22e494e878704da0acc4458cdf115d22e61598de304db099c12a82b3246209b2159c25511720b743e482671b620acc45a48d584da09be45188c284db09bc1368f171bba0eac7a448d1a4d2114a45cc8d51172234494e878b0ffa0b74119828d259e0abc53148d591a24a743c7865f04ce08ac934928708a52346159825504ce36c446188a325ce26ea447cf07111e3bfa159c2b3069622e2159c26d04de09541338db104563c5c7a482b307563772467d31719b502ce03f80b2919b1d6c3b6865c91973a6c6958e5f073a39a2081cd5f1196040c71048cb873a0e7c71248c9980e2d02451c8a304e23c1c1d58efe914743b41d590d8824f048c0938186803f007c45190cc918f2cd477d48c5996a3282461ce4f04e23732460c66516810ace137826d054337747a48ed51e2e0a7e15982a1053d22fe3ca9316917b1e1c45dc0eb0cb922e645c826f04da3bf2407c80f1e0d22e67788271214508161028554916f099c12a9231116b32a41388cd491170ab444548b38eba1d4c37948af86620cbc52548ab89ce0c22159c29f05662c0a12dc2ad04b5228e86e83ab1c8922660d49060911f0eac6e6488b855e26aa361c6c303312216338856890eb111c2d644db89b60e4a14fc04d0ba6089c01885b5053d219617d937c853f1f6c2fa829f1a31204e171937c84cf327c1338e52901f1b6c785480d833608023b7c761030d1dae06c80268ecf06ac3acc13d02d11d364cd8ad68e1f27ac17b89f68dc701d456346818d02284235cc28106260a12355c5c100720732345c9cf054626aa1b8c37105a11a065378a8315221a045454683889a475a340cae5187519ee1a38113030d19ce5fb831c8ccf06bc05281868c970f14386898d0845017602e8059030d18be07286831a3d175e1748b9508fd170e5a28d131691163e2c785c31f92124c7cc45c3890e12247d0458f937e3f3a2bbc083030d14661e583c90c1614622b7c28f132d15b653e807585ee04ca02fc07500bd15ae03a85d6856301d4158450f80ea143a2b4c0751971035603a80d4809301d402444fb80ea1a2a26bc07509ad13e603a89da89d301d4432448380ea1d32238c0750cf5111e03a8672886b01d4515442980ea362a1e7c075169d0e2e03a887484c301d4130437180ea1a0216cc0752645037e03a80de842701d444241e780ea1b8a0cdc07524d5066603a86aa832b01d4387418f80ea1dba0c3c075033505f654c8a71153a2a542148a9a81e301d402f839480eb084c0be82f306e2111c0ca818700ea12d4096407580ea05f417987590ad215b43b386f309e901d60c78199170a03a4325807518aa31ec07883e718c906660be82f324e1063e0be82f3032a061c096819901d2228a0bec19902fa063c659864b18ea32dc61b8bf30a8633320c7c19902fa2fcc1e7864b025232141b181e682fb084c0be82d909d2063c93f848504d22c3216cc17d042613a41e7821302fa04a461885770869063e01786d50c960b6411083ab191d05f61e7838b04260f3c0cc8371088e15a42b5818f090a12cc25884a118aa352c6a890011a7647ac44780cf0faa05f443d86b8831f03a41b884470ad2061c0c7856b0aa6155438a814b02ce0c9462b833b08e2120c62a82771a95120e0178bed0c9616dc16a87d70f7e120c13b8c810bfe31a2241cd9b23c236fa238c3710ad20e066918ad484270dc42238be90906300c258862f181e0f8c61241e786e2111c65985b50756084c65f838108e2334c0f38cac81e3170c078822107562bac05a85c30ad215bc16c822105aa1f443cb8d0308ad12be3e88797039510d610c84ae879f061c0ca88ab01d204b20f3c5bf19f906660cc8c1724e106661e78199060249fa0ccc199079e192c2da822b09f2079c01d82d9090a10d43b58371088e1d642508c1509f6309c60844fb819e13ea0ccc8af03310f3e1e7923f0333300c62a864b0ed606643ac8187017e197444c8666879f0f3c241cc2507ea2fa21e7c48318f60f3c1ee8d7e879f120c63d858f03ce06640c383cf1b7e126405f80b713b91a562cb81de879f15ac2b7935308d200442d383ce8907079c241864b07560b64406458f8c96079c01d8371088e121425984a1101e2fa42c78c8118d2222c40987c101ee052c34a480f890a192c45988130f82203a459c88b07ea3092407c1e7090a22cc067803b01e91a56445880f10f616d41b884470ad215ac34a8afc91670dc422384a1090a192c16c8c151b360eac406c88b101a1e5c06048b18b421ac2457c371061e111a21ac20f086922b62588076886b0eac21a888a915701d462548a380ea30da44cc6531a95224601a8d5a8a4b) (ReplayFast.packedGroup 6 0x14e450b46118a6e1842362c327065e28ba339ce3b218608847f74631998220221f2c2d117f10f4e1f683d307ca3c3a316c5390a62285230fcaab0a5a2862308c5411431162628d851d0942498a2b6c345030d13ee13e80170e71136e27688a6885f2be421783ad075242b2217ce33074e38f21d1c3d51e550e8675983a1228e0eb473443a187420e8c74843d1805a2042139c2731df909d613a82771de10ef602f84db030d0e5686c8e4f075643b21c5c6310ab90c460ed81d90b2e00441e542f9a1463bc41fa90a085cf15b4172c2f902650b2617a8aa3107e2a72150cba316722e6c4148bb4853f4b3c05180a1037a08cc96f85df007e03f437f91c3151d0a763668b5684e3020c6bc426ba606475212fc4e70da6111c46b425d81060942123c75d048d096e1e88f2884af4a3c37986c90401091e30886cc83271c446ff402984aa064c45e82570326233432f8029048e096c12a80eb0cba1d4c4d283bd04d608cc1a1833f1b6204f412f867304ba0b9c5d385df081e061c0b180e284bf09546d8824704b60c3412f88f684d7095412b8db1032603ac1238029077a19743c7865f119a23dc12d825506860cfc09e8453081e012212bc193119a00a4123825b04aa2694117823504ae0d0c19f813d05f6235212bc247005209540c980eb134a08bc11a83bd0cba1d4c12d825710262fe212fd37d23ca0c22126c47124c5092e095812902d100a60c9824704aa09340d580c7192a09ac6d8802903b6165402d82e48053095412d826b032600a465a824d0356031c6d88c9511d6045c933402984aa096c13582f3196a09340c981ab018e36c464a802911ee23ac8de851f049500a6014825504d632d40c988cd049a045c1c5865f0356031c12d85df059225741ca91bd0cba16542d085db116e1d4c8e2833f00260c8c12f82d08497064c32f844f084a091c12d8325053a367459c4029840609541358db1196a064c466824d022e0e2c64a81ab018e02d4324824704b61f241259073085e13ec182830d0b3e165c32e931700b6471498a8755183623dc01491a111860a7c5b1848503ca0a84138861f11163bb2135c24d192a064c0d580c7048e09546f090730b3e016c188826b20150c4612a822f046a0bec37442e59172402a0c2c185032e02fa126c19304b6095445e83428497092c12680110b2e4712164d31502b62342156c05f072d09a622386b10b2a1b4a0fcc05d03f1064e134864f0326091c8cd8df084d3064c1a382471b56030c7038df104b609a447b82ad05ca08cc18482c9174e1b4445b80e285cb0d1c6d58cb5022e030c6f8825b04aa08ac07582e5067a32541c5840f08a223cc3c4888485cb0d1c38383110d8a0b9445b818f01c61e242038450862323e4186933f023e0e5a156c2471c0e23dc6d58117032609a41a38cb50186096c12a8343067e32541c5840f12ba0e542ef85950d9e0c4498a818f08a216048de4269848e18b470341938326193c1238dab196a381c6f88255045e4df412b82ad259d064e1238dab196a030c7038df104b60954134876711ee4df411981930b1232540cb840f00b6114447987890ad5162619e83450d8a162405380488b1316248e2800f0026216c1ca45898b2a16642c483948327095412d8dab0f9213ec19e83450e0e23e407187330326221247cc00f0032279c8e24767848e37c470382691b5632d4061825b04aa23dc19f8343068a32540d5840f01e2165498a842b0ecd23de46582710d6909a6123822f26fa23fc13486b491e71cb4478c705177e038a188c75d06220bc2477c19b085123b6900911491d706f4050803f02ca1c7c06d88e491cf167c53c48e58a32038a086c03f021920be35e882e89f7045c64a81ab0672065c27d48b78e5a22da46ac049055b331c0c182ac91173ba47908dc885430a8484083dd211d1ba66638cb5192a06ac156d0730b3e10a2123c2ad048e235495b888b055a47b41568b8b048e09542ef86e924620972471c75d06220bb2468c59501e122e647386b591c62ccc1d589188ad3017c1c942ad91aa4a743c3875504b60954156811306860cfc18688e50ad10abe2ae8559094238e2156c8d5253a1e1c3c5863b048e0a1c1ad825b04aa23ac12a88d5253a1e1c12388b911a248c415686b51116188446542ad855a0aba468c24711aa4a7445c878f0cbe23b435a88d091db09ac44548eb8532060c0c880ad06860c0c241926684d7317413591d29173235494e878704b6095445c48e982be038a135c8e7074a3a841358eba91cf09541348271119648c462e8d6923a5239614682f0855f0abc4d948e39e1a3c541d28dce848f235494e82470f1e238632f92b71716114a342c4950b1d0c4e2c78499246509b623b8552848f235497f826d11aa0a1c1ad825b04aa343c94e87550ea61e3c1a1833f03520c3412482470626316c37f88e10466299c0f882b303aa05a42d6923709421a12470c25b04aa0d0c46a929d19be1e3c32f822b11a1130e261806a84db235497f825504b608bc1468235069209b419f48d788e21312461c8e104e2230a12ec10304ba232a451c0170f290a7e451829f04e2238c8c8429f9e323d2c14f8dde9187230c46b8df9053e3e7a471d05522460a7c74a46e78b3e1b9a470c8c31d56370414f8e9e91af3aac1388fd091ab4b9c6da48c39d3209c47b448b999be)) (q (ReplayFast.packedGroup 6 0x1e0400b80e7068e32d43f1897680b7039c0e1865f0c920c6400b844d108a2e6406c805b058a0b1c92e864f084a06bc65a92cf0e3e075c01f8bef19ca098408187e7076e1a02081d2cf03560bcc0d78ce50c9e32d421287e7107619941b58325020605f61518b2a820720a46ce40e5894e30f202dc64f084a06bc08980b5196a4b3c5af80a30142479c072928105e60b8c0be81df00260b4c36b85a10b4e016c1e58253151e147414184c5064a147c081864f06f21ad446583f50c560f8c107910282fb193c2ca85970b8e016c1e58253151e147414184c5064a147c18f810382fa1ad4465810308ee07a218fc64f063e0de66ce82a0863f232c35a83f50c560f8c10791c881cb00fc44a40d9863203f45cc88450cbe11340738113002e0d1c18c8281063e19942cf85970b4e090465a92cf0fc6016c38b8b150026032c06c80e5238e1474547817d090a23fc35a88cb04761bc218fc1af05024b3c5af8682853f122c3429116821b00640fe40fd85020c3414240c790d21d2a00bc01701ce0bec0d78113025a1fd405f80a3014203f4063928906f222fa063c0e70fea06bc05f80a105f6044c09680a301fa0c6427a91e501b20c5c38f4017835e031c07382fb0632005c17d81af022604b43fa80bf0146028407e84f523ca1ee406c833715c21c7a073c845021a333c18f80e7053e08d218fc78b253a039c0869317046632d40d78404821b0c7c173810d0f0e039c94e865d0c6a18dc55088a3037a081c46d4427866e094a18fc10d0f0e197431a80e7022e4b3c9408a7923a23c22164c0e1030d0aae29d8d9d153906ae08b92232501065605d819507e20fcc63b41959b4a0fd4635410d863206ac0738cb517320654142810d063d09f633c8d30832b030c2128cb5063206ac92e80e70c9202d4192827d0c9e09ec5f5819505ce38c416488c7084e289c1d59059206e0aac857410d822e4b3c0869280832b1cec422878b0f021bcc0ca8177104d09f60d58319066a2114061844d01ce0a0433288e905ce09f2474c78b0de60abc416c59b01c5157e5098333154506ae0d580e706320b9c061844d105a48fc2af82830cca3c222afc82d0186109407381ab05ce0c941a08cdf17d638c42af482d818610940d580e706320a1410b83250abd1a0e05082528abf0b9c286c8051515015e69188050a3e109402b42ab809a174c15544279c660fd471f427d822e333c07383190502199478491d1250106ae073878b0cba18dc31a88450de64a745cc868306321cec0bb81ab0b8e077c9548d31002219dc65a88fd079614342a991bc83570c641428341035620b2073d2d501ce157c3c3865d0602217a073d2d5063206bc09492cf018e2d7c65a80a101ce231414282830c9e199407188d1055e4c2a073d2cf014232d418c81af16be031c13e80e7068223a413d864f17320c8c900842719d62392474c55f01ce0c6465a8185035e2d7c063827d0502199411784290b2a109c70088e881cf157c18083190e76030c96780a3196a06bc5af80c704fa0cd41258b65165623d4115827b0c9e2e6407384f50726152c35a8103119620ec23bc2890c55039e0e8871f024a04a408c847701cd23d618c92cf014232d40c281af16be0a04129859f085208ba2afc1af16be031c13e855f060523a62138ceb01c5157e276842796ca2db4213855e82330b3408c82ce8abf2db45a98b2b0abe2df2413c281248a34c213ec27d104e1e1c0d7830116be025c32e4647932e0064323482791d209f42b88319050a0a0c0e881d3196a333c5cc91c70cca23d43f3c8d101c5027e52c81331bfa21443f38827013d23d647481291189027e04f8f7b16e62e1c6278b30813f289404f8a3288ef139c13d81d106461c7c1a084770aa6092a13ec27d11d21e1c32e8b99060618d431b84fa91d30c94061842505e62012227c44f1ba60f6c6ee444f87ea0f7473a40838106094a189d23306264a0c2c7427d8606113c13e8325037a06fc1798b1511ea23a432f444f8cbe109447d864f0f16197431a84f10ae24b3c53c844f0aba038a47ec341132e0a0a227ccb509e204a42b882f3089e092c192851f1b3923ee32f84250f1606bc17987810cba4a740fd8b15025213c447d862d06320a141928d9c91f70c64672882c91f328c41998b6a91a33e0c2ac482d8632045c4108280905314dc29c8a2d0546287a374c2192051113e585816e84b71ba4925825a86f319e44164319835e0de40638829046a197c22788d111761d5414f401786321e1c46688450f0222fc109801691e71bd40c7482d9a6208d2414c02905e6197c212844d089e0de417d88290f0e4a7401482f311e6078c32f8425089a113c1bc82fb10521e1c0d78047173232d4477482995aa20b466f882891ef1e2c3c048f3917a0bcc061837905f600a42279287084a113456a882d900a4c041928ac910a22acc566882d104e40f21bcc37911d700a452f48e9884a20fa453c8a715b520a64148ad48fc71f8c0d7805d0cce07f246bc7870e790de6973837891ab18ec55048d18f1622ea461c08507911416282855291730ccc40248a78666288a445c707208922163af873c90b7126424890d290532b6c7bd8a229027078c0fd819b808e066a408c56b05591d9e0bb93728ea7486c47446e9a212492c789453b95462a7429d8a128da30cc451e46cf8a46) (ReplayFast.packedGroup 6 0x177c1638c2d05251c062a8878c8307062c0c181668daf10cc14b46818e3e4b3a33fce61075a4482132c0ab04c919f68bd910f07563a0230fc6cf0c3d071e0e383028b6b1c74380455f8b46234c408850709f10de60948a3a82c305840ae818686d71c14696431d86f207f218dc53f0a7a287a189c1a9062505061b58a69063a0c6c33f8140885f1fe45c6431382de496461e40e181c20b42137c26f17c10be6080926685930f741fa916483ef07dc089832d24cd0a7628e855c84f316542cf85a1187a0a72139c21d045240a2118ca7f06522842073c0e7040f1e2c279874283cb36ec59790fb074a44820cfc39300a1039e119883b01cd03c65cc904481cf039c0f287f50d06039c078823303ca081c91185990b2e048c07f80fb035205742af8b99119a0a0c34082d1033e01fc0c3420781e2039c232820701e208cc07381e50202196c35782310ea204ca118d0cb21620fc486341e59c62039c3e383251052147c1198d23112a2a2a078c8bd046620ec07381e50fea09cc46381e50246379402880e701fe03ec0d48017069e0b2411882f9262a09e42ca8ac9068a04f407842c99932081c36282f883cb039c0d48ca70dae039c933810f035209cc9aa927325c2418402882ad0b42329c16882c9085e282c2248a67090a37943e388c7067e0fd41828e3300560792139c27301ce005c18981010d5e2d8c56589d901223d347a383f11e310c4e07381a9104e09ce119889d04e50bd607d80ff02ba10cc093427381ce09cc0b2831284e71f1c64c820704e6297a073c2f50f0e039c451823311d222bc45a84eb036213bc22488f10b6a0cdc17382e9114a19f465348f180a20e4c50591df025922d617a80e7046623a43c38017116922be17a80e7046623a43c388ae91d31e1c217887323ae0bbc17348d38316065c40848b5925e114a457c017125e4d32451c8bd05e91b5e11982e68b6b23c439e42f58466157c17380e70466005c718842f118e014417a84eb089215f40aa90a685eb114c2da84070dad039e2af823305ea08cc00b86491c62284c4d5808f1df63bcc6e58ecb054e039a44ec8451525157e42288a48557157c155489b947e0bdc52448958afa2cfa41dc845107521a61b28d40907722941734519830e09340408518905306a4413d27302d11fd60b286828fcf04cc17b8b4c8fc701fc093469b8c421a6a3edc1b1194d0c4e00b92e1062503c602f818701e202ac01347b98ce2018a3c0c6cd11491dfe33892668aef01fc2bb477b82660bdc5a5476983261f2471c415791961ad41fb83f51a8105561c883930b3e33b2028c05102aa055a287c4d50a1d1d3e33282828e971e2c3a1c0170e2f3eb432e47018816061a376c72b05611b7600b834f0c6a18dc45146c58d8a297a012c77714d60092292cbb70aa50e06564852507011b5e05b8e3307ba38da21bc087086d16d64d78c511365014685680511c65039e2da80e68d8b0cc454846838d061b141f983f521891b1677e83f11df11ab60b781e10e7d1a2e990836b177d1a168d48eff21b20fdc86a4683a15e42ac1fb8ef280af015c341447b88e211ea341ccf513551a0631d830c8ceb003c1cb46679d2e469a177c5df05dd16ae39a855c8ab3005c22942c5a5b20b121e2c3c50ab10bbe5ca83911416176c177429b8c8a02c414d4275831e15ac36941e5a1623dfc0f2907484e709d42d582731fe509d62d582750ce912f62e284bc81bb037416945ab9de23fb413b90a284df1104137459d8cce0e5a29dcb5916d5040e44d859d0e9e446c1f78f1281b30364081853b0b55199e389856a8b1f002420f453b87e62cf20c0c189030114760b1815f030d0a9601482a4848f1d9412342c98b2a4a82152c35b11a60a9448840dd81ba0b22189cce323aa269214fc3130b1e125c14f43d98a7631ba16dd0a705b614741ec8ef48c9722bc45a83e307ea3e522b6ccf705010b3e5ef85a715a1038607080dd0ada0b3a315c5f119b9181e30383cc8a770adc29d460d8f0a1bca303c6070dd917be37792348b573c441f090fc8a770a8c59641998d46066216ec60d0c120b7223bc4770f9114768538ef2886f301c21b43d187a20adc50744a79766063a241c087050511de98f8664889b2c9c5894083827a020a21bc009176e32aa202c5ef14b617c450d43d38c860a621e8ca0f054628a21bcc7130335031e36680c6830306040b3434789220f42196c1a9090503ce10c80f281b3109406c431f8d8a307218cc77f086d0c369a7877a85e3165c3b441d78a82075a170c24b0e010b1e12586dc857700a415d40e5807e0392162c1a124090a8631e864a84c30d24333425b822216aa125c89d069d085628184a90b2e0f340108599090107a6186859904f6165c48b82508337078c0cd40f3805e03ca0f3c54d1991075e19682e081cf08543ed409f83861d0a02dc9d1135a0a9c53a4057856a1a2a00bd2d501ce016c9448cb501ce0d1c08b86670186113402d8017063221145cc8b5705e2078c3f185df0b2a167c2d081e70d5a4b3c0508cb5033e0c9453c82f301861094094809f04960cd412982810c9e030c212866d00ae1ad446583f507c63954881854321e1015e28f8b6300ae152c150409f86822ae4468851b05e6027c0bec17d151506ae35c8340820703648a78f3307ba442206cc3d304b5016e02d878b0386))) (q (q (ReplayFast.packedGroup 6 0x5ac19d88ea816b10ec05a850d05460c9447b86c50c7608f494d8b8b08a2198a368c02d04421372257c5b7044231041d284ae805f16dc11083a5009e00ba0e5c3a503951b3684f80051ddd1a0628180088ccf476400145ff866628422b7c78719c505c60c782b1170205c21b4c56f06761c041b4456f86e615ba2c2c73f02c246bc48b456f86762ee41b4454f81f632321b4cce70509082672f820d2085079e0268209005d0726094878c832b079c2a781950f122e6439b419583ce0da40ca854f15b2161400b801b09de13ac0e48bfd0ade20b2287c5bd0ccd006e1a7801300361fa20f3c19515b216143c4854f0a1e112c0b781690f1a04ec0f3859b0e6e1f142ff467586da0dbc2ca867483cf06542a78ad90f1a143c22580e303ce17fe5c58cda8bf322c42e388748bbb1cfc39e88b10b8e1a22138c27102d1143e56c83fd814211520cad1d10329079e3c4800924222b9c19c9256832b2b642c287890a9e065439e870307f906562a7833b01d6065427785dd0f1217e45fe850f03cd17e60ad84ef0bba1e2456c854f0bf2439c3768b81078e102c09345f9831e2efc2c2840b0c0e004406a45e191661cda2eed1d1029916fe37792fa8adf230c0b4456b8a8214e458b4559807616fc2ff41bfa4024d0c96b40c581420312090c1210301066607588ce808f078c02381bf033111462ac845084d31abc39582688a4b1d5c44241c1802e26a2017c02f17e1009e07f80fb0382009c3b087e2885715f42ac842a8a373a0c0258dd88a273434453444f814a0884651444d9bb23d0c1d28f1c87b31d5460f43d1819e09821d4c3a51e350e6642484e30bf10e2e81483a5200d0bbe78690f107c643e2152c1511e2d09861aa804f0f49071e1c585548143028406141af968e1492050c0a1035e071c05041f98eae1d7c39c40a18142005c64a8cb50fe906be0d780a101f603fc00b82a50d0106be05080fb01fe06ba0e3c0a101f603fc4958928835f1cec340419f8ad60e5a08fc11f267e0e6208bc56f038d02fe653927303f1029622786d08143028406140a38d222a42050c0a3017e005c05080a5123606bc65391d1124a112c2be82ef25ce2a7c22683d10a7e21a205fc017014206bc05f8b5f153d02fe492844b09d60294050891b035e045c09691d1017d065e21180850a26063205fd1df05ce067a053c3930722003c66c40a5802e049465a826107b2028605080a3835e1d32050d2cf014e029405180a10322246c0d780bf025a065c615851b007e470c06180a70142062c1d4451b817e08d21d4c57d11c9065e27a8235007e1dac8e191e5046608042ef85dd151d02fe06182fb259e029c05280a30142065c0c8818b017e246c0d7891909d6160c2be83a90d9a06f467381d30456025c472847b08e217843ae86d311ce146a366c2850502321c366474d89e6241a05fc1af017e029400b80290e9924b669b8ada8ce71cbc394818c86e32fd48ee426984d2063a168c37105a109ce13986728a27144c1e648b18b2a22c248fc2cb10c916ee2dd891f224216e488f491f8b6216cc89148a79d22083482947098e12247a03ac07516a90cbe19788a686e32aec1b8492b837a1a02164c2c907c6440a494c22f037e1a021d4c185196a0ea2493c9271e2a3d241f88f42924f249c88f83f32315249e1fb83f5223124960d78907802e241c06149238202248c2588478924712e409648afa18638ec1d290b48dd322bc37449218b6e16cc2d89032923f28f429c8b8c923b3d0c8c583e322bd246e06184ef123306bc00b8907920e02fa48bc7630e71240609d91b50dce181a151c9010545245619d904492270f9c6ee4911a0ca01e478b46d19cbe39541f18dce8ad307b4934432f865e1b421b8c56906e124360148d2082eb2b3c0ba8a5e91a33d0c6ec82211d851fe60c588d0885f1fe421746e98dd23a2a485c9a10a6e268a482ce81016e3ce2481c4b719cd1fe63fc8523170d18463088903143d1c2629b8541146d17860c785e10e11240e29c8ab092030ad462342a393520a8c4e648fb91f6392a47ec2a7166123ee05b8f0481670a34059427384e63a2c10f8e0a91ef29fc1958a9087131eac1c4468b8cca1a2a1e9c24b07a518262d288f685e3092c17842918c120a4247ac51f01c51dae0e1876a91e30d3c00b894084bf1d5412f42698eaa09a23cfc5630f3d0c5618a8cc489f71e1427d480f9d523d1c2488f3a8b1f203c778429b8b1e0a6a474c02915e11f265e887c885230a4483945279652149c59248d383da2e5217ac34905e907d60fa8062919b00fc1e748c7874a44c245ac823083a19041cb484f933a14e44f14821904200cc01c8ebe90433d5c01a8ea4882f39e480c912f082e45b20f7c1ef116919fe0f78724838f071c181467d9042108a2b4c34505990a4e11f82928753213c2b443a78cfa19fc1d383a91d251c7e5c5871e859733cc05680b107250b1e16382cb05251c7e38f85df0b2a39423dcc7b9004d0a4e2198292916b0a3c39248af844e086c70548a38022077a44ec77d0dbd14b644e8ba90a5a290244ec5270a7e291244ac57d053d129e2bf84a690cb2e2c00487408d8707040f8828f0d85143e06d850e90970ae45c4483b90962dda413cb6705722762406c865045d1b3611782fb1019071e36681c68feb46f4053842a8ea320145ba471f9716) (ReplayFast.packedGroup 6 0x4a3a012c78b068a222c394869d0d461b94479402383524a5a006c2a51f3d000e05089a90876000c545819509de2a44542853d06ca13cc27586af1a6e2af491f836f00ee0db400780130b2a166455b839724c6188489f9027230e00bc7444003801a008c5488551004a052c242806500061ef43ea866300aa48fc251859b20461aac8c14023804a003405089a908760694331857510a2211c42a8843020213c409984e7150e1aec0118a890a9603b2012c00d004a13c409940258cc60034032808d019e052c24280030f6e20c4012806708d9009605089a90cc60034032808d11ba23640448024811b116c0a5848500061edc41880a11352069454491dd0f8605ac5fe866f064a21e45484089821605e40bd877d019e052c24280030f7e220c3db843b034a15d442b87b510a2211c42a8889011a0d9c3c88089078202f496183ab0ab24d1a046c4cb020e1aec3be857510aa222440f8485075e17ac0518afd11be0be2012c6bb001a0194067845b0296121400187b7014226a421d81a50cc615d442a884310ba04042b088dd11b213441bf802517fa2a2404c808d0ee60da44754025814226a421d81a50cc615d442a88430d7613443be814b001a121403280030f6e20c444480b523ba4d1c1ce8024816b2a4405089a908760694331857510aa210c35d84d106fa0dfc0068065019e052c24280030f6e214c412885d0ac2237446c84670132009434787cd077e18541fc409986ce1e4404c81350f41028e2ba885510862144423802308ce1be440f817909961dd43cf83af077e17343e640558296121403280030f6e02844d4843b09de2a2c0d286630aea215442181010352028c02a84a5011a444202ac0bb09ce2a1c27881330296121400187b70192472c08081a911b6131488e845b1082243c53e8055058240fc83e82e303ee02fa051c4e7150e13c409986bb014226a421d81a50aea2154444884311ba23641b380a302121312051c77d150e1a1c9a38613073a0bcc96d8ca714f9019605089a9087613bc54581a50cc615d442a8889020213c4273806502662a1c34384b3096e1df49a38f9b075637d2032c101014226a421d84ef09e2139c5458133150e2ad442a88431112019405182f30baa2a343788375121e116c3b980b48147019405089a9087613bc54584f102662ad442a884309ce2a1c35d810105f2041c26883750de1019605089a9087613bc54584f102662ad442a888910861df433184e7150e04040d4923f09623d6c49186bb05e61b846fa85e5074a0b5403292db1f521f3c18491cb03d63d9a046c00d0202198c04684b30b363e6a046c68708b6003424280a1135210ec0d286630aea214c4128855111221442b0814b11ba236400180cf0f6e20c401286a517fa04cc544877d00ce11b49a386bb0bca17ac3e686fd077e218c2fe83f8804b052c006848500061edc06780a1135210ec33181a5152200943378879064a05ac544806788ce437a012c777106215d442a881f11ba2364236846f0df2009430a861d0f9a1afc1be83af0b9a1e7a006c0a1135210ec0d286630aea214c4408855107a210c0d48a8506ca019c09980a308b613b4543845d08be2a2409f8bfd152203bc046800d0d0e4b6c24f8a7d01d20bfc65340ef86ca1a4c30e849f05be03a42ab40a3950a0d9405089a908760694331857510aa20f424e80e900ce04cc42184ed150e210453e811305fe499a046c06702662a141b280a1135210ec0d286630aea2154421807709da2a1c00692db14fa25dc17f86c9061204dc06290f2801b2a14033813309da2a1c2308a910eee0d9405089a908760694331857510a6209442a881f10b2158446e88d906ea0dfc1bb837d09922a0c051808901de02343c8800d076a21ac3e585f30dee189c43340ef814202dc4d440a3950a0d944d4843b07f60edc3a082a280cf15c42668a85014226a421d81a50cc615d442888470ae218ac03386870db6028c3c380ef077229fc27f8a891eca0c9428640ef80ce1b6c3438a8506ca198c22d807704260a7c09490aa80cf1b545428365014226a421d81a50cc615d442a883d0ae206a424d845b00ee02ec0338a89027e2ff4357910f223a13d4228811520c2102c20786970bc5019e05089a908760694331857510aa20f454283650936116c3be87ff019e222440f81a90296237446c845d08c62a1c03383b106ea341418c8a7c80cf03a42f585e50daa10ec0d2857510a2211c42a88890ae201940338a6701de0bcc3db889d0f9a1e443a483bf026a1402109ca8506ca01dc05089a90876198c0d2857510aa20f44288847099e15c4266862b0d0e1b6c05184910a9a2a2422e8a87022a138408a80bb03521adc26c821302c204a41cd80e6842702ec1098f9708a216d432546b7a14a04a47c944e186ea1384014875d122a297a266c6d5150a0d9405089a908762a2c0d286630aea21444238855107a207c26683af06ea133c27a8a8f1a0a1adc1738d64899f2a1422d849b014615345448a6909fe2d1c53f44cd8cc61334542836522320dbc03b8c2b06da004c8bf859901da1202266c0a11352198c3be933b10aa2224421814b11ba2364242810109ce3f2c54380030d764d1c3db87bd0d0e1f543559029247e446426283670213116c26784cd02f60424085839f17b239aa331c5370a4614c45488a89150a)) (q (ReplayFast.packedGroup 6 0x2dc78b40338066397c78b80b7005209ec035c0a1136d00ce72f80291e2e00ac83281b9122200cc0a5911f00d6410c1158227016e053c5f58b4905c6232c87c908104c203340698f9f222a00fc8e1414fa23e01ac821822704563c5c05b906500660c94179828703b204a47cf8153029e076c0f48b45119507a605b802b071201b20edc7a30f4e1f843f587ed0576195c32c835107f2209440141d9a23e089c95c89a880d73c5c48881e30056419405b806a80673c5c01980a10052397c1159043223e02dc0ec827b136d076601580b70052419448884030fbe0252019c03301ef04a47cf403383d242040668f170066447c72f823904f6076c0ec85970b323ef4008801304a20c1416187ef0f7e206c8f080f7222a12141a292628473397c0f49081019a06ec78b8033223e41944888029044e02dc04a87af2396100c8218239050e2d24465837e8473447c83291cb0806410c3f08029006608e42c884730713013c2e190f883d33c5c1cd81db03d24194488802907110e6e78b825504f641944888389837200cc88f8e5f044e02dc04a87af2396100c821862f243e445446583d121f10a2650888c51351082606686cc80d7410c104804d051201ac3d187e1239608e42c585f686ff098487c4371816e02521b3c1c113610d1626384d326ca43e2198c0cf06e10c9e019802d0076373a18cc85b1f210c563278f8485bf1a2439e40f981e60fbc1fb807d05be03e418a808b22e645b410a836c862b4504167913a85bf0fbc1fb807d00ee03e607c808b1db903e6258917281e703cc3278ec481e701f40798f3507d63d0c07c8f3d059f085425491cd0022004c16740f981f2166c7a540f985be3aac01c80f31e6a0fac7a185bd051e124427b8029109a1f5c3ea80f90f7e21ec8f0855b15f90b7e0798f3507d64de47a141cf8b7a20e441887d910fe0c640e74213810209941e540f3862a01f40458f1f038a03cc6ed804f0b3601dc1b7836d1e963cf400880130b2e166410a83cb24c63d0c1ff84c705be084c35542df8f9e1f543c9887b071a163444f40f381e612dc7a5884d01f2128c79e40f98faa21ec334889f09623d0a079c1c5266101f616481c518ba03cc1ed83e31e2a03e416f82c90c0201f418ad1d11d5501f60e284b10afa21c425e8e1d00ee10ac2cb85991bb63d2c00880131e7a0ffc2409263109a13dc26384d30f9e3c7c3a08793102a013c1e1838700fa371c129824f062a0a12191c0390d564d8c1c487d68633188457e42df81e60f8c1ef8f42859303cc1ed83df059244643279028859303cc1f183db1e2a03cc1f183db238221c2079ce731e560fdc8af82c90c9e404c258887106de01dc2cc801322b2498c269912b009e03ca147c5b90cd2124420c883910621f6443f869b109903e607c83ef074503e607c8f3485171e24145410f821e153a059c28f0c8d016602c80b284bf13c412f42d186921b0a13cc5a504f10b06220842d17490a9605082a485171c1453240578516036402b42a5912e2762148c285065d09765cc8017069e1e1c39b86a10b91095e228865e848f14441e642139bb6086476241eb901e07ac09a848b1e8107ae24484971d4d06be2448df283332c640cc8f610916409a0ccc489092e3d620c9c5ff152105fe0d487e882f30a1421382808287197c32083b3083e27d209ac1351f823f540a183e71f4104d60a18fa11faa04d41f881791f9d05ee203842a82f315f40b8c0a108b1050e6fd8eaf1fa63f542a18faf07de0f8c0a18fc0826b37ec7ea8eaf1fa6197c2a181351f5d059e20384508287022c7dc4135826a0fd47d0413581160f8c7dc410b9baa0ea479a4109a24a0e9473640f987c64542077c51b22fe0e9489c40d98f1e1f9205fc32b017d032647e89e8817f2c7c15389d6817b1e2c12b40bb848e2d5a05ac7550eba1d940b840a397f6094a04ccb89002e278a046c34502fe062c09e88cc80ab09740b34025804a2b6c1938b60804b1c541988ac88047148c2958ab08007000c540401b827a0d14050834f09e613b4278801b01f603fc093843304ca008c0b281af0d1611fc71c85530f0a2524012802700b225dc168402389e602841a7801b01f604f41a2812701fe0994229843309e230ac09481a9004646ac19c805512ee017437f808101b1015666d878b01ce0154214402383520cd492c401b803613cc05084590286114200dc4f109da13cc0d480a10112008c00d8065011a2d1c2a9876905964c7a046c0890046023498f80a10331023603284f109da13cc09e8345035202342a987850e0e2042046c02309da04f40d48345055a16841848977014213cc278808900361c4476980e080cb06a43ac401b827a0d1423f8b4700ca006c23e92630e22064c96485a1055a11da032c47f068a14142a985030646107c03282ad00be167c83988b480cb106c148841c804713c427684f30352008c23f8759035e02240118065032213b4278847f168e13cc09e83450352141419185a90119019627684f108fe0d140d484f901be064c2cc836d1181008e27980a1011213c409e81a900460b6433d810f02ce0d1409e83bd06721d642a987111c7219941f2859906da21cc0324023827a06a40b480230672064427984f1068a154c3888e3901020bac046c26724cd02260d48ce480cf039c66d406581d603e44dd40558d66) (ReplayFast.packedGroup 6 0x2ee6de8c7f017633441fa864f1a9d03162b38565009e0e7c1c340bb888603146a783db1b0230a42de80bb1ad60fc40bd8dac818b31fc6dc82771852110c2b38c410f9e1e4c6bd83e31ad6022c6c040bb805200f42b385650432013c1cf91a707060e1a041c2d901b9017e1648e6680b739bc74383e31bad009e03e9178803300640134033a36a049a00ec1a909de017c019857d0312016c041836f06da349c008859703160f3421180eb0352016c02f84ef006615f40418d27031604f400e847903120dbc008836d0b2e0f341e8864f0501020e041803300b6112405081a909de13ac2c181890176007427981950d5e225406282fb0339031600e87da810700cc0d484eb0b0606242be801d09e605a41db814c80b70284019845500b6160c94e405b8066028422a84f30512065400e80330afa05bc0d48169027a028419f825509de13cc35781f709d6160c0c480bb00be052c02d8895018a193c1b7836d00ee066400785af0b2e166418e808301ba03bc5b181e7209903be0cc80c503d604d407783d3092e082202dc4ef0142016a14dcb5b06562dea0fbc0330afa007411240bb86460ebc20884550c7602ea0c4c01d02e900ce00e803302eb151c076403380be13ac2778057006502a61f783d51e4d015e4398143111a0dba019c1750cbe017c27984ef032a028402b886516c602a43278033157e0b044f240a9814213cc02b805f10ca02a40ca84ef16c619b40bac4f309de0efa0a1c87300ee2c4205dcadf1a2e11f2033c6db1982173a02fc195017615f427581a902ea0ab42a3857f03ee017c20a814280bf13bc0d484eb02ea0ab42ca836d017615fc0ca854700be0e8c2be830903ee0a6c00e80a1009202240334175817613ac1848547035206542bf84ef076a00742798189027a057c1d1800f1c3a04b418a871d076e165c5f282fb03be0a140148174862b02ec2bf84eb032a151c09e83a3001e38740a641f787260e44182813d0e2502ee00e81a902d202ec2c184eb032a04f409f83a309de003c1b78062817713ac27781a902060e64693836f06da062c09d813f001e165c1e688b4803b13ac1e780bb02ba0074081815d00c70554071401d817605741e780e302460f3c05d815d027e028427984eb0252040c2c180ff069e1d840c58063076e486c0fb801d0892082a05dc3cf01fe03ec050834f024e099405d85470afa0c5437f808116810c5600c8c0a817706a427583e50b3e165c07f80fb024e10cc050834f04ca0f3c094812309de0f9c22a858301ce18d402e805905c60ea437f816d161202ec471831487cf0f3c08143e581420d3c07d80ff024e084c1e780e2805f3a3c816802f22890f4e01c8698878302841a78433047e0f021e8c74104890f3e0808c2a878319c40c3439380be0e4a1dfc1950d5d09fe0c2827e877b285455288b9155106be075829719b504d609a81af091219a47b68fcd1f961e747d441af9f8a0e947d340c5a45e04d40d78df4816b031405a43b9818a17e2134c0c504d1067e062819e804f031401343b7818a24021dac0c50abd0ece06284a6853b031414e4161818a05821d8c0c50b690ebe062847a8753031428c43a3818a167213ac0c504e90936062824c81bb031406e439b818a181a1c4c0c50a390b7606282dc81bf031406f437f818a22da156c0c50559097e062825e824f03140934379818a23ba1a4c0c511310176062805c80bf031402f42b1818a0ac206ac0c501a901260628048868b031426b4323818a13e218ac0c509d10c4e0628470861b03142234305818a10d2171c0c508510b5e06283ce81a30314068418f818a063a0c3c0c5030d0b1e062857704a50266560809884c713cc13142c380220084128426180220982151c56908a1061611581d303a20612133c0c504cd0a4e06281a90edd0a2606c825684c3008414942518cfe0c320aac40702a90916655867c84731284534420f81420a8a106c239041a0fd4289420d962a080c1078227041a48fc820420f962a080c122820f247e3852122cb15040648fc72e4239a49208e41078dc4847349246ed41f3869643420a7c0a113e9027e04f81f3029d07a618986d883b70f4c10541d99f1a3e3c0ec8f8b07de3a720eccf8f0ca63e3c0ec8f8907c63a720eccde903b63d440ec8f851f1e022c7c384af04ee3a720edc31503b33e3c1fa8e9c81d3139407441bf814209ba0c2c23d058d053e1228243018d03de31d8d1481d3134c0bd857d00da22cc30685e281a7170419140c58eda1d6c32e8349030a27d204ac0a114c501b62be84b30856103403684f50dd61974062406d896615f40bd84d30856103426c806d040a103c2cd80a108b222643b1937f0bc61cd41bc80e680db19cc27e40538e521cbc0cd4033805240848be8e8122f644dc32984ae801b03dc72f8f17016e3c5c01990d902a203a472f800d223e089c144400d829e41940698e5f01ee00b4074911f0456410c2e9804d0052080c01990d91e2e00340ec806d0f461ea43d391cb0f7a1ec4982809505ae01ec88287c9086e00240e99201037e44540299123096616fa0ecc0e921b2003478b8e5f005a447c2e9804d036e232c1d6910d03b21ebc8e5930505ae4dd4882835700f61e4406680cf11da42020ecc09500f64dd4882414f81a6397c07b802d223e08ac821804d0406130c20140d39cbe)))) (q (q (q (ReplayFast.packedGroup 6 0xf4228857d0079027600a803107ea079a046cc430cf21b640f4833900361aba025cc430cf242e40e185c72552078401f8d31011a4bec17e809f24b500f6018801507ea145a00ac0050b36005201dc02900560dc200ac031013a3524018803b041230046a18015074a05ec694403b807a00ec01885670ac615942b0804b175e2ec45d0844b13e2023c0ba8a42809702ec018809d007a15f402580050966158400280bb0076322c0188a4702a216ac692404b807a00142b18561009615f45da854d0a9613b4357404b8176030201ec0050b36005201dc005007a0314025803a818b00141b980c18062027669e83f71a9100ee002803b06e634a201ec373002900ee01d8d430ba20e143c9886b1a920304600403b86e60012018c005007630bc018837318a500c601d8c2f0a42001463c83f118da01b462c8be7006203141cf881d0f5a04a48fc8c49040608749548c3480770274629803d007612cc002409d807612dc002403b800a00ec6368c7907e2027205dc59b000902762cd8c528077001401d84bd18a500ee01d848f18ce14842be80050cee31e41ed8c5f0956140c67f80210aa61354397839a80772f9c01d8c590a42012e0368004807700ec62985210ac20e7c2be8baa807712f4002c5670ac602ec002803b009630bc04e8ce7186a31cc5f382d50f9e1e4c4188d7b18b20dbc1b6800f0b2a0e5c20c84d318cd0276002803b026a00140258c2f017631e42b1809d051e30d204ec64f0075012e8e8803b800a314c01d8005007b31e41f88c6c80770014629803d185e001463c803b017612641ed8c5f009615f40bd8c59013a319c5e1839f17cd02762b185610942140c5e2403d800a31e4025809d186a00f4633857d01ba12b42818d1b01b500f601e800518f202ec24681ce813b001463c804b01760274633848d08d620cc1ed881718be2f9c062817b18b102760028c79095a027406d80dd87b6317a06dc005189a12b402585630ac2140c34087dd18fa2ba461f8141188a0c4c1838581173d012e2908005800a145c02583f70ae5012e0028517009611141f18475059e0fd400a409d81b62eb2025c3f5002a0fdc4568572800b03741fa80bb01ba012c0b9864f000a02740fb81ea813b193c22d85670a3e4de416784a90332324c1b6836f013a35dc2cc8c0d00261f3c93187931af6134c0ce400582e6012c00280dd017606b46b8846b10721f641fb8d7326f2193c649809d197506b60b9804b000a037405d85630116193c12a8239043206b414483f705423644661828f1c3d0a862b285610a961524156428989ce08620d6c4e3035908662b280771b2e086460941ad8516193c06e85670aca06b43328bbd0c420a0457a41ad811615941508449089606b41448a070c322812144c565011e295c30c8a54835b151c8da81ad1ad908e62b385630aca158411c8bcd177611242258bcf1402186c30c808f160a2f4c1b48a50847308e416083f705110b062718076851315f46c842558c9e207440c87d90f3611ac1fb81991b2202749bc8c9a8473158c2b08e2682e7012c00280bb01ba16e42b185611a5e08e469c83590cd211ac3cd825508a2101c69481730012261467886030b2617446a14173809634bc12a80bb01ba08e422884070812102c00283f71a7a05cc2b0850b051215245fe8a4d011e02844fe428987ee34f42b285610512152c27382ad97ae294c30c808f17aa005c50142899a7211ac41988171a520a2466b879b0cd20d642dc85650ac215744ba8bc11796341438d86150c4234942c98b0104f6058c2e5829705c5095606e83f70afa34f211cc0dd04720fdc69e4239809634bc00285630ac2140c2be84a1178905ce0258d2f000a037405d8cb107ee34f412a8d390a0605cc11c8d0682e702ec65880dd000a012c69782551a720fdc69e91eb0faa21ec28182770ac615942b0887d0c3205cc5ed8bc709c62f3a0b9c5030d020a040b94255806a073e0e7846a80970f8c06e4005890a02ec06e804b04aa15f422882ad000a34e42488c8b01ba15f42288209081612fc09340058afa158c2b082090a061f74340840b0aa615540028b4719e20d145cf8163060e3492156c3f501b90a262b3856514c1095602581f701ba0fd469e420987c60fd469741eb8ace330c10491ea8097121467381f7017603742b391d1009607ac6618c9d013a08261f187cf1ae61e4c0458d5d1b4235ec60c41eb88b6339c8e88871059e38742cc801324c6134c12a820903d509561f181988413159c04e83e30f9e35dc6aa8b9d1819012e06e80bb03ee121467391d10aca08242488d91197a027470e8d9707c61f3c0258d710f26022c10cd3651aad082603b8c9a83ef0fdc06e41eb87c6324a06ec0bb01ba35240f5848503ee369c24b91d1194907de6738ccb0ace21c470e80770b3236cc0098c231b32498c16a84d30f9e2e746b341eb81ba35242b2856103d6359c0458d7d07c2369c2be84b1178201dc2698d9883d736cc06e8d490ace193c6658c231af60e0c16a40dd81ba359c1ee8d7d02f6079a06ec0dd1b65079e1f98da681bb00dc05d85630ac20e7406e83dd1786124c6be8d991b4e15f42818bb4833b35541678d5c833332ec66182cf1979062613b8c4082e7159c2b1856115ee1124587404b8096304a09ac4a318cd03be205812681bb0e740b991f10709) (ReplayFast.packedGroup 6 0x39c48b186d10cd218543e54189a096022c824411986b246547998dd91d523d1c7618ed101160b5406781b5051e01345628f2881a70dd407c83df07ee04640c480d31d7a022c75f40d381a600e20c4cf3901163cba08ccea501163a8a069c35d0442177c6ea84071ba500c62cd864f06ea03e449084b9232a12c424280a9032e0f8c08c8199006239ec0458e70806319a42428277112206d41f18359096212e4251822103121f3c4188031098e0c2426e86150f9a174c2f280d31ecd066680d808b202100c6018846d0116033c7dd419792423aa44688ec3019e4d8a054c0a903230284577826e815313bc327859b06da0dbc03b8849185646542ca85af001e00446db839709b2134c0cb8191033202a41f783eb1e7506461f78ec08153066c0c8865107de3d0416a87d30fa221dc3cb85f50b1600a4287862301521c547818413082a0ecc14e419b87de3cf20ccc21b06ea03e20cbc07706de003c1b68595072e134c1ba80f9075a06461f78dd6831f166c8be9175031e121425184b922de00e47df418f86da0dbc03b8595001e4ddc8b7418d9d0e37e474a80391d1905fe406823482eb2b5441f8ada80af015c43981431c3a0db410a8507002616642c4417384c2301a0b6c0a1005230e20b3c18b032d05760fd820c82b3251c0ac825c812f193404b41418812114209ac5371555048637988b30d92204a063c2f1018d04668b1816722ed03de2858048807300e407b4117a5c613d2088cec71d5a3d348ca80f71e7d043e80a8fb701ef1aac3eb87bf0f9e20c426e84190a5e4782078c90b0a72150450640ef814226a206ec9f5047a23a204fc39b01c5024e0938044811b102c0714059833607f2029c017069e1bd2025c28706b6190a023c059008e1aa42a880530096028412e8ce2808f011c0d4804b00b2024c046818701ba03bc025805902de03ac339408d8316060c39a8168808f014c02580a101f603fc091804702c210cc4d240478096014c07f81a900b202840468b4701ba03c429291ab02da04ec04f932517ba167c0238b8081e3012c02c80ef81d6027206ec04b00a602843aa87650cba338a06dc0cf07a500160029350813b1cc4395818e8127060439a847880a7014c0d4804b00b2028404981e10b8e1ab4414816906721cc4180822b031604ec31f809d04ba336a04ec34f170203ac1dc40938126014c02a8829035205a40c5805902de1cac398830105f611e402580a1069e1a8427384b7008a05fc075818d04ea07d412f409380aa016404993730089024e02a8053009605bc0d4805910520c045c0827102d204e405080930dae251c66d4055825208d2029c04b00b2154439a872f00a6015411a4093809603aa02ac05502ba03fc02c80fb0e6a012c2a8872f00a61ca40d482fb0242061c2198379045d015602c8735009615440d480a11476060c94b87c70dde2e0402a80eb035e2114339405383c21f1c23480eb0619012e23280530676016402592a90f8d012e029831706d20cec02c80a1069e012c3c2872f01ba19c417c809d0f8d012e029831703520da419d80592422036c3e3810101f6012c141800903de038c394815d06f2024c9448b8081b708cc029c05903921544232846908ca014c11581c900b21cbc1b480a1032a1a74186809704c20afc06d405388ca01642e381c90e521cbc2a8833b01420d3c911935300220a0c0c1805301de1ac497d8b81061a2d1c08b40538e5e0d3c2d080530b92076a077c2dd09f5037624180e281b703dc5a040ad8aa22e0204ecb81012703fc07d810106760164050834f050a0a0c954804b168e024c37f867104a602b40b0852504a1024e00c828280b3016419d80f106d202840ca873f05061fdc04940598142016466d87870142065438b405980b2027439f882902b603ec07f8433024d03063c285e0813b0bd402c87c70142065406080f706fe1cb4399854d032a11445c5926910ca247c26f809c81831ccc33080a1067623a202cc05906760304062c0a111d1030602c833b1179016607880a100b20a14474405980b21e1c078865d067603aa02cc0a1032a116406d8059045603040508195018a0cec5dc84f505f627d413f92690231031632780eb018a336a06dc0a10c9e016411580db10e623a402c80c10142065419d81d1177207e427a89f509a6043c12840db8c9e028415289bb04c22322062c29524d2115c46040c18602016205ac0ff0525027e67192531349027614683890e6d016602c80a119c615bc45d4059867603c40508059041603fc07d8433067607e42c281110e49016619d80f106d202840ca873f03f2060c14187f708b2208c4604021897606f42e380b500964aa40f08191007e04a4176805923be041401082830466062c1468201014649943594059814206f409492a903c200fc07d826505060164119403d81422712018d16322ae325c7d94015819e122c9b14005807a00142be809c800b027c04e8015006200142b0808f0182005c4f98365096627f2060c1710079027e00a809f0ac202740028a4706ca12cc526409f813a0304062854b013e00f400a8363006215841ee83f51afa329420385031ace161c5d5839d1b65031600a80050ac615845da8365071d0306228803c813f027c018801507ba0fd46be409f813e027205dc01d23bd027e01e857d007a001426084bf01de)) (q (ReplayFast.packedGroup 6 0x3fe329802915ad031e8d9823f018d03ee2de821081c303cc7a440619b9e244c9064035850205b2011c061008e0184011801d0069008e030801d00c20d84011406181c2018418d8a150a822aa2070c06109de1842030c0e100c2284430f80a10e0a14fc552851f155e47d4354825c81c3284429f84ef150903562cd828a80c315c405080610f0e1c5a030c539142614e450d851f0ae21b3c31680a1133210fc2788705080a1164030917907e2166c32a4061a3ea0ae450d405f85e6017600c87c6806719b47848cf900bd006600c80330502035200cc03301aa03ec07f81a900320f040ad82848033018402e810101fe03848e685970032094a070c05d19dd0186019865b01a900ce02e80d500c203ec07f81a903be165c019812301c100ce03080ff03be165c050923f01f60d3c0718213006503860b28161050610cc163405d8252017406a8335027a03ec07f81a908660c84449867b0e16038202ec0d5066a0a0c06a8335027a01840d480a1069e090c37f805d0416039c91f828481ab05b4030c12900c103261958b5c816b0284064406180c202d409181b7054901861198309022a018205ac10101fe06a411a823319ce048c030805110e602d406a834b003d02d605080fb01fe00741a7826508a1018607d80ff01420d3c03085df04ca02d20dbc0a1069e096c19641af803a05c20cbc01d0142065a0d6c69f1e3d00e62448038834b06f42ee419d837a0ee20cdc19b1f963e742438fc48337324424a8d9e83331244198418d8a6e27020c4c8bf08b1054e7989019082e09dc8b740fd8c9e08d202cc33f008e0cf202ac8730afa055a01fc129007d01061658872807f062402a800f0142044c01f82e905da1d543ae8059253a2a9a01fc0a103122a9c0a9803f01fa010407380ff031201540a9803f001e09e40fe863b128e15b202ac18d007e01520cbc459020506360c6818f81422a9a0c6c03f02a60a141928041001e04a407388d503fe4be410b865f0c122a2c21282e71009062601f823482a704a401f823502d905461928290826b028427989ec821b18ec31b8639021a0baa098c029159504664028ae282230294113805e821f24b456740f9a1da43a41fb8f0681230a14075401b811e02445114005800a13b45bf400595ae00145c88047147202844f281a300362d5408781e302224ce407c87f30fe219145c587fb1002176411b8b5d023a04c418583508223006c5aa8ad702222e2c12082f7026600145c882d103a608d2088c01b16aa02844f2811116dd043e05089e524d22dbc087811185ee04cc2798b891ba22d9a087d26901f302844f28b6f098e2d9c165843106ee1154859401b95ae23c40f682f10035034e0f682f10496006e3c081d30459001600284f31711001638a807316aa02844f28005147213b45b38b7f11d23744069823d17162dba002c571014209bc1438047172200745c48783014227940d2801b00e62d745aa86fb065614dc2bc923b10aa2144429861d1086220439084f116ee1a3405089e5128624fc2768b6716fe1b046e892db06fa00142fe863310c1034e5c882c516b9030e4fb89f913e625ac4cf40b9a5c2108a02dc0470aa5013673d88c722e5008e0118135155900d66388ab10a7a2a92018d13d230a0e947434001a3a2016c018864f006a3874258800f00220db403b88490b2a3cfc8128fc7230a3a1c6db839705aa088426c87d70f561ecc061804d0c720004045840f032e456c872807b02a200ea000d18522de02e41d6800081873cfc2be916f07ae456c20983b2809b193c018805b006a12c470e801100ee0db42cb91851d0e409416a87d30fd6088479f80b7009a030c14382bb0cb205c48b740c3849e05e441b855c809b3cfc74380b700520a040354035a3a2016c018859b006a01348c491851d0e193c81282210c9e409479f8fc70153125c0a986670d55013601a805b0062193c2cd8077090a12e40618309160e465408880a91ebe383c8198fdf0cd206dc02680d3202a022c1f6901e81a7033c1ac807b0f32179a054c0770972193c24280310b3600d4061805b06122c1c0889195031a01dc25c84850062193c2cd83ed07c2063c04580a88187139c03b40a9a2ca45a4110810e806b016c018864f0b363d14815918f230201dc334848509723f348c580cf006a131c23688390fb20b547464035819e0d64327902b006a06d4184905116363a3402686ab0f9e20c42398791083241bc03d84f70012458202dc4d3094619d2018c0a90c9e166c018836d06de01dc61591950b2a003c1cb84d30232034c07c802900b63c0c7988f3d1bae1c6c04582210ca6143c3008f2680b7193c0148077050a016c0458e7922da030c32f880a80b70a14014805b016e01aa069c0a9006201dc424836d0b2a0dbc007839709a613646db801103323cc41f1914d1c36104c06983b303110666054803100ee21241b6859506de003c1cb84d309b236dc207840d01a6065e2be818986fe0a7208cd1711e82022c1f1915c81f33b0480c808b07c6403a018c4b1094602a401880d381a60f7c1fb8f2701163cc2069cf3b22d60f8c04591568063166c327837501f2248425c919509621214054835901a600c42718309163604641f18199036a18143e787d70fb21efc0c485d3032e022c73d91771f76478402680cf10dd065e0da83591f66) (ReplayFast.packedGroup 6 0x1ac08c810702da031432f80eb128e0c0406c82f300520064511832f01e303c42b588fa80d7041c09481610052041c0b68301018a03ac4a38149065e0464045806b016e17bc273810f1e150586014814900d604640b68107018a03ac4a3832f01160c0406c80b709ea030c258888e81e303c401e414983520464083816d018a03ac4a3830101b20bcc0149297147604fc1c0411982da041c06280eb128e0c9432f842506020364179802902e9041e08380eb262e0312083c133018a00a40b6824b026a1b8c94e87710cbe109406c92ff01d6066c00c8149046a08cc970810703c607c414b8181037a185c192805902c2046415982490d7a4ccc0ea87f10412221c1ec86df0942043a0cdc0c502da092c97f832f0686030c11980f90cbe05b411a808b1b620eac447839503de064e1f190ce82ef2e440aec2b9043103963bd87e700ea2e4c0cd403582da083c01a823d23ce026c09981c1032615b41a0882b247e03940ec815d05e60ef427382cb003e030a0aec58f016e022a01ac20f11c200d491f820f1716030c38f81f710e5026e04d818e8237014406140a783ee029a04dc11b0136070208dc15d05fe1e2c32e86350c12343c0ae8845117e1b7408d821702ee09f20aec6091a1e05720bec74104ad026e04d84f3054e18243c5816d0186343c5cc865d02fa29ec31a86390dba011c27d833714e60bcc1188f54813713cc0d182a70ef213b427880c30f16343c32e865f02fa29dc59286250c7210942998a7301360eea132d145200e3ea4436913880c301841f4920c81e310940788d9c84c311040ff425f8c52086a12ec1fd0bda01f20b2c43b087207f20a1c2f31a4503fe0a180fe82b7050c0ad40c78286031a050c0a102c9096e0a187b881bb028406e425582861dfa129c0a106cd093e0a182de817f028405f424b81422432078c0a101e1090e050884e847f050c1324239814220ea0bbc14302ed08b60508908844f050c39342218142277210dc0a113ad086605089e8842b02844ec421381422752108c0a113bd083605089e2841702844e54209828616b2100c0a1139907fe05089ee83fb02844f241fb814226ba0fcc0a1133907de050845683eb02844f0414381420d3a02bc0570b46050a091c32f02461cf20e6ceb7039903fe3c585c88117393c07c81f91c8637340fb81fb050a03fc0758845262e0f8c723808b07ee392c16784b103e907ee0fc864f1c8507e66e683f51c9d07de72781f71c9103a636380e883ef0fbc6e641f58afa2a3a0e7c08f148105665cc815926e647d2056c8d7015a411207cd0ed1e0e073c876807d01f20b3c45690e283df2e9c00f41cf87ea435a0dac4070cbd0676547826d09e9042e1fa8e76807300e41b1810a831312cc0b08b810339054e01486e282173df4061403983123c4401c864f1d7d00e679c8f350186073c0f08ea50d56054c01c87d70f7e17a479881b503de134c08541ef88fe30cc77541b5839e078475286ab0f9e3c440a980390fae1efc2e085e91e6206d424b8f33059e3c9479b83570c02042c15e84d31d9e11fc2e9930f1dd500e60e78f110962128c01c8f328313166c7884153805a375209ac7fd253904c618483970bb62292084c5b70c61029e43980c2804f029c98b802681f7170407d4027804e0c040c740a7804e0c040508aa70c72005c013c4f30142009c25e8188804f009c050834f23a24b8405380010841029e31e86410ece1e52013c30f09e613c427686d5014e114409a810902a6009a084c4f308a20c3c1b1813503c220840e784ed09e2029c36a8109203e40142d888a11c1104262798451061e0d8c0f08821039e16dc27684f1014e1b540848f1b11423752084c4f308a20c3c1b181e11042073c2db84ed09e2029c36a8153021204c20a9c2cf00ee054a098d135114239fa084c82102120f8c7a991248187028441382a50c764be441382a50c7604c40b681f5128e197c2128b9905e607dc061832103dd030e4138131054a07d432f84251a1e0bcc06182aa83ef209c09889f3056a2a720fac827054a4c2441382a51a1e209c098816d054a4bfc54080c300320174970925304f6085a061c2b50185031e0e881d303da031a0f9cce7046904c609882a51a1e197c06c82a3054a343c06c8b65054a18ec4a38d0f1732197c212877b03e60c8447c880483e71dec0f7c53b1009076618c81d883d741b41fa8ede83670c9414d9297036504f61e383c90b2e228a012c32f027a00920f4c44f03cf01f473341e1a3a20722084c10b07c604248a841db8ada0d0a0e7c1c90c9e39f20e4c65f0caa053c88581c903b6073c5a081e1045605ca0f0c1db04063c441438ffb1a3a1f4c3f582bb016e395a0e7c14f039e442c38f81db046a072413d81f32151076e54682271cad073e78888730142395c05b89d883934434885865f01fd070e808902b07c63b0a0dec019105106de7808e9107ee3a2c25882cf00ee3a120b2c70f011e226a0b0c72f2469056e3a2809c81db006407641498032499a0a2d18d1d1e0e948a2403980723cc2091c31f0e0e0cba06fc6db074a377a048c7851c55021e258855c802f197c22881b10f1e0074327801725f22e6494e86350afa166c27584ef028a02441b6836f0b320044009890901be0f2c024851502921ae41a1407f80fe021c211411583164c32080c45b1791))) (q (q (ReplayFast.packedGroup 6 0x109401e804f00a60bcc324809904962014192874e80c3101c015c0c30056055a029c85f128e02d4035865f084a013c179803d0086217c4a38053100a038c05f812b0252339415740538c920262027c235038a08cc02180330236010c42f8233046a0714019804f00a633e4003405383ca030a027c189008b055c06140338cbe2e9c071806d0065010e027804306020112027c0fd00060bcc454803d0c92193c0a887091a460262022c903117d00f6038803d00e2030c3c78b9909d60c1402a403d8c9e005c11a401b8362014a00ac4230ff2038a003c0450c9e197c00a800705e601f4027806101e6006c1408d01128e4be4043401b8052197c21280eb0036288c4a392f9041622e401e40618006001a027c04502b2005403e864f0cbe030c003800b002e102c0a880f9009206ac1a14045802a030c003807d124e00ae005865f0afa10ac0a0812b024a251c1e283b0802b030c00a802b1196197c0bd89268057166c8e88fd10c9e038481791910056462c25882cf00ee4612015c203015100568b28e910186080c00a88cb0742451c327859b009e40bc070804b01f6073403d84b11c3a10ac43887cf00ee004c1ff85990f2620548c2848124c613dc26383c30b160e3200ac00103cd001e0038f49000e030c119807d01fa1ad45d3865e800f00ac06180070406005403081f300890186493918b0c9e166c8e8902f232202a47e840159d220184493918b0c9e00042cd91d1094640bc0188fd101f60052030c4b1008b079c353817b119500ae061823300fa0fd432f8ba700c201148e381571cba43dc015804f06aa019424284a1096a12cc8898f9d03ca033c0cc80f509ee1edc004847320c5019603e865f04662e9c0308045238e030c0ab842b081601540a09317128e13d42ae84fd06910116119807d0cbe2e9c06180fd02ae0154215840b00ce019402284bf0125019e07e823300fa197c5d380c302ae12d4022806583a201aa030c23503a601aa003d0c9144e01f41fb90c3059e387443880072181016e5d3805080a7044c012812c809701f4070891d07c24592012c12909de030c27580251856039c1848054807f15f42c189c7029a439c38c81550816012a012c4ef004a47441fe81b1003a15f401f808d05ad012e0b38186806f0e6c37383cc804b4744081802502ca030a012c57f09de02ec8e884f309d6078401c804b004a1514284819f02161abc5b18746804b00e40f0803706a613bc05d91d109e613ac00e8009004a2cfc90681eb07ea028417281b900f204c401f9135020a013c065806e804b4744012404ba2a60782010c09b0186008402583010181012e029804b001a1cb41bf82670d8e08cc1848171004e21ca029c02106021e52025c7850e85003600680910043008437782350135010e688809a80431a94673804b0d461a7437780210086077c8e2805b25c20b840a7402180861a94023810501ae0084093404b8d46010c0ef805b00a61a74372809d02b6012c377837b2426038a021c6e500a60184021815b0022027417580e280c31e14029801100861b9439e8705013d014e013869d0d460184029822709e6136c05340618e520ac202dc69d0d4603fa020c21f00810166425820c80330064044404d803228ea002c301000901062d98066807710f40c64015843a0052016c01904a9002e023800a804b2da40e483ab00c1002e001800b004a00740b881bf000203b4217804c804b002c00181968017002c006c3010135002e2f7802d00160e9c005802d000605dc69b814f0472139c020400b80060bcc00e81a9003212c4005800d036634dc0bb400b80760094005403b803a000c0df400d837e04cc0068176805b000c0d74025860248d4092800305e6009428f83250712348c00e8259016208340fb8904804b0c0491a8003003a03141429197061e0e9c0fb9269029d002e0c78003803a095c00580590006057c0d48025003a0164001800b005a0bec0af804900d6095c05580b1015e152c2a683350cbe103c422819d047e074411780a3050100b600e805900b6197c061801d04ae0164001815f00920064205840f09621bc435a88cb064e02940f383f507c602dc0ee90f0804b0c0c33d80b1041d00363488750801700743a5400380b200640018047147604fc1314003805a016400e8257004a006451d80010e3a060c706806d0186002c09980030be2079a005c019030206a494b93270296080c17d85bb059a002c052864b03ce0eac20080cd17fe328c115800d24d20b1c41a402d8cbe06a400c81830302169c04185fb004a000400e825700b2052c03684070186002e2dd8133014a192c0f3866d075600b42f284010376308433587bb0f821f2c3d88357001600ec7874025803a095c31c80590032009451d81150b2e21c2012c01d04ae030c31c80191476060c08a84230c1e182c00f8283015a009202cc01902de00640d4805902d2089409c813b01b2197c03282810456074412d864f003206a40b480e3080e1d4a032c01d00b2036417d80650032089423c827b045e02cc0d4816901e205fc122825681e304e41288241008a095c000811481b3006402c80ed044a0cec19282f3003a083c32f9253084a09ec286842f0dd1016602c806580320192035c16d020e0c0406280d9023201ac087816f0cbe03ac4a382f3065e00a40788a22821f) (ReplayFast.packedGroup 6 0x4bc10d400d801a001415c81f8804314c4016400d801a005e143802a801b0034002800f85720802006c00505720034099800f00420862007c02d0342001400185351b46214c440871506661c8c005821b001a04cc039821309da086401681a1000a000c29a8da310a2211c42a8843029612141088529108204040fa400d805a068400280030a6a368c42e8807001e005c0068a20802f002c36a848500560bcc0a58011012a342c2b481ed11a646cc3fe876508a2199414c85d7022e062c102401185720012007c02d000a013c34883330699003615c806b00120ca410d4005832200a401e8015005a1e0c0028013008e008c004802706be005a004c33700110016014803d000a0c940048040800b002c0158005005200f401685371b3a0bcc0698034800b00a404d8005005500260178282800711040268214800300e42be80010f12000c00684ef034a0a12001c001001a13bc3c481950e7e22c412785c502461a12000c039001e0044000878909d60c2427984ef001608ac4e3806b0186025c02a805301aa2192000c4f30072003c3c484eb09de009439b836b0e32439c00881250362271c9348033000200e4277807705161e240ca81670092102c004852d006204cc29382a7000500ce01c84ef007d009627584ef00724dcc019937300c5004601c800f004a004427581b109e613bc00d92e1006e0344028840900960b6a028c78909d6006c27984ef04d100de01280110f1213ac2778051003613cc27787e70d0500463c484eb09e613bc01c8c2b0b3600041b780d5001e006c9708719002200dc2114053850201fc0bc40518e6e0dac14f403989de1e2497184eb0072030c1b28057000201340e4403989e61e240ca804500a210e401c84eb25c608840478a4f0bda2da4000805680a3011413081950072073c0ff404f82ba004a001c00304b9013600181648097000c072404580062dda021c0031519010600180c8807b000c56b4035800601d2002c003000900be00180dc805b000c02c402b8006053a013c0030239008e0018a38803f000c5aa401780062d7200ac00303f9004e0018b90801f000c1fe400b8006063a004c4eb0afa13bc1b7807700260934111400786760032001c00702da003c00480070006071491f8b41166e038c107809b018618ec181800b128e05344228b99022200d421580150aba22ac1354003801e000c1428007003e005c31c894703b6083a00fcb99108a003c0018281046e002400388f503d2083c97f823d0af6013400f400f8012003c7848007108a2e64107857b001200040be400f8012003c0f38009001e038c07380270cbe030c1d283ab05de01b4184866d01d233e2007c65f001200048e8800f0056012a007d1d10002193c013865f0012001c1148023001e070c015c42b0c7202e2007c007004e08a4011859b0c9e24848e891950002197c004864910121f443cb802b0396450c8a5842b1c3a1b6c0208741001e04cc2e980bd208d00ae000859b0c9e47448ca802704522484003802300560024324827707c612bc8968fa322521b6c1a38e1d096221c40999127002616643c58d8d24c500ae32f8009000e00ac2e985d11d9a06b478e813308561e2c3a08120805720243e887970c92010408485f501be3c8a013c84500120294780859b026e04cc36d8ddf1a9a3a52004c009004e0174016802f00e200ac01e8787010d00ae004802f005a193c01380710b361cfc3848273005500f6016802f004e01c425e84b1038d00be01686390cba197c01380c3005a102c3c3800901ce010c31c800700a207bc107816d2582017c5a84027805a002401480070c92009c021802f007a197c205804524a6219413d86810a161b2c10b80c304a61ad446588ff07ea023c09380b71cb2036c3784045800e083a021c1b5005900be013802d0cbe101c0224027801200bc0de802d00e200bc0b19379001212c40138a66805f00243278217005a01c40158639128e021a015c007005a0024011865f080e030c324844d115e166c0a2809b04a604cc05b86db008500260168639262e001c181802d0006197c2058407001200ac0388029018647442cd804900a6121425884a3005e013c070805b23163b847e5823b0715016e003802300d2090a027c007074a013c0118264805f00b403880090cbe101c205804900a6030c2cd91d1005600a4017804280a702141b684f50b2e091c682402f800e12c4251804f004600bc7058df510da3a0a027c5f1026501365a88142808706dc0704009807a00ac016865f080e102c140800901ee0112015c65f005a101c327802a805b19940168281007b001c0b6402d800e00b4003831102e600f4040822d0d2a0f2a01ec043000e04f491f804d05d60f2c2cb85a70e1a077c007801304ce01240928303028e0b4c08f803c809b010c04280488087001c327802d01cd00f612b803380aa030a016c10d0cba1e3c12b401f943207ec55881d7152d001e021803d003e01ac0c2822b23aa47b431d827b0316013497f8b5101160b0c02780070186301c44783950756064a00fc03d0c76343c09a805302a60b0c0218317005a08cc0e2804f25fe4c24061825717162e3c13d803316a2007a029c233009e197c784805b0185010e0218234809f03f4327804380d600f497f80030ad900f610380430cbe013c02980610cbe)) (q (ReplayFast.packedGroup 3 0x3bc1098201018e15b2003c4ef0005001600e8003802200340028003005a003c0fc800711720864004821b0652090c6ce40078056002c0038011001a0bcc0698094800f001c00884f10441003e023802d001a069c00880050432003c192833504361bec01d400f80220864016800d000e0884002800302d607d430c8c830032086a006c0291ab20012003c0050052356400b8005001e0034003833524c1001e0068047000e04cc016801104be0862003c00d000e004410c8021005a001400181a71b46214c4408025064a0cd4391821a804b005c0088201001a001c10c8021005a001400181a71b46214c4408283047a) (ReplayFast.packedGroup 2 0x1415c80090016010c00082fb0036000a000c133003e000c0008013003a008c41780070089002e15a8005800a00262798002800b01ac09980030002086400281f9000e0884005800905f620bc10940098266000c00081f9002a086415b882f0552))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28562 : (runProg 6 (evenMask 217) (s28562,get4 s28562 0) p28562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h68 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z7256,(R u1 Z3 1)⟩,⟨Z969,Z4889,Z969,Z969⟩,⟨Z1999,(R Z5991 u68 68),Z1999,Z1999⟩,⟨(R u49 Z2706 49),(R Z6752 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R Z7595 u118 118),(R u65 Z233 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z5225 u26 26) u90 90) u100 100),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2134,(R Z6100 u70 70),Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R Z6868 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4260 u26 26) u90 90),Z7744,(R u76 Z498 76)⟩,⟨(R u76 Z1440 76),Z5399,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2319,(R Z6344 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6984 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4684,(R Z7838 u118 118),(R u79 Z743 79)⟩,⟨Z1783,(R (R Z5575 u26 26) u90 90),Z1783,Z1783⟩,⟨Z2494,Z6627,Z2494,Z2494⟩,⟨(R u63 Z3272 63),Z7110,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,Z7277,(R u65 Z28 65)⟩,⟨Z986,Z5073,Z986,Z986⟩,⟨Z2028,(R (R Z6022 u68 68) u118 118),Z2028,Z2028⟩,⟨(R u38 Z2773 38),(R Z6784 u68 68),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3883,Z7633,(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),(R Z5275 u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2163 108),(R Z6158 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2997,(R Z6892 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z594 76),(R Z4332 u100 100),(R Z7767 u116 116),(R u76 Z594 76)⟩,⟨Z1497,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1497,Z1497⟩,⟨Z2349,(R Z6486 u118 118),Z2349,Z2349⟩,⟨Z3200,(R (R Z7007 u70 70) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z762 15),Z4764,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1824,(R Z5762 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2531 113),(R Z6691 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3345,Z7136,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z7359 u116 116),(R u65 Z70 65)⟩,⟨Z1053,(R Z5150 u100 100),Z1053,Z1053⟩,⟨(R u38 Z2046 38),(R Z6044 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2849 127),(R Z6828 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z4034,(R Z7675 u116 116),(R (R Z401 u68 68) u70 70)⟩,⟨(R Z1259 u26 26),Z5323,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2181,Z6218,Z2181,Z2181⟩,⟨(R u63 Z3037 63),(R Z6911 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4410 u26 26) u90 90),(R Z7791 u116 116),(R u79 Z656 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5491,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u38 Z2368 38),(R Z6558 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3229 u118 118),(R Z7026 u70 70),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4793,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1880 38),Z5839,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2550 49),(R (R Z6713 u68 68) u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7157,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,Z7445,(R u65 Z130 65)⟩,⟨Z1083,(R Z5198 u100 100),Z1083,Z1083⟩,⟨Z2087,(R Z6072 u70 70),Z2087,Z2087⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6847 u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4204,(R Z7715 u116 116),(R u65 Z449 65)⟩,⟨(R Z1367 u31 31),Z5346,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R Z3096 u44 44),(R (R Z6943 u70 70) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z710,(R Z4574 u100 100),(R Z7813 u118 118),Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5531 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6590 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z7052,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4821 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1933 38),Z5915,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2645 u116 116),(R Z6731 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3517,Z7193,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7262 u116 116),(R u1 Z12 1)⟩,⟨Z973,Z4894,Z973,Z973⟩,⟨Z2006,(R Z5996 u68 68),Z2006,Z2006⟩,⟨(R u113 Z2739 113),(R Z6757 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3860,Z7606,(R u38 Z251 38)⟩,⟨(R u24 Z1130 24),(R (R Z5230 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2142,Z6122,Z2142,Z2142⟩,⟨Z2966,(R Z6873 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z525 15),(R Z4276 u100 100),Z7750,(R u15 Z525 15)⟩,⟨(R Z1470 u31 31),Z5405,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4700,(R Z7842 u118 118),(R u79 Z747 79)⟩,⟨Z1788,(R (R Z5581 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u49 Z2509 49),(R Z6647 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z7120,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R Z7287 u116 116),Z35⟩,⟨Z990,Z5099,Z990,Z990⟩,⟨(R u38 Z2032 38),(R Z6027 u68 68),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z2814 63),(R Z6808 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3918 u26 26) u90 90),Z7645,(R u79 Z340 79)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5297,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2167,Z6172,Z2167,Z2167⟩,⟨Z3008,(R Z6897 u70 70),Z3008,Z3008⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4356,Z7772,(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 Z1503 32),(R (R Z5426 u26 26) u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2355,Z6535,Z2355,Z2355⟩,⟨Z3209,(R Z7012 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4770 u26 26) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1831,(R Z5769 u100 100),Z1831,Z1831⟩,⟨(R u113 Z2535 113),(R Z6696 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,Z7141,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,Z7373,(R u1 Z89 1)⟩,⟨Z1064,(R Z5155 u100 100),Z1064,Z1064⟩,⟨Z2064,(R Z6055 u70 70),Z2064,Z2064⟩,⟨Z2859,(R Z6832 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R (R Z4136 u26 26) u90 90),(R (R Z7685 u116 116) u118 118),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨Z1277,(R (R Z5328 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2203,(R Z6226 u118 118),Z2203,Z2203⟩,⟨(R u127 Z3051 127),(R Z6916 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,(R (R Z4416 u26 26) u90 90),(R Z7795 u116 116),Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5508,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2380,(R Z6563 u118 118),Z2380,Z2380⟩,⟨(R u63 Z3237 63),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z886 u26 26),Z4797,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1919 u102 102),Z5847,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2577 113),(R (R Z6718 u68 68) u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3460,Z7162,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3774,(R Z7459 u118 118),Z160⟩,⟨(R u24 Z1088 24),Z5205,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2096,(R Z6080 u70 70),Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R (R Z6854 u68 68) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z4228,(R Z7727 u116 116),Z459⟩,⟨Z1388,Z5351,Z1388,Z1388⟩,⟨(R u108 Z2274 108),(R Z6288 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3107 108),(R Z6962 u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z719 u70 70),Z4624,(R Z7817 u118 118),(R Z719 u70 70)⟩,⟨Z1736,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6596 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7066 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z940,(R (R Z4825 u26 26) u90 90),Z940,Z940⟩,⟨(R u38 Z1937 38),(R (R Z5956 u68 68) u70 70),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2657,(R Z6737 u68 68),Z2657,Z2657⟩,⟨Z3546,Z7221,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7268,(R u65 Z20 65)⟩,⟨Z978,(R (R Z5059 u26 26) u90 90),Z978,Z978⟩,⟨Z2013,(R Z6004 u68 68),Z2013,Z2013⟩,⟨(R Z2750 u118 118),(R Z6763 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u38 Z263 38),Z3866,Z7612,(R u38 Z263 38)⟩,⟨Z1171,(R (R Z5234 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2146,Z6138,Z2146,Z2146⟩,⟨Z2977,(R (R (R Z6881 u68 68) u116 116) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4302,Z7755,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1480,Z5409,Z1480,Z1480⟩,⟨Z2339,Z6426,Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z6994 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4716,(R (R Z7852 u116 116) u118 118),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R (R Z5585 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2519 49),Z6659,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3317,Z7127,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7291 u116 116),(R u1 Z39 1)⟩,⟨(R (R Z1020 u68 68) u116 116),(R (R (R Z5105 u26 26) u90 90) u100 100),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2037,(R Z6032 u70 70),Z2037,Z2037⟩,⟨(R u63 Z2826 63),(R Z6817 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3992,Z7651,(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5309,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 Z2173 108),Z6195,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3015 u90 90),(R Z6901 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4376 u26 26) u90 90),Z7778,(R u15 Z621 15)⟩,⟨(R u32 Z1515 32),(R (R Z5430 u26 26) u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u38 Z2359 38),Z6540,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3216,(R Z7016 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4781,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1840 u44 44),(R Z5775 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2542 49),(R (R Z6702 u116 116) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z7145,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7393 u118 118),(R u1 Z101 1)⟩,⟨Z1074,Z5178,Z1074,Z1074⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6062 u70 70),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2871,(R Z6838 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z424 1),Z4188,Z7690,(R u1 Z424 1)⟩,⟨(R Z1285 u90 90),(R (R Z5334 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2214 u44 44),Z6231,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),(R Z6928 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,Z4460,(R Z7800 u116 116),Z688⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5516 u26 26) u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2393,Z6568,Z2393,Z2393⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7042,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z902,Z4806,Z902,Z902⟩,⟨(R u38 Z1925 38),Z5855,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2597 49),(R (R Z6722 u68 68) u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R (R Z7170 u116 116) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3800,(R (R Z7486 u116 116) u118 118),(R Z166 u12 12)⟩,⟨(R u24 Z1092 24),(R Z5212 u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2109,(R (R Z6090 u70 70) u116 116),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R Z6859 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4244,Z7733,(R Z481 u12 12)⟩,⟨Z1393,(R Z5379 u100 100),Z1393,Z1393⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6311,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u108 Z3116 108),(R Z6971 u70 70),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z723 u70 70),Z4640,Z7822,(R Z723 u70 70)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5564 u26 26) u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2454,Z6607,Z2454,Z2454⟩,⟨Z3264,Z7098,Z3264,Z3264⟩⟩,⟨⟨Z950,(R Z4862 u100 100),Z950,Z950⟩,⟨(R u38 Z1941 38),(R Z5962 u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2667,(R Z6741 u68 68),Z2667,Z2667⟩,⟨Z3572,(R Z7235 u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7272,(R u65 Z24 65)⟩,⟨(R u24 Z982 24),Z5069,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2022,(R Z6015 u68 68),Z2022,Z2022⟩,⟨(R u38 Z2767 38),(R (R Z6776 u68 68) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z302 15),Z3878,(R Z7620 u116 116),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z5269 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,Z6144,Z2156,Z2156⟩,⟨(R Z2989 u26 26),(R Z6885 u70 70),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4308,(R Z7763 u116 116),(R u79 Z551 79)⟩,⟨Z1491,Z5415,Z1491,Z1491⟩,⟨Z2344,Z6454,Z2344,Z2344⟩,⟨Z3194,(R Z7000 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z755 79),Z4751,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z5650,Z1817,Z1817⟩,⟨(R u113 Z2527 113),(R Z6667 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,Z7131,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R Z7340 u116 116),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5112 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u38 Z2042 38),(R Z6038 u70 70),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2840 127),(R Z6822 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,(R Z4012 u100 100),Z7663,Z366⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5319,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 Z2177 108),Z6202,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3023 63),(R Z6907 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4400 u26 26) u90 90),Z7783,(R u79 Z645 79)⟩,⟨Z1536,(R Z5469 u100 100),Z1536,Z1536⟩,⟨(R u38 Z2363 38),Z6547,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3225 u118 118),(R Z7021 u70 70),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4786,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5786 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2546 49),(R Z6707 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,Z7151,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7424,(R u65 Z126 65)⟩,⟨(R u24 Z1078 24),Z5186,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6067 u70 70),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u24 Z2878 24),(R Z6842 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4197 u26 26) u90 90),(R Z7695 u118 118),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5338 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u108 Z2223 108),Z6256,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3082,(R Z6935 u70 70),Z3082,Z3082⟩⟩,⟨⟨Z697,Z4512,(R Z7805 u116 116),Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u102 102),Z6580,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),Z7047,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z911 u90 90),(R (R (R Z4816 u26 26) u90 90) u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1929 38),Z5860,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2633 113),(R (R Z6727 u68 68) u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z7178,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3821,Z7589,(R u1 Z200 1)⟩,⟨Z1096,Z5219,Z1096,Z1096⟩,⟨Z2125,(R (R Z6095 u70 70) u118 118),Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R Z6863 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4256,(R Z7739 u118 118),(R (R Z485 u12 12) u26 26)⟩,⟨(R u32 Z1412 32),Z5393,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2300,Z6334,Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z6978 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4660,(R (R Z7830 u116 116) u118 118),(R u15 Z731 15)⟩,⟨Z1771,(R (R Z5570 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2478,(R Z6620 u116 116),Z2478,Z2478⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7104 u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z964,(R Z4867 u100 100),Z964,Z964⟩,⟨(R u38 Z1945 38),(R Z5970 u68 68),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2673,(R (R Z6746 u68 68) u118 118),Z2673,Z2673⟩,⟨Z3589,Z7249,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7257,(R u1 Z5 1)⟩,⟨Z970,Z4890,Z970,Z970⟩,⟨Z2001,(R Z5992 u68 68),Z2001,Z2001⟩,⟨(R u49 Z2707 49),(R Z6754 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,Z7597,(R u65 Z237 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5227 u26 26) u90 90),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2135,Z6102,Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z6870 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4264,(R Z7745 u116 116),(R u76 Z500 76)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5400,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2326,Z6346,Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z6986 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4688,Z7839,(R u79 Z744 79)⟩,⟨Z1785,(R (R Z5577 u26 26) u90 90),Z1785,Z1785⟩,⟨(R u108 Z2497 108),Z6631,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7116 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z7279,(R u65 Z30 65)⟩,⟨(R u24 Z987 24),(R (R Z5074 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2029,(R (R Z6023 u68 68) u118 118),Z2029,Z2029⟩,⟨Z2775,(R Z6789 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R Z7641 u118 118),(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5276 u100 100),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2164 108),(R Z6162 u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3002,(R Z6893 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4340,(R Z7768 u118 118),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1499,(R (R Z5423 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u38 Z2350 38),Z6490,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3201,(R Z7008 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4767,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1825,(R Z5764 u100 100),Z1825,Z1825⟩,⟨(R u113 Z2532 113),(R Z6692 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,Z7137,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R Z7360 u118 118),(R u65 Z71 65)⟩,⟨Z1057,(R Z5151 u100 100),Z1057,Z1057⟩,⟨Z2048,(R Z6050 u70 70),Z2048,Z2048⟩,⟨(R u127 Z2850 127),(R Z6829 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),Z4036,(R Z7682 u116 116),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨(R Z1260 u26 26),Z5324,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2182,Z6219,Z2182,Z2182⟩,⟨(R u127 Z3045 127),(R Z6913 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4411 u26 26) u90 90),(R Z7792 u118 118),(R u79 Z657 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5500,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2375,(R Z6559 u116 116),Z2375,Z2375⟩,⟨(R u63 Z3232 63),(R (R Z7031 u70 70) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4794,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,Z5840,Z1897,Z1897⟩,⟨(R u49 Z2551 49),(R (R Z6714 u68 68) u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,Z7159,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3769,(R Z7450 u116 116),(R Z139 u68 68)⟩,⟨Z1085,Z5200,Z1085,Z1085⟩,⟨Z2089,(R Z6075 u70 70),Z2089,Z2089⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6849 u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4208,(R Z7720 u116 116),(R u65 Z450 65)⟩,⟨Z1369,Z5348,Z1369,Z1369⟩,⟨(R u108 Z2269 108),Z6280,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3097 u44 44),(R (R Z6944 u70 70) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z713,(R Z4576 u100 100),Z7814,Z713⟩,⟨Z1712,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6591 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7058,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z917,(R (R Z4822 u26 26) u90 90),Z917,Z917⟩,⟨(R u38 Z1934 38),(R Z5947 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2652,(R Z6733 u68 68),Z2652,Z2652⟩,⟨Z3519,(R Z7199 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R Z7263 u118 118),(R u1 Z14 1)⟩,⟨Z974,Z4895,Z974,Z974⟩,⟨Z2007,(R Z5998 u68 68),Z2007,Z2007⟩,⟨(R u113 Z2743 113),(R Z6760 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3861,Z7608,(R u38 Z256 38)⟩,⟨(R Z1155 u31 31),(R (R Z5231 u26 26) u90 90),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2143,Z6131,Z2143,Z2143⟩,⟨Z2968,(R (R Z6878 u68 68) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z530 15),Z4298,(R Z7751 u116 116),(R u15 Z530 15)⟩,⟨(R Z1471 u31 31),Z5406,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2330,Z6414,Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R Z6991 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4708,(R (R Z7849 u116 116) u118 118),(R u79 Z748 79)⟩,⟨Z1789,(R (R Z5582 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u49 Z2514 49),(R Z6648 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),Z7121,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R Z7288 u118 118),(R u1 Z36 1)⟩,⟨Z998,Z5100,Z998,Z998⟩,⟨(R u38 Z2033 38),(R Z6028 u68 68),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z2815 63),(R Z6810 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3982,Z7648,(R u79 Z341 79)⟩,⟨(R u24 Z1192 24),Z5303,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2168,Z6174,Z2168,Z2168⟩,⟨Z3012,(R (R Z6898 u70 70) u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4360,(R Z7773 u116 116),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u32 Z1504 32),(R (R Z5427 u26 26) u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u38 Z2356 38),Z6536,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3210,(R (R Z7013 u70 70) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z786 79),(R Z4774 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1834,(R Z5770 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2537 113),Z6698,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,(R Z7142 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,Z7379,(R u1 Z90 1)⟩,⟨Z1070,(R Z5156 u100 100),Z1070,Z1070⟩,⟨Z2065,(R Z6056 u70 70),Z2065,Z2065⟩,⟨Z2860,(R Z6835 u68 68),Z2860,Z2860⟩⟩,⟨⟨Z406,Z4144,(R Z7687 u118 118),Z406⟩,⟨Z1280,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1280,Z1280⟩,⟨Z2204,(R Z6227 u118 118),Z2204,Z2204⟩,⟨(R u127 Z3056 127),(R Z6920 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,(R (R Z4420 u26 26) u90 90),(R Z7796 u118 118),Z671⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2381,(R Z6564 u118 118),Z2381,Z2381⟩,⟨(R u63 Z3238 63),(R (R Z7035 u70 70) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z887,Z4798,Z887,Z887⟩,⟨(R Z1920 u102 102),Z5849,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2594,(R (R Z6719 u68 68) u70 70),Z2594,Z2594⟩,⟨Z3465,(R Z7167 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3793,Z7467,(R Z162 u12 12)⟩,⟨(R u24 Z1089 24),Z5206,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2104,(R Z6086 u70 70),Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R Z6855 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z466,Z4232,(R Z7728 u118 118),Z466⟩,⟨Z1389,(R Z5374 u100 100),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6292,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3109 108),(R Z6964 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z720,Z4628,Z7819,Z720⟩,⟨Z1758,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1758,Z1758⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6599,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z7067,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z941,(R Z4828 u100 100),Z941,Z941⟩,⟨(R u38 Z1938 38),(R Z5958 u68 68),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2661,(R Z6738 u68 68),Z2661,Z2661⟩,⟨Z3547,Z7223,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7269 u116 116),(R u65 Z21 65)⟩,⟨Z979,(R Z5063 u100 100),Z979,Z979⟩,⟨Z2015,(R Z6007 u68 68),Z2015,Z2015⟩,⟨(R u38 Z2756 38),(R Z6767 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 Z267 38),Z3868,Z7614,(R u38 Z267 38)⟩,⟨(R Z1176 u88 88),(R Z5237 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2153,Z6139,Z2153,Z2153⟩,⟨Z2982,(R (R Z6882 u68 68) u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4303,(R Z7756 u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1481,Z5412,Z1481,Z1481⟩,⟨Z2341,Z6436,Z2341,Z2341⟩,⟨Z3175,(R Z6997 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z752 79),Z4720,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R (R Z5586 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7128,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,(R Z7292 u118 118),(R u1 Z40 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z5107 u26 26) u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2039,(R Z6034 u70 70),Z2039,Z2039⟩,⟨Z2829,(R Z6819 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z349,(R (R Z3996 u26 26) u90 90),Z7653,Z349⟩,⟨(R u24 Z1198 24),(R (R Z5313 u26 26) u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2174 108),Z6196,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3016 u90 90),(R Z6902 u70 70),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7779 u116 116),(R u15 Z622 15)⟩,⟨(R u32 Z1516 32),Z5440,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2360,Z6542,Z2360,Z2360⟩,⟨Z3219,(R Z7018 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z793 79),Z4783,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1843 u44 44),(R Z5777 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2543 49),(R (R Z6703 u116 116) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z7148,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R (R Z7395 u116 116) u118 118),(R u1 Z103 1)⟩,⟨Z1075,Z5179,Z1075,Z1075⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6063 u70 70),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u24 Z2872 24),(R Z6839 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4190,Z7691,(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R (R Z5335 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2217 108),Z6232,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3068,(R (R Z6929 u70 70) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z689,Z4464,(R Z7801 u118 118),Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5517 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2395 u102 102),Z6570,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3248 127),Z7044,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z903,Z4810,Z903,Z903⟩,⟨(R u38 Z1926 38),Z5856,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2598 49),(R (R Z6723 u68 68) u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R Z7171 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3810,(R Z7488 u118 118),(R Z167 u12 12)⟩,⟨Z1093,Z5214,Z1093,Z1093⟩,⟨Z2110,(R (R Z6091 u70 70) u116 116),Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R (R Z6860 u68 68) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4248,Z7734,(R (R Z482 u12 12) u26 26)⟩,⟨Z1394,(R Z5380 u100 100),Z1394,Z1394⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6312,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3119 u116 116),(R Z6972 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z727 15),Z4644,(R Z7827 u116 116),(R u15 Z727 15)⟩,⟨(R Z1762 u100 100),(R (R Z5565 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2475 u44 44),Z6615,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3265 63),Z7099,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z951,(R Z4864 u100 100),Z951,Z951⟩,⟨(R u38 Z1942 38),(R Z5964 u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2669,(R Z6742 u68 68),Z2669,Z2669⟩,⟨Z3574,(R Z7236 u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7274,(R u65 Z25 65)⟩,⟨(R u24 Z983 24),Z5070,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2024,(R Z6016 u68 68),Z2024,Z2024⟩,⟨(R u38 Z2769 38),(R (R Z6777 u68 68) u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R Z7627 u116 116),(R u15 Z309 15)⟩,⟨Z1181,(R Z5272 u100 100),Z1181,Z1181⟩,⟨(R Z2157 u44 44),Z6147,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2990 u26 26),(R Z6888 u70 70),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4316 u26 26) u90 90),(R Z7764 u118 118),(R u79 Z555 79)⟩,⟨Z1494,Z5416,Z1494,Z1494⟩,⟨Z2345,Z6458,Z2345,Z2345⟩,⟨Z3195,(R Z7002 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z757 79),Z4752,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1819,(R Z5668 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2528 113),(R Z6668 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z7354,(R u1 Z44 1)⟩,⟨Z1048,(R (R Z5113 u26 26) u90 90),Z1048,Z1048⟩,⟨(R u38 Z2043 38),(R Z6040 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2841 127),(R Z6825 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4020,(R Z7665 u118 118),(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),Z5320,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 Z2178 108),Z6203,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3024 63),(R Z6908 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4404 u26 26) u90 90),(R Z7784 u116 116),(R u79 Z646 79)⟩,⟨Z1546,(R Z5470 u100 100),Z1546,Z1546⟩,⟨Z2364,Z6548,Z2364,Z2364⟩,⟨Z3226,(R Z7023 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4789 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1874 38),Z5823,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2547 49),(R Z6710 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3415,Z7154,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7425,(R u65 Z127 65)⟩,⟨(R u24 Z1079 24),Z5190,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2083,(R Z6068 u70 70),Z2083,Z2083⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6844 u68 68),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4198 u26 26) u90 90),Z7696,(R u65 Z441 65)⟩,⟨(R Z1363 u31 31),(R (R Z5339 u26 26) u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u108 Z2224 108),Z6260,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3086,(R Z6936 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z703,(R Z4560 u100 100),(R Z7806 u118 118),Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5525 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2399 u102 102),Z6586,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3252 127),Z7049,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z4818 u26 26) u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1930 38),Z5863,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2634 113),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z7184,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3823,Z7590,(R u1 Z201 1)⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨Z2130,(R (R Z6096 u70 70) u118 118),Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R Z6865 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4257 u26 26) u90 90),Z7740,(R u76 Z486 76)⟩,⟨(R u76 Z1428 76),Z5394,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2312,Z6336,Z2312,Z2312⟩,⟨(R u63 Z3128 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4664,(R Z7831 u116 116),(R u15 Z735 15)⟩,⟨Z1772,(R (R Z5571 u26 26) u90 90),Z1772,Z1772⟩,⟨(R Z2479 u44 44),(R Z6622 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7105 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z965,Z4879,Z965,Z965⟩,⟨(R u38 Z1946 38),(R Z5978 u68 68),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2700,(R Z6747 u68 68),Z2700,Z2700⟩,⟨Z3591,Z7250,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z7258,(R u1 Z8 1)⟩,⟨(R u24 Z971 24),Z4891,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2002,(R Z5994 u68 68),Z2002,Z2002⟩,⟨(R u49 Z2719 49),(R Z6755 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,Z7599,(R u65 Z238 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R Z5228 u26 26) u90 90),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2136,Z6104,Z2136,Z2136⟩,⟨Z2961,(R (R Z6871 u68 68) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R Z510 u90 90),Z4268,(R Z7746 u118 118),(R Z510 u90 90)⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨Z2327,Z6402,Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z6988 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4693,(R (R Z7840 u116 116) u118 118),(R u79 Z745 79)⟩,⟨Z1786,(R (R Z5579 u26 26) u90 90),Z1786,Z1786⟩,⟨(R u108 Z2498 108),Z6639,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3291 127),Z7118,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7281 u118 118),(R u65 Z32 65)⟩,⟨(R u24 Z988 24),(R (R Z5088 u26 26) u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2030,(R (R Z6024 u68 68) u118 118),Z2030,Z2030⟩,⟨Z2806,(R (R Z6790 u68 68) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3885,Z7643,(R u79 Z334 79)⟩,⟨(R u24 Z1189 24),Z5294,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 Z2165 108),(R Z6163 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3003,(R Z6894 u70 70),Z3003,Z3003⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4348,Z7769,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1500,(R (R Z5424 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2351,Z6495,Z2351,Z2351⟩,⟨Z3202,(R Z7009 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z767 15),Z4768,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,(R Z5765 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2533 113),(R Z6694 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z7138,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3721,Z7361,(R (R Z87 u68 68) u70 70)⟩,⟨Z1058,(R Z5152 u100 100),Z1058,Z1058⟩,⟨Z2049,(R Z6051 u70 70),Z2049,Z2049⟩,⟨(R u127 Z2852 127),(R Z6830 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4040,(R Z7683 u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨Z1273,Z5325,Z1273,Z1273⟩,⟨Z2187,Z6220,Z2187,Z2187⟩,⟨(R u127 Z3049 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4412 u26 26) u90 90),Z7793,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5501,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2377,(R Z6560 u116 116),Z2377,Z2377⟩,⟨(R u63 Z3234 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z864,Z4795,Z864,Z864⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨(R u113 Z2575 113),(R (R Z6715 u68 68) u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z7160 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z148,Z3771,(R Z7451 u118 118),Z148⟩,⟨Z1086,Z5202,Z1086,Z1086⟩,⟨Z2090,(R Z6076 u70 70),Z2090,Z2090⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6850 u68 68),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4216 u100 100),(R Z7721 u118 118),(R u65 Z452 65)⟩,⟨Z1371,Z5349,Z1371,Z1371⟩,⟨(R u108 Z2271 108),(R Z6282 u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3100 108),(R Z6945 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z716,(R Z4580 u100 100),(R (R Z7815 u116 116) u118 118),Z716⟩,⟨(R u38 Z1723 38),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6594 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7062,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z936,(R (R Z4823 u26 26) u90 90),Z936,Z936⟩,⟨(R u38 Z1935 38),(R (R Z5954 u68 68) u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2655,(R Z6735 u68 68),Z2655,Z2655⟩,⟨Z3525,(R Z7200 u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7264,(R u1 Z18 1)⟩,⟨(R u24 Z976 24),Z4900,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2009,(R Z5999 u68 68),Z2009,Z2009⟩,⟨(R u113 Z2744 113),(R (R Z6761 u68 68) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3863,(R Z7609 u116 116),(R u38 Z260 38)⟩,⟨Z1167,(R (R Z5232 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2144,Z6132,Z2144,Z2144⟩,⟨Z2971,(R (R Z6879 u68 68) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z531 15),Z4300,(R Z7752 u118 118),(R u15 Z531 15)⟩,⟨Z1478,Z5407,Z1478,Z1478⟩,⟨Z2331,Z6416,Z2331,Z2331⟩,⟨(R u127 Z3164 127),(R Z6992 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4710,(R Z7850 u116 116),(R u79 Z749 79)⟩,⟨Z1791,(R (R Z5583 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u49 Z2515 49),Z6650,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z7125 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7289,(R u1 Z37 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5101,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z2034 38),(R Z6030 u70 70),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z2823 63),(R Z6812 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3984,(R Z7649 u116 116),(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5306,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2169,Z6184,Z2169,Z2169⟩,⟨(R Z3013 u90 90),(R (R Z6899 u70 70) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4364,Z7775,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1510,(R (R Z5428 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u38 Z2357 38),Z6538,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3213,(R (R Z7014 u70 70) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z788 79),Z4777,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1837,(R Z5773 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2540 113),Z6699,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7143 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7387,(R u1 Z91 1)⟩,⟨Z1071,Z5174,Z1071,Z1071⟩,⟨Z2066,(R Z6059 u70 70),Z2066,Z2066⟩,⟨(R u24 Z2866 24),(R (R Z6836 u68 68) u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,Z7688,(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R (R Z5332 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2210 u44 44),(R Z6228 u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3057 127),(R Z6923 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z676,Z4440,Z7797,Z676⟩,⟨(R u32 (R u24 Z1623 24) 32),(R (R Z5514 u26 26) u90 90),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2384,Z6566,Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4799 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1922 u102 102),Z5853,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2595 49),(R (R Z6720 u68 68) u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,(R Z7168 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z164,Z3794,(R Z7472 u118 118),Z164⟩,⟨(R u24 Z1090 24),Z5207,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2107,(R Z6087 u70 70),Z2107,Z2107⟩,⟨(R u49 Z2926 49),(R Z6856 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z477,Z4236,(R (R Z7730 u116 116) u118 118),Z477⟩,⟨Z1390,(R Z5376 u100 100),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6302,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3110,(R (R Z6968 u70 70) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z721 u70 70),Z4632,(R Z7820 u116 116),(R Z721 u70 70)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5562 u26 26) u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6600,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z7078,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z948,(R Z4860 u100 100),Z948,Z948⟩,⟨(R u38 Z1939 38),(R Z5959 u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2664,(R Z6739 u68 68),Z2664,Z2664⟩,⟨Z3553,Z7227,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7270 u118 118),(R u65 Z22 65)⟩,⟨Z980,Z5066,Z980,Z980⟩,⟨Z2016,(R Z6008 u68 68),Z2016,Z2016⟩,⟨(R u38 Z2761 38),(R Z6769 u68 68),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z268,Z3874,Z7617,Z268⟩,⟨(R Z1177 u88 88),(R Z5248 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2154,Z6140,Z2154,Z2154⟩,⟨Z2986,(R (R Z6883 u68 68) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4304,(R Z7757 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1482,Z5413,Z1482,Z1482⟩,⟨Z2342,(R Z6444 u118 118),Z2342,Z2342⟩,⟨Z3177,(R (R Z6998 u70 70) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z753 79),Z4724,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R Z5615 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2525 113),(R Z6662 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,Z7129,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,Z7322,(R u1 Z41 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R Z5108 u26 26) u90 90),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2040,(R Z6035 u70 70),Z2040,Z2040⟩,⟨(R u127 Z2834 127),(R Z6820 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z4000,Z7656,Z353⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5314,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u108 Z2175 108),Z6198,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3017 u90 90),(R Z6905 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4392 u26 26) u90 90),(R Z7780 u118 118),(R u15 Z633 15)⟩,⟨Z1534,(R Z5465 u100 100),Z1534,Z1534⟩,⟨Z2361,Z6543,Z2361,Z2361⟩,⟨Z3222,(R (R Z7019 u70 70) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4784,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1844 u44 44),(R Z5779 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2544 49),(R (R Z6704 u116 116) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R Z7149 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7397 u118 118),(R u1 Z104 1)⟩,⟨Z1076,Z5180,Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6064 u70 70),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u24 Z2875 24),(R Z6840 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4192,Z7693,(R u65 Z434 65)⟩,⟨Z1287,(R (R Z5336 u26 26) u90 90),Z1287,Z1287⟩,⟨(R u108 Z2218 108),Z6244,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3071,(R (R Z6930 u70 70) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z694,(R Z4476 u100 100),Z7802,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5518 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),Z6571,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3249 127),Z7045,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z906,(R (R Z4813 u26 26) u90 90),Z906,Z906⟩,⟨(R u38 Z1927 38),Z5857,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2610 49),(R (R Z6724 u68 68) u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R Z7172 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z194,Z3811,Z7568,Z194⟩,⟨Z1094,Z5215,Z1094,Z1094⟩,⟨Z2121,(R (R Z6092 u70 70) u116 116),Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R (R Z6861 u68 68) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4250,Z7737,(R (R Z483 u12 12) u26 26)⟩,⟨(R u32 Z1399 32),Z5391,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6314,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3124,(R Z6974 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),Z4657,(R Z7828 u118 118),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5568 u26 26) u90 90),Z1765,Z1765⟩,⟨(R Z2476 u44 44),Z6616,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3266 63),Z7100,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z953,(R Z4865 u100 100),Z953,Z953⟩,⟨(R u38 Z1943 38),(R Z5966 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2670,(R Z6744 u68 68),Z2670,Z2670⟩,⟨Z3575,(R Z7246 u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7275 u116 116),(R u65 Z26 65)⟩,⟨Z984,Z5071,Z984,Z984⟩,⟨Z2025,(R (R Z6018 u68 68) u116 116),Z2025,Z2025⟩,⟨(R u38 Z2770 38),(R Z6778 u68 68),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,Z7629,(R u15 Z317 15)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5273 u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R Z2158 u44 44),Z6155,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2992,(R Z6890 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),Z4320,Z7765,(R u79 Z556 79)⟩,⟨Z1495,(R (R Z5418 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2347,Z6462,Z2347,Z2347⟩,⟨Z3197,(R Z7005 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4754 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z5693,Z1821,Z1821⟩,⟨(R u113 Z2529 113),Z6670,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R Z7134 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7356,(R u1 Z45 1)⟩,⟨Z1051,(R (R Z5114 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u38 Z2044 38),(R Z6042 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2846 127),(R (R Z6826 u68 68) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z375,Z4028,(R Z7670 u116 116),Z375⟩,⟨Z1235,Z5321,Z1235,Z1235⟩,⟨Z2179,Z6211,Z2179,Z2179⟩,⟨(R u63 Z3025 63),(R Z6909 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4408 u26 26) u90 90),(R Z7785 u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5472 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u38 Z2365 38),Z6555,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3227 u118 118),(R (R Z7024 u70 70) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4791,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1875 38),Z5827,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2548 49),(R Z6711 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R Z7155 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R Z7442 u118 118),(R u65 Z128 65)⟩,⟨(R u24 Z1080 24),Z5193,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2084,(R Z6070 u70 70),Z2084,Z2084⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6845 u68 68) u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4199 u26 26) u90 90),(R Z7702 u116 116),(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),(R Z5342 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2229,Z6264,Z2229,Z2229⟩,⟨(R Z3092 u44 44),(R Z6937 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z704,(R Z4561 u100 100),Z7807,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5529 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2400 u102 102),Z6587,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7050 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z913,(R (R Z4819 u26 26) u90 90),Z913,Z913⟩,⟨(R u38 Z1931 38),Z5867,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2635 113),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z7185 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3830,Z7593,(R u1 Z213 1)⟩,⟨(R (R Z1123 u70 70) u88 88),(R (R Z5222 u26 26) u90 90),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2131,(R Z6098 u70 70),Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R (R Z6866 u68 68) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4258 u26 26) u90 90),Z7741,(R u76 Z489 76)⟩,⟨Z1429,Z5395,Z1429,Z1429⟩,⟨Z2313,(R Z6338 u116 116),Z2313,Z2313⟩,⟨(R u63 Z3138 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4672,(R Z7832 u118 118),(R (R u15 Z741 15) u31 31)⟩,⟨Z1773,(R (R Z5573 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u108 Z2491 108),(R Z6623 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3270 63),Z7106,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z966,Z4885,Z966,Z966⟩,⟨(R u38 Z1950 38),(R Z5982 u68 68),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2701 49),(R Z6748 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,(R Z7254 u116 116),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,Z7261,(R u1 Z9 1)⟩,⟨Z972,Z4893,Z972,Z972⟩,⟨Z2004,(R Z5995 u68 68),Z2004,Z2004⟩,⟨(R u113 Z2738 113),(R Z6756 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,Z7601,(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5229 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2141,Z6110,Z2141,Z2141⟩,⟨Z2965,(R (R Z6872 u68 68) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4274 u100 100),Z7747,Z512⟩,⟨Z1452,Z5404,Z1452,Z1452⟩,⟨Z2328,Z6411,Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R (R Z6989 u70 70) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4696,(R Z7841 u116 116),(R u79 Z746 79)⟩,⟨Z1787,(R (R Z5580 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2504,Z6640,Z2504,Z2504⟩,⟨(R u127 Z3292 127),Z7119,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7282,(R u65 Z34 65)⟩,⟨(R u24 Z989 24),(R Z5092 u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z2031 38),(R Z6026 u68 68),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z2808 63),(R (R Z6791 u68 68) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,Z7644,(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5295,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2166 108),(R Z6164 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3005,(R Z6895 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4352,Z7770,(R u108 (R u76 Z604 76) 108)⟩,⟨(R u32 Z1502 32),(R (R Z5425 u26 26) u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u38 Z2353 38),Z6534,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3203,(R Z7010 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4769,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1830,(R Z5768 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2534 113),(R Z6695 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7368 u118 118),Z88⟩,⟨Z1063,(R Z5153 u100 100),Z1063,Z1063⟩,⟨Z2055,(R Z6052 u70 70),Z2055,Z2055⟩,⟨Z2855,(R Z6831 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4044,Z7684,(R (R Z404 u68 68) u88 88)⟩,⟨Z1274,(R (R Z5327 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2189,(R Z6222 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R (R Z6915 u70 70) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4414 u26 26) u90 90),(R (R Z7794 u116 116) u118 118),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5503,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2378,(R Z6562 u118 118),Z2378,Z2378⟩,⟨(R u63 Z3235 63),(R Z7033 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z885 u26 26),Z4796,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1918 u102 102),Z5844,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2576 113),(R (R Z6716 u68 68) u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,(R Z7161 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z154,Z3773,(R Z7458 u116 116),Z154⟩,⟨(R u24 Z1087 24),Z5204,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2095,(R Z6079 u70 70),Z2095,Z2095⟩,⟨Z2912,(R (R Z6853 u68 68) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z455,Z4224,Z7722,Z455⟩,⟨Z1381,Z5350,Z1381,Z1381⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6286 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3101,(R Z6961 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z718 u70 70),(R Z4584 u100 100),(R Z7816 u116 116),(R Z718 u70 70)⟩,⟨(R u38 Z1725 38),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z7064,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z939,(R (R Z4824 u26 26) u90 90),Z939,Z939⟩,⟨(R u38 Z1936 38),(R (R Z5955 u68 68) u70 70),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2656,(R Z6736 u68 68),Z2656,Z2656⟩,⟨Z3536,Z7219,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7266,(R u65 Z19 65)⟩,⟨(R u24 Z977 24),Z5058,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2010,(R Z6000 u68 68),Z2010,Z2010⟩,⟨(R u113 Z2745 113),(R (R Z6762 u68 68) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3864,(R Z7610 u118 118),(R u38 Z262 38)⟩,⟨Z1168,(R (R Z5233 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨Z2976,(R Z6880 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4301,Z7753,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,Z5408,Z1479,Z1479⟩,⟨Z2338,Z6418,Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R Z6993 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4712,(R Z7851 u118 118),(R u79 Z750 79)⟩,⟨Z1808,(R (R Z5584 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2518 49),Z6651,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3298 127),(R Z7126 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R (R Z7290 u116 116) u118 118),(R u1 Z38 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R Z5103 u26 26) u90 90),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2035,(R Z6031 u70 70),Z2035,Z2035⟩,⟨(R u63 Z2824 63),(R Z6814 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3988,(R Z7650 u118 118),(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5307,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2172,Z6194,Z2172,Z2172⟩,⟨(R Z3014 u90 90),(R Z6900 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z618,(R (R Z4372 u26 26) u90 90),Z7776,Z618⟩,⟨(R u32 Z1514 32),(R (R Z5429 u26 26) u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2358,Z6539,Z2358,Z2358⟩,⟨Z3215,(R Z7015 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4780,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1839 u44 44),(R Z5774 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2541,Z6700,Z2541,Z2541⟩,⟨Z3372,Z7144,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7392 u116 116),(R u1 Z92 1)⟩,⟨Z1072,Z5176,Z1072,Z1072⟩,⟨Z2076,(R Z6060 u70 70),Z2076,Z2076⟩,⟨Z2870,(R (R Z6837 u68 68) u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z415 1),Z4176,Z7689,(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R (R Z5333 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2212 u44 44),Z6230,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6925 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z682,Z4456,Z7799,Z682⟩,⟨(R u32 (R u24 Z1624 24) 32),(R (R Z5515 u26 26) u90 90),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2390,Z6567,Z2390,Z2390⟩,⟨(R u63 Z3242 63),Z7040,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4803 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1923,Z5854,Z1923,Z1923⟩,⟨(R u49 Z2596 49),(R (R Z6721 u68 68) u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,Z7169,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3799,(R Z7484 u118 118),(R Z165 u12 12)⟩,⟨(R u24 Z1091 24),(R (R Z5208 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2108,(R Z6088 u70 70),Z2108,Z2108⟩,⟨(R u49 Z2929 49),(R Z6857 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4240,(R Z7732 u118 118),(R (R Z480 u12 12) u26 26)⟩,⟨Z1392,(R Z5378 u100 100),Z1392,Z1392⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6310,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u108 Z3113 108),(R Z6970 u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z722 u70 70),Z4636,(R Z7821 u118 118),(R Z722 u70 70)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5563 u26 26) u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6603,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7080 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z949,(R Z4861 u100 100),Z949,Z949⟩,⟨(R u38 Z1940 38),(R Z5960 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2666,(R Z6740 u68 68),Z2666,Z2666⟩,⟨Z3560,Z7234,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7271,(R u65 Z23 65)⟩,⟨(R u24 Z981 24),Z5068,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2019,(R Z6014 u68 68),Z2019,Z2019⟩,⟨Z2762,(R Z6775 u68 68),Z2762,Z2762⟩⟩,⟨⟨Z300,Z3875,Z7619,Z300⟩,⟨(R Z1179 u88 88),Z5254,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,Z6142,Z2155,Z2155⟩,⟨(R Z2987 u26 26),(R Z6884 u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),Z4306,Z7758,(R u79 Z550 79)⟩,⟨Z1490,Z5414,Z1490,Z1490⟩,⟨Z2343,Z6446,Z2343,Z2343⟩,⟨Z3184,(R (R Z6999 u70 70) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z754 79),Z4732,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),Z5638,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2526 113),(R Z6663 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7130,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7333,(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5111 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u38 Z2041 38),(R Z6036 u70 70),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2837 127),(R Z6821 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4004,(R Z7657 u116 116),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5317 u100 100),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u108 Z2176 108),Z6200,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3018,(R Z6906 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4396 u26 26) u90 90),Z7781,(R u15 Z634 15)⟩,⟨Z1535,(R Z5466 u100 100),Z1535,Z1535⟩,⟨(R u38 Z2362 38),Z6544,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3224 u118 118),(R (R Z7020 u70 70) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4785 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5783 u100 100),Z1871,Z1871⟩,⟨(R u49 Z2545 49),(R Z6706 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R Z7150 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z113,Z3761,Z7413,Z113⟩,⟨(R u24 Z1077 24),Z5182,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2080 u102 102),(R Z6066 u70 70),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u24 Z2877 24),(R Z6841 u68 68),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4196,(R Z7694 u116 116),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5337 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 Z2219 108),Z6255,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3073,(R Z6931 u70 70),Z3073,Z3073⟩⟩,⟨⟨Z695,Z4500,Z7804,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5519 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2397,Z6579,Z2397,Z2397⟩,⟨(R u127 Z3250 127),Z7046,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z909,(R (R Z4814 u26 26) u90 90),Z909,Z909⟩,⟨(R u38 Z1928 38),Z5859,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2632 113),(R (R Z6725 u68 68) u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z7176,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3813,Z7588,(R u1 Z195 1)⟩,⟨Z1095,Z5216,Z1095,Z1095⟩,⟨Z2122,(R (R Z6094 u70 70) u118 118),Z2122,Z2122⟩,⟨(R u113 Z2946 113),(R Z6862 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4254,(R Z7738 u116 116),(R Z484 u26 26)⟩,⟨(R u32 Z1401 32),Z5392,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨(R u63 Z3126 63),(R Z6975 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4658,Z7829,(R u15 Z730 15)⟩,⟨Z1770,(R (R Z5569 u26 26) u90 90),Z1770,Z1770⟩,⟨(R Z2477 u44 44),(R Z6619 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),Z7103,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z960,(R Z4866 u100 100),Z960,Z960⟩,⟨(R u38 Z1944 38),(R Z5968 u68 68),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2671,(R (R Z6745 u68 68) u116 116),Z2671,Z2671⟩,⟨Z3579,Z7248,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R Z7276 u118 118),(R u65 Z27 65)⟩,⟨Z985,Z5072,Z985,Z985⟩,⟨Z2027,(R (R Z6019 u68 68) u116 116),Z2027,Z2027⟩,⟨(R u38 Z2772 38),(R Z6783 u68 68),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R Z7632 u118 118),(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),(R Z5274 u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2162 u44 44),Z6156,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2994,(R Z6891 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z557 79),Z4324,(R (R Z7766 u116 116) u118 118),(R u79 Z557 79)⟩,⟨Z1496,(R (R Z5419 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2348,Z6470,Z2348,Z2348⟩,⟨Z3198,(R (R Z7006 u70 70) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4758 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1822,Z5698,Z1822,Z1822⟩,⟨(R u113 Z2530 113),(R Z6690 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R Z7135 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7358,(R u65 Z69 65)⟩,⟨Z1052,(R Z5117 u100 100),Z1052,Z1052⟩,⟨(R u38 Z2045 38),(R Z6043 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2847 127),(R (R Z6827 u68 68) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z4032,(R Z7671 u118 118),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1254,Z5322,Z1254,Z1254⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨(R u63 Z3035 63),(R Z6910 u70 70),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4409 u26 26) u90 90),Z7786,(R u79 Z648 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5486,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u38 Z2366 38),Z6556,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3228 u118 118),(R (R Z7025 u70 70) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4792,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1879 38),Z5835,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2549 49),(R Z6712 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7156 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,Z7444,(R u65 Z129 65)⟩,⟨Z1082,(R (R Z5194 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2086,(R Z6071 u70 70),Z2086,Z2086⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z6846 u68 68) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4200 u26 26) u90 90),(R Z7710 u118 118),(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),Z5344,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2235,Z6268,Z2235,Z2235⟩,⟨(R Z3094 u44 44),(R Z6939 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z707,(R Z4572 u100 100),(R Z7812 u116 116),Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5530 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,Z6588,Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z7051 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4820 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1932 38),Z5870,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2636 113),(R (R Z6730 u68 68) u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,(R Z7186 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3842,(R Z7594 u116 116),(R u65 Z232 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5223 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2133,(R Z6099 u70 70),Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R (R Z6867 u68 68) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4259 u26 26) u90 90),Z7742,(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),Z5396,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2318,(R Z6342 u118 118),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6982 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4680,(R Z7837 u116 116),(R u79 Z742 79)⟩,⟨Z1774,(R (R Z5574 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u108 Z2492 108),(R Z6624 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7108,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z967,Z4886,Z967,Z967⟩,⟨Z1977,(R Z5990 u68 68),Z1977,Z1977⟩,⟨(R u49 Z2705 49),(R Z6749 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,(R Z7255 u118 118),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28562 ok28562)
