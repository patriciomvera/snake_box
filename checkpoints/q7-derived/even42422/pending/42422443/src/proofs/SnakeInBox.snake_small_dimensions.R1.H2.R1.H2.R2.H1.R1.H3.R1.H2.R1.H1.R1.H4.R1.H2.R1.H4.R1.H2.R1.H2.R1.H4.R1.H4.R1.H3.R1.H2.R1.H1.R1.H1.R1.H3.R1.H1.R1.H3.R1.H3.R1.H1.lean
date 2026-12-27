import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s35693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 111060070252556) (lf 57349)) (node (lf 128105521160359) (lf 1080981569252753494) (lf 9002839868166017318962) (lf 128105521160359)) (node (lf 57730333810761) (lf 8855301941074556616748) (lf 57730333810761) (lf 57730333810761)) (node (lf 16846250155) (lf 108858027065352) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 927831143100301328) (lf 12348489764) (lf 86321394720907)) (node (lf 30240126951443) (lf 1080943082922737680) (lf 7748542341442337062972) (lf 30240126951443)) (node (lf 7583965201) (lf 1080963973643681844) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 12617244732) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 954857689941966892) (lf 1099005860212703268) (lf 3691175955)) (node (lf 16711622825) (lf 7084333436405832597532) (lf 9003074068540780544074) (lf 16711622825)) (node (lf 51133398278219) (lf 7379562422871689527354) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 1062958376529264710) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 1116992774085738550) (lf 12348686392) (lf 1826977)) (node (lf 11806492703664705601592) (lf 954855485616848936) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 954876379022393422) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 1044932977064558600) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 8707691942095406694412) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 15033983100) (lf 9002956961756329164850) (lf 129205167038635)) (node (lf 129206509461643) (lf 1080987067414872108) (lf 129206509461643) (lf 129206509461643)) (node (lf 16108069036) (lf 801717705861644300) (lf 16108069036) (lf 16108069036))) (node (node (lf 3154255887) (lf 107212853116956) (lf 945853783786012708) (lf 3154255887)) (node (lf 33538661834789) (lf 9150485859658302554128) (lf 9003002003250161090620) (lf 33538661834789)) (node (lf 8929206032956583854226) (lf 927851479636181044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16645005524) (lf 14967079004) (lf 16645005524) (lf 16645005524))) (node (node (lf 1946378259) (lf 878307492130979886) (lf 6936777503711955402790) (lf 1946378259)) (node (lf 138001260109995) (lf 1116978477548339228) (lf 1099008059235991640) (lf 138001260109995)) (node (lf 1810525) (lf 1008916280579260480) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 120952655151192) (lf 1056887) (lf 1056887))) (node (node (lf 15100813469) (lf 102265521143866) (lf 134153036005436) (lf 15100813469)) (node (lf 1614019) (lf 7379562412976084877352) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8043744303011894837332) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 107757508788232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 8707745985290935238668) (lf 13355835527)) (node (lf 59927477723179) (lf 756683905725431824) (lf 882806687940509752) (lf 59927477723179)) (node (lf 7315480589) (lf 1008908582789791790) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 1564708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361882121) (lf 1080953531236483100) (lf 1098981670956531748) (lf 44531361882121)) (node (lf 101717107957927) (lf 1008926172962832400) (lf 1062957271447371844) (lf 101717107957927)) (node (lf 134704470319301) (lf 1117009263874179124) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 101161445818424) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478164998020239958042) (lf 107214597963828) (lf 8707854085975643488294) (lf 10478164998020239958042)) (node (lf 68723570860077) (lf 7822347314543632957468) (lf 68723570860077) (lf 68723570860077)) (node (lf 123160135155868) (lf 1080987068757049408) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056383) (lf 97859890610184) (lf 2056383) (lf 2056383))) (node (node (lf 24741763391493) (lf 107215269625920) (lf 120959835799626) (lf 24741763391493)) (node (lf 98531217785703672605851654) (lf 1008923975550156840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 1080987070233444438) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211577) (lf 129749620490248) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10403029131) (lf 3408255) (lf 8707854071681992327180) (lf 10403029131)) (node (lf 1433647) (lf 7084333429808762830864) (lf 9003002001051137835064) (lf 1433647)) (node (lf 113813078204559) (lf 963865986091106350) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 127556167467044) (lf 1990771) (lf 1990771))) (node (node (lf 1466515) (lf 963877533915988008) (lf 5906235428) (lf 1466515)) (node (lf 66524816023607) (lf 9150341751067296202780) (lf 990900775847329862) (lf 66524816023607)) (node (lf 135804116066455) (lf 7822284278442500816950) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 909834883244310596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832345229) (lf 131954482479156) (lf 882798990822244394) (lf 14832345229)) (node (lf 864795044787617948) (lf 7084324435803647606824) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140752589668512) (lf 1008923977697640520) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952545) (lf 1098969576328445960) (lf 17248952545) (lf 17248952545))) (node (node (lf 6715398561535624495238) (lf 123159128072270) (lf 15838576728) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 954857684640104492) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465768) (lf 105015977697340) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260741) (lf 76971719819276) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 127552744914956) (lf 1204357)) (node (lf 127555698237606) (lf 117660831416406) (lf 9002857882564526833714) (lf 127555698237606)) (node (lf 128106595147973) (lf 8043681230626878980140) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 115455096930312) (lf 7584194667) (lf 7584194667))) (node (node (lf 95117487743109) (lf 981874338628845584) (lf 13556596772) (lf 95117487743109)) (node (lf 102816619585683) (lf 1008906381753237520) (lf 990895278289190972) (lf 102816619585683)) (node (lf 102158438020456222141603906) (lf 900822184887795764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 13557555274) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237127) (lf 123156846370860) (lf 8707628905994274553894) (lf 1237127)) (node (lf 32439015923739) (lf 8855220867485170778140) (lf 1044956066809086032) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 7822320309438543102010) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558109) (lf 1062960575552520266) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1826971) (lf 864793393975787578) (lf 127555697705016) (lf 1826971)) (node (lf 106115557171361) (lf 1080956277062271016) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 9150548944137946316878) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 882806686598234120) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 7453331359479384997900) (lf 4630585349)) (node (lf 129204361715851) (lf 136350381604984) (lf 9003056040948131495986) (lf 129204361715851)) (node (lf 1053955576127045770) (lf 1080958476891324460) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927759) (lf 882782499154460684) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956871) (lf 864780749122306076) (lf 846777889042399268) (lf 9731956871)) (node (lf 64325524332597) (lf 1008919575892967440) (lf 8560181070686570725444) (lf 64325524332597)) (node (lf 64327403610195) (lf 1080973869248479284) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986667575) (lf 16376127604) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 981880387217866798) (lf 7231970444888118886438) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 7379535384781250838556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869853) (lf 7822347334334842257472) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 134153237332056) (lf 1007727) (lf 1007727))) (node (node (lf 12953329809) (lf 927848738507571264) (lf 13154058308) (lf 12953329809)) (node (lf 1613893) (lf 864783495753891880) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 963886876812034132) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 1062957271447273480) (lf 3326251) (lf 3326251)))) (node (node (node (lf 891803995751956615) (lf 3473785) (lf 909804095912099852) (lf 891803995751956615)) (node (lf 59926403915789) (lf 7822176171160722800656) (lf 7453376419664914595896) (lf 59926403915789)) (node (lf 7315628113) (lf 864786794288775214) (lf 7315628113) (lf 7315628113)) (node (lf 13577312605488510992464) (lf 105015977410596) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512712200) (lf 89620667662364) (lf 990899676335603748) (lf 10035389081661512712200)) (node (lf 100617327796375) (lf 1080987065535823888) (lf 8707809066472044118084) (lf 100617327796375)) (node (lf 14832804037) (lf 1117010363385823284) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950943320) (lf 882810542942093372) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361549) (lf 109962102112308) (lf 103365502009386) (lf 10537361549)) (node (lf 68723839311925) (lf 7896161312436369653788) (lf 68723839311925) (lf 68723839311925)) (node (lf 778331) (lf 7896134315027861192776) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 5369004040) (lf 1958079) (lf 1958079))) (node (node (lf 1368103) (lf 981894683016511560) (lf 14093533264) (lf 1368103)) (node (lf 113812943986823) (lf 1080987067146436648) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205353373736) (lf 1080981566635507798) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 129749620555784) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13624270987) (lf 89619861889040) (lf 846767993437601828) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 8855220860888101011472) (lf 7453367414664683094076) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 1080987067549089838) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 11140849702) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 1116985077504344104) (lf 134148203872292) (lf 12013756563)) (node (lf 66524279119913) (lf 6862963500321660567580) (lf 1098987168514900038) (lf 66524279119913)) (node (lf 1108007568553853078) (lf 7822320307239519846454) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 990899676537126980) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270363) (lf 136352529055796) (lf 103366038880306) (lf 270363)) (node (lf 103916332482716) (lf 8855211866882985787432) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925351) (lf 8855419050058031251528) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 12616957960) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 113260637421646) (lf 134155183489116) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 94566321913900) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 105012755791880) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 91268860657676) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 6936777489418304241676) (lf 1204359)) (node (lf 32438747504683) (lf 1117012567442522202) (lf 7453376416366379712562) (lf 32438747504683)) (node (lf 127556839325892) (lf 900814491796176940) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930605) (lf 127556167467016) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 702640716170477700) (lf 1116982327450206224) (lf 15570108452) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 1008911879311458320) (lf 945859281747066940) (lf 837769598262853778)) (node (lf 133605092925651) (lf 1116994970222805044) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389332) (lf 1564752) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 1116987276527599660) (lf 107763280150566) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 837755296490618908) (lf 1062964968028831826) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 8855392020763685584954) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 120959097602128) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826959) (lf 954870335869190202) (lf 108864268189756) (lf 1826959)) (node (lf 9445602264933595545760) (lf 7379517376979811090472) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778560549) (lf 9150566958536455831630) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 882808885621522440) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155205) (lf 3506545) (lf 8117414146134136815628) (lf 1155205)) (node (lf 8633859947400709554314) (lf 6420169578360718196752) (lf 846777890921480248) (lf 8633859947400709554314)) (node (lf 6241787979) (lf 900815587817979950) (lf 6241787979) (lf 6241787979)) (node (lf 16175194343) (lf 945832893937762316) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 927831143905607708) (lf 990893079265738788) (lf 13892706443)) (node (lf 1499191) (lf 8855391997673941401616) (lf 909834882774548548) (lf 1499191)) (node (lf 51133264076869) (lf 981897974504865844) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 882810542271004722) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 123158389964846) (lf 7748515307749944885286) (lf 12550627475)) (node (lf 35738222026805) (lf 7822284264148849655836) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 927847084676726848) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 1062977062656868447) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 303139) (lf 981891934036115520) (lf 134153572876356) (lf 303139)) (node (lf 116561655931074) (lf 8855337967672552390696) (lf 116561655931074) (lf 116561655931074)) (node (lf 15503777959) (lf 1117015867118256212) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 990900775847247880) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 9002920912068589207564) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 756683910557270032) (lf 945857082321141816) (lf 130303739125901)) (node (lf 6241689613) (lf 900815591307804718) (lf 6241689613) (lf 6241689613)) (node (lf 132507192107241) (lf 111057050353700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87970662170764) (lf 92369915904040) (lf 108857557303332) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 6346436651858344083484) (lf 1062957271447437380) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1117012562409111604) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 945859282216828988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230797) (lf 116561319460916) (lf 11409162282) (lf 121506572230797)) (node (lf 33538661785629) (lf 8043744272225569259548) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 927851482723237960) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 129749620129800) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811120682653817520134) (lf 1117002671837872200) (lf 15838576720) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 1080956277868068904) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 123159933059162) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408193) (lf 9395535884) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7453250302387237781643) (lf 756694357259911184) (lf 1062940778772611108) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 837748699420852240) (lf 8117450201319434911804) (lf 131403384938639)) (node (lf 5436465225) (lf 1080959576402952238) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 860285396771553322) (lf 16443662547) (lf 16443662547))) (node (node (lf 1745043) (lf 783720904101576748) (lf 1062964968028782628) (lf 1745043)) (node (lf 12953526455) (lf 7822194192156302082076) (lf 111056580640842) (lf 12953526455)) (node (lf 66526426882121) (lf 1008919578443104310) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615731) (lf 1062957271447494724) (lf 8389615731) (lf 8389615731))) (node (node (lf 221199) (lf 864791194952532022) (lf 11946098738) (lf 221199)) (node (lf 516151) (lf 7379481348182792060968) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1117015866312949832) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 720904) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241189) (lf 123159530725460) (lf 6936804531906789441586) (lf 57727112241189)) (node (lf 48933166964745) (lf 7084387488397454164012) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 1564680) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 7453250294686092181516) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 7305739392490930634764) (lf 1335435)) (node (lf 102816082665643) (lf 131956429316208) (lf 7748542335944778924082) (lf 102816082665643)) (node (lf 6107553867) (lf 9150539918246993887276) (lf 6107553867) (lf 6107553867)) (node (lf 16108069098) (lf 105012755988492) (lf 16108069098) (lf 16108069098))) (node (node (lf 774704907479523460) (lf 774708756574732316) (lf 846774590507466788) (lf 774704907479523460)) (node (lf 8929061901273685835922) (lf 7896107262643771342864) (lf 1062952873400926268) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 123158187737140) (lf 133605361377491) (lf 133605361377491)) (node (lf 136355885498580) (lf 14093639762) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1515671) (lf 95668450787374) (lf 120957419880486) (lf 1515671)) (node (lf 103916399583387) (lf 954848888547082268) (lf 1062970465587003480) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 123157785575482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 1044950575089516626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346513) (lf 123158390063162) (lf 12617187388) (lf 4362346513)) (node (lf 565315) (lf 7379535391378320605224) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 123159127752782) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 990895278289027080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 882782498147827724) (lf 2617319431)) (node (lf 33538124898341) (lf 1008892088101863440) (lf 7305793459875714990136) (lf 33538124898341)) (node (lf 7315480645) (lf 95665833541678) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 1062926485121916940) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 981874339434151964) (lf 103359999082532) (lf 7600842263877932630150)) (node (lf 65424633258007) (lf 1008923973939544080) (lf 945863679390908484) (lf 65424633258007)) (node (lf 12544308438262509879364) (lf 113258019799092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 1044940128856637490) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 95665833492515) (lf 1044926379995037734) (lf 14698373275)) (node (lf 33539064504365) (lf 8043681221830785957916) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455517) (lf 954868682440998976) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 801717702841434120) (lf 2105567) (lf 2105567))) (node (node (lf 1368227) (lf 1080971125838446656) (lf 129755660517446) (lf 1368227)) (node (lf 1630279) (lf 1008922876038512680) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 1008926177660452950) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359031) (lf 111056043720712) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885787659) (lf 3506557) (lf 8707809035685718540300) (lf 2885787659)) (node (lf 129753983303820) (lf 1008900884195016720) (lf 8117513249515194957880) (lf 129753983303820)) (node (lf 44535523139655) (lf 9150539919346505515054) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124990184) (lf 12818513956) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422740499) (lf 878304193193394216) (lf 945866977925742628) (lf 3422740499)) (node (lf 35737953558581) (lf 7084306414808068325404) (lf 8707908145663846449220) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 1117024657037197364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456441) (lf 1044940129527726140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832378013) (lf 119859854393396) (lf 129753781469226) (lf 14832378013)) (node (lf 106115557187757) (lf 123155772309532) (lf 106115557187757) (lf 106115557187757)) (node (lf 140752589668572) (lf 8855392028460266979400) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657969217) (lf 846767993437601800) (lf 8657969217) (lf 8657969217))) (node (node (lf 100616656707719) (lf 109964250021960) (lf 129756465823826) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 819749693805723692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 131956428734576) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 882782497342259212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740957921293) (lf 819744752043212816) (lf 882798990016725028) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 954842291477315600) (lf 7453376421863937851452) (lf 1071961176664227982)) (node (lf 44535523123217) (lf 900819985864507444) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315731) (lf 1098983323848310826) (lf 16846315731) (lf 16846315731))) (node (node (lf 1745029) (lf 878301994438541356) (lf 134148203937828) (lf 1745029)) (node (lf 16711622839) (lf 8855211860285916020764) (lf 990902974870650954) (lf 16711622839)) (node (lf 12691900403601495457864) (lf 1008923976489680950) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8255135803) (lf 945864779774967878) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 981891933365026870) (lf 103366441533496) (lf 1319067)) (node (lf 1564855) (lf 819747494782468136) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 7896161339924160348238) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 16375513096) (lf 3293449) (lf 3293449))) (node (node (lf 31338833158153) (lf 116561319788628) (lf 828760193340211250) (lf 31338833158153)) (node (lf 44535120437257) (lf 837764097012875308) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 103360468844552) (lf 15906726059) (lf 15906726059)) (node (lf 3195219) (lf 97865930522636) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 9395896332) (lf 77978150488493595035746308)) (node (lf 12349415590) (lf 1080981571400237142) (lf 7231970451485188653106) (lf 12349415590)) (node (lf 48933703852041) (lf 9150449846254446313516) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772246187) (lf 111063492804616) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 954870333050617872) (lf 12616957988) (lf 95117487743115)) (node (lf 63225878470707) (lf 1116971880478572560) (lf 8117477222917199183932) (lf 63225878470707)) (node (lf 62127843385361) (lf 1116992771199516724) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528306159701) (lf 13154902084) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175943) (lf 954870334929666092) (lf 1099008059235991588) (lf 3691175943)) (node (lf 1116998273120780456) (lf 7379481341585722294300) (lf 990907372917112912) (lf 1116998273120780456)) (node (lf 51133398212635) (lf 7822284280641524072506) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 1098987173548294214) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 1116999922186387510) (lf 115461069619256) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 963862685005807656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 8043744299713359953998) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 1062947375842476040) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3211625) (lf 9002839847275296391180) (lf 1089541)) (node (lf 129204227498123) (lf 1117024662070427760) (lf 1044932977064869938) (lf 129204227498123)) (node (lf 129207314768011) (lf 1117015864433901612) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 860288693293219852) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 819744752848519196) (lf 97862440861732) (lf 5301739535)) (node (lf 64325524299827) (lf 900799098633388048) (lf 9003056046445689634876) (lf 64325524299827)) (node (lf 1744981) (lf 954873077803057204) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 15570821224) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 954858789453594670) (lf 9002812839971183280166) (lf 3959660571)) (node (lf 138001260109979) (lf 85770228891676) (lf 9003074078436385194076) (lf 138001260109979)) (node (lf 6241869909) (lf 8855337980866691924032) (lf 6241869909) (lf 6241869909)) (node (lf 1056879) (lf 127556167467096) (lf 1056879) (lf 1056879))) (node (node (lf 1319057) (lf 107214866972730) (lf 108864805060676) (lf 1319057)) (node (lf 1630403) (lf 1008911880922071080) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1008923978502946900) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 945863679390810120) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 9002893890470824935436) (lf 11208417415)) (node (lf 59926403964941) (lf 6862945479326081286160) (lf 8117450199120411656248) (lf 59926403964941)) (node (lf 6241787973) (lf 8855274920576303972398) (lf 6241787973) (lf 6241787973)) (node (lf 1974385) (lf 778276) (lf 1974385) (lf 1974385))) (node (node (lf 10035389073414974177288) (lf 1080971123422527516) (lf 909834881834975268) (lf 10035389073414974177288)) (node (lf 135802102669491) (lf 8855419019271705673744) (lf 1098986069003206724) (lf 135802102669491)) (node (lf 14295916741) (lf 116556554731572) (lf 14295916741) (lf 14295916741)) (node (lf 66528306077753) (lf 990896933730746424) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 102265520603188) (lf 8707908129171172032550) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 8043708243428550230044) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510666338460) (lf 1117015865776078912) (lf 121510666338460) (lf 121510666338460)) (node (lf 2023663) (lf 101158828146696) (lf 2023663) (lf 2023663))) (node (node (lf 88255274378863047984037892) (lf 954873085252239432) (lf 127556905664586) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 8855401018067335692328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 1117015867252473942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 990907372917112840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3473791) (lf 9003074034455920082956) (lf 11476770955)) (node (lf 25841409253391) (lf 7379481334988652527632) (lf 8707908139066776682552) (lf 25841409253391)) (node (lf 131405532717199) (lf 1008926174976098350) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986913395) (lf 129755190755364) (lf 7986913395) (lf 7986913395))) (node (node (lf 1728659) (lf 981877088682983464) (lf 120952453726244) (lf 1728659)) (node (lf 66524279136297) (lf 756690507627036700) (lf 1044943972181082182) (lf 66524279136297)) (node (lf 1108007568553951430) (lf 1008911881861595190) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 945863686705791044) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14832607389) (lf 136347495333923) (lf 1062942977796210730) (lf 14832607389)) (node (lf 105565801365676) (lf 7379472340983537303592) (lf 105565801365676) (lf 105565801365676)) (node (lf 843877) (lf 8855401035659521736776) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 11408850952) (lf 17248952513) (lf 17248952513))) (node (node (lf 8486322024707362447522) (lf 123159128334414) (lf 16375513176) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 123156845461548) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110232232) (lf 107764958093380) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293509) (lf 990868890009763852) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 129751768203276) (lf 1335429)) (node (lf 127555698237606) (lf 123159933378650) (lf 7305793456577180106802) (lf 127555698237606)) (node (lf 127556839325892) (lf 1008916279237083180) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389501035) (lf 12818513928) (lf 8389501035) (lf 8389501035))) (node (node (lf 95118293082253) (lf 123156242235408) (lf 655396) (lf 95118293082253)) (node (lf 133603213631667) (lf 9150404794865009737744) (lf 1044938474622943292) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 927843783054671924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306044981) (lf 13556768842) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1499287) (lf 123158389948460) (lf 97867675353126) (lf 1499287)) (node (lf 67623924949035) (lf 9150368772665060474908) (lf 1062970465587003472) (lf 67623924949035)) (node (lf 121510733439179) (lf 1008916280176607290) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1062960569982378058) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237135) (lf 878307492936286266) (lf 129754720993336) (lf 1237135)) (node (lf 141300197728441) (lf 1116985074618105896) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 963883578277150798) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 891813885987192840) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 846753701128798220) (lf 2483134469)) (node (lf 129205167022219) (lf 136352529088632) (lf 7231970454783723536440) (lf 129205167022219)) (node (lf 1053962173196812426) (lf 1116987273910353964) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927727) (lf 909832137485139980) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 878307490923020316) (lf 882806686598234148) (lf 11745239183)) (node (lf 64325255864357) (lf 7896161305839299887120) (lf 8707755023276515573828) (lf 64325255864357)) (node (lf 51132995625029) (lf 1117002666804314164) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 16375513183) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 123156979630115) (lf 7453331373773036159014) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 1008908581581832220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 8043708263219759530048) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 1062970471157170268) (lf 1007711) (lf 1007711))) (node (node (lf 15100813457) (lf 954870336271843392) (lf 120959433146436) (lf 15100813457)) (node (lf 5704851525) (lf 7600959370658021179432) (lf 5704851525) (lf 5704851525)) (node (lf 16040911015) (lf 1008926177526235220) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 1098986069003108360) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 909804096448970764) (lf 40134926016521)) (node (lf 59927477723149) (lf 1008898685171728400) (lf 891813886658396216) (lf 59927477723149)) (node (lf 6241787917) (lf 7822320302841473335342) (lf 6241787917) (lf 6241787917)) (node (lf 13577380161132323242064) (lf 107764957872164) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 87970662170764) (lf 107212853706780) (lf 1044942872669356068) (lf 87970662170764)) (node (lf 135801968418983) (lf 1117015862554853392) (lf 9002956971651933814852) (lf 135801968418983)) (node (lf 16443482325) (lf 117656066375732) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445950943288) (lf 891817742196850748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12684861595) (lf 109964249595956) (lf 107763548586026) (lf 12684861595)) (node (lf 35738221912093) (lf 1008922875233206300) (lf 35738221912093) (lf 35738221912093)) (node (lf 778327) (lf 8043708267617806041160) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 115454224138248) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 30239724216359) (lf 123158725419080) (lf 720976) (lf 30239724216359)) (node (lf 127008023060679) (lf 1117015864165466152) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 1117010363654537302) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 134148203937800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476885643) (lf 10939293748) (lf 91264834125860) (lf 11476885643)) (node (lf 96218744414351) (lf 9150368766067990708240) (lf 882808886426894396) (lf 96218744414351)) (node (lf 1071978770998050958) (lf 1117015864568119342) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 882796792805621798) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 1116999921246863400) (lf 115454627168292) (lf 14161240211)) (node (lf 66524816023593) (lf 7084324429206577840156) (lf 8707854103567829532742) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 1008916279908171830) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 1044942878508122180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 270351) (lf 10939760692) (lf 107764085456946) (lf 270351)) (node (lf 105565801250972) (lf 9150359772062875484200) (lf 105565801250972) (lf 105565801250972)) (node (lf 1990887) (lf 9150566955237920948296) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 13153894408) (lf 3187075) (lf 3187075))) (node (node (lf 1384489) (lf 113262784905294) (lf 129757942218856) (lf 1384489)) (node (lf 57729796874311) (lf 7084369473998944649260) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255283307) (lf 76972189384712) (lf 8255283307) (lf 8255283307)) (node (lf 3260743) (lf 93467883945996) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 7305712370893166362636) (lf 1335431)) (node (lf 58827831894059) (lf 119857707188314) (lf 891810588660383794) (lf 58827831894059)) (node (lf 15570903238) (lf 1008919577772015660) (lf 15570903238) (lf 15570903238)) (node (lf 7584194605) (lf 127550328922120) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 89619862355984) (lf 15838576676) (lf 774698310208405636)) (node (lf 1089973376620322978) (lf 9150449830861283524624) (lf 9002956967253887303740) (lf 1089973376620322978)) (node (lf 118211795902611) (lf 102262903357492) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434528969722038816768052) (lf 778320) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 1116999921515298860) (lf 108862791794726) (lf 12282159239)) (node (lf 103916399648939) (lf 864776894657495068) (lf 1098993765584666706) (lf 103916399648939)) (node (lf 138003407855819) (lf 954865383906115642) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 129757338239056) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 111063291478076) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 1008906383363850280) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 981897976786665550) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 891816085010481160) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 8707709956493916209164) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 702640710196887568) (lf 8117414170323392626744) (lf 8633913990596238000266)) (node (lf 7315529803) (lf 954858784151732270) (lf 7315529803) (lf 7315529803)) (node (lf 16175194319) (lf 76972190007308) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 954870333855924252) (lf 1044936275599491108) (lf 11745222791)) (node (lf 31339772796967) (lf 9150539902853831098384) (lf 8117477227315245695044) (lf 31339772796967)) (node (lf 64327672078421) (lf 123159127375924) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 891817741525762098) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 1080959579020197934) (lf 8707745999584586399782) (lf 14698111123)) (node (lf 35738222026797) (lf 1008911880116764700) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369885) (lf 7896161332227578953792) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 1099005865245966440) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 123158188548160) (lf 13288210502) (lf 319523)) (node (lf 954873085387358340) (lf 9150485872852442087464) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 123159530405972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326259) (lf 1044943972181000200) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205152082650513412) (lf 3391869) (lf 76971720179724) (lf 9740205152082650513412)) (node (lf 130304812884109) (lf 6420241635954756255760) (lf 990893079265935416) (lf 130304812884109)) (node (lf 7315431437) (lf 7896161322331974303790) (lf 7315431437) (lf 7315431437)) (node (lf 141303419347177) (lf 12818448420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10738606222) (lf 819747502097350696) (lf 1044943972181000228) (lf 10738606222)) (node (lf 9076653869361651826838) (lf 6420223628153316507676) (lf 1098986069003272260) (lf 9076653869361651826838)) (node (lf 48934106587207) (lf 131956428636212) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955257345633878072) (lf 105015977639996) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730843) (lf 117658683621428) (lf 11409227818) (lf 121508719730843)) (node (lf 68723570810925) (lf 1008923974744850460) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827031) (lf 7896161336625625464904) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 134148203511816) (lf 8658067521) (lf 8658067521))) (node (node (lf 100617059377319) (lf 109959484866595) (lf 16375513168) (lf 100617059377319)) (node (lf 118211393151111) (lf 1116985074887098408) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915945) (lf 9150666044325327929434) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440961) (lf 801717702841630732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155085) (lf 774708755769425936) (lf 1098969576328445988) (lf 1155085)) (node (lf 855780147877691534) (lf 864770297587728400) (lf 8560172059089269456956) (lf 855780147877691534)) (node (lf 7583965263) (lf 1116988373421981742) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 860290894329774122) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474323) (lf 94568939159596) (lf 1098993765584617508) (lf 14295474323)) (node (lf 136902151184567) (lf 7895981168451274506268) (lf 990902974870585418) (lf 136902151184567)) (node (lf 66526426865737) (lf 8855392018564662329398) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389615723) (lf 1098986074036666436) (lf 8389615723) (lf 8389615723))) (node (node (lf 778267) (lf 900827140072210486) (lf 127555295051826) (lf 778267)) (node (lf 516143) (lf 7822203205952626606120) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 123158725099592) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 14764703752) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174537) (lf 123159530987604) (lf 7231952437086679138354) (lf 31338833174537)) (node (lf 57729259986953) (lf 7379535393577343860780) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 105015306240008) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 765688907835981836) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 7453313345080875483148) (lf 1597579)) (node (lf 96218878664843) (lf 136354475565176) (lf 97862441107506) (lf 96218878664843)) (node (lf 7181295691) (lf 954857687324721196) (lf 7181295691) (lf 7181295691)) (node (lf 131957302050988) (lf 76972189581324) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1171471) (lf 878296495806578716) (lf 882803388063301668) (lf 1171471)) (node (lf 33538930286643) (lf 8043681215233716191248) (lf 1098981670956761148) (lf 33538930286643)) (node (lf 120410953375891) (lf 1080969471201902644) (lf 120410953375891) (lf 120410953375891)) (node (lf 16645005554) (lf 1564760) (lf 16645005554) (lf 16645005554))) (node (node (lf 1515681) (lf 819750800632234030) (lf 127554489745446) (lf 1515681)) (node (lf 138001394393259) (lf 963856087936040988) (lf 1098999263142838360) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 7822320312737077985344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852565098911132447113276) (lf 1044950569250971730) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319069) (lf 1080966176089964602) (lf 120958896275516) (lf 1319069)) (node (lf 581699) (lf 1008908582387138600) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 9150666037728258162766) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 1044938474622779400) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 7748515293456293724172) (lf 4764803079)) (node (lf 24741897609229) (lf 702640715028725776) (lf 7453367412465659838520) (lf 24741897609229)) (node (lf 5033730061) (lf 7822239238048180518958) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 1062972117002059788) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 981891931620196380) (lf 990895278289027108) (lf 1187857)) (node (lf 65424633159703) (lf 8855401004873196158992) (lf 107758045757508) (lf 65424633159703)) (node (lf 121510330785989) (lf 963886874261880884) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 1098983324385181746) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 95668451377198) (lf 8117513239619590307878) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 1008916278163341340) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 8043744292016778559552) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105535) (lf 76971719622664) (lf 2105535) (lf 2105535))) (node (node (lf 1400995) (lf 1116998271643877440) (lf 134153707094086) (lf 1400995)) (node (lf 47834058006599) (lf 8855392010868080934952) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 8855419057754612645974) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 5906235400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033271307) (lf 3539325) (lf 9002956940865608237068) (lf 5033271307)) (node (lf 1062952877763674252) (lf 8855211853688846254096) (lf 9002956965054864048184) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 954858786836348974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541484) (lf 6376063012) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570453523) (lf 864783498371137576) (lf 990902974870536228) (lf 5570453523)) (node (lf 31339772813353) (lf 7379454319987958022172) (lf 9003074065242245660740) (lf 31339772813353)) (node (lf 135804116164807) (lf 131949717749812) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 1062954528037240892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506840682637) (lf 15033720884) (lf 134151828045866) (lf 121506840682637)) (node (lf 106115557187741) (lf 774711498374479912) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095008) (lf 9150539933640156676168) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249018097) (lf 91264834125832) (lf 17249018097) (lf 17249018097))) (node (node (lf 127005875314855) (lf 954876383787122766) (lf 134154512400466) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 837764092583641132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789159081) (lf 136354475245688) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 909804095509135372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1946296333) (lf 837759150552727568) (lf 93463857414180) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 963849490866274320) (lf 891816085681651772) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 954863182198259764) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 12819251250) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295474309) (lf 837764099630121004) (lf 1062970465587003428) (lf 14295474309)) (node (lf 12953526441) (lf 9150359765465805717532) (lf 1062960569982320714) (lf 12953526441)) (node (lf 1549304248486510664) (lf 1008926175512969270) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16846315739) (lf 108864469663814) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 123157517459510) (lf 107764488110136) (lf 1319063)) (node (lf 1564847) (lf 837761893560385576) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 8043735292514105196622) (lf 1597603) (lf 1597603)) (node (lf 3326217) (lf 828760191729549320) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999397) (lf 981902379597906006) (lf 7748461271151486107698) (lf 57728185999397)) (node (lf 57730333745221) (lf 7379562415175108132908) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 107764957872136) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 101164465455116) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1106053) (lf 3178841) (lf 9395961868) (lf 1106053)) (node (lf 127555698237606) (lf 1117010366271782998) (lf 846774591849726002) (lf 127555698237606)) (node (lf 57729796874249) (lf 864785694777147436) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 12818448392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 963859940119330832) (lf 13153894436) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 79173159125008) (lf 8707773033276978577468) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 100063880069172) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 13154115652) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838921751) (lf 963864889196724268) (lf 93469628776486) (lf 5838921751)) (node (lf 1531963) (lf 8043564128240474112028) (lf 120952453791824) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 1008911882130030650) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1130536563082215610) (lf 111057050468426) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1269903) (lf 100066497888310) (lf 12348751928) (lf 1269903)) (node (lf 11806492703664705601568) (lf 981877083783725096) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 1008923978100293710) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 1098976173398310920) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3309929) (lf 7231970430594467725324) (lf 872488965)) (node (lf 102816082649227) (lf 131952335093872) (lf 1098976173398622258) (lf 102816082649227)) (node (lf 1053962173398212802) (lf 123156846051372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 846753702135431180) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 878301993364799516) (lf 990889780730806308) (lf 5301985295)) (node (lf 64324987412517) (lf 7896134284241535614992) (lf 891820483728162884) (lf 64324987412517)) (node (lf 51133264076883) (lf 963880277192015924) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 15839256684) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 954870335063883822) (lf 6936804525309719674918) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 1008906382558543900) (lf 9003074085033454960744) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 9150485886046581620800) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 127550328922200) (lf 1056863) (lf 1056863))) (node (node (lf 1581217) (lf 900825489529700416) (lf 111063828348996) (lf 1581217)) (node (lf 1663171) (lf 8855301938875533361192) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 8855401042256591503444) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 107758045659144) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 891789697939456012) (lf 13355901063)) (node (lf 33538124849165) (lf 7084306408210998558736) (lf 8707746009480191049784) (lf 33538124849165)) (node (lf 7315529797) (lf 7822284274044454305838) (lf 7315529797) (lf 7315529797)) (node (lf 62129722695761) (lf 105015306240036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389081661512728588) (lf 1116982328255512604) (lf 945863679390810148) (lf 10035389081661512728588)) (node (lf 101717107859607) (lf 9150566924451595370512) (lf 945863679793578052) (lf 101717107859607)) (node (lf 16443416787) (lf 123159664312372) (lf 16443416787) (lf 16443416787)) (node (lf 66528305946681) (lf 1044940129259290680) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478164998020038606860) (lf 107214866432052) (lf 9003056034351061729318) (lf 10478164998020038606860)) (node (lf 35738221977645) (lf 1008919576698273820) (lf 35738221977645) (lf 35738221977645)) (node (lf 123160135106716) (lf 123158188228672) (lf 123160135106716) (lf 123160135106716)) (node (lf 2023615) (lf 103358119837704) (lf 2023615) (lf 2023615))) (node (node (lf 88255274414891845003001860) (lf 963880284506996808) (lf 129755928952906) (lf 88255274414891845003001860)) (node (lf 118211393167559) (lf 1008926174573445160) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 123159664623702) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 1098993765584617480) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3506559) (lf 11140382756) (lf 13624254603)) (node (lf 61026049810471) (lf 7822203192758487072784) (lf 9003074058645175894072) (lf 61026049810471)) (node (lf 131405532684431) (lf 8855419035764380090414) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255348851) (lf 134153237332004) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 123156577935400) (lf 127550328799268) (lf 12013723795)) (node (lf 35737953542185) (lf 774704901304713244) (lf 1044943972181147718) (lf 35737953542185)) (node (lf 999917328870719638) (lf 9150449851752004452406) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445854497302812360888) (lf 945863680263340100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730829) (lf 136350381572148) (lf 8707854088174666743850) (lf 121508719730829)) (node (lf 105565801365660) (lf 7895981175048344272936) (lf 105565801365660) (lf 105565801365660)) (node (lf 942183) (lf 963880279742267464) (lf 942183) (lf 942183)) (node (lf 17248821441) (lf 11945787400) (lf 17248821441) (lf 17248821441))) (node (node (lf 8486285992611741450374) (lf 1080977171206242382) (lf 127558113624156) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 1080958476085526572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129196200) (lf 12818571352) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342661) (lf 1062926485121433612) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 134149814779916) (lf 1597573)) (node (lf 15570763945) (lf 123159933640794) (lf 882803388868755506) (lf 15570763945)) (node (lf 13490503876) (lf 8855337969871575646252) (lf 13490503876) (lf 13490503876)) (node (lf 7584194661) (lf 6376062984) (lf 7584194661) (lf 7584194661))) (node (node (lf 95118293049477) (lf 123158389719056) (lf 720932) (lf 95118293049477)) (node (lf 133602945163411) (lf 1008908580776525840) (lf 1062952873400860732) (lf 133602945163411)) (node (lf 102158438020455122562727954) (lf 954865381221548084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 14966931530) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1761431) (lf 1080958479508570156) (lf 101166210285606) (lf 1761431)) (node (lf 94905178124558541550665770) (lf 783712105391308828) (lf 1098999263142838352) (lf 94905178124558541550665770)) (node (lf 138003542139091) (lf 900822188377571386) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 1098989372571549770) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564823) (lf 900827140340645946) (lf 134152767569976) (lf 1564823)) (node (lf 869299194305118368) (lf 92367298658344) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 1008926177123582030) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1044936275599491080) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 7748479264659274694668) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 6198808649475800924176) (lf 846777890384609336) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 837765192095268910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 909804096918732812) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 900809546141335580) (lf 101160438923300) (lf 13892722831)) (node (lf 64325524299813) (lf 8043735258429244735504) (lf 9002902928456405270596) (lf 64325524299813)) (node (lf 64327672045651) (lf 109959484866612) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 860290894866645042) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 123156980588590) (lf 8560136018197622521894) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 837755300919853084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369941) (lf 1008919579114192960) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 1062970465587028060) (lf 974959) (lf 974959))) (node (node (lf 15101075617) (lf 963877535526600768) (lf 127556503011396) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 8043681228427855724584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 8855419056655101018196) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 108857020432392) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 8117477196528920117260) (lf 9740061023700435124228)) (node (lf 103915460059277) (lf 8855193839290336739344) (lf 7748542339243313807416) (lf 103915460059277)) (node (lf 7315529741) (lf 7896107279136445759534) (lf 7315529741) (lf 7315529741)) (node (lf 13577380161132323209296) (lf 108864469516324) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 87970662170764) (lf 774711505823563816) (lf 1062957271447273508) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 123154967003152) (lf 990899676335767620) (lf 7010591510958326464662)) (node (lf 16443416773) (lf 123159932780596) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445950812216) (lf 909830485197799484) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832345243) (lf 113262784528436) (lf 108863060230186) (lf 14832345243)) (node (lf 68723839311917) (lf 8855392004271011168284) (lf 68723839311917) (lf 68723839311917)) (node (lf 778319) (lf 1008919579651063880) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 5905874952) (lf 2105473) (lf 2105473))) (node (node (lf 56628540203047) (lf 123158725681224) (lf 14764703824) (lf 56628540203047)) (node (lf 118210990497927) (lf 123156577615912) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 1080987070501879898) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 1062977062656868360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624369291) (lf 131952334995523) (lf 945847186716147748) (lf 13624369291)) (node (lf 131403384971431) (lf 783705508321542160) (lf 7748515319844572790844) (lf 131403384971431)) (node (lf 1071978770998018190) (lf 123156980269102) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 1062940778773078054) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 92369916493864) (lf 990907372917112868) (lf 14161436819)) (node (lf 11511308765289750364200) (lf 7379472334386467536924) (lf 8707908146763358076998) (lf 11511308765289750364200)) (node (lf 48934106603593) (lf 9150485880549023481910) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410180968632) (lf 1044942872669577284) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 778273) (lf 13087244340) (lf 111062620389426) (lf 778273)) (node (lf 532543) (lf 774711503206318120) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 981894678251782216) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 13288128520) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 963886881576763476) (lf 134155988795496) (lf 31338833174565)) (node (lf 44535120453641) (lf 1008906383632285740) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 12818087944) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 6936741460621285212172) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 7748434228663000907788) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 119859854671962) (lf 8560181060790966075442) (lf 90068884478223274941366282)) (node (lf 15570903236) (lf 1008922876306948140) (lf 15570903236) (lf 15570903236)) (node (lf 8389500973) (lf 129755190755336) (lf 8389500973) (lf 8389500973))) (node (node (lf 774704907479523466) (lf 756694358065217564) (lf 16375513124) (lf 774704907479523466)) (node (lf 1089971177395601554) (lf 864770301614358544) (lf 990895278289256508) (lf 1089971177395601554)) (node (lf 133605361361107) (lf 900825483422728244) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676543674628493180980) (lf 1826896) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 94568939749420) (lf 11140726822) (lf 14429642887)) (node (lf 103916399648923) (lf 900805692213329948) (lf 9003002015344788996178) (lf 103916399648923)) (node (lf 120410684874907) (lf 8043744288718243676218) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 115455096979538) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830097) (lf 981891933633462330) (lf 12617121852) (lf 2214830097)) (node (lf 1153027620231119008) (lf 8855256902879259574312) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449944167) (lf 1080987069696573518) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 103359462211592) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3178869) (lf 9002857861673805905932) (lf 1613957)) (node (lf 8633913991695749628042) (lf 7084252365015470014480) (lf 8560136028093227171896) (lf 8633913991695749628042)) (node (lf 5436432397) (lf 123156979679278) (lf 5436432397) (lf 5436432397)) (node (lf 16175194287) (lf 990868890211549196) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 963859940924637212) (lf 1098979471933243428) (lf 13892706439)) (node (lf 30239992635415) (lf 954842294161932304) (lf 8707773037675025088580) (lf 30239992635415)) (node (lf 64327403610181) (lf 1080977167783411764) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 97862910935090) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 1116988376039227438) (lf 9002893904764476096550) (lf 12550627467)) (node (lf 35738222026781) (lf 864776898684125212) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 8855392024062220468288) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 1099008064269221996) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 123158390112320) (lf 13288276038) (lf 352291)) (node (lf 109964384813188) (lf 900812292772921384) (lf 109964384813188) (lf 109964384813188)) (node (lf 1908841) (lf 9150666041026793046100) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 1062958370958917640) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152083120300038) (lf 3416479) (lf 1062926485121794060) (lf 9740205152083120300038)) (node (lf 103365704237196) (lf 774698304234946576) (lf 1062950674377605176) (lf 103365704237196)) (node (lf 7315628045) (lf 1008922876441165870) (lf 7315628045) (lf 7315628045)) (node (lf 1153054011731837160) (lf 115461539381284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10738606220) (lf 878301994170105896) (lf 1062958370958917668) (lf 10738606220)) (node (lf 9076653868811560468630) (lf 756690502795198492) (lf 8707854102468317904964) (lf 9076653868811560468630)) (node (lf 65426915254355) (lf 136354475212852) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554793) (lf 103360469073980) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805813389) (lf 117660831105076) (lf 120957688315946) (lf 10805813389)) (node (lf 68723570810909) (lf 1008926173768138780) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 8043735289215570313288) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 11140382728) (lf 8658034801) (lf 8658034801))) (node (node (lf 96218610196615) (lf 109962102538312) (lf 14093582418) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 7822203208151649861676) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608430249) (lf 1080983765658763354) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473729) (lf 828739301008506892) (lf 3473729) (lf 3473729)))) (node (node (node (lf 15944059559947) (lf 783715955024183312) (lf 11408850980) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 900799095143563280) (lf 8707746011679214305340) (lf 1071961176664260774)) (node (lf 5436465169) (lf 837769590141796404) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 882810541734133802) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286277) (lf 107213926858796) (lf 127550328864804) (lf 1286277)) (node (lf 12416639145) (lf 8043555121041219354652) (lf 1062960569982255178) (lf 12416639145)) (node (lf 12691900403601495457864) (lf 9150539923744552026166) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8389615707) (lf 108864469598278) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 963877534855512118) (lf 129754318340146) (lf 188431)) (node (lf 1581247) (lf 1008901985317273640) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 1080973870054113352) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 15570108424) (lf 3178761) (lf 3178761))) (node (node (lf 57728185999399) (lf 1080980471888609364) (lf 7305739413381651562546) (lf 57728185999399)) (node (lf 48933703852101) (lf 1008908582655574060) (lf 48933703852101) (lf 48933703852101)) (node (lf 16846266603) (lf 105015708942344) (lf 16846266603) (lf 16846266603)) (node (lf 3490127) (lf 8117333081340843999244) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 7748461250260765179916) (lf 1335443)) (node (lf 129204361732267) (lf 136354475827320) (lf 990889780731052082) (lf 129204361732267)) (node (lf 129207314800843) (lf 1008923975818592300) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302050988) (lf 860280996711710732) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1140973579) (lf 783715955829489692) (lf 891810587452260388) (lf 1140973579)) (node (lf 31339638579237) (lf 1008916277358034960) (lf 8560280145480326545468) (lf 31339638579237)) (node (lf 8043744303020015894674) (lf 1116998268757737524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136355885498580) (lf 14765514844) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12349341846) (lf 837765199141748782) (lf 129753513033766) (lf 12349341846)) (node (lf 138001394393243) (lf 123155771719708) (lf 1062977062656868440) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 7896107289032050409536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 1062964973599031378) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805813393) (lf 1080971125435793466) (lf 127555966140476) (lf 10805813393)) (node (lf 614467) (lf 8855274917277769089064) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1080977168588996686) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 1098981670956531720) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 882782498684698636) (lf 4765048839)) (node (lf 59926403964965) (lf 6346436645261274316816) (lf 882806687403638840) (lf 59926403964965)) (node (lf 7315628107) (lf 1008906383766503470) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 1098983321835044876) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 123156242333724) (lf 1044938474622779428) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 9150548910053085855760) (lf 990899676335702084) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 123159530078260) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 882810542673657912) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 95665833664558) (lf 9002956955159259398182) (lf 1286173)) (node (lf 68723570860085) (lf 8855337961075482624028) (lf 68723570860085) (lf 68723570860085)) (node (lf 123160135155924) (lf 1008923977160769600) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056439) (lf 91262015537160) (lf 2056439) (lf 2056439))) (node (node (lf 1466531) (lf 1116999922857476160) (lf 13556645962) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 9150539916047970631720) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642281) (lf 9150566962934502342742) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 120952453726216) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033517067) (lf 3359103) (lf 1062926485121859596) (lf 5033517067)) (node (lf 1062952877763674252) (lf 774698309066784784) (lf 1098979471933505592) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 1008923975952810030) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 120959097602084) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237139) (lf 900812295390167080) (lf 1062960569982205988) (lf 1237139)) (node (lf 66524279136309) (lf 1008898685977034780) (lf 9002920943954426413126) (lf 66524279136309)) (node (lf 118211661586583) (lf 136347764326452) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 1098983325056270396) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719763613) (lf 15033983028) (lf 8117414162626811232298) (lf 121508719763613)) (node (lf 103916399599773) (lf 6715389554328785485864) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564941984) (lf 954873080487510088) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 1044926379994693640) (lf 17249018081) (lf 17249018081))) (node (node (lf 100617059360903) (lf 963883583041880142) (lf 14764703832) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 864785690750517292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 1117024657305698416) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 76971182948364) (lf 3178821) (lf 3178821)))) (node (node (node (lf 3020038157) (lf 864780748316999696) (lf 990885382684229668) (lf 3020038157)) (node (lf 1466419) (lf 981863889644191760) (lf 8560181066288524214332) (lf 1466419)) (node (lf 7583965257) (lf 963870381587218484) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 12819300408) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702723204) (lf 864785697394393132) (lf 1098999263142838308) (lf 116558702723204)) (node (lf 136902151184553) (lf 774704906136551452) (lf 1098989367538155594) (lf 136902151184553)) (node (lf 1549304248486494280) (lf 1117015865104990262) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 16846315707) (lf 108858027212870) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 123158390030390) (lf 108863999754296) (lf 1319055)) (node (lf 1581121) (lf 864783491727261736) (lf 1581121) (lf 1581121)) (node (lf 1089999768120737954) (lf 1008922878588649550) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3375377) (lf 891810587452260360) (lf 3375377) (lf 3375377))) (node (node (lf 57727112224777) (lf 123159664943190) (lf 8117396152626348228658) (lf 57727112224777)) (node (lf 48933166948361) (lf 7822284272944942678060) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 107758515421192) (lf 16040943787) (lf 16040943787)) (node (lf 3293523) (lf 103363488743436) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1138821) (lf 3211609) (lf 120955675049996) (lf 1138821)) (node (lf 15570641062) (lf 1117010368419266646) (lf 846774592386596914) (lf 15570641062)) (node (lf 57730333745161) (lf 7822320301741961707564) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 115461539381256) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 963877532305375248) (lf 13288128548) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 7084369458605781860368) (lf 9002920938456868274236) (lf 92487031319405306755432466)) (node (lf 50033618231379) (lf 864793387331960884) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 13289119814) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 981879287706239020) (lf 6936741474914936373286) (lf 1237139)) (node (lf 33539064487979) (lf 1008901984511967260) (lf 134148203937872) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 864793391358541882) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084829) (lf 1044946171204460618) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1564827) (lf 107214598537270) (lf 120958627840056) (lf 1564827)) (node (lf 11806492703664705568800) (lf 123156577026088) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 8855401038958056620110) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 846777889042399240) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 7305757406889440149516) (lf 2483101701)) (node (lf 129205167055019) (lf 131954482577520) (lf 9003001997752602951730) (lf 129205167055019)) (node (lf 981897982089117834) (lf 9150666019036560490540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 882810539720867852) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 837759151358033948) (lf 1098976173398310948) (lf 9731956875)) (node (lf 33538930286629) (lf 8043708236831480463376) (lf 891820484265033796) (lf 33538930286629)) (node (lf 48933972369477) (lf 123158724673588) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 15838576735) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 963877534318641198) (lf 8560118003799113007142) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 7084387479601361141788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369947) (lf 900825486912454720) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 129749620613208) (lf 1007735) (lf 1007735))) (node (node (lf 1843361) (lf 927847087293972544) (lf 13153992772) (lf 1843361)) (node (lf 1728707) (lf 9150449844055423057960) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 9150548947436481200212) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 1044942872669356040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 9002902897670079692812) (lf 13356032135)) (node (lf 59927477723173) (lf 7379454313390888255504) (lf 9002893914660080746552) (lf 59927477723173)) (node (lf 5436383245) (lf 8855301942174068244526) (lf 5436383245) (lf 5436383245)) (node (lf 13577380161132323242088) (lf 105015708942372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035389081661512728584) (lf 1116999920441557020) (lf 107758045659172) (lf 10035389081661512728584)) (node (lf 135802102669479) (lf 981863891926204432) (lf 8117513256112264724548) (lf 135802102669479)) (node (lf 134705007206597) (lf 1080981565829988404) (lf 134705007206597) (lf 134705007206597)) (node (lf 66527500640313) (lf 1098983324787834936) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478164998020239958028) (lf 105564055535668) (lf 101166478721066) (lf 10478164998020239958028)) (node (lf 35738221977629) (lf 9150512887853136592924) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 1116998269026631744) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 108856349065224) (lf 1958111) (lf 1958111))) (node (node (lf 88255274414894044026257412) (lf 981894680869027912) (lf 134153975529546) (lf 88255274414894044026257412)) (node (lf 127007486189767) (lf 8855419032465845207080) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751488355205487591464) (lf 9150666042126304673878) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440955) (lf 127550328864776) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476787339) (lf 3539327) (lf 828753594659684388) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 1008901983706660880) (lf 7305793462074738245692) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 981880384600621102) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 12819152934) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 123158389915688) (lf 129749620490276) (lf 14161207443)) (node (lf 66524816023605) (lf 6715389547731715719196) (lf 1062958370959065158) (lf 66524816023605)) (node (lf 1108007568553951382) (lf 864791192335286326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 107758515585092) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615939724) (lf 136347495456820) (lf 101167015591986) (lf 8117414157133615939724)) (node (lf 864795044787617948) (lf 1008900885805629480) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106994141370981130044981282) (lf 1008926176720928840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157561459784024256) (lf 12348489736) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8486322021408760414342) (lf 1117005970372755534) (lf 129757136912476) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 1116987273641361452) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621220008) (lf 129755190755423) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162439) (lf 1098955282677268492) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 6789203536828359393292) (lf 1138823)) (node (lf 1400875) (lf 1080983768276009050) (lf 7748515314347014651954) (lf 1400875)) (node (lf 127556839325892) (lf 9150485875051465343020) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389533805) (lf 120959097602056) (lf 8389533805) (lf 8389533805))) (node (node (lf 6346382602072256233604) (lf 1080953530431176720) (lf 14764703780) (lf 6346382602072256233604)) (node (lf 133603213598867) (lf 7379562399781945344016) (lf 1098981670956695612) (lf 133603213598867)) (node (lf 120410953392339) (lf 123157785034804) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 655423) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 1080971124496269356) (lf 103365233573926) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 819740897712701468) (lf 990907372917162066) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 1008919578711539770) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 12818514000) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564815) (lf 927848738104918074) (lf 107764756545596) (lf 1564815)) (node (lf 1153027620231151800) (lf 7084369471799921393704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 8855419053356566134862) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 1098979471933243400) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 846753701665669132) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 6346382602065745772560) (lf 7748479288848530505784) (lf 8633913991695816810658)) (node (lf 5436432453) (lf 864786790262145070) (lf 5436432453) (lf 5436432453)) (node (lf 16175194347) (lf 122604942393356) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 900827138327379996) (lf 101160975794212) (lf 11745222795)) (node (lf 11363716799950966136882) (lf 1008922874427899920) (lf 909834882237677636) (lf 11363716799950966136882)) (node (lf 64327135158341) (lf 954876376337989684) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 846774592856358962) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 123156979802158) (lf 9002857875967457067046) (lf 14698127515)) (node (lf 1548349) (lf 7379562406379015110684) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 9150512907644345892928) (lf 6241820701) (lf 6241820701)) (node (lf 909407) (lf 1098999268176199772) (lf 909407) (lf 909407))) (node (node (lf 1335331) (lf 981890282822516800) (lf 129755526299716) (lf 1335331)) (node (lf 117111478853765) (lf 1008916278968647720) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 1080987070099226708) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 108857557303304) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 8707773006888699510796) (lf 9740205138888510980100)) (node (lf 130304812884139) (lf 9150341744470226436112) (lf 8707773031077955321912) (lf 130304812884139)) (node (lf 7315628101) (lf 1008916279371300910) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132188991568) (lf 111063492804644) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731948684) (lf 783718705078321192) (lf 1098986069003108388) (lf 9731948684)) (node (lf 9076653869361651925158) (lf 1080943083728535568) (lf 1044942872669519940) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 1080983764853276724) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643491687329514818043960) (lf 945860937725395004) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914386186381) (lf 116559171977268) (lf 111062083518506) (lf 103914386186381)) (node (lf 68723839311901) (lf 954848891231698972) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 8855365006862502707272) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 127550328438792) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811084653856798556166) (lf 1080973874818842696) (lf 15570108496) (lf 88859811084653856798556166)) (node (lf 127007083520135) (lf 9150666016837537234984) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789404841) (lf 1117015867520909402) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375425) (lf 1099005860212703240) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624500363) (lf 734172510832263184) (lf 1044926379994693668) (lf 13624500363)) (node (lf 131403384971407) (lf 819734300642934800) (lf 882808886963765308) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 9150666020136072118318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 12819185706) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286291) (lf 107213659013160) (lf 1044950569250865188) (lf 1286291)) (node (lf 106115288719529) (lf 7600833263271384809500) (lf 9003056051943247773766) (lf 106115288719529)) (node (lf 66526426882133) (lf 900819989354315830) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 1062957277017636932) (lf 2056315) (lf 2056315))) (node (node (lf 221207) (lf 878304194132918326) (lf 11946033202) (lf 221207)) (node (lf 516155) (lf 783718697629237288) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1080987069293920328) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 655368) (lf 3260675) (lf 3260675))) (node (node (lf 22542605918217) (lf 981901280086278228) (lf 134156257230956) (lf 22542605918217)) (node (lf 57730333745223) (lf 9150404810258172526636) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742763) (lf 105014769303560) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 7231889365801174908940) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 7231952416195958210572) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 131956429054064) (lf 9002902918560800620594) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 8855392013067104190508) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 134153237331976) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907278172292) (lf 878294296783290396) (lf 828760191729549348) (lf 774704907278172292)) (node (lf 1089973376418857106) (lf 7822320286348798918672) (lf 1044938474623008828) (lf 1089973376418857106)) (node (lf 120410819158163) (lf 954868679756480564) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641320661) (lf 14094426194) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429905047) (lf 107213927448620) (lf 11140792358) (lf 14429905047)) (node (lf 138001394393267) (lf 927827290380206108) (lf 9003074072938827055186) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 1008923976758116410) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 990907373118521426) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346525) (lf 123157785894970) (lf 115461338054716) (lf 4362346525)) (node (lf 1597507) (lf 9150404808059149271080) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 1117015866715603022) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 103359999082504) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3195253) (lf 7453367388276404027404) (lf 1105927)) (node (lf 1417261) (lf 7895909104260166680592) (lf 9002857885863061717048) (lf 1417261)) (node (lf 6241738821) (lf 1116988373152989230) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 1062954524816015372) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 963877533110681628) (lf 103359462211620) (lf 13892968591)) (node (lf 65424633258023) (lf 8043744265628499492880) (lf 9002920942854914785348) (lf 65424633258023)) (node (lf 64327672045637) (lf 1117005965339246644) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 990889780932476978) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1116999921649516590) (lf 8707773021182350671910) (lf 14698111115)) (node (lf 68723839311931) (lf 7822320292945868685340) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977949) (lf 9150539929242110165056) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 9395339272) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 1080969474624847936) (lf 120959567364166) (lf 417827)) (node (lf 116561454579844) (lf 1008919577503580200) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243881) (lf 1080980467123880020) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 1098987168514752520) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152083120300036) (lf 3441021) (lf 1098955282677628940) (lf 9740205152083120300036)) (node (lf 129754989961386) (lf 7379472327789397770256) (lf 945857082723811384) (lf 129754989961386)) (node (lf 1695823) (lf 8855392014166615818286) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 115455096930340) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 837761900606865448) (lf 111056043720740) (lf 1204243)) (node (lf 1515577) (lf 6862945485923151052828) (lf 9003002007648207601732) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 15033401396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554745) (lf 990895278490615868) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12684894365) (lf 119857706909748) (lf 127554758180906) (lf 12684894365)) (node (lf 68723570745373) (lf 1117015863360159772) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474209) (lf 1008922878185996360) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658034753) (lf 828753594659684360) (lf 8658034753) (lf 8658034753))) (node (node (lf 127005338443943) (lf 109959484866627) (lf 127557442535506) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 1008901985585709100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 1117024664016584816) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 846753699786424332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 15944059559941) (lf 89619861766160) (lf 846770192460890148) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 927820693310439440) (lf 9002893916859104002108) (lf 1071961176664260750)) (node (lf 62127843434569) (lf 864791188308672564) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880243) (lf 1062954526829281322) (lf 16577880243) (lf 16577880243))) (node (node (lf 1745053) (lf 819749701120606252) (lf 129749620555812) (lf 1745053)) (node (lf 136901614297257) (lf 1008900885000323100) (lf 9002956974950468698186) (lf 136901614297257)) (node (lf 1549287205854937160) (lf 8043744286519220420662) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 8389615675) (lf 945864786217418822) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614215221262) (lf 981884785264377910) (lf 134152364916786) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 783718702461075496) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 1117002667073142856) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 15838576648) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241161) (lf 1117009268907638868) (lf 7453313365971596410930) (lf 57727112241161)) (node (lf 57729796874309) (lf 8855274919476792344620) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 105015977410568) (lf 15906726091) (lf 15906726091)) (node (lf 3162451) (lf 8707628891700623392780) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 8117396131735627300876) (lf 1597587)) (node (lf 102815948431499) (lf 15033720956) (lf 1098976173398556722) (lf 102815948431499)) (node (lf 120410416439435) (lf 8855419034664868462636) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906717868) (lf 12818939916) (lf 15906717868) (lf 15906717868))) (node (node (lf 1140973575) (lf 89620667072540) (lf 97861903990820) (lf 1140973575)) (node (lf 64325255864371) (lf 8855337954478412857360) (lf 8707854098070271393852) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 105561438289972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443654356) (lf 14764728412) (lf 16443654356) (lf 16443654356))) (node (node (lf 1269787) (lf 864786796906020910) (lf 134151559610406) (lf 1269787)) (node (lf 102816351084699) (lf 1080949679992504348) (lf 1099005860212703320) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 8043681241621995257920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 1062964968028889170) (lf 1056891) (lf 1056891))) (node (node (lf 12953329821) (lf 1116999922454822970) (lf 129754989428796) (lf 12953329821)) (node (lf 680003) (lf 837761897989619752) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1117005965608026190) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 891820483057057800) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 8117450174931155845132) (lf 11208351879)) (node (lf 33538124898317) (lf 6420223621556246741008) (lf 7748515317645549535288) (lf 33538124898317)) (node (lf 6241738765) (lf 8855256906177794457646) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 105014769303588) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 123158389817372) (lf 1062952873400696868) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 963849493416689680) (lf 1044942872669454404) (lf 93696104730989123407757334)) (node (lf 14832804051) (lf 1080980466318344244) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 105015709204536) (lf 2039929) (lf 2039929))) (node (node (lf 10478020867438799962124) (lf 100066497314868) (lf 1098969576328855590) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 900805695703154716) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008927827197329564) (lf 9150548936441364922432) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056431) (lf 294920) (lf 2056431) (lf 2056431))) (node (node (lf 29140078370853) (lf 105564056027200) (lf 13556711498) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 954855488301465640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129453998121) (lf 981902374833176662) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522871) (lf 127550328799240) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 1098955282677694476) (lf 9597722763)) (node (lf 129754989961356) (lf 6715398548333900709904) (lf 8707854095871248138296) (lf 129754989961356)) (node (lf 131405532717255) (lf 8855401021365870575662) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663525096) (lf 120952655151140) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1269907) (lf 900827139132686376) (lf 115454224498724) (lf 1269907)) (node (lf 35737953558569) (lf 8855193845887406506012) (lf 108857557385286) (lf 35737953558569)) (node (lf 135804116164759) (lf 7379562420672666271798) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 891820491177246788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12684861581) (lf 131952334995508) (lf 8707709972986590625834) (lf 12684861581)) (node (lf 106115557073053) (lf 6862963506918730334248) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564941984) (lf 8043744296414825070664) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018049) (lf 1062940778772611080) (lf 17249018049) (lf 17249018049))) (node (node (lf 127005875364007) (lf 981897979403911246) (lf 15570108504) (lf 127005875364007)) (node (lf 1646665) (lf 900814488306352172) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 105015306608690) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195205) (lf 945832893064970252) (lf 3195205) (lf 3195205)))) (node (node (node (lf 3020136461) (lf 878307490117713936) (lf 11945787428) (lf 3020136461)) (node (lf 32439284441139) (lf 123154966413328) (lf 909830484191166524) (lf 32439284441139)) (node (lf 5436416017) (lf 123157516566580) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 12819333180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 927836092177694764) (lf 1062977062656868388) (lf 1237015)) (node (lf 16711688377) (lf 783712100559470620) (lf 8707854105766852788298) (lf 16711688377)) (node (lf 1794139) (lf 1116992771468492854) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1044943978019749958) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 1080963977066709046) (lf 111063023042616) (lf 1564833)) (node (lf 11806208975238779568160) (lf 900812289283096616) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 8855392031758801862734) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 97862440861704) (lf 3408145) (lf 3408145))) (node (node (lf 57728185999369) (lf 123159665205334) (lf 8707691962986127622194) (lf 57728185999369)) (node (lf 57729259970569) (lf 1008911881190506540) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 108864469516296) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 107761535320076) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p35693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50ec0f25441834e0472a1fc74b04e2064aa1ec0470b620f72a1dc0b3015e00821d6c399075950e62b6801503c950de1bc86b102160b4224fc3a7093d50d61bd80ab26d5508e0869422a867065c19a9431824605023c7c7db0f1d50be09386f9090e141aa16c4ef178150ae2d385e4a85318c4317857ca84f0de408582cc908b211c42254258b4e1782828c43908a6414224fc67d093d508e2a986b7079613a224fc0ed093d50861d286030af91ea62b6801503cd0ca61bb8328842b17bc02c8567042a207c3e687a8a1d7038c25050c7a1d612ac25290c6a1d743ac25890c4a83f16bc2d5874a850b06dc142541d84963f42a0dc3a701c6127aa0cc3a7093d505e2cc803b0b8a014c412c8250ef320543bc541582160b4aa09c1b90b4e078aa08c0a104d10cae1bb832aa81f04b40b3540d8c0601bc119540b8e9e1a2438b5409833a022c068427986f609e2a03c375033e0e32120cfeb1ffa090480554038b061712a00c27525cb18f431c857c89f3134c27c4217836a016410b45618ec21582967d2e5259e0fcc95352e587fe0f9c97243958eca0e52830ccd919a24f9c66e503fa802500c81f843920c1500ea009403086e4102a02c3ff0b060eb2a01c43d2803413c826844f206d4ffe7b380c11ff54ff639e87330dd54fee3a88716a7f3043427353f786ee19bc339832ca5ab10fc21d92d4a7eb0ddc3378673064d4fce0da805d042d1f8e40a87e2a7e305e40c1811ca7df15a42b58704a69f16c49a7446b8a9e02b423553ed86ea1d940d68390a7d71d940d68392a7d3189c1b980a104cd4f9e3a886f50c1e149c38c864b1057214c42a882aa7cb02ac06853e38c4e184432553e18ea60e0a9efc1a907254cbe0458085265e00fc01053858b0e009c9c253dd8f4a1e5a9edc1ab27854f663b293d881ab1b64370874a819f03540be80cea7b3153c0d68560a7af068c9eac0ad01994f4e9e9858f0b164b6a9e9d0cd0b0e433a15ec37105794f463bb87dea79f0e8c02080b707b94f36160934e851b0084087828d05a1414e95d845320a54f2e03284268f57217c3d5478990aa1e229e4c1a5278f043408e53c583524f0e05580d28133422c88a81ef1edd025604a8007013107960dc81e4a7830194214534f83724d3a97ad1d1258310e48de504986ea1d7c1798394a07341249609039255d4126824843b08724152824d2f508a641229dfc5ff0852109400c86fb0af93ee67d08fc108723ee29dec37507294eee36f85e0a77305c406253b7874606a40698041015a0f729dac1a901a94ece0928508a073110421c9038a763189c0e58268a6c3155405b9360a75f019421553ad8df6125428d53ab8bfe15f29d4c1a901a54e9e01880dd00414e9608581a505e204729d1c3770e0218bc3a5455d8a9e14ec2ae53a18aa20ddc381874aa73f00d41da539d835a0e529cdc67d01da0a529ccc0ab272f06a406553958cda15f4356869ca72716140e253918b3e00f41e1538f834604729c6d0ad271701449c4c7990eef213c3bb53878c6a196a9c2c1b110430ab412381c68ddb06c43cb87dd104207141d6868d0b891ba637687350dd14e0e0fe90aca703023c0a4815503254dfe18c8192a6fb0ab43868694a6f71aec08b82d0838700b40da823b0b22070a9bcc6530ca21d2a9bbc67b0e060a5a9bac6bb022e139a9b9c6d50db61d2a9b8c03307694dbe319865aa6db05f40bd82790e860b4a9b5c63504f14da62a78560a6c70e949b153678b4e0804162804303cd4d9608d865f8232064a32cc6590e6e197a9b1c60300de10a29acc701064d037606f80dd032502f605e9358a6c318fc235427786f609da9afc5550c7e11ba9aec24120f94cbe0a48155010a064c06e81b9012200840a48155265d4d160de9344a6b746ac21e91a48fdb155423547e7902a1fb23b5c76b0fcd1ec61d087b0a6b3009c84547a5909a1e9241fc43d23551fee08681928ee31dc43fd48238b320f023b6c76d104515962e285650d211fa63b687e88f6313341db427386f609ca3d0c84d0f411e9e3d8883f0f4d4d5e2cd85c48f0320bc3c0411182220454010410f8226043c01053558aa202b40548021092e146c28c85ff08514d4e084810700410e4e1ba8392a6a30284063534f808e079a672c35b033e0e4a1c2c36d07092e5e0708294971f2e3c17382d905ca2e5a5c7cb8f19ca0b6c5d34b8f85ba0ba45c7534d9fd609248ac534b9fa2424c1219074a69309248065347a68e1294258923ea68f49042559256a68b03843398294a68705ec0c18166a683066c99fc10b0239493e095812f085548ee99f924f08a648ea99fc44108764912904c3a507424824942933d88a649a2904c441087649d285ac3e507fe0fec7d750ad8362070a84cc1b90ad60a2c0f45097a12e426485a429ba15a482414d82a7213d4826902829d216d40468088fd7054a40d284cd09921820a749045097a12e0aa414d82a7214d4cde99b82a9054e425299dc73b0e6604b41945099853e0aac84c5339a1060a948b45335874a0e8493b9287086e4a8285ad335212f42d415182ad212d42d685a82a124014cde84082ad23194cd685491f1054a48da999d1f91ade48b623f8471155147e623e84731a9942b68fc90ad054248b2998c03f265f010c0c9532d80660eda995c03101f94ca612582411fd54c9e120824720e9) (ReplayFast.packedGroup 6 0x51c241ac5a703c920ce31994368e9b1d4c1c244d989b21ce63b0945c8e4f04bc28e46f38c4a116a378c5b107b516fe0c280cc8b73049429585058dea142226cccd529121cec39c87370e9a33645c5832f0eca337464e860f09b206842828a83033212041c287d10faa20e4416864b0e521c64290855a8a0b2e2c66c94890e9a1cdc39c873b0eca136464e8cdd0c1e0cbc2dc8505195616fc32488330fb20e0416b8c828a0b06842ad8cd919ba183c29b90610c4a32dc05687ed08da105c1e28505199116e65c58cd929121d3439b87390e761d9426c81a119ba183c197847308fa32dc65580ad0fda11b420b83c51992156c282c5210a6e14ec6688cc10dea121c38c85050b6f1f3442c44d9993a3374307832f12ce258c59083650a66522c3e987d10faa200c41c882d0e3a1c6439387290de61bd4378864b0c8e3344240847308fa16dc2dc8139150632dc6558819035602b4236883503260ee41e2869301fe332426b84a909b151b637b88670c4e084441487ab0f8651b4133548d82721c0c28e47238e8613a2327c311041e09da324c64f0e461922a45c197290d5226a2e8cd4a90f1d641c254858e321ca432554838f061f5aa40c0ab04ed51fe0559468a8fb20b4326547ba356111c803547980ca025aa3bc4451ffd51d63ec8832a8e706ac2af547183564da2a37c1a10abd51b60b88310a8d7066c9b454698c6a09daa33c63f04ed519631682688f17031c3c2864c8f031e043c554638ee21f82415c82b0e3151860fb9090a8bf20e438c439586ea0e52a2ec1a726d1320e16f9341190551368c5917b08a63feaa24c19f2779510e0018792a87f16942f0481d82ee2072a17c0c50c961e163c28832a83b18cc23654178b1a5122a0ac6330ca950461e284e8905f1bd441754058c661972a00c63504e94f8e076867d052d4f86002801101f94efe41c871ca767050c03980cea73b1c5c2c38718a65f00c499746ed8b1a1bb29aac0a726a94e4e1bd943ea70300c49c04215836a0852146c379051915962c08564a6fb0de4a0a536d86f650029a8c3f3282d4b560dc944290cf1d449f148658b1e4df2431c377289921862a4942e90bf110496a485580525012429c2472839213e1b99410909b0db49f048478ec6196a417c5492765208e0bf936c902f1d849ce48158736208a408c1b127251f6e1d293be870f0db41c3426786e6099a245c19926a10ef61cd83bc87870e6c1e142bf86e20afa0e8c1b303a1073e0d981ce84d30dcc134430d86de0c320e2c1b10389071e0d881c6850f06dc143438386da0e0a1c0c36d07010dfe1b6837e873f0e7c24543bf87360efa1e0c39b078112261cf84888a131524284445b8a9a116a282c5490a091e463ed87908fb31f6c3ec47bf8fb61efa3c2c7db0f0905de40b81768f1b205c3c647f5902e1fd23e6c81710211e0e40b87828f3f1f343cf477b8f9a1dea3d9c7cd0f65000e40a80029017205440547fd902a1ff2416c82f10591fce41787f28f5f20bc3d74801908e20023dbc8470f6d200e423880290732154429480d90aa20323e2c8550f89206e42f881a8ee7217c3b947f190be1fc23e1c85f0f851ee642f87b8904f209c41c4809904e2022403c84f100d1f0642787c09033213440c4769909a1da23fbc84d0fed1cc6431873090bb219c398481f90c21cc240ec8650e61206e42e87308acf206c2b348199032159a3cac81f0acd1e4e40e856682ef1e4c0bb47918f2a05da3b9c79102ed000e3b980028edf1dbc00147698ed2000a410c1b10b0e2082a2dc03509920eda187c36f061d0c461b783108a0f152428344d98a96136226bc54b09ad11762a6845c891b0e7c24645618a9e15821cac1ad07294cb61d0932ca7f3154c9fc542183765082875c3a721d54f362d893cca7e717c49f953cb874a4f2a9d7c3a5275d15760d0855ca6ef06f49bb53c1874a4f029c8c39b27214e7e1d0939ea6e30e849b853ad8aa24eb29b5c37b26d54d661bb935884eb0dec13a427b86f609ea237c55508dd08b60dd822c846306ec118422f837608baa1ec3a526590ed61d083b48a2f154428b43b387420eca1dbc3a1076d0ec61d083b0885b0e942164427874a109a212c3a508492e5e0de8b9688d3155423444678aaa119a236c55508d90b3e1bc82ce85a70de416942d586f20b52196c37706590c9e1bb8326864b0ddc19241e78372079a0f1c1b903c507a60dc81e8846706ec1194291837a0a4214ac1bd052912761d3849c83c306e40f043db87460f6a275c55309d513a62a984e889cf154c27342cd86f20b32168c37905a133961bb8ce4853306f414c4293837a0a4a14bc1bd052d08d60dd823487bb0e8c1ee43d987460f621eac3a307a90f5e1d183d688530e94214442b874a10aa250c3a70941138e2a984e289cb154c272438f86ea0e3a1c8c37507210e361ba838c8a3f154428f451b8aa2146a28cc5510a3114762a8851ca49f0e94927455b8a9e156a2acc54f0ab1157e2a7855ea86f0e8ca1e540d85f250da3d4c1bb281915ee2bd87a8a6eb154c9ba539b837a4e6a9bdc37926f54d9e0dc9366a8b300d43d854578c6a1972a2ac0d3007e0792a29c0e301f906460c8874aa8a317842b5869a8f77211c3dd544f8c6a195aa26c2190649512e0d180d2a8931a4c1d687e31075511e0cf8392a88b06941c95443807e)) (q (ReplayFast.packedGroup 6 0x4d248f755718d4a1b32075d03f10be4acc22992fe81cf03ac0738192aadf4bec82e843b25a155b6309860f185555ae24784e2aad300140078096aacf068429d855aaacb2b2c23a8d96aac71d4c37a8527297d55861bb812d0325539e05a863329cd557e096832aaabb1bf4380857c9baf375c565847b1b2d556e31f80b708d9556611d8e40aaaf08ec79f5555a1063ff411d9148aaa710241035527820a549aaa8d535212d0c4618887c50fa1553e031954aaa9b06745c5554b8bf208c2545c2d915154fa60cc93e90eb21eac3e78386aa9301e47e854dd832a1d4403d94dcaa0b206ca824967832a1e0c3c68966aa8f02cc0ee8278aa8b03c407c8020aa87123c2735537aa6e04cc14855298c7e54a2aa0c27303160b52a9bd39b2a6e0a4aa9fc601046554f63b2855caa771bd438c5517aa2e0502a9cc2a51ef12d5e2998b56aa6f19ec28d53778e7a4ddc168553581c20a42a99c11709d11efe3df885caa6350ec13c552f8e7a146aa96c3a7074a1462a95c27f22d154a605b8278aa4f1aa415e5525a6c21ea466c5523823a03e49a955218eca157aa8fc7330e6e1474a8ec1850fd9546e17793bd0e6a1cdca6855199956050aa8bc78d0f95524609186f72922050aa8ac031011d53f610d8276a9eb0434a0854e9830a1472a66c1d304ea09cc3a194cca9a3074c13c94cd83160b4aa64c48f26e952260e582db2219519e1ac94cc99bb086466cc0b728cd33563b687de993b0684a644be78e0208841954b2186ee53d2541c18501a50a3e541828f29d23362147ca83051e11cca448cd495072a0c66a828f09021ce466c4829825e14dc0b3428f851e46545908be7105253f464e482996422f9c14788292a163374a688cd896432c84a628828aa27068c9e15511a6a6047297ad2f5234d53fe2b8869ca9d3258c66a54e7879211b27adc3c508153d267df8f4903e23d6a284c7cd0a11535e1c28c91828630de3c687d692d3028c0624829851e539c64e882917ce53f48ca4965a9560eb2431d1d1048e422a414d4e715062c8464e828f12d225948ca8829011a335466e83371922535c4318c36a9af33743a981a100e653a4a6e8cd90ec205842af4829993a33540d0828f232a33743a98337192204b4a7f940f186e14ec35091d30e1a15848e8828f19b2189c32588290f564fa4107832b0e021862590cb2129ce327414794d723295346308862123a15336a688219072605e40be94cca9cf0a3ca73550f8346064aa86c1dd05120082a85c76327bd542610794cb8246532a094c12902560082a83c10d09d1532e1a194caaa0b20a43254863825a218ca6780e12875540e8038fff086e4002a80c4190fe2116aa7fc21904a953f61a68cdca9f71acc3a554f9883253de316845aa9eb1bf419494f38cee1d2aa78c19f29df1d8c1c942678c5a099aa76c19f281d53ae3b68798a99f04b4a6754e9851e066464e94e7a7d63352a72d4e508a210fc8d254e5a35610ec8e054e38c0208d2a70c7010655537e0cd811ca9bb183ca6dc0a10c4e50baa6cc66d0d391d361a7874ca9af0d3c66e54d58ec65112a69c0a10189534610c87330e6e0cac0c29496a99f0864a66d4970e7e0caaa65c6f7062153263b0855ea98f17e411754c58116033a3fdc5530ff5530e3a994bea0c31d8c32e428fa0c20a3c66a94c18ec251aaa5fc385297b1c64a5bc8390fa152ce0cc807d2941523e07a80ef0041418666c8cd5291e41829f2c08b296541861478cd50342156ca5b8a83051e33540d08cd9065e059429b90610c4e4f9461b54bb8c1e4742a5bc28f19aa33641978cdd0ea2183ca5b8c9d0332521c3e887d5107220b432587290e321484a5cc1a10ab552de66c8cdd0c1e0a3c66a81a10eca0d7c5f3862100fa402c0b2855ea96b1d94a2f54b38156205aa58c48f27f152be13982790c7208caa56c171294152ae3cf87e48df31be420c8508a9530224067445d814a1172147c28f19a952963b1945ea92b1c0c28f545f834a525265bc1210281320e04480830041135e354810509ad205e0d180ca89b3042c168428f89b232dc147881706d50a3e65b876116423374641854f09b20cbc4b4896528be32741b28753032e0a3c541807b294a529e05094a0a94b30dc31a949702fa18d4a4b80af0316061410c827503ae529430b857d0dfa4e4c33b832ca94b0964a51c031012152861c2948301890a3e3b081ab051e527e12980ce851f196c39f862f0c6215f40678089010609341478021293b02a4069428f82620a3c196545f89b2205e1ba82fb102d32de6418cdd16420cbc66c87510c1e517c39b8765193a0dac1b2949d186e086413b80b7196d5276313949ca92f086413b545f99b233743078751164214cc641832f292e3274a45949d0fa21ca4a2f4cb7996e1894a4ed48b293751d432554998c1e1d4429981250dea106438c85b70a11525e26c81ad292b0bec9de54918e3232ae3c7885a99071364a478cd90ec2320c541847f08ea32ac65b85db2809320e26c948f19b21d84a4880cf04a606aca478cd90ec25244a4a8cab08e2320aa4ac7610bb61974a49c62f0c3d524632d86590c66176c65b84711955523e24084731506522665b81ab17153fce1248ff2a7731e040624cd1824e142226cc4d919a93326056944a99830f1c2be4c83996e2e2e05680d292cf4ee40a149638ec2) (q (ReplayFast.packedGroup 6 0x5812304cea307ca166433481b707320ddc1bc837b0c1237b401d860b03d607840f1800f0ad208d471f85ef08721e4c72787e71bd210a2305c599036e0e6421c8e4f1e6a38fc2f78e730f251826334837706f20dec30481eb03fa07840f18815001e15a42f782351bdd06d60e18f29036a3bfc7308eb9005e57cc3418f1903d612bc0e2879d0fc6164c1d641b587323ca40da8e4d1d663c040d8802f2be61a0c77b81eb0cce12bc0e287970f3a1e6c3f1882710aa1a5473c860b103106d61f28e7b2be61a0c0f581b51cc63c7401784af0be325940e241b58d0607acaf9837706f20dec3048e550cce12bc0da81e90ad60a4a0dac3e507320ddc1bc837b006e003c00882991bda15c442a82350fba38fc0da85f08d070ddc1bc837b03c2078c008961a8c1300bc0d883e50b320e640e286ed0f3a1e643f1876d075a500c2e186830c1220620e1c1c32bcd57b601d8052abcf39ec777c37706f20dec76dc293052215ac743c01103d139de1bb83791d6657b478141c383863a8a70cc0630469380e0b282569bd3115c1e0459387c63c8a0e1c1c30b2637ec70a84391c063cd46f485ef1bdd37a621c8e03102a1984335837906f637a40f581e103c6003c2b48e070856142c2278e0e9bd33cd40178f2906f20dec6ff8def1c0e0f9411e90ad0f3a1f8c1d6844f08a6128c7078e771bd1205621c802f073239e40db83770ace1e543f4879f102a07ac8568237047a38643d48dee902b3ca41bc837b03c2078c01b800f0ad237fc701842907ca115c40a4e799e5216646ff4e198e820ddc3a4837906f608dc70c85690c0a07a4007822c9c330ddc1bd8237047a08bc73745939bda070e0db8f2906ee0de41bd81c303d607f40f081e31c9639347328e63006e003c2b4856b0b260e641ff82351c7e17bc21c8e4f0852115c40a87e91c32159a0e1cf291cf2070c72ecf291d0d070e0e18e4b1cc610e47278599073606dc79a8e3f0bde39cc3c986611c3319ac72a837906f6113c2298e5d1c3212f473bc50b00ca128421580110ad207a2739c02907e6387601d962083870fcc01d802703863bbcb0a837706ea204485682a1046e3b241b0824902be389a2f4c02707e600ecb1441c3804e0fcc01d839b038658a442a41c3804e0fcc01d837706ea128c2f481c308a639dc40890ad054208dc11e8e732bde387273bc3f31c6f00ecb0a41c3804e0fcc01d8e772c2a0ddc1ba8811215a070c15082371c6e57bc76d4e2b804e0fcc01d960a8bd316641cd81b706ee0de41bd8e2b1e6a3c2421d8e372bba018c11b8235215a17a42b485710f2e07a43b5881900220f0c33584d128323c7279ac37706f63c36301806f046938ae22984391e1a018c0378e2a9e1b0ddc1bd82350c063a2273cc37706f63bcc7818e651e6a00bc1ff960f1cf2114c21c8e3d1e1a0194af356298fca58963bd8052ac1f00ecb12439fac1e0e7ab13c027054a20422f8c59907361dac40c88150be217bc22b84291e11589611e9623ac2a42b2b10c77900a55866b1096191ccd5886733961d831a05fc1bc837b2c3a504ab0fc005076d5876100811cac3715ac14c56199e52104c9cf47eb8ee21faab0bc58f054a0712b0ad38900a5584e9c490aca6a316043609350ac231534052817680b31e5c3b588148007016406d80032159583e3fe879cac1b1da4b05c77500a5000e001879cac1348b46a6847515393ca61bc837b1d8f16c402381e89d7f3afc7638f290d863c8a763c6c70d8a3cca75fcebf1d8a1b0476356078bae1b8ab02c37906f6109421396038ad2580600781e8abff17dc9d755fd801e0242afdc965038d0ef62cc83bcabf3142c9d755f782ca0d9aafac6710d3157ce1bb837901da19f414c55f18bee1862aeec37706f65772a63c37706f6531aaf7c15f06c157b63398292abd70cd464955e986024e3aaf3c603046957960b0932aabc719c434f55e196262c4419b8b22abbf1b0414755dd80c608b2aedc3f30b3200ec1e155d98e761d14375540387ca1664a0155d78b4a0f6aaeac66b01b60e7aae9c0f706c957460e395cf8d265736413879aab97570c18155c98cd21a4aae3c18d02fe0472ae2c67121d5570e39d87450dc557061a4884cab7f0dbc37b881aab7b56f464a8337191156f619e83491a0156ee19b81050d5209fc16c82bd109a1ee43e754a18eb20664a5055b9962a32b41a18c88a95752ac85655b7837606e413a54f38cf653caadac6f70e3153f6010943b29f956ce03d8195028551ce3b0947283af09dc13c821d03ae15f2364c6a509e21b22ad8c73726d156be0be87ecab5b17e430c55ab8306147aa7bc0a529ed56a63f6846d083a3302ad3c3551a0d569639a87430cad568e0d2838cab430feca01559f804e07e42c782ab2b3b014c9c481c4ab3704e4381851aab331d743735597814e02a401055958a76564e3ae946ea907520c1c3559182461bdc1875521835a5482ac7c6b905a956363ae9368ab170d7c1c955898d52041415f5587835255fe17e957eab0b09e4a57873719c9560e0fc9090ab0316441d6557f8ebe4ef2a48c343292155f67b3918903fa42029d3c06303764e9aabdc063012d4c96aba93252aee1b1cabcd00904924242abbcffb04924202992d1eb0d8e462a931d57724c61b1499255778d821b1c9325575a11a47841249004aae7045c2755349a12a) (ReplayFast.packedGroup 6 0x3dc406090049f3f0674054819287cb3e7c1f28fb307e63eb21f2cf9f07ca3e841f58fa69f3f3e7c7d98fbf1f593e7e1f28f9e9f7f3ecc20292a49f5b3eb495f4fb387f20ffc1f392e29f5b10141f692a887cb3ecc7df83e51f593ece1fb83e11f6501360f79613009906260c481872c9b53cc14b564b8aaa02b40c95649ac92113c21c9282ac9349c421e9268ac8f152c6e1564586620cd458e564384fe0abab20c6370af958fe39f87ecac7b18443a8864aac7701b4288842aac73018c1194f098ebe3c22068c1ab01a1142629386f52a76558c42c81690a11193e08f81850c9d0a163348284ac6f0944049563589a65752ad0c15f00c60934a8a4cd599aa5682b19c6730d3558c62958b52ac5f11cc5db562d81c203f2b15c15f2a2958a60fe81c4ab9b57340e256278ae2187a2f8c02f0be158860318230ac3b057c995561b8ef61fbab0cc2c10525369e2548da6ac1f057c1b5560b852a0cb2348c70b0d21581600b80fc839f166c01c81f7039d4e0e2c29382ac07161485655f78bf208caaf9c6730edf132c34f448d8fea116a1cec39d091a036c3b755e7806a0eda246c5010919574e339959d81c20a5a75cc2c126891dc62c88eb88bdf19cc2f7476f8ee21dbaab9c13d0a81540e2a785510a7953963398296a9af153c2a88540a97f003c0474267814a099aa56c8070fbd51f63ac8625033211eca01d403070d50663ac8380a80751f43ea4f35a96e1c5a799c0e309393cbe2a885551e5717dc2124f238a66120403d81950ea20d3ca5694d69e3b1c0c09c832a9e331d4c37a94be9e1f5394a814f09834a0bfc9de420583720812378c0470de13c0e3ad86ea8b7f05e42df4f018582426414a4eff8b4e3b1277dc5a507b13bde18982c105213bd63f584889de71b0427a4eef8bf2093c30f4eeb8bf21872771c56b03cd3b7e2fb84289db3180c2154ed3a9d642b2767c53d025e1512765c53d0a8a3b26097851e873f07f433380db073e589a2f7c313052d085e2f78243042d3b1616081e68b3316641f985c49d870b0414a4ebf8c1e356275ec10d09c93aee35d95729d7300bc0e34eb3843e04d41924eb1806203f4756c017012d39e61bb837502c60d9273bc50b21d539d63ab83830f661b32739c25306ee0dd4afb4e71802e024a733c19729ad123606d866b091939962fb861e9cc70cdc5ee47b38fb2212a3cac7b30f29398630382569cbb003c0494e598012005c0484e5583de0712727c37706ea0d8c04583649c9b005c1484e4b836a07bc6f84e4586ee0de4a9a4e3f8c1e50ba71ec1b50392080a715c5710525389e12490ac9c470fccaf64e1580a220942e14e118b32170a705c671283137ee6fd8efb08063bd26fdc3ed07e23c3a0dace672c3a06d26f7c02f005237b26f4c15f012d322615581c490ab00a41d693d100a1205612f82550bf208d23c9c5690c3d1bb61bb837906f608bcb01822c836b58640da860b8c1616142c18e4a8c173bac2c88e60836b58640da8e668bd315a430c45938d32106e2b88618878717dc9e041b5836a000c39d87450836164c2f486eb0786392a2f4c003051e392c73083c31c8e1b1c72c45939cc23994ae1828f0d82396220dc1b500063ca439d87450bd2106c77f8f030dc63ca414786c11df5106e1bc837b06ea106c3058f332b86164c0f581e1060600dc7088ec507ce567a2c9c02f038a1e743f18593075a12d4791460b8e761d1430586e307ca00bc1bc8375051e0c0c0f581c50f3a1de4af68e170d82382a305c73b0e8a1b9475f828e8bd306d40018f290bd2182c37683e70f2606343a284e908223c8c65284d30c123c623c9c3e7007600bc0fe959c8ddb00bc1cc80031e523bfc0fe81c50f3a1f8c42a84a31bd20de41bd869f041a1a0e2b581e28c173ca47088dff0d0217a43418f2906ee0de41bd83e50c1607ac37681e103c6003c2b48235082237bc1838c888c170f94017860b038917a67948edf08373bac6fd81fd004e0fcc1cdc03b2b3906c62b8869a80073ca41bb83751dde17a476f8e4b1d62106c1cd81b105420a747798ec90dda3af440a836506c637ec262815f046e093c013803b1dc6389c0018e748bd317a472046098ce2038c2629418878739647948e4d1bda00ec0148e6107ca16646f488150fba13143b58e5509a60f0a2f4c37706ea00bc304868305420a7437687930bd20d8c11b8253215a1e743f18e151e5238446ff8df507ca205425183ac9c2b0ddc1ba836502c637a476184511c4537a6794881509460eb41fe92ce902b0de41bd869f0d4215ac18081e28bd300bc7948ed91d960f947698df70bd20eb425184a70d3e19c4767479386ee0dd476e836502c6057c79784511c791bb61bc837b03d6078c2b586ed1e6607f470b46ed86ee0dd43768ed92ba61a7a376c1fd1be11a0e7778f291d7639dc75c868303fa37ca341c6ed005e1a0c85646ed86ee0dd411b94c71ce208e41b18eac8d070f94305c79d0f321f8c3b683ad2806128c35f86a083870de41ba95ca836b070c0da8eef0836182c73082a51d71182e77786811e520de41ba86091c9a398c7228669053e391c6f6860b03d6572a304ceef054a39ea20dce4b054a3ac20dace83038606d472e8ea30c12398c70a802f07ca166433481b7073200ec0fe8e2b0bd21dac40c83ad078212dc257845708363cac78e8f090a16)))) (q (q (ReplayFast.packedGroup 6 0x125c2a252df81520122939c02727193eee24984e69f233eec1fd84071f213eee93983fd1f353e5e94b926f07fe3e5a1f0c3e125be3eeab81c5a907a92cb6198834706922cb2b22c17b2e053466b228d1916560d54647574183760962978d741143933b61738cec9a7f4bc495d84372609347668e8d3f09e213bc68d574193fe13c44e6425b84b65cfe19482349873038461c959698fb1a9463e4bf986922fe2648c197068e3244b864c398aee0a5257fcaff069e30e2b9ec34706922c32b96c7490e7e1d1c39b972cae77183c98045fb8bf610a2b9cc7490e8e5c66030805f03255a5e3a4874704da09bcb4b537f8e921d1cb8c96db26fd5cde002800701710c56074831505215cd602083d8ae6717f4118573181c65872b97c06b032534fe69284ed1a6d347669f8d1d09e634cab96d41f03d15cae1ee8412ae53052404b5727a896062c9c74a8382f22a0ab92c3a70742133aab4d56903d15c8e344868716315c861b5832aae3f06ec0de89af2d6a2622b47c17b2d1d5c7607f82d4ae371bd429581252e0d5c662fe822ea95f003c05994aead8b01fcb6257178d424c82b78c5392de155060dd81b9037a5502b8ac7370e86581ab89d4f90fea1f5a2d0c5a10bc55c4600983d8ae1f042c17a938eae1b065c1a38382ae1706e41015709832e0d3c42687b30d9919062b585710c815c1e0a08cab9956502ab82d32d08292ba65748ae5066a2f6a574c34706622ba2089c2d1059e044c0f257038316034ab80c5db0cb15bfe24884e6adab14c4b6a4fa98c1e3ea2b7ec5a10bc1545eac883430246545ab7dc5a10bbd5be62f9861cadef0f14b7056418c765902b77c7370e865bba366c74f0d0e1b32b3cd2852cf249d2b7ac00d0036025ab79c35515d55bc624a92e2addf0c0434b86e6abd30434af456edaa3615f208ac4e709c604541ec551b874e0e8c2714823837a0e9c33e857c85df0bbca8d81d310451bae2ee86ea92272444489857c92172424485857cadd7042c17c938eadd30b9c5ad56e785160ca2b72cc2309e23072b71c1bb03725a02390c27d0cfd1b4e24893f88d9f1b4c39086ceadc3124427156df85ea07a2b6ec0b903252efe3468689177d5b6e0338230adb335dc6ae868d19595b5e28f818309d55b5638b96d399560502b68c68f051d5b3e344868717015b36002800f033a025a186c6f706195b2eb10823100ce032ab64cc0b08e2304a3dfc6f70f7d5b1e189822ead8b0d443a786890c2a14cc0a28cab0e395b0e08b82d4903320643ba47bf86e21aa43df95889f033d3c1528f80ad8305e428d52cf83060b527d2d2cf1f495a5eb4b819280a300ec0288e10a77f0fbc955523ba77e1f4280dd23b2042405c21c901aad7f2be41a38be4a5bf4b7c1f392baad7b045c16952e7805e07127e4ca8108f232d27dac197069e21327d4c3ab25a1203640687d082d30494a8c953a828f051c7e48fb507c63ea20a3c14725560fc4968414787ce0ff49734145828a05a40a356bba86e4f3c13952a5ad42011c31f92a4950f2a1c16e8a72ad7305941b556b78086079a5cacb9505b22e220a7c061029d437603280929fcb43347f2843b21b95ad609c832cad6718546ba5685ad0a4374866843721f55a8602381e4a16b010cb504fc787061ecc3684fa59f8e42d47d25697830a5a5c13956b1827204bc1b456af891e133ab56c27f2ca15aae39b87430dd55aa63a786890d995a9e9b38192a97f0014a5f5693ad262fbc16c8c02ad4b057c04a414f829e023ab51c2fb05fe179ab50c2c503cd5a7e3078c10ad3b110422d569b80c2053c04b5699897a4fe2b4bc31900d652bab4ac31904655a4e16e82e717d55a46085938ead1f062c0654051904a0142b46c1a927795a2e361932098332f8460d868918315a260b28094ad0f1cdc3a186e2ad0b5a14864843d21855a1621c844f21b55a0e3078b6cad0302ac1394bf98d120b9c91b4bf197e20d241988bf897e32fc419e8c04acff40a421c9024acfb02ac0ce80d2acf759ec86184411fb159ee22984391fb559e621d9032acef018c049567582c23ac2b39c05b036d59c617a8b9698571a3c3468c2aa6034b6c980843b20c554360728294a6ab2ea41ab8ad8a65f06e49974509830a4d52026c02700990e763a98508836f06dc1ce54fdab6e53f20ebd2e503ad1a460de950c842b090c10a428d8aee0a32305c5870d21000e3058002a9bb1204a6e546d868251b2a53c199294d596e25a965aa5531684954418981d20622b14c5852c51389e0158e26ac230dccb0854f9814a53e2a67c35d299d1be609386f8a7630dcc9d8566f897a578ab36c76327793eb60898faca707009c9c15591868656423a6c1970e9920a60d08828acd7069c9e3554f84a2553ab34c4c52b89599e056941caccb5994b3389a1066a2322b33c337069e229ab32c989137e0d0c4545663837a06ecb30c36306d6597e096832cacbb00cca3c565b8b1a0ff41d656598a1610aab2bc16301f9595606e80fcaa671aeca9956538b42168c3a5558b833e562aac1c5392b05594635382bcac9f14dc64e561380c6017c13b5583891e4b8e097851aa54f1d0c39f867f28513ebe2b685de87c30f841fc83ed254d0f867d783e11f494afe2fd842ca55317cc2be52a58b520f627dfc04103253ece23f847d15913eb60ec82d29f4f07fcac14fa1a396) (ReplayFast.packedGroup 6 0x16ec5c44ca1837209ea23bcfc9194229d423b8a769943120c23d8ca09f933f2465457cd8332449abe5c2f52681340e19e83491a055f260cc8384af8f349c1988d0caf8b520c06257c38406169c2ef57c18b761b42b88c56f2e215efebde8bdf17f60d2460857bdaf7a32541a68cacaf7b0d141a98d26af7715c45cb57b989da27dabdbc56b2e695ed62b4861aaf6711eca50485f837a041c085885e9cc70f6c02087ec97b72f6c7318be8af6317fc21257af8bea186abd6c73f0e66195abd5c7330e7a1b8abd4c73f0e66196abc5c10b05a95e060d3958ca9371d64a4d8380a63f1764974c75b0cb9116e2b485f501aa17820b8c17108b540de98f83f325d134661d190369a0b346468256ff978a2f342958adcade335cc690834f167516262c88588adc3181cbc056bd8d665bfab50c6b32dc11176316845cacb700a4b2d5629804e58a2713c58b1c4d4d363ae9470a6971becb7846d38d661b4a994c6bb2d794a962d896a0a0ab41546b851638b564a92872d0e5175d40e632885a0a06f16a42be4feda0723fb4222844d086640da7ebc63f074a3f5c2fd50bfaeee1b1436391ec9ebf3d7c85f50e7888610c48d24fcda6963f349a6823b20154156bc58d569fbb3f748b190550476439a95ac47313c13d7e9948f5e9fdb3fb421a844725693fb6820842f209d3f5e00c92e49ebf3d7c7eb823d1fd93d7e1248f5eaf4f422c4b291a6af4b42348ef81f1222d11c623e84711b295e8e39f874309d65b2e0c1851a9fdf14a46d54f8d9f1a08e41228feeabf700bcafd562f889611448d35443ac5e2f228b1cfdd22c5450e2d581e2a1ff510cbbe506fa0de5df27f9cf3707fa3ffa7eecfdd047a3fca7eecfdd048641ea83bc1a3019602acb654fcda69608f49a64f5d9eba47aa7afc243049641da7aecf7703fa424a7a8cf51228643fc0f78fcc9ea33d747a881f11ebd3d760fe8f5ca88751d43235127a0de521a859cba317260b845e55079a31245ec1ff8f66a0df51d4bbc4f8da0f208fc7ec403d807a510a4b2c7710b2200bc4b24f5da0e207dc87f4f5785d60b8c5f54f4f83f23d5279ec3c90819013e013804f2712071a0ffc58f23dd07d60ff8f571e9e3cf40fa8f429eaf3d5c0fd81ed1eb93d5e7ab8f8c83ff42cc0ff81f303f241ba859d12720ce07dc859512783fa07bc89345898b12160c87f52d98b0a162c2c892d8af4316ac0f24f5783e23d5abcfc029282d4c460f79310a8c3424c844843321151a563348694a17b446c7ba90bd1e7d446e88d946120c9446e0fe81ef22355e767ba81fb1e7d3ab60048eaca17b07f40f88f549eb3199c34a4f45a17a3e6c7a281f11eb142f6bce90bd03ee41a2bcec1ef03fa44b2bcdcf771e7e08f47b157999ee2445cbcbc1ef21195e56bc783e0af274c5cbc7d78f2f23100c1fa8f6aaf1f3dbc1fe91a6a62f4c5c8e5578da3a208f48a846cf8b7a1b3abc5c4ef1ac1455e8ab919d04724242bc4d7891ede473c1ff91a6af135e241fb84051ed55e267ba83f923595e1eb228a8301a6592cb9a404d80720132b99cf71211a07f48ef513988fa285a872cbcb09e22f02835c637275e5d0a7a4cf4921ca07dc0fe906aa1cb43940f79138a62300e4988538b84da5cca98bcf7107f246a2988c027271607127e2c4a7096a3f1296dd31125a24b6c25492c8a6234c4425384b5262d4c4699084af26215e1601d803922252a4e33e8a92af07162c0e257818b124f4a8acd08b0492400a5f9d15917e54c9e2198445234945368a5823d21093406843823d22992ca65948b2f17f60cfc6805159a64e456411c9092a2bf08fc994915897e745248cf823d21052ca6594834b066a2fca594caed06662ca285fd03322be08ec85f46cf8eae1b3c1c3577f8016006404b57038e8616a408a9702a3f347e46b7577d8eb20e1abbdd005235210ec8df57798eb2192abbbd18523be1b0c8f146478eb2191abbac7590c8e5dcea3a9486aee35dc4221843124d15dc6941842f24e15dbe1d183a108215db61d183a1081916de29385b6ada75b4c38c56edaa8615029c6c133271956c60d395b0aca312542a2523b869248ecb86533fabce105281fc6d32dd9217e14a857726a50f9e1f3903c8df3060c0c5807126a50c3e0d382f5267d05beb28816f061d03ae81f80eb10be115422892b48b6f1d4c19b86f90b6e56d2246c48d0fad48ee299923a8d9f1ecc36756a98f665aa2bb5c1bb04a92a5654a835514e5207e13f881f0f8a56420e8c03d03a154263e19508aed3183cada576786760cf459a57658a6e1c9abb1c27f1a2d5d2e3ab974aae370d54b8d4f979f223e5abb0c4751b295d7e344874f03320b9cae095718f6655c2baec16528dd5d6e2f9861899cf327c16e8ce6aeb3042ca204a9381da1282545c36504ad2a1e5458a8715252a2e54582e705c229ba545ca8b051d3f1e35382e11f8d2ad6344868d15695d5e29d8c9c947728ec1a4834f146528ee51d834715095bde3a196f72c815d56005801901215d4e1e48048aea30cf459455fd800a57f2b6bc73f0e865b5aba7c34f02d15d3613f9516ae971d3c6a2574985120d92ba3c21f00e14f560d593d49bb71d5c1c14d05966634141a18d4496af2d5c6ed521fa43e0a848745205a16e4814152928ea71b4e3428f47bf8a961efaba2c67305295d0e05684689f8f1d5c7e3538d8a3a)) (q (ReplayFast.packedGroup 6 0x282c2a68d8d074e0ef439b86332c82373424884831b562b0463185a12bd25bea631c5490dc63c942798dce8cab15242498d670a9a363432a8deb08d919562a4854d2bf23632249c549141615346c6854b1b720e9cc2495332ab633ec631906b1b56124cb7b846708da062c0568069016a605ca088ac1085600840f48735090217dc1d78dcd0caa176c5e281cb1cd61114736506b8a9215346c698490a9636e475596d71b9a120456080ad08da1d0c835968f09d15b5e2a685491b1a152c6dc86332fd6373cb4dc68d199957ee3f695f9815a11fc5604deb8c6637aaa8ec46708d21d0ca74c18b09d5525623384690e7e061428f546389022ae289cc46708d21cfca744f5b8a2e146439f951c9e0f04e4a4a4f059bc61d2a779c9cb08fe222a718c54d0a9638c276acf07085e3bb2768caab0902369227ac54d0a9213d2766d6d708cd3b0655684831b593ad637d86ff0af93a9e31987ec9d17094cc174e5f8b1e12b438782ad1eb1396e3ad981f0cb9394655c84811b8138d6056846c9c6335e46c486871b1538b601d98410fd60efa710c54d0a9636146b0847d08fe3704b338ab89c372afc3438abc9bd711f46e64de580da10aa6c8c74308be13aa644cd551ada1a1c6b54805a272272a3ffc5a30d6615f227acd910d0e364a1deceab077a11143ff84f528b6112440244f58a963b9c77284010d8212a472f84f4940b00cc0328090900b3c8478b840109523a2a3ffc3bd08661114224844d0ffe3b847748e290a163944afc47ff877a113422486450ffe10042198eab0b02201471a8e2d0976142c5498e1b1c420a946444805877a112401983b709763a7a3ffc3bd088a3b9c224844d1e4238cc25d932c882f0f7c1da43bd9de6105c7538ecd2bce516c1de476b816a00821dec4a307423aac3b586c11bd620143fb9841098638c41de8035273e281474c8de507920f141e387ff0afa1bec9d6851701be01b40104de59bca4f0428b85190e7a060c2734de58a9a152c6c497e11b0928162a685492bfe61242ac87370eba56bc6c847ff8a9627f4bf08a048ed70e842da8eab0a963c847198e0d00664dc4209876b08623c14aff80651dbe125c24783c9004227f4ab3855b035602423b5cde5094616042a3854b1e2a61043ff879f1cb6009c1cf938303f658a475a82371d820ab40de80e12d363b521dec76b0fee0ef4c208ef89d9b3bcc20b8eab28b6579c25184c308963a2a74cc5f50bee145a745cf211e2e37ac72fd8373081395e9eb8ab89c870d3ca6144fb8bee15f220bce85088e3bcc7428e431d56105c25798410ff2201c27d8f26882f105c2178f0a882f110c20b8f1f1e5a610c2858e518ae26112721ceab1ca2111c2218ed10b0210bc7458e431cae12d42fb8e991e41395e12982371cae397c7ad8ed69caf17dc11b95f91d9a395c7adc2ad2bf5390e2c08e4328c53b462178e8b1c6a3b4471884af30821fe44038deb1c653b462da850b1c6612d425f8f5a9c8700bc7214e519d5610bc73285811ca23b447824e51805e3942c24c54d0a92152c6dc83c51b195a6e018815f2d365bd49b295970129384e79284031c253bce20084051c1913ee360854b09f537ae2a58ef2991337ac01381fd2f061e643b685c90d8238ca0fdc1fb191160be018982ea95b11147964ed18a9612d436083ad295a13d2766c2531d9a57e4768584782c2025274cd5f91d313d6e2a685490a9635546bd8f5b1b41611625f90ea9cef12fc73b5463895e0eb4a319840b0873cb471c8f0b2bf23c7ac20c5490a96199c24443f787ee0fd4792583f9dda1004773583db07a37f677384031bf960f61fc83f51c1960ee2228f26b07313dc01d88050ed60efac1bc7f7100960d602f80650fd90ef62a6854b077960ce3b08558b0631abc9fc582f82be51e2c16c47b196560ae20d869a835306a45c5582986f21ac43a558278c2e15f2c12c635263d608e2fc861e9db301bc76c581b808e606aad7d5af0ab560860d3855ab03f172c2be4e71801239c2c0ec00b0032024a998d33103d1606e2d883d8838f4f740e3581985fe0e52c0bc6b709d154fe18d953eb00f18d49b5980704e960562b485e4b027079c163874aadb35b64b688ca30d12356aae8c58f2ba127de4fb89f914561a344b649f7ada227dc3448950ad4f5a9c9b55811801e02bc0f3936aada31a1cb68580f8cf219d43a5580d8d661d2c33c84eaad13094cb44580b9dbe4d8c0578276b01312ec1d85807815e08cac02c5a703cd600e337866d0e95600621d900cafff0804a1557fd8dbe1a82bfdd1ef08a646c2ab8c1990eae55c41c357f9832a0d5c03c8142afef06641a68384afeb27fcbf9c9fd2a895fc63ad9386a8cb0294a3257ef8c5a072c42752578d5a1aac2be464b8c4a11ec32540c78332031a920d25724ba12bc92057ed85f24df2bf5c6af2fd30f14a089483831611b215ec5d71e05031ea4180c685030a0415e57e78c661d8432e57e58e5a1932bf1c0190855015e26e804507b5015635784e88003015c000805481a302ac06857e18eba1562befc3df07c25f7601983b2afb7478c8f484b12361526e312949aafb316b43a557d7aca6177abe1d7c30bcd2efe3b2958a977b2efc5de57c7ab7a5f1abeac75d0abd5f4e07a80ef06f650ec0c9812b291d5f461f288dcaf9f0664add4bbd851e2ef43478bd29f93) (q (ReplayFast.packedGroup 6 0x128c644813309ee0f1424f87211b861a346624721878a33c49b085dd254a17742a58c5d1782503467c81cb1cd104ce75580e7092e12646788423292a3aac0738497093233c42118ab70a960e8c1e283c9078e27f475a85570a3e1fb409b81330c6600846e080310b7e518a24cc49708462adc073854b093213dc1d183c507920f1c4fe8da31d6a133c2ab85210a7237145a98721083e152cbf947218a9627f40b68f070fda345c3a196410e42545a27bcab7092e103224cc497156e10341d38423156e039c2a583c507920f1c4fe8da3092a59042be841d0fda02c4bfa449788462adc073854b07422d1427b8499078a0f244fe8da3092e12541d780212c82107c05887ec89330e842a5849913fa368c24b8495075e12ecb20913908da107c3b544998932123c4f88cb089ef2d142118ab707be039c755854d0a96347c20484f71c1a3c547168efc89ef152c2118ab701ce2d147558d1f08120f7c2a684f70ff2610470498391df113de2a58ab7168a0f7c40384f69a3f0e842a58413078a0f241e389fd1b463ad426480351eb6146c20f8d0e968b128caf344238a9a039c55b854b1b0a27844f18b450846579c24783af158e0f2c75a84c90a2d108e5a2854d13c627842a58d85156e039c2118d7d091e0ebc56383cd07963ad4a2d851b00da343e099802088472d142a689e313c2152c6c28ab701ce0ef47558d0f1e4a104c25483cd0796108c78d4d0f968a128c2a689e313c2152c6c28ab701ce343c68f961f0845347e2a5854d28463612687cab7168a10242a6854b1d7a3612211c49b093215f42118035004133c667884b5096612a4774850b1dc933c677384af096e3c542858f20968b153475580e7156e105420685a5168a35f46cc868f19652d162a689e113c63ad42a58d8502da532424784cf2b0633c42908b451b32347c7838d0f2a2e09fc6594d1f8a9a36644f089e31d6a152c6c29583168a1484a648cf1091e05b49b185111a3e10a42b88d69001232cc14a832d2e9a343a6b4c54d13c627842a58d850222139c3578cb30d12365a68fc54d13c2278c2a58d85084633ee369857c991333ec7924ac7891e5a84ab584e50e7a1adc0c181110afa108c28f4ab78a9a2adc6a68ac718c7318c1f484031c01318e77e83ed1c192b1e2a68ab71a9a2b1c1de85a51c252b1e2a68ab71a9a2b1c1ec4ab781ce3aac2a38ab7074e318c24784991912272c6ab96411962136c1e88eb50afa10743f6818f015a1d2c54e8d1f1a9712046b74d1f8eb635cc3438d7099635904233846d083a062cc0b857c9913318c55b80e7091e0ec4c1e4c638a96318a55bc54b156e318e6b08e2108fe2ae463185a515364dc49eb4c6387b62b1e00283b530792b160c1818b2c7e147a55bc0e7138e2adc3a18ac38e7e117cad584e6956f04344e383d10746039c273873d0d66155c3f6841d0afa002c1da89cb1536271c27380e7083a1cf42ab874507461ffc23f888b1506151ca874557830a118428f40e78a9a15242a580e70aae36e46c689c73092359c56195f9156d2b0e2ab80e70cf12ade2ab854901ce152c6dc854d1b1a271cc248d6707a2282c50687ed156e139c39a86b30afa17dc23e865b1b992ade2a4854b021a36e24e3c4e509c6062c3a1846c8cf315242a58db90e864fe22abc55709eb152c2a4945d0ec236ec2408ab7035613d42ad455781ce155c9fc4655a97a0e0a2abc73528b9124ebf1857c81cf15242a580e71b7e124c9ec854b0a92039c69d83bd1d561cbc0b6945d0eba1d846de8dbb0d0e3684ab38b51069e155c38597748aaf039c249945d1d3e13d62a585490ec236ec2a68d830aae12045c58ab681cf124c0738eab0a9a152427a83c50caa35ec6c9868f196119560738eab092613d41e2854d0a92364c2a680e71d56124c27a83c50a92559c5a193d91a560d3c32a81ab154e05cc392807b0a66399a32ac54d078a1524ab38b4327b234ac395816d0ab615842908d8f1b26183c72144f589ea069c2ad84bb081913d60d3958d26d21cd439b84e9290613d2073c0e7092619541d383bd0a9a15242a586790e6e1d743b084dd0356156c25d8ac31abe352c4e38d691ada1244235846d0c1e0f442ef857d0bee3cc2561c54d0a922a6c2ef85a508da11f46c74a9b877a2b1233cc4930caa4f642a4855928e251ac9b4852109ba05fc54d86790c661fb4236847f0a8e603c1d385490a96222455b84db07a24eac3a54a9b8a9205cc3928d1f1ada2ce454d834f155b01ec73340e78a923aac249865501ce2ab4a2e46798a9a152423f8aa689bb137433c8d6889bb11fc23e8ac281cf151ca3881ab0e6e1cec3ae855b01ce13d42a1849d094211ac236857109ba493c0c94ac59e4a0fd47764aad8eba1d846448aad158e120c5624ac79d82355232ac17d26d21d8432a4ac59ba61a1c6ea44f58a9a152427a8d7a955b2ab45628687158d19562a685490caa11f46a580ad0cf3120454d46558a9a15246c78d69015a11fc56144938a9a15246c684931ace57e463185490a9636e432a84db0a9a36341e884931ace282c1d38eab0fda11f423f8dcd158219e42be85f71bd637f4735d371019d37ae1fa983a8cf315246b3854b1b72151c24886791bd636ac1d88dcf07561d6c7824deb8a92152c6dc84912d3636aa67dc4b51dd9318e2a4854b1b72195426d84931ace) (ReplayFast.packedGroup 6 0x272a0d4d45d0a963714a2e854b157637040d481331b4615246dc80e709022ae40568ac31eb613042114ac3a8ba04cc2a58da303522aec5618dc10c1e18ec4fe89ff0a9236e40738547083a117c30c8de7300615f2561c54b1b82120455c80ad0c1e15246dc80e72e8611b420e873f0c321c8479684c10a664b8c5a9463b8a9618ec23e84811ac22ae41e38e34957706a4099945d0a96368c2a48db901ce2aec5a989ff13fa18cc9a5812f157e1a6c2e5865c957f3ad42be841d0a392aee0738633035251742a589fd13fe04f455d8abf15862d0434d836506d2211c32e85cb304d2d062998ed69587152c073945d0a9236e4319813d157606a44fe89ff291a4e8420e92570d3506a6099945d0a96368c2a48db90a7237145a981a9157f0d5466241a981ce5174099854b1b4615246dc8539035218cc55d8b531b8a131c29089fd0d021cac0b9816d0e4a1c5c42c878d2b66050c55c8447089a10d4b3394051de23b842d284fa9577152c5a98dc50a9236e42a3866d300633149d0837506aa0d946f041a9a8ba152c0998da30a9236e429c8b531b8a039c29086810e561c946e0860f09021c4c55c88590f1a05cc0b6854b035234f41a793b2954b0b84b8448ad8cde19c4971413382661afc25186a101cd04ce09980e70d021cac0b9816d0e4a152ca2e88ad16a62a9419796d51b892a96a2e854b026622b45a98cc52c8e15246dc84a301ce151c5528de10c122afca068abb01c2068c9958ab91bf203047124abf8a92152c6dc8cf9268a3abc13f8d17157b04e4381832895771ac4a06810b0ce6567409c8f072742118c0c94ab785fe0e3a552c3551b8922b6a2e81330a96039c25185491b72591c6e2812f198a22b434f854b0ce619bca06832919f2345c19e827f1d5d22b625180e70d3e19bc2a5945d0266591c07384a30a8e15246dc89ff13fa22b434f8673281a33e46628ec925c610740b29395154a3704319980327425d8c6ef4aa58a96120472b48adabc6039a099c13302fa062c05688ad154a4da42a48ac11b9e2aac23f8d6695571abca084aa5915a04cc0c584a301ce152435f8aa51556359ca6c9410955722b40998aa50a9257e2552c13302fa4da2456c13302fa4da44564a9b888e38e2456c133115a13ac357818f0a8e039cc0184a30d3a039a3d9c7b30d9528de1d28cb094033c84221844b1dce50f471949d59a962a72289c73d09b6155a275c0ad031e062c2a3874b09d60e8c1e883c51de63ad2275c4eb0a26119a456c13303161d0c23284e88e431c8445649a5949612045e448078a8e1c84403874b0a1e22b6a568ee8900f378c2228de688471fb440386332eb6108a390c44308923bc226ec63b07a211b2099c0e7026613743a187210ed719c49fc47218e86546c3b5964089bb04cc07385470fda11b439783c507a213721fbc3f7307d137625183b10e42181c2a488ad28e24dbc26e48ad8c0e15246b387f988fa4dbc6e6476b8a9251745054721874a1c842fb84928e43128c7788f27094e43ac78f44fb874a13ea099c4a301ce151c09987ed08da0e9420e83c507a20ec4390872f0afa3a14395816d0756110c4e593d928d626944568e4313a91cbec0186710e5d1c8609980e7088a1c82397c66d031a139a390c7ed08da0f1425183b10a8e378c77387211dca136c289874a8e43151c6f1980309461294774850f0e9613de357869c877b3bc479384a709623c7c2858f2c8267039c1de86710e86546c31b863b026615f2235c80708473c2c2178ef0877b1d0c56189c6826718cc3a184a300160edc099947128d64da4baa817b2eb613a422f8fec826718cc3a194f51009039e099945d02666084073813308461cd427b846b0ec24f641de872f0a9a05b429b876b1a5236046bf8b410c1e1c823b5c13308d61d843ae8eab0a9a1fe43b5860f1b3e1a3465c476b8a9a3aac099875d08d6039c3b087f90a6e1daa3fccd9d0d0e366a3b5c46b02661d7421193d9077a3aac397854d02da1dac69887f921fd201e21984451dc11fe616b966a8ed71cbc2a6816d0d0e183c6978b470e430d3cbba44f78a6a550c0bd855a88d7108c24c939f0846126409980e708d614d4b5744998e6e1cd4bf4446b81ce108c39a951b092e04cc3b0875d0bbe11aa24bc56b0ade0f44658446b82661d8407384972be23aac1de84230e6e1d742358a9b1e623afc6ae4497877a039c211873702661d743b095af08ce14d41e283d10762177c76a446b894613dc23383c507a20ec42ef8c88884704cc0738eab0a9a152c21184970e6e1d743b08d891b96371c240860f157a06ac235855b0a1657c429a8f1f1b4e3c9a24bd45d0265108e09980e71d5615342a5849709321a1c211936902fa362c27b87ec88473aac24c8687092e04cc073854d0a961d846c5842308d613de5a28cf0893304cc073854d0a9612646bc85350ab2156c3b081ab1b0e12045524499892e04cc07384990a6a5c942ac94b90ab6547c3b0817902fa06ac20e95f1275a11b42a584f708fe12046b18a01198113de2a58abf157628dc30785331e591266073813327b21cac0b9816d0e4a152c699945d0ec236946d484810c1e2aac0d5855b0a4214dc5a4834f2da5125e35f813301ce3aac2a587370ab251c429a8e310c663b44211c6bf0d0e386c2408dc88267039c1de8eab0a962adc21184970932))))) (q (q (q (ReplayFast.packedGroup 6 0x155e2cd85c28647093ca63418982160de43a582d506460622292c2df0396443201ec1b3007913ae2c795cd1eb111ae031840b806237a21fbc58503fa4e0ca75859882df0b7413f86f70d1205bc3da964282df1ee43e1816e87ab149443043d18d2e15f20b9c37b0c7a1d2a0b6d4290cb904ce2d283d481cf04cca2c80e682670fdc9ec813301ce1a04395854d0a9205cc0b687250a96102c6c18d2b09d6364c2ab93692b1a158439a969901ce164c2358133084a4f2c2fb83d08aaf06845a181ab154e14841a7851380f606a2275d82107ed102e1fb80e7081619bc33884f70a6a13aa27bd7810d41102e1fb80e7034e156cac685350d310fde09980e70a9a152c6c2840b0a260f341e58557021a0fdc273866d09ed0fde2a5854d02663614073851308160f2c1e685570ce21a742a5854d02663614073851307ee04342eb86df1b2a4e3c2408aa88aaf15342a48d8d13c6278475a854b1b0a123c4f189e10aae132c28d4557826e55121fbc1330a9a15246c6854b1b0a155c35794b10a9a04cc289854b1b0a155c35785491b1a0fdc9fc849b082a00d407e45578a9615340998d8501ce155c31d81830d3a19c433684e68c7704cc2a685491b1a278c4f0854b1b0a102c28983cb1d6a19e428f863b000e155c07394ff085119e607385572be918ee2ab8513076e10521e8c3d115363bc22abc1330a9a15246c689e313c2152c6c2840b0a260f2c75a83cd01ce123c20a84c7075e146c2a3c1371a1d144e2a681331a9a60f41d881330a9a35342a58d850a923634073848f098e48b49b8968f0b7e54bcaa1440b8a9a04cc2058c631a99102e099854d0a963614073840b0ce219b4271440b826615344f189e10a9636142a48d8d01ce1034205810d00aa1a72205c3af158d0fde1fb856b08150fde1fb854d0266278c4f0854b1b0a039c2be86710cda4fe2260c35f29dd0fde099854d0a9236341fb853901ce125e2b8869e8817153409980e70a9236341fb85390d3d0f4622683d087ef039ca2c80e7026615342a48d8d115a04bc4f189e10e420fdc2b486190d3650a472d43f79d6a13ec28e43d1888a38a20d4d5190e2d04ce09987350816546c24c83f707a206a439b8497098220142be841d0fda02b427acfb313a91306099873508160f440d480e729621302205c54b07ee27f44ff83d1035204cc39b80e7081613046e0848108fa2ae46b080ad2b5113063ad8698881704cc1fb854b081606a44fe89ff07a2547c20e857d0c7637043ad869b01cd102e2a583f713fa27fc1e881a902661cdc39980e7098e12f4211841d0afa102cc1e8d6088170fdc09987370a960f1c236840b015a173472843f787a204cc3b0873301ce0fdc29a951f0ab610740bc86190a36130439043d1835204cc39a851307a213d2289c5490266152c6dc873501ce59a49fc43d1b04261149fc43bd8356156a0d4c13303521d943ae83bd01ce19cc39a86810e5615240b687250a960f446df8d3b1b7a6084290851309ba0b5c17084d919ed144e2a4854b065e0d3c19b8b512676345226ec717296e376a0d4c3bd0a9204cc39a873701ce19c42a58db903520f146b3857108fe2b0405687ed275e1cd4b4784e6877b039c33881330e6e1ccc39a854b08460ef4acd851b25c605e40c184dd0a26139c5008da316a614bc78b84a728b23ba2289c1330e66039c33883bd09d7146c0bc855a89bb156c07386730e6a152cb5e8dc516a6331468b853306aa3adc76b827f06ca33e41c582d0877b039c29083bd0a6a14e434b86d30e5605cc0b6854b1b8a2d4c6628dc306aa5c1a1dec13301ce1ccc1e883f7077a1d6c3504463a96e0e12211c4670aae1fb21dec54b1b8237146d186710ae23b3c30c860f077a147a1fbc13301ce1d7435043bda8b20ef21e8c13301ce19c439a93f8835353a4236413381ce51740d481330ce219b41e883f7158a139a1fbc0e70ce2151c33c872e87a3039c09986710352151c397845f138d04ce0d483d109ba118ca2e813301ce151c1fb89f1091e131c4e383c5084513761d383a507463b321fbd641092e32c475a857d083a1fb40c785130e950f4623181a928ba04cc07385490a8e28346d58a0b097a131c4e383c507a2359c1fb96410afa137439e87450d5e5f5c9b784fb2bf51376273818b031a1fb42ff874a88c706a4a2e80e70a92151c2318a0b09ba13ac1e283d108be359c39784fb0ff113ae0d480e709d619c44e344eb8a9251742318a0d141606a40998dab2c8211b40c584dd01ce271cc0b84c109f61c8226ed45d0a92118c5058a0d0352039c26e951d08ce19c4b2044dda8ba118c2a481331b5606a4369945d08c615245058a0d2c82118ca2e854903520f14afd8d6688c706a4a2e813301ce118c7ad91390ce2123c26d89f109ba13ac3f644dd8c6e3462231c1a928ba04cc073854709ba06140c7846308c2600c275873d0a36123c4f88a3689bb10740d4945d01ce137455d873d0e7e19bc23683c5157e002c7798a1f076a201c30f9409117a14cc74f4abf874a15f255dc1a909ba0e94a2e813301ce151c5618abb078a11b4bd1848f0a2a27c455f4abb8a8e039c0d48ac309ba10741d2857d28ba04cc00589f1076a2aea561c6710a36060c0c38d9130052aee0d480e70a8e123c28d8183030e3644c0181a908da0f1426e841d074a51742be8423b07a) (ReplayFast.packedGroup 6 0x25141aa8140842b08544b68a2b05ba5ab210ac85b06e23aac13083970dee0d0c69794cb2b2209fc141894d051e1d3c3538eaf273a217431482148f230dc4a3381950f2203fc0828cb11e12276c4aa899316a2281a658ce85141127be784810501fe4fac19789db12aa264c0b78a0693b70e8c1d384e4931b26342bb85730ada4f64485498d8c9e04f400d800d011e01e42b983a1074a40047ff861f0872402a459c3a5074e263478389c891070e8482083a5209e0e9c6dd89ef0832276a0c8c16b19ca601a0c0c64b03020642327d3d911190646a90888c8303192c0c08191033e55fc768864e8f87187c4594191996225441bd8577002a006c2b9856d0f8618d43b1816b19ca08cc382980704ee079c16381908f873aac441835f27d61cbc5108a190f8652ea768c57707420e9c34d84ce9963067c1c6819f2cda24962b983a1074a0d7c0af8ed08c9f193c44148b3a89e0804c034883803615cc00680930c3e2492327c13d06be220c9f5816b12a23aac1d083a50e5e1f0c459930b257a10e497941818c96006c0068091124a3b542b9861f0e5e519c31a93d903020cbc32788be83031d8c31a946706f615dc00a85730ada53bc658817902fa0604a96936b0e0a604a327c64f13311f0e23a89e28c9f3aac4f1807b032a0e9451085331d9a1bdc826878708321f0c506864f2a593b5649294a50e5d256620c89589da3186c0754ecf917e14ac506464b936a1ce43254ecd80f634ba4d6c3a313593b260b080909d6f1a3cb6a464b90fe3aac4d489b908f626d475b864b0ea22702760c53712a13afe2ee976e9d6f0e848d3464b9d5626a44dc862508f6028c75b864b10621fd43798419086e10ec4d8942f032a1cbc455853726153ade1d292c09d5f0d0cada49ad8d461a94a8389ac9d5718fc1d183a5016e11ba74fd30f259a12bc98d4e8587460e9c75e4e6d874e13cc2768a1d306227fa733ce67253e457411e90ba9ccf399c9ae90fa9ccf08e41239164932318cc2334951825e54b2459c52d0a462852441c3a1074a22cc4418f0e924b0e841d280ea910727cc4a8812d132215cc4419473011627d4481861d1cce184c199919e91072544039812d1322061444193eb135624941d183a5193a11a44fc89f513b60cdcbd9492587460e9405080a31249399e9f589aa93ef4ceca23495193ee2542492c9db26be24924fbc5770d3e27e4a9689ef1cce0d244d5819f29de149c39789f5156e183c4fb93229ccf15dc34f89f303425f544fb93349cb70ab48514e5785e60e3a728c2f30d620b440bd90488b2715ac2e585929c872d84b748b6a9c7f066cab04e39acf63f9271bc34f1a512cb66948b2d2bd538ce0d2876305e24ef2718cfb3175d38b6b7685449c53093c1b544a1b01e1282712d6b1063a4fba710c2f1284d386e39a937c9c2704d4ba34e0d97322d445da4e09866e56d2700c601063608d26fec5f30bea1d2a6fcd7192db9371e2c88dc69bd70aac153929a9bd31cd49de4de7a5ca15f42fc82769bc71ccc33f4de18be617e4a404ddfa6c21c826eec1612971376e22284332185373ea9485fb1b9d375621587ec9ba703b49ba4dcfa6c609d26e6c2e71711372e3ae946a9b3b0d9412f4589816236722bfd2d90b1243342bf90ca9b930d7ca034dc7805e52ac1d64dc1ad164c726dfc37b015e01b40c94dbda47e12a49234dbba0ba129c82c4dab8d620b526d4d38d0a81360e23a8d2c99f715c46c143cb87460f2c67d4bb788ea2eda6d3c0ad014e10a26d0c25f00c6095a6cfc7350e8619726cec4210fd917c62c885f09b37474c8e584b5234d365e0568ea69b2b1abc2734d938b4e36326c8c5f904a258e263bc2e318ed363e2b0817d0fda17dc9b74d8d82165ada120c32f22be0902429c853212609148054d8b8d765b0a6c4c2211b0f1c041964d83843a4db26bec0391af91c8639094369b033bd4aed4d7f85ea3b1a6bec1f300a5143e2ff850f085535eeb0d95ec9af315ac2ef4d6f8a1e5ec26b4c1e7282600fc13b4d6389920ec26b0c44d22dd35369c181fd1c6d142e28584a09a971ac4bf646d189de1b4269ec6a509e25f0269dc2fb2b4534ce0ca807b29b534c629994911a5e181c3c3950904ad34be0918343028505a6295816887a718cc1e9846c956f1d7c55b4d2b9f223e92694d5e1165a5d9c5934d1f86ee0dd412995ee9a2f142cb344d158dbe080a687c56b0bc933e613f91f08aa7154ca7d4cf78ea238fa260c47b224d05ae0cf84c08193184cbbc40c3818605ac0644cf18eaa1f4c3ea8845105a5f943684cc18ea604942958e66907f028cbd94335887220fa188c3352916048c1884cb18ec60e3a650d7b50bc132263a8976898c71d8cb464c5da286504c32e4b538ad61a7a5a8c33d02dd2d2611680672e5d2d1e0f681ef1ecd2d0e7a7910c96835b3c5c64ac7aff6418c821844520ad2b162fb842a9587174c2be4abf8aea187a55dc56f0bbd2a9e3da97409537546c273819301c6565a51bc16304bd280625384b520b527c64038618938f414c226844520790e7620c839c915b52dc1c04861aada309c30a8ddc900f15a42f048058ada17823fcc56f0bc11ed62ba86188e5f15cc30c472b8ad2177a392c1bb19411c869ba934e8cf354cc95293288caf0dec3b086350e9518ee17383490d120aba2ccc5a5081217922c9d4290cad)) (q (ReplayFast.packedGroup 6 0x226c1559249203210ec91c489b8746421a441c3a1074a0e9c26988830556431486c843b1fbd220e1d083a5074e493480e843b247d217640783a3074e220c42b84cb112e0aac42e489787460e9c91084d3242d220e4078a07281a25d41d083a51e12060416c887fa3e6403c21d91f690bb47d426991fa90af0e8c1d390a109a64272407c7a7101e3a144aa480f8aee007c407829510ae13c4147895d05f21ac4acc4857aeda252a407c3a5074e217440784d310ad203e1d183a5101e484242ec3a107460e9c90784d32415216e0fc85f090af405421d9218901f10ec8094805a11a454c11d90048fe7092485c47a7899617b2183c59125cd0a1e35882ce81b7036c18382870f4e4fca3e1c12d06491e4655b81808f1738dc596459faade167c958844120791d1e78481808de75f8434d464f8aee192e34d95950d3d17b600f800d2cad167e21c845320950e3e3af838e87374234bb68f7107420e8c1f0859f03d646a401491b5074e47542c885ed230a080c1cd8ebb138a192c8f182ab095e17c2325c3a5237e0e9c8ea8577003e252c14e9171052e0c144598501090e477426589c2873700542b6897303d205bc16c839a8bdb5db47b883a107460f842cf83a5237e0e9c8ea85771296192c2f6917105ea25cc13f88b30a021dbc8ee45ed8aee007c2f6464b929615dc00f91e3054a45c42f6c2f50529167e00a856d11be4234bcb81fd03f2445c8ef918528563b1436f917123c60a944a5457b8b2242b2283c73d0e661b9a26ac10b05f251021cbc35f156d07462cf81d085df01f4061418183022702162c4d50a0d06064da8181115606842b0818111560b1429d89b90e5e183c4d5857707420e9c34f92da858b06044558ec11362149c0d083a3074a157c64e873713721cbc233860f25d626a4985845925fd06060c0872f136a0b144b1887e858b0e9c1d289b503021cbc0c889a9058a3c1c4c5816f12420294299819500f611d49dc8ecc830326d40b7892107460e941d381810686262c78382c5135206444dc94dd2e8621fa162c9b10a6605bc4908419105e203c3f994f908ea11cc43f89631371060609e801b074200341d2818113723fb44b1809083230e8c1d28990830305bc49083a3074a537443f81812e8626a20c0c16f1242537443f86270ea214cc1d283a70a9a52644d88f071316322442895bf135a4d344de416f82de06040c889b527b605ba0c8c577003e0644a338297015600542b68397058a079cb4082790e6e4f7c1269398858b02aca2f8d3b102e1cdc1269480842b3b3c5104191adea4e620c0c16f03024f6c4da41818aee007c00d857303024f940c882950f9608cca3f94810e6e2494a234191a7ca060400d857305de06441ad823328fe24920c8c0ab00364f94ac2819d002a15cc2b68393071a1cdc76294810f9608ca0c0c181011605ac3c5418183020bbc0ce80ab002a006c2b9856d2b0a0644a40823306b61f2c762838c832306743a187370e8e1cfcb469447058a054c9c941818aee007c00d8573052a4f943e5823329021cdca238165273105be755864b0302193c0b78215032215ec2f6894d12c211ec37988310f2225844a6862511ea58f44b646f388f6028c3fa86f312ba14dc4ac4791977e25722f6c5ed0f221f0ca33835f2b161d7c4028d3b11dd201650e8b511a7623623e5c35b13ed1f0e2b9861b00360e8400683a501263fb23c8c64f1d5615dc00d800d0a6e14ec5df869f0e5e024c3c887c313f227d4308807d11051f0e3c8872f07420e943e18a270d1e185498047c38c260e841d392da8bdb15dc00d83a1001a0e942f6853b0d3e1cbc5df80930f2206fc71c47918e5e0e841d38917121e240c314c60f25b517b600a82b10ada07ac0f385ed037e1e44ac5875f0c511e462bb85730ada242a2f6c3a50e5e518201ec5ed00791e2e1af872f04bd15ee0c882b1002a15b42bd81e7112e3c24314c805217915ee17d8395117d064615881910af6529444b457b8ec615cc0cf816b19ca59b4c0387c30af506463b180150ae615b40f581e703224f6445f45138eaa144a10ac16f0c9608540c04513814611ec31285bd0f15085600d85730a2618a43e5816506b60d7c11982150f211f2e3e5879105e215dc4c3894106a62adc17d869b1306235434481bf21811f2e5df82f112f91e4617888f88c53067c2b9966d1b92186c2bb801f003615cca03816506b608cc14b8fcd072e23e2289c577003e0e8c1d388a51142069475d82ef05e259b445b88970a26519c14b83968a27230c465857307460e9c44d861b037e184486a90f109a643da10ac61f1f9905be3258181131a519c3278eab02de028c4f5898f1e1208544a68b5113cd05be4c694670c9e14840b78215832a14842bb801f1e120a5c10a83971306261c4a0896f0e9e1a2437b83430a250e5e0d282f1021637a41684215803e0e941d3811f024a048c4ca896f0a3e0bc4085937682df3aac10a9467002a15b41d283a705620dc40b7811f024a048c4ca89a3131e147c78486ef0e661cfc4a2899f28be51141aa874f0d4e502c16e868903ce215c4288275108a206c12786cb0c4a16d4a27899c842b0e8c1d3854b0a9a3af44ee416fa8ce06543c88f09042a03fc082839719623c244f78343143a05bc4ae439787460e9c2728992842b0dc43b981770f0e1ef43e582151346) (q (ReplayFast.packedGroup 6 0xbfcb46888c803f006c00697e1032228640b78a21002a22fc4ae8355074e0e8426786810aee007c1d28f070a2e266414b940d12fa09fcac887c70f6e590c16b82db27fa1764473419180360034bf08a2112ba0db400a88bf0322152c2bb801f074a0e9c327875103523c1c28b8999052e1bbca06897d0d52207a0d4c01b001a5f840b78a210ea2193c00a88bf12ba0d541d383a1099e1a041b681910a96085450681250dea4fec42c88510f9a0b1440d400d802a007c00683a301f906460c889ed035227fa1d1c3a700360e8426785770d3506a61d3801b0742133c2bb86f28323128c0b7c883002b064407b801b2b260054bb687a6802b006cac980f712a227cc00d83a1074e13b4506895d139a121c75f88e7002a0be46a5943902de0b949a39258802b239c00d80150ada0e9c0f381a921da44ec0f78fc283530e841d384b1218e44c40f78fa2832303dc314976d10b9047e31284c0803706440b081910036003408f809083430c042ec8208823f06a4bb689cd1d0a047c1d181a12cce278c1dd83a123460ff47b641a183525db42b689cd0342178c1d083a307c906860d48a1903523a14bb692f1060227344ae811f0322006c006847d0ae63b24ac3970f034206022b9c3a3074e492c2699250835306a44b187610322006c006946b012106a6742811f0746204cbb68faf0e5e06a42788a231456183c2f6857307c64bb20d4ce85023e204cbb6885d0946064442b80730a42273c4ec81a90c1e20bc452485790265db4742811f10ae14d442ec85d13a213bc4e1485d89e25ee242bca1109e22722417c1970eb25d3a409c191003600349a68dcb0121203e8bd917f0872462a08fc9ff114a27fc4aa8191023e058400d800d269a024208fca07032201cc2908a09023e22dc29d8628823f0d2434482e70eae0e941d381971922137408f81250dde147c4fd47b99b7a12d4253925a81b719ac06d47a793da39b44e241a185b225f20c8d76d0342225c268819104fa0e941d389cd25e239b44f9940d12fa257413f89991e0e03dc2a0436d86da0dcc0b789308f23097c12c835904691e3e3ac864c8c9f189431389e31d5624c22f6c3a107460e9c96484d3255515ce1d083a307f64efa0d0ce85034106a64e1853b115d06860d489ed13fe15cc45b81a10ac228241d083a714061cbc327457393fe06a44f6976d138a13cc503878f0ae6258c443807b07561e422b9c9ed2eda27142b983ab0f2217b430c92088f230e8442b87a720491e3e197879083531ee43c78a0703525db497841a994121d3c19785210a7614d445b89fb0dea04944078887032a01ec0d4868912a9203e1d083a511411e3e3dc8a09065e14844ff853b0eba14d445b89fb10ba04944ee8419293220bc501881312c61e3cad988868f7328243dc80f7116e064413e8a070aee0e841d289550d360d54344901124ee1ef621d92868f7303dc45b81910a422adc0c08a0904fa25543dc940d12e91ee61a783a5074e09fc16c89931f6a3c1c3eb89fb0f1a22ca0c8c7b91d0a203c3de88b701ee06443148a09156e06041a489548c5327b4504857707420e9c34c89ff0e72280c3978628832327b4504857707420e9c0c88a070d321a1c455d293094e49da0c8cab7030227b44558a090a4227fc760875d13f61bd420c89dd28e206444438a030332183ca6148ab87420e941d39281094e49a23dec7b9112e0e941d387bd1176128c277853d143a28847838ab71156266245dc80f112e22fc07b89f291570cdc0c0464f8c1e193c96d480f901e225e1d083a50e72225a452d3d9030122864b188978e5e3fb242eceab28e20644493888729ba280a3c8c85d0f21220e00f800d01f9215e1d083a7140240ec25490428f7b1ef44418856901f3a144ff880f0f72225a441c43b07420e8c1d38882912f0e841d183a5074e2834783899914420d0c3de88570876220e93684d324cd21fe2408d3290bb0d3c504485787460e9c81384d32059203e27f95728f7b0e8c1d283a724f2134c94047b99d0a17b43dc880f07420e9426581630f7a22fc0d3856111961cbc46186892e751ef6407801f09961ee42bb80150ada1ef41be816f274a07a414a885d05f6215c44b90a7224621fc47048578aee203c00f8295002a15b41be816f03d21ee43448a0910ae442c477887f83de3d9242ec577003e0a541d083a510ba1b1443f485d8aee007c14a9201112e0b744ba47bd865e14840c082e70eae065c1c187d30fae1edc3c6863b1166220c50a47b9865e14841d283a710ba0b5c0b188ab03021ee417c88c70f7a1f5c3c694331166267c7838a108f7b3ed451547b982c622ac0c082d7065e14843dc88b7032e1ef43c487d106fd1ef61d283a7286622cc4c98f0713f51ee60c0832f0a420e941d387b92a4e22940cb837f0fae1e34a1988b312de3c1c4bc47b983020cbc29087bd0f721e343e788a11166232c3a983809167065c0928140915715dc00a856d06fa0bec17882ff02de23ac0f38b97130624dc0e5910a9143060444189fb142a25e4a9387b90f9e3ed4506853b1175226e37a87530e2d220e1d283a71e0e14e41b2485d901e15dc00f83a5074e058c42e8295052e3c1c4418a070d62132cacc854091071e9c1d083a5074e220c44d84d325ee416c21d92ca91370e841d183a525ba411c21d92ac91070e841d183a51106) (ReplayFast.packedGroup 6 0x38821c8c09b0af206f40dc8915034a2adc1c889110d3623cc178868911ee072c891912f054241ca0b8ca1f0bda256c0de81bb067a0d544cb8171117917b647281b9103a24242f68a17116a2adc50d87f90b7a44b245ac8e5013606f40dc81cb1c4225ea446c1ef1ed117b63b1958b0bd9207650f881d142e08dc00c800b29e2023c446481d846e15d432186110c36467a392c073116915ce2b988f312860d044b545738ae60cf41a988fa8ae7245419c89a086e306f40dc94268617043402a42b7837242f215ad4b31199050630d8fcc813715cc0a0872513c2239c47288f5142e18942a681bd037206ecb7195b704e6222c47087430e6e1cfc04d81852a820cb44bd8997056a517c4d942b586e206f40dc81bb0eb206648b79151222a0c2418582b5056e207247ac1b903765002473c141037206eca0088e691e31d4cbfb48ef932e1bac50548eb83720262473c1412dc615cc0dc8a17013223862b9888b0ae60504392847b13c1191e32394752831237e0de81bb2cbd236619b88fa91ab0bac2de856c8c9715e432548cf928e25ac465c3371285231e2ba80190852002c1db816301d5230ebb285370e6651ba45cc6f70a4e106466848b1917222c446488a90c1e047e0cc811e917301ec0ca88b90c4a028c41f8cf7137d22e64f48f23134d123619788c3091a01ec0ca88b913d2277c66089a6918722044498889293221ba45cc625014620fc06289af2a021df2246c8b1117222a431280a3083206642469486917f0cdcbe4489d88e612044404725816e18fc3924573837606e40a082732b6e026c31194012a525b8c2bc8fd70ae65d543da8aa71f9a243444c8873122a01ec0ca848119ed15ce39b800b0aba0edca37873f2eca06ec3da884d1f9a2a9c47f8907083215ca426c1bb1c0660720a0c84d028222740af977e917715d430e81bb303a3f32426c84d028223c445bc1bb1f9922760a088f1037621345f9488d83765552426cabf0283223448f81bb109a22740cb814112761d4c1a7825502d201cc49486eb1a6224720b4c1bb04ae0954303807302d105064268140916b181cba0414192762274446891906ca0504375892890eb175ca0a484d909a5304496484d911a247c49d8875113a065c48c884d0fae1e340a089290dd624741b288b48283223448f8197109a1f5c3c6834f024a14ac0a048b5911a247c1a78197024604fc039976a90eb21d448c888d123e06e417382d9126a352c48d4875927624cc48c887502be2a9a43ac88d123e06ec45a88752b8122d630788af123a1bdc446891f066e1d643e888390e2a1a243478935124656544964875833221d40458254916714ac44d484d911a247c1a481bd0372213416b82d9284e246a457c1bd03760d743e148a780e65d02446c1bd03722234710891a911b3c2444648a58ff207d2446c935111a247448c8b51127522860dd950b112f1ed412b488d837a06ec0b8888d064a0c9c0bc8733072224ec44b889d12320d542bc81b9156e0bec34d88cf225e43040f78f9c912f246434482ff126922360de81bb02e20d6447881bb2efe221e55f8fcc8dd704e4375488585fe1a82063c757018d033600681a301ea523cacb808101991c7600680cf289602a4641471b8e3a1c7c38d488386520c94300962090bb058442bc06529452146a168bb8905f35cc59d852b1acd204e2cd858503e217123e0c5910b064242314c00d016a02c431487c10af2523a3e0c7c11025207e3a98f350701204ebc086330eb619740068633016a063c2aa80d50bae172c1ed84670bfe607c00583b52f2a272a3e0c6290c661d6c0c7818b0aaa1abcc188aab00aa1d2c23087c101ee43ac286800b07661f1e3e390e7238210bc8d547c7a37a473421b91a68f83003431480b50162523a314c0b1015a18a4a51818b155601549cf84610d5e5e047168f0e8f4f07dc8364747a6724682397c00d0dfa1c04c0f46ff854a57421f4c3e907e2100c97043e99f7a0fa47d846fb896a12a496346f3896612c425292ca8c535e043148633016a02c40c785550c9e03542eb85cb07b6119c2ff842a8c9f18cc9744629801a18a4327872f0e7a1bfc37d981f01621d6c05a86e30de61d1a1a1c343193d1d1e0c286090a311cbe00686290c9e02d4058817d030a14742b086f3aa8a1512367c197032a2a42327c1850d9e193c375c1bd03761c0c196464f85fe0be4056864f10de22a4453889f1192228cbe788b48d9f00740059831091e03f2327c0ad05fe193c354c197032a21f2327d75505fe59941b282f90c9e01ec7fe464f90f221f443b889310f656ec44246298c661d6c0c785550c52035432e4629883a0bfc05686fb0e060d9400686330eb64dbc32e861f303e17b6baa976a8aef151428c4573a002469422991c48adb1d64a0144c18b1a0eb21d3c75b2c0d0e96126953e8747186412c43a1968e2d0a1cdc7c10f310db63ae86ea85a71ac41694335a3ce0cd48e042c585d61b3a10ad30120a24adc22090428353409421b9028832359249429275086e4a7a0c0c7f72ba905c61ad87c282df451c840823d2315007e8a3908104763fea00dc7f50f9a11cc20c81710a0900561a19430801b0e6c742801b07420e9c00a800d2fc222fc0b784cf0d02257451083550322286400f8215141a06043c6885911361d1a0c0c1250eb622cc0a08181032a)))) (q (q (ReplayFast.packedGroup 6 0xb9cb5495c0801b00346f34593801a164a4b7c00d2a6125b60068cfa92c3003456143d1801a0f424aec00d1d691ffe00687fe8a8f00342a3416d801a05b2094c00d02512566006925692ab0034be94951801a607a4a6c00d304d252e00695108df3003437c4945801a59024a0c00d254d24ee00692a8926f0034a7e4935801a565a0ebc00d03ad24ce006948e92630034aa2492d801a4e9a494c00d25c9249e006955c8d2300343484925801a548a491c00d25a924860069428923f00349b6491d801a4cba087c00d021d1c6e00693528a1300342844111801a0442010c00d004115f6006857c8d9316ec3644713869e3ed4a5b871a8037149c00d44998932517200dc6250c1e1d4437a801b10b21c4a48dc00d26e618041e846ff8cd21bfa43ac75b10e924662de8cf0922f026c0dc81cb05b6419a489c73f0cb922360de81b9060622344814911837a06e46d5490f83320e1a45fc753117d22ce1a788b28df712cc37d490b8ea638223c7c6270f1d1e2e1be878a920b0d3c66042818eaa34f20fdc58503f504060808280918b5a5c4624903acc605a2146c579051915ee017857a91eb1d7c72b48e79c9639021e9c0b507a523863b193868caf0664bbe454f8a9e195a1d2c0630749162631b858891b3039c74948cf801a098404d943a919b1d4c91d447188e247e2465c2d7217d23162fe937e915b06f461c428d8d6a0a32451c52f1fdd22861989766912f02d4ba9489599b25aea3b8c771046e2afc0b481bb02be3f32446c73d05a920761d09065210207cc79f47a58af21b7c34d4797af1a422a3b8d4c50ee10e763038169065e1e5c50f89b313c20e74505479782d2058c64e477192c62422249c1ef1ec5106605687ec86e33fac11c8fd0860b0bd41b8416982d208dc0dd8abf17e50ae645e852b1415098e37786f50dee5c7a0b8c33102e105de3e787ab0fae0dcc0508199109e0aec0bb41c78ea65f243a6886e82e30b6467c416982e206f40dd826302d224540e38419069e0c940968898838f071c0b482b9060215e4479869b0926468215cd70b038d05a613181c70372080c2bc816912d60ae4464834709264684180869a857325ac45789a10662124c8d0864b143d05a60b88169115e0ae41a488ce85735dac0b4830501161d4c16b81bb04ae181c15c84930ee21bdc45687148ee322bc8d0864b132d124e0de9338857321dc0cc956312ae593c4ad41698ea60b5cbb580730572124c0cb81690ee2255c3758d3112851dc60dd8257037a4ce43a986072475124e15c8301113e15e434d88e111890ae61a4834f113d098e0e3817111fa098c15c830109250ae60dd82570572124e0b88947137e15e44dd869b11c10ae62ba82050bb21862131c17111fa5dac0b889bf04c621f404588a906aa251a131c171137e098c249898884c702ecbb588af2ea9071e0b881c704c626fc4c482b909270cf44a342b982e2124c46d4263838e05c40dc82b904c61dc4bb5808b2cca0e423b8c09b0572071c0b88579037a15d40dc856f0376245447d84190ea6443c74090832292072c13281ed11ee0e046c587cf120a56fc3528d4b1225098e15c81c702e21dc448a88fb10e610643a981992f923a04131477182e2124cb3283050ee2530450f47718692232a249c1b90723443c44690828573071c04d8373037a06e40dd88ed119a235c1c88753092621c48878e81229245a40508199117e099418487d70f9e05dcadf80ff05721a8c16a88d289275dac0398753011622540cb8d308833236447e42638fae1f3c04d8373037a06e40dd910f229245a40e5826504c60c2447b95bf02ee1a8cb8e439191da0cdc46b43058376225a10bc7d70fea53da0e3c1c711da240c4c281bd03760c9409688c90136072c0b889bf0372443c1a3896a838f06f40dd8325025a05c40e3821711520d2444f4217813605c40de81bb064a04b40e3821712060e440e586eb069e0d5447e89af0a56124c12a86eb03720c1488c85750c3215044b19754860b1bac18281b9037641c48849141083244dc9f987a50f2e516c3b89132892705c41a788fd0376398220cc00d0af215d42b78492872325c41a788a2842f236c1a78894838f05c404d8217038e072c20c88cc842f06f40dd8325025a0c9c37789030dd625c447b89771146065c2958390838f06e483481bd224206ec8838325025a0c9c37789030dd60c140b881c70832085c16d82a5224a44bc18186df1e8910660de81bb064a04b437588db11c622543a9819702d10e46660881d2985085e0de81bb064a04b444f800d037206ec0de8325030a0c9c39f86ef0dd605c42bc85750ade085c2998391135e124c89584190fda269a2b9d3f327ba1dc21c8c1972985085e0dc8171060a1bac0de81bb064e1bbc192812d220e44848348e61038f23f4466890711320b7c29581971982207c78c802b054a163c0e3821682e306f40dd8171114234ec47a88cd0ae60c9c39983908ae705c445088f50136239c69d88cd039606f40dc88fb0ae623cc13f912091cf15d40b8950b1142186c2f688e685e706f40dc82f291eb15d40b8950b1142186c47a4903837a06e40dd8327064a1cf496748f991e624445a888fa91eb06ec5f948e783762fcc47b41719a7605c2470c689234122d60918eb6903b181c039825c82e34fac0b842f385e60a1a2f6c1bd0372) (q (ReplayFast.packedGroup 6 0xe760de83859fa23fe4152900c842f05a400c800b02be02420bbc575042e5174c10873312061864553884d02ed0c361818b8f05710bce17983012e150ace1599177055641fa179c1ad00ea06f4a06809b2f020b3e47281cb12f501d60de81b900e90aee0de8076857306f4134d18d21020a948b341ad8af206b415c869a835b09a478481ac856b0adc15d8f09130d06b60d688eb05690aee2eb8268856b06b443888db0d0205a419788ed0ea65f243e88839056a181c38a86f50dee238c37588d6856b026c0b4832f294e01cc050974105690ae60dc8d15040d09fe45d890c835b15e40d6869b007a09fc0b493d91b965d54553836a84ff15e400c85750c661d84134869f0ab2563429a817d1ba906b601e81ad042e18cc98f8268842f285c240888a835b06f40dc81ad11ca0adc3fc86df0daa0b3c4bd809b037252220d6c03d0c6609a43ad865d0bae23940d6821705ca26ca134c5790d35085e47282b71116272c4c3804b0dbe3d9a0d6c8e5056e15e40dc869b0f4a0bcc4bd83a1122d01de79f95391ec901d68859065054a447a01ec07700ea00f40d68077007a1ce423a89e0835b11d44f24141832a14cc76640a58a5605a419789050e4a3c6203bc075111e1ce44454075913a00f604d803d0c4e05a419780a50142050403a89b3143e5f34a5086070c2201ccba0890880eb050404d80a5014200f403a862702d20cbc03b88a911925f34a5086070c2201ccba0889880ef050401e80a500ee026c050862702d20cbc4f489bf0eb25f34a5097c90882085a03bc575007a00642148169035a050404d80a50c4e0cbc03b93e7118626ba133c09b0c4e05a4197896b128e090e30797cc835b050401e80a5116e190c45d414180ea00f40a081690136287c45e835f06b626f44844141807a01d432181690aea1d940a0835f0c3660742ae88c68283190c0a08177aeaa2a9a0a0c643003215d40dd800b011e050444c40a580ea00f44378893014a05a404d835f06b6270443940a590fa1d4404d862710ee02943ea882d0c1e5de2052c169065e06f40dc838105ae0b64a13887880eb026c01e862700ea05dc440888b10f6029444987510486026c0d688770bda21e413f8b512b2222443e4957f0f5e4ec443842438246026c052854d02d20cbc0de81b90d5221f41c287d70f9e58443d595bf01fe09a435182bb05aa21e203bc09b0142189c0b4832f00ed05de04d803d02ee090ca6e89e8848706541218a1f296a3c24476864303721fe4514911b0a25090ea6e809a83a31fe415b4177807a04f40b4832f116101debe68725294101d609e803d02d21bac03a8077122a01dc449819501361bac03c94d30efa1fc44f494f9142501de01e86eb013601dca6e875102d20cbc04d888910e61bd429586111056219a03bc03d0dd604f40b4807586b2123201ec169065e00f403a807702ee099c4cb88bd0dd60d640ca8a0b1366287c4ad86f503a20ae4a6186070485099e0bb807700ea00f404d8909132e22f403c86eb032a534c5058a1f0efe049415c87892ff101de01e80771115090e04d80a102d20cbc16c837f0fae1e0c45380c480ef00f403a88bd00ee287a0bbc03d111501d601e8a1f02d201d41ad835f007a026c19789e11212265c4ad821104ce1eb43e2830d04fe17b44bd407580ea00f44458a1f02ee07460b4832f013606e44d989e10ea6529cbe487d70f9e1e0c3fa87ab09161174a328025013206e40de897b1b1627f41dd81d11c3a1e8a0bbc169065e026c1b989b313c21d4c2a6862d294e5f243eb87cf0fa21fd43d5883929ee099cbf788e5073a265c1ae88df0dd624243778a0b0486206ca9d850302ed0e760dc95bf0d4e068450d41c7922a23e447b4075942e00f61ce873913ca289444788c1007a01d44cd807780f6065404d80a1018a1dfc3c485331a5d01d60ca816901361bac1ac8a0f121a049429580792ff21e04a69403d944a223c4608195013618b42a6886d02d20cbc1b98365136e1bac3a981c7141e529c3eb87cf0fa21bd4295807500ee1e343e687f50f5620e440d87170e3232dc9ce85b908ba51942ce866300790e7632588b90ec205a4bae816906be5d04b27839c917315d400c81690c960d7c214835d111e27944cd8a25136e22fc3eb87cd118622e4507488785560a3a325c1bb303a221c2ba80190852192c43988b791fe23f448a809b02d20cbc3a994a72f921f5c3e887f5107253e4a7b8907088210fc375890b11f5192ec0e800b0eca2afc32588b7122a23cc480953d076d240610a855d0d1e24024e0d46d10f526f6a3689969373026c45d890d11fa189c2b649b58d3e1b8c4a8861c936301147df49ad8ba215f24d5c07b12cd26a609c87032b36127c19449a780de180c11849a3852e425a4d0c2c70d79267e05a8020916b1bdc45a499d8102021c38d4999811a02140884995a54a4d84c0d499380c658da4c7c5f70b4a10241da8005000e0f6c21587ff12ba4de4af8498d806610241da498b898a19c436f869c9313019401980932a9a5972183c02f03f2585418349878ade17924c2c72f12ba04ea18ec31d06c9260e030972892fb4f0478349798e861cdc3724977897e506a4bac5350abe05ecaa140cd81de03323f7c5a703721b6c9b998030c0215f22e4c0291af6576a2e3d6250fdd158e2e485630b8d16a62d497d892e7) (ReplayFast.packedGroup 6 0x1c160918dfc8943048c25046ef824638fa375c12316911aa60918a9a82e7048c0b9418982460622351c12330191a56091964c8d17048c4aa468582465a9a334c1232e311996091980e8cc7048cc01465f82464cc222dc12308b5192e09198288c8f048cb2a462b82463e7a30ac1232ca517b609194f28bd7048cab0459d824624b22b3c1231641155609193808aa3048ca0f45498246247206ac12301a9149609193728a27048c9bc450382464e8a275c12326c9124e091865e81bb048c06e448d82461d2a0c9c1230325122e7d3979c88bb2564373442b824626c41ec43d58d8a505a1e0c56b0bc50e7667581cb189d0dce2698cba859f1e643b68e1082470b3c09195031d410c362778cc4859f03dc1674309a87e1032182c57108590bce2b5869c859f048ca6b8ea08577009cac093d105090ae69c48284856b129c159c3fd1b8d0a16013803903de014a141c2011dfd09fe00b823284870fc41214267804e07e42754265844a09da131c5a507b9090e26982110fd65752109c5a70bc50846269939083a317e4127861a835f00acae841ad8b1e0a9434a41a189e2368a0bbc5710c39048e0918e8d08623a52091cf2f0245006600c8cd6828303dc04a4127800a3972091c5510aaa4f2c091844908aa38ba091ce3b08963c4a082c92102da196c2e7894c820711cca4d40ffa8aa5b340f240d985ce1a24063c60f119902fe1ba8763301d02969529532814302c405a893080eb130caf3403d8dbe58ca00ccb1d0a563332005c1bb037215d404d807500160064479803d127e072c8829065047a187c88e403d8032002c0f581bd037250342f694270216223200cc075003200f42f6893e807b01d4063816900320d7c44f8359128625ac01e8787028100f603a816900320d644a181bd001606e404d80c70396442c14181bb220a084c734835f113e048c0ca896b10d602840f5803d08ae0dcc0d787ab0ee64ec442781050206257c3158953056a3c2488f828f0d0a0adc2b389870fd20f7c1e283c12225006603a896b0016026c06380a103d600f42aa8169065e06e44a381990ea65f243e987cf0f761eac00c83651286029409780bf056214940e582df27620c0c0da958912be18a40cd87fb12a502fe03a896b0136031c0de81b9127e362c4a9854b017e036413295bf0d465e2a06cc00b0376124c83a40bf837206f449f8d8b12a6152c3d5896b10d6026c05083730af206bc0dd91052216213c10983090c561dcc07f80d912220a3c34d911f0cd20a143428794814b25ac4a1816906ca251c04d832f0ea65f243e787ab0fae1f340cc80a106e615e40de85750372255c3828549024e1dcc052893f1b16254c1ea80f7129d02964a3809b014207ac0dc82b10a4a072c9d88105060606d4427895f12a61d6c31186af0e95006637588af12ae029444f400b80ea25ac03a8877017e00f40bb981d034206b4005827f0902090a005cabf02d200642ba800b0ec250542ed83b51fda10ac375964f06cd06b655f8169065e026c0dd890903a226cc30a8ff70332558c10888ee83432afc01e81a10ec64dba0d0cabf303a01d40dd827f09023f74479417782ee01d40d0847f129106860058177076a00f403a81a10c664c7c8d38949051e0eac4a7874f294a251c0b4832f0136529c4ad807b2eae227a0bbc075034206e40bb41a1834212044af41a192be06840d642438136189c0b4832f1176090c47e41ad8136537444f41a182d20d7c13340c780ea21da05fc8d100eb02fc39c80c7035a026c03a82cf017e1ce4445810b0bda06e40de9427035a00f405f83bb0c66068432d8263073a030415d426385e6031c0b482531119068617980c7017e06b40de81b90e6a1d8cbc5830c818f02fc0dc81a1017e06e406381778bb6081a063c0c702ee286a102c455235d031e063888b02ef1ce405f40c7860a081405f94a502ee06b41318739013602844e589b308fe031a131d4a50372081c13187391395098e2da86a7057226cc3b0826305650ae62da8169065e06647e3840307750ace39c8a1e84c705a419786890e9e1b2c421884b10721f6448789b304c6069c2af85212815081605f873912f505de05f81bd03720b5c10285d9294a509c159817705ce25c2159c2b105ba05da0e6c7630399074603e8908839b1ccc48141c79faa408c152900e82ef260416c89ba81cf1abc37340bf817e05dc07381d110e1039e0dc8207017e223c0e382d702d20cbc0bb889105f621f4a0c87d5105a1f4c42287cf035a01d40f587550136189c2b785b50bbe0f7c15d86470f1e039c17a82d7112221a404d8373035e21e435381cd10361b2c00085eb0cca1a2c40c41c7817e05dcb8581b9114a21c20bbc0bf035a026c0de940d10f201d40e381cb05720c0443840bf837a06e417980bf02ee2604a1382f503a223a20bbc2f3037a06e40bb810b284e0b5417a87350ff20adca2e88e482ef0acc0d680bf05e605a4197809b037225c44bf830d03320b9c1bf87d5105a081c0bb85b50f1d0ace05f82f30bda25ec2f681b9296a1fe485e88d2838f01d40de82b2817f02fc15882f3035a11741ce807d00f6071c5538898838f05a41af835b038d11760b48019001660741af8090877706f410bd16f23a60a9484540bf835a0bcc158830d03720aec103820305ae05dc2da81ad042e0e7405f8aa71371))) (q (ReplayFast.packedGroup 6 0x804a1a877f26e2553c54188d711d22ad459a8b29033a2e2c1e18b43968642242179084968708e48a7842f22952cd63bf89b9045a0804a1a954f03d602ec55285db26e223a455a9791262d23a611b91952106443c7b4918f00720fe42c888550946110cb3a919a8eff08b410094350bb626e4552950b046e2fcc4d3877f2f7a4dc411b8aa517e626e42ed85cf2bba2cd23bfd195233e10cc8c9422d93722a94a858169041a080c2ed85cf045a4dc4329865112022a0cb22954f11ae23a45a181d91216284c16885f70efe2d1ebca97bc968708dc5a38ec72f2a2ca2474d6450ca62404328937102d208dc8ca918f11d2242c50985f7166310bc8c948e9968e55a2116c20d0b9e176c10189b9154a542c11b8bf316622d0c0ec81d3045a269c04380331b2e23a4c0d979496872cc4a858b4711d24dc45a14b47950607240da819d2cfa27a25a1c1c9036a2cd60d18842966346548cf9371088a463a596d1e1048e4232590d50b2f7926e611b968f0b7e26e4552837110a617e440b881b2db52b0e73782391c812ad6845823922a12aae1a2835106a62cd21b8d55506e2091411f9074944708dca638a2290a7214c8418ffd0492467a553c5f50c3d2a96a528a9b819e08dcb074a2b9cd64dbc514c65b0c5e289e9e0884c944b605c0f44a239cde556470f4a2190ce111c217900083ff162c0ff4a1d9ff235848ba4a1b8cd258aa50cc5cf0bb61944005857d2c1217dc3f64a15822a062c3f64a1392920b42508c1a52cd90e964a484d882e7168c2d38173074a5002507c18b26ce09e2506c06b2d29282e11998070b4e6042504c18b28d1281e05789249407252416a4a01833e59b24ffc4db091927f64f4820293f701ac11949f986d2187c75685710bea582a4fbd6510a8127d69cd89ca935b1c0437e89ac93e725c44b582c3065927be9db840c93db50acac7458d8b1a1644b70910293d7249c19649e98b4e197a1f3cf3b07ce41124f3d7b50bbd260e018898293cb10dc97d49e3ac421e5a4f0c26d0405277e3a187370dcd277637e870112c1276e6e9937a93b31694c0b496b86ee1234281896a93a31bf419649cd8e7a273248dc91b0dd51b8e4ac86e2939f1c1430d49bd8c0226f24e6c6051291272e38196b4939325641d349c58362186a4e1c669012d2706331869a937f18bc1e89714937b0c6c11749bb9a4e32543448d2492bf342c675895f194d26e60bf818f0195244e3998912936f1df41ed49b3802e02e2428c851179526c6086866912624caa4d7c7eb03c1266e7438294932f1a9c552498f929212324c2c73d062e0b424c0c03f03cd25fe059893092f74d3c20849718bea25ae37e857c8d6f154c35b857c918323046a1495f96a235c24abd525286d25560c5817d0239254e380857c929f498c6e049498d721ad42be490784c2026c1bd82250632241a4a3c261013618f431c83d12d0d250e36b86dd091924fe2fc857c925b2ad453c491d80d657da48dc3190325245e66f82dd1a4924560bf818f01a51b1e03380b88d87245436192a30d8a4a5a361c6c30d8e4a6a1f5c9171f360fac7ca4917922e49f41f6928a922f245c1f5c3eb080a3e4a48bc3f324f5245691b92350d8248c2488c7050c3d24363998328921707240da85ed05961c142be48efaee223bc93549078e36064a474c90711d22cba483c34d06962cfa049c0330c6a584c0494903a8960252480c169015624040064093812659f404b48ff91fe0d341a58b4e920318d4a3f8a830ace364247fcd3906ae2cc247ec201284923e603188f92a2901461f9805091f74d541a5834d15c523e6031855502aa010c2ce48f783361fea477d77111dd23ce070888890d3596c36088690fbd23be944843724fd235e0b488d691db068cbc348eb8cc615f2474c3571a4d238e1608ec691bf516420a48db8072166c70a42898c8224ea116d62100c615a4144822c91af249c19548d38eb65aac32e48cd8cd2024a441c9591e050a260b4802103d204c41448882919304a40c948c781c20082388c70b0e224682461c28904560082460c2dd19c522feb498bd917ba0b84147447988f2296245dd15923a122e62a3851a916f541c43648b1a116400c1229194915f257428b48a98e6a1d0c32d48a78276064a452c2590632097a23ccc0b08f2304a44fc7410a39227668091b8913355dc8c54893ab363c32448c11109c9223e43c828e88bb0f4422e488da1c24c1c152921a9117400c845823b22a122262f6829491030044009800f0b9626122ffc5ff085921f64ae851c90f70ddc397848c90f321c46534877848e21ce122905c90e313c4662486f85fe1d7c373486dadca302a435c13502620082434c76d0ac5219e7ff91a7086a4692426d2f5264e471421791ae90875e1cbca45098a721422415c3790216064a40dc1a30156064a40cc31327c51fc629a95430e6a157a3f7c2a51ca91fae021803f032503b6076867d1d851fa625f8f328b0316049ab47cf88e6304a3e4c6470292064a3e2c4cb2bc90e761bd8379073a06d23d6c06b03251e963d2969f18191e9630996b28f4742543cad1ed03fa3de23c3c429084e17fc28d4781898a578a3bfc7430b5a10641ec4123971e2de414782e116f902fe09180be8efb048c4d8477382461fba2d4c1230b511d2e091898e8e4b048c48d4717824636fa38ac1231bf1) (q (ReplayFast.packedGroup 6 0x24c459043ed87da542c0d180cf11ce5914205c66908150fb604381eb060507cea8981f3021642f40f592a507da07240da81a300a2033c489945526e215441f2876118150fb685e81c9036a033c1f6840e83e7544c85e81eb039206d40d18a83135d021e0f580870ee2172c6c681f3271d1dc60f9848a861718d48a141f383d6021c17c8950810f239c0288087217a175c4b181a317162d0a043d0bd0b96175c4b181a300a25e646058087019e5e3cb2297872e72242401983b325be24c2043d0bd01aa07cc02881a31716258c78494351a960b5c0f586d90eb61dc40b4887b010d07ce2e585d703462e2c185973503e6205a5ebc2e913f2300a5a3c31705252d0eb648b8e884f01b42134b358fd60792598c7a92dce50823b8c36306d61dc43974a0b86d645e24a8c75b03723174a3f86352fe23784a2b8c8914150af62eb8d9f0579140e2818950831320ac4a481889643305460584f3184527e617282eb051d24061a78ae491db0d241a38afc91d34a34815845324d5220660a8c2309de307243bc445089a4092316c1b51bee07bc72441f38bae172c1ec80d50856052444041ed836a18b40f981ed1bd91efe7ab8c0305be2fba316c1b51bea07bc723462ba0461154930449fab36127c4e543ff8392078c0cec1b50aa103fe2b485710d7a140a043cbd7182618b404340a5814a362a049c0f72bcd021e6128bff17ae2d9c60e8bed17ea1d4c0e587be80a332ec4fc950b010e4dc40498b4701fe32ec4fc80510c56553c0498087122a2a0ca8585a52f0e235c0ce83fe8c57194ca1a85a71201024e4fc8cbb01fe021c9b8918f00a24654049966707862cc2049c9150b4a23b2043c0ff00a22454b228653197627e411b85cd1202553c0438ab50c3e17dc1f68b42810f03fc65d89f900a2194c2e689010bae2454b228093046e02ec8ca80872cce0f0c8c9842f07da463a043cf692106166495288e9010307bc8874051997603fc04080872a9e18aca1a8cbb13f2190c05d8b3500a1021e65d808126e227e4a8580930c8602eca3f978922ae5ef4043462b997602049b889f91641021e7cb8876810332ec07f8a832c8a2454040881b2a9d020648a96451506244c1ef8cbb13f2542c0b480ff012608dc32180bb28fe455c195887707fe067404080870c561e4c5c580210826367c1ee84151f760eda43bd0831ed201442c28027254a21dc8874cbb81fe08dc4fc83710bf241da348c329044a1a4222cc45923252c8e4178b22913f061c44f4b23a1763e640fe929c847f3f8c11f907c9627091411c8ff496232aac589834d16450cfe19f8b12957f0ccc1a58b1082630cac0988889064d08ee8ae9031047642ea54dc2952cc127e64fc80ff046e2afcb138a9b0ec605b21f6d32d00660fb2245c48b2af932de2998adc8d471a8cc0b857c9963058c2a0436780e204a409a83669923425411d915a945728ac8e54c8992b221ea5c7d08b222a07b48c049f9819e057c07f80cf15364f14aa78a830ca65a34178823713f12ca684291b1054a45aa552c377032528ae8df843123b9048e5c7812291b73ffc842823b229503fe07f8658913b00c43234045808a04341ee487783ee236a423cfe110ee40ba216c06d0a8e10b21fcc031129508f615585f081ff03fc2eb875b1456033a07fccc901fe08dc0678ea5047a00cc1db964507db068c07b89c2847b03fc11b80cf23a246bc426844300ca4d8c2fd91e717e6211cb5c40ff847a024c07f9513254903fe11e83ed0b9a024c06780ff28fe32c207fc23d01fe0fe2284c81b28a903fe067806307da033c01985cd046e024c07f809687f310341f640ffacfa03fa11ec2370126033c1fc80330b32599c11e83b7113a597403293c1084e06742ba850901a5227644e84330892516c86d489da1ae10f4a2d90e2847b0fe40678033047a227411b879717e611242199155229e0594a3c489d819e0fe401983b7046e018c07b809687f30fe444e8c9093eb27d4acd489d87f250d411b89a71bb60fe4067823700c650d44d382470892111421992b324d2059459443f98f2e08dca1a89a710990fb6067937107da0fe484943ed87da3224a3f80930b4e08dc07f80ce87db22741fc8c8907da024c05d8d0f154a44742c89311007207bc5d9885509461a3434e91ee996308dc07f43f999120fe4648c44515492276644979a87f332243cb43ed812632243cb979b07da0fe444e8599154932260499815046e033cb10942b2869320e1bc857d129217b40894873a53221cc87b4c77a31e0ff47b44c0d981a59fa627cb7f17420b645c84c399c3e3a941248e40981b110499e4b79858e25aa5a4cd8b303654ca091c123051e0bac63b424184823d7a1ffc3ff1a512a968a691ae80a3420c8ce8f6903fa01424dcd083233a07f47b449898b461af23bfd811045d0ffe1a58357067e341a116ce831be20ffc7514093937208dc3bf8207045a2a9404984131d8e2624a1b807526e92a963bf8415045b08b43bf89b9154a4dc4590d789164108b63bf8207045a26e455280bb0c8607ac11b8051008e16c4b228b49012607a41638b79131326246cb4b79a86e01d42734b4983d62a944dc877f040e190c05d8051082a2cd611b981b0c662e2cc1a819d165300c404b4051a10646747b491910b0a009c028477f845a26e4552950b017607ac11b85db0b9e) (ReplayFast.packedGroup 6 0x3f22453c37507120d6445342059b763ffc10291aa9b7736ec2278451201536ee8f38db188a6401a6d5cfcd0626214a6d1d2e306c9365e8418dc7231d1f6e32086628bf717ec3ed4d919b2212042398a769b232a0423a8cb49b1f334cc168a7e9af70a8c156909e9ae3204c2c28ed29acf125c30c4d3d84320d921a5c3570696327a699d08922da0a948e3429798820a5a698c6010bfa250a697cc4129c923e61bc86b10e091c8e36e88f88d471c8c3514d2b9a5e34c4695900a9a63113421990009a5f400c8de844123a134ae21a91c49a2b33dc30c4d0b8e52530a4c7c379131d34066e78cea99f72af476c47db8fb6123267cc75510fd077e10e81de805b00bc0164cf78ad2178a676d55b26c533ae76c8abd1e19338e2368cdf8e861cfc33f894499a315ac2f044ab89564c4a660d7db198246a425b91dc998312d425991aa9977116c30e48cb91965ddc8c486c1231900b60168fd0987b551c49b41df83be15f261ac6190bf20952611d2a50b62225260ed08d200a09148cc4ae9a36260048e34abf957e2ba4864843f1fb12ba621b843b1fc52afe7ed90c308a2436a47cc6d70e0a0f4235cc6b50d722534ad246ed8dda23e2434c3fb10d11fbe01387ee918706ec46142678556099a45ac33d116900365fd800c8d17066c3454aab957e2ba2205caab08152afe1a28abe8513194414446c98eaa1b224b7d5b712dd2d0e3178b4283af2fec0eb491f97f6247a5a3c67b168d206e1bd881a980b00bcac04bfbadc6002a0cec1c903391a161bd868496871d846c7445b8be6116a596d361254925de4bb8b4a944330d48c048679442219c8de843b2005271e9bd81df1045258e596919890f742148d782491ffd15465fd8b4287db271c8f0405192c60142193cc1d18460d241a78b1c81570ab415190a480a302ac71981a3021601440678c3d180a32ec0b4871d00220fb430b8251129251fc16a92a50aa220d439983270826022c0398e6b10f50fb6055810b187a301432c88a905aa169c1f64cbb834602ac08580cf187a30140288253049a1964454947f05aa212c41a4459a32211648ca4c89889e4732509c9cb06c90b3650981b9059927b64f685e498c709646208234987b06f461e805098bb317480594772005317662e91a708a6474262ec44d088e46ba5cdcb9b23012fee5fd844308924912620c2590626097a61ec0e10e3930de32886530b4e320a61ad17f086a3fea611cc9906aa2cca60ecb591a8a0d1c66b44dd8e9e1372607d1dd200a10fc8df4c05ae1e02aa48bc91705b233b2601c3f124712fee92a923d089e494a5cdd18b088a45ea5c5c66509cd2d0e92f9243088a494a595c0e9032502ae0559726834306846d84b2582d224d258ac017026a582a372c75b0dc9287e30b888293df46048bd84471ff525de29785331b6522f65c98bcd170e2f2c5a88b9a90f734146958d211676065c6b98d211a162cec3a98d3090872d645928b51165519563a98654815702ac4b182d700a22c542ed85cf019e01cc045937103460bec43d8915108521ee6b98b3b2de234847da85330ee330dc0a240ab962a068c45e80cf02d2542ca258a83122a02ac4d783030ee221ea45ec1a31716258c0288b4313de06e42ba8579143e2394ba093c1011622f429989090a8a150445497a915065914aa189770a3d27be58a8b4300a2033c0418089049a51fca098e4f13de21ee9b8887a97eb31b461e8c6b186a2d446204bdf8e9e1a243654bdb9ef20ff48d8495f92be35ca43dc87b03462e2c4b180510e3a1adc07897950a8a355c59d8baf0a5e24224f7c71b03462c542e68771293a22a4541830312621aa41db89ee9687527c0284b158cb2033c58a80510116068c4b1825117160f0ca85816900a2244c541871d065603c46d48d052bce23ba58ac05104a619621cec39d175d26fe4ae867e86870d0c64348a19142569a4c3c665115d260e08884e692a301ac11a46d18d4a1b42484cf73223207bc847490186ea0c0a476cb15192a0d3c656487b80a2502405380a9126503365fd8c0f05ce2f7a028c05110f65c2ca2580cf014e02a449880cd1d61235e1a48b6c8fb32574490848c8d6f527477d45938d6e1232043c75b0b2501463ec81c9036a068c028820105ea512c541865901561e4c32f4051aa26014404387d90346212c2a8876116cd212e0e481b515061faa2a8c1c9036a515441a89130aa11dc62eb87708fb31f64a52887a8fb3235c16b805111da21ec17a944b0152258c2da8c232e9624245f68c2517c62ffc35386890d96212c3ec970d019a2bda476c20710f5235e180887b80a2021c4b18b668ee31d6c32e8631019e26fcb8245c397d224045ee450997e22f6a205c8ed2de630120f9d09f21be435c83d80db216d07362e194eb0af5021e0f581f3039a07b404385a70742260c2df43a19b1a068c2844087839a318c043805107425a443df43a1874242020e6c1f303d607342d3936707db07240da81a3150614220e6c1cd07da068c0f9944b01520de408580cf0cd207ac043898700a2258c3b841cd87da0de408581cd0e860b540de887a839b0fb41bc810b081622a432d81cd10f7068c06786691506527439c808700a25e6401889310d522202205ca8303e6068c06783ed286a0144aa785cd0e7238cc5f1840b11ae2fc41c8440b86f2042c2054771af32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c32883a11e12175c1b8888b0fb211b45eb819b06d51f6602885d72c111efe9b89793175d1a46166804f27e21a443df450380a2002c3ad940d0d621b9cae986730a051efe78487bf00a2002c4ef892116ce4fdc1b18bf28f7f1d6c32d46af80a2002c3ad810d278e1abc6ca80e702fe19c43ec96688d230b344aa80510aaa5fc434842cd937a328416687bf009e34949a08e3716ce0dac1b84d2580a21efc0278e091d0239546924e8181ee214409191849c1301443df82cd009e4f1c0cd809516ce42cc00f49bd859a1efc0278e09271e042c4de4e09859a013c7049341012a39b67e68b669c6f4d0472a4e098f7e0b3402789bd96ce048c0b742cd859a37f465089bc9bfb06ec4aa8817183b4e3c01880630e3526f60278955059a15545b389a511750b364aa804f00a215541668e090bca531c329942b0b46169430a936b2a0e26f48728c1d16cd0b360dd85cd1bfa0de40858e090bf2194c328857d0bda0b32704cdfd12aa01442aa87bf2682013c4548b670b0e13626fec05112aa15543df804f1a4b048c5ffcf671ff646040608a4a8aab06ec01880632bba1c6c2aa47bf809e06949d293c92b4604749de81090e661d8cc028cd10ff2179c1ef87bf17da214434e9117211a478c8c28f710072567a5f6c0f71cda24c23dfc1a5277a1d8c39b8955274a0474084980504f20dd4650859d0d23269c695447996d62d7416e8b5a844f2ecc5c882dd16fd013e2458691009e07b440e81b90b4e363408e817d044e40e42f1875b074251a46b488f9186d0e862fc8bec844f20742d3804f0bc620742d38d8d023a066c0be81b90d223c249f8875b044e51a40f1940d0d621b9cae9872f2e41089e3488227103a169c6c6811d03363c241b54227903a169c6c6811d033605f43df93f103da0e84348804f10a6089c31984791cd1089e3ad81b90ee6141c373864b12b2504c113955117c52fb63ad85cb12b21c943734bd78b4a26da348c691091528864fc8d2505d232523dfc051297e1bb4a3488348d23013ca15881c809f122c0278e36838327e45eb8bdc809f07042eb86211d024fc40f6881d0b4e0e840e086911b1a04740cd94bf001e013ca06858727e204740cd87bf281a1cfc4ef938b2e42574a3dfd40d023a066c0dc836b1c1214944d695d28b0f214c6d58360809f3a049f881ed103a169c1d081c11b1a04740cd8691297e004401b800503720f7ca0987bf1bfa35a43b98a211cd22ffc5f682df231642047b3918d27fe161c0274dfd93be18e41e880fc94430dac59847bf903a3a049f881ed0b4e0e843488d8d023a066ca5f8e8483832074a12881d0b4e363408e819b27e207b41d08691297e003c0dc8e810382194431a862f12424e2c0f182cd0ce60a2c7e68be306c22cc20e0c69129ce20742d38d8d023a066c9f881ed074252fc023800f006e05f47408dfd081a07040ee954b28b20dac1b88e088383194c2d381ed282635a400693630bda19940e087bf14410706a2d95e70946048c8408ffb22fe459c8c19187038259ca6fec81d0b4e363408e819b27e207b41d08691297e011c7408e872a663a144408be317ae3fec8c5845322f613341b58dfc9d0f1a4440e85a71b1a04740cd93f103da0e84a5f8e811c5e1efc1b58be3081645e2717c12311311a4640e85a71b1a04740cd817d27e207b41d081b91d02601441a8691281a175c71782771dd63a1a717ce2f13bd3a1e13b87730dda0dac4298e0997c62cc699b8dfd1c124682348c81d284a207441a98050b4e363408e819b02fa4fc40f683a11d0218d413b86ed1d0e2cc401a97a906d61a444298be317e22f5c8bc4e878c6a169c0dc8653001a242c35a84d896634fc40f6881d0b4e0e846c6811d02fa20d431a82770dda60140cd8e812f520dac5988fec9d0b0dac42947258e4a38b25f7c2e905b62fba740c48b034a047408493a5300a2072736cb1506d138de71b91849cd711b405a88349cd3422c7b781f9230139869ff918080ff01fc03e8a2c816f18fc05b4e5d929225aa72bc43925f13956028809484f73d341f990d0816f02dc13d4e4fa9c215f26b4c5a71ad1392e007813b0fd5044e08994129c8f21ec1fe8f771e7e092479b4e3f9baa104a71dd2a50819255e4ab92a4965b2cb4a1b4e379ee207e48464e2f8ce624a2716c6db0cc61a7a710c14b0fd5387626383b09c2b16ec8ef45afa6ea4d3c27184e50b5e5ada708c3fd07c63e2a706c5a50bc537ae14f907e855337ac85c82a921f1382615590829c0742bc91882ad24b937f699b91789bf3120453f4df7928a119a6f3c44724e92cbe6f38d2706aa2cba6d1d59b1b4537d65da8ba1066e2e626f3c349068e2cfa439cde707b5211eade97c71959092e439824b108d37a624097609b07360c5484dd9843a25226ccc7050c31228e6ec8acd08f636622a3c8a31695109e2a384268fe711cc659424b84961fca60dd0df095e43a25fec4b5095249b247fc8ff18362ff41a78af09bcf4fbc2d4415d8c321d9c382415382ba054c0c94ddf8a86376e2a3851e9bab377c95249cd8e8627326e9cdc721012cae8f091a9088a472a072c0e51655370602886209b7f2e447068bb29b7b205418f82549a7b096469e825e9b7715c4212450bacb215c42854aa598820d92074d7450ce603a40728aa50525170614785c116fe16f465445c18b82) (ReplayFast.packedGroup 6 0x33f6afe95d688571df40c9842b0162008263cc77d0326019c01048c191820b641738cfc96cb3ff48ca80c11ed1168e508820318f2168c0918b648b470144005937d0d6a168c4a688a896cb31e411b8b649a8725249be4b65903a2d94840917b1ece443415cc2b90af534960918e7c98f3080c0274bef922e2fba3d6c0670f592fbe1478c7905c2325223cc5671c9d0b8e23c8bef051e0b8c5ec491badb6246a68cc6692a293406070869491af082c02741cda0f20732099c13307b6003c05a8ac50fd91ffe3ff8b5b11ae2d82650c7ed1bee02d41ed4b8b957a14f23e0d1a1233e1c2c8cd40878bb2021a0e6d17b221a462484087c10b36073254ac06f1a0128ee0b094a2946b28ec54a8a3491db2cbc4764ab98416021a552c06903251ffe3ff8ba9068a2e32306c60d154a1144229925e954b4084227901e93b3557c78e97b08fff0d4c1a68b7c8093061402447b9abfa0792043c0870cb11abe33480908c1b49149218455202d154603480b888bb374c8bd40878e72021a146c7b92481077e4ec857d0ffe2e2a043c0870b4e363408e819b12aa013c22e93e1106a079ca348635292e086c50881df051a140e0188d9c88bb013c4aa80870b4e363408e819b01e203e42d38a1100a222a422e82e909b20794afe8aa504bd11762d38051300a078cafe8635292e36721f0caaf157213bc56542e98c6a30f20efc0510016077ca34408785d2175c9cf805100160ba404386af0a06175c50895c727e2154440e8c4f19421174306801107b60f82306c5d70c1a0f6c5eb8005033603f2306c5d707c2313a22ec2e9103a3284508850300a2002c043875b0d7e571c9f8804f046e128c07b80f108ba15c431782951b1218347b891e322e246a484680290dfd32862eb8a110a06014400580870d5e1d6cae393f1009e1c9407b80f108ba15c431782951b1218345c38365212d2a2e84d829f219d1efe3df82ab053e3d023dfcf85053a3d4a257d29b24de12bc94847258f7e2eba2a8c81d05d2175c2a8460d8e4a2a2a2a8cb65175d0ba650882e9024622a49be42e9a30a20744aa93f105d215442cc805111525ea4a838851283a03dc26484c30a36092cb7f925285d320744aa936b14220144005804f05d2183409185cd26fa509c99486b5124215f439e80e110a20a5c07c8223012130768f990ab054a491a2a8c0510aa1300e4e8824d06512f06110857c8c0b38446018f88844701941118604976f272c2a04551976e51340b08550944318d44b7467994422e845bf82e717650ba60918679111e439417482e51a852ede40788572899220e73181328c1b4d04091430d851e0c3465e424b976e292a027c8830c1a013c1258bada8b21ba2125c04f0c1a122c1258b6b28b2232a5d1c0111c951836027824b082a5e242458b62809f013c306939e809f013c306824b174659ac9f889552b8e069c08e882b17ae0424c02881d16d22d8cb41814696cb3d9c8bd83fd230918360279781009e2d949ec840907be092c5d19425103a2dac5b08b690c1a0b849f88955034e20ac5ae460d903a462c7b3918121021834bc2848124e52e8e39c804e96cb013cbc0804f072a0f7c125966b27e225540d3944110560424c02881d16d62d845ae8b6505c244348c28f6722f6420427782ba92071b14443476b899638b2125c24b2f02013a125c04f04961dac0d389030abe1d843104903809e0e540b1836a917b291c5d08bab023e2ec2441c04f0e7218823b5c04f072a4fc44aa81a7105638bc4aa824b02be240a1d0c43723890b3601a86f885532ed4a4c8bac8497013c0d381690ac218846ca404f809e2d9c15482cd074222f4125800b0ed6220c1b5476b8016092c16683a10ed6220e07b86e90d3e125c44181768ed71dac12582cd07421ba45d184970c352e8e00588830bee0254af388fb8a8a3c3a3b5c2cd07421ba49fe88bd009e4fc426284cd099623ec7cb851b2336105441743a1809e0e845b346a3821a164c35187430ed634621d0c8bd2b8e255402793f107422e8c45e836a97472e8c45e82cd2b8e255402793f117824d0447b812310a21a847018b86978323ec5e586c32bea1a6433693f910a246625d1c0f7117a0b34027836b11f62e8c3618b31051d2e8e45e80f706d60b3402784cd1f2e2e4e20a8bae85530144154499d806a191a45eca1105531884125c955009e2e8c9a0824b117a0aa45b348bd974625544ce815f102d0aa65c98ca084972e8c0cd811d12aa092c348881684972e8c9a0804f0016092c1ad8f091179092e5d180f712aa571c9f888f7009e2adc350885104962d6c1548e0284972fcc5e0824a974730747848d2497272e4c5d182d9170d36565f98bc110a508ae1158930983b3074692c36b1339328644c855502dd30764ce82cd12aa013c9f881a5274a0474084944b034a4ef43998b6700162f2c46593450d420da4498832d00c64c92483c90706d12676027899d02d2013c5e0885316cd2f064aa8c1d0aa926f60d2894a87434d0447b8e80859b0b341d08620859b0b340278e6d12aa512c166804f012a057c4cecbf316cd1a460af816913390b364aa81bb1bfa1554166819b01ee03d44a5806f076e3fb2166c9551bfa15541668f09009e1a423ecc1bb0e491efe5e084ed17711a467428b6687430b34ae38955009e4fc42eb85cb0d5e1a443df8b6700a2)) (q (ReplayFast.packedGroup 6 0x7240da81a7046e0bd476384111a9a17a44238eaf11d902de303813b06f62cdc12890bd04e609d40c2873f0656105405b4b3786f6095410d8dce8f7b4f3c13c437b86f605743de813b082a095410c841b108e58647b4919d21061d1c0fe8b7e827705a409d896d0c3104ee1bd815d02761ef60d3811900623774357413b83aa0c040f5837b02ba069c11b825504d6086410d8415108e05a4498893302320374b6c8b37032604ec3de85111a8d2cde6518d971a360d1c59b4e21a36a477c1fb8f709beb106c4508d670d360ddcaca8364816f37d405b47bd8f7a49da065c1ab019602a4710450d835607240da850c9d5f04b432f4c3198f630c24ffc5cb13fd1ee62f487b89d5b1d743714eaba31e46846cb84b5233114362df850c9d43059ca0789509a0709dc0be958c85471d1c681907f0546425274fcba11762291c9f48b709d2b5b648d0415dab5a05726e7cdcf10cd3a4e10382f71d8d3a36042808d00413a1e042893297270b0476d415d82ba081c425d0bd172505760ae884b15af07240da80ef0a91212e0ae82531096081c20a8ad69143106c2f488a11acd212e0ae84150bd2094c47682370236398c9e1945510965b7a742c2ad1b8e46c2740d2a51a99151e37893751d8d148e29185469a9b420c7b480271a990166841919d1ed246449c1803b00b135fe6bf82069a9b420c8ce8f691a9a4642731ce592656528c08d8119094618b43344e5b9292370a05ac46908ce02d4bd04e55a8363ccc2b5887c9c9f3364c0d891f2f6e09ca087ceb3021d392e0e982069c933924a3d91cc9c9358bc7ff84432005390e4d08e7e9c6f07240da4e218bd207922e4d5f110cd0576067815c8a1b17a432f415d8f6a057428681eb05ea0c0410386a11c423b1c20896d923c646c47bc91ed2376415426885c89c43143410382550f6a057418082f502320754345836519b21a8420d8545172e10544e596d9266620bc986450d84aa1ed40ae811b0a1a0be471b8795217a359c7104795839207840da87949c6f0954197860719b2105445e9333102f422c8e781fd1edd143612a87b502ba046c35081c30a1a1a842f48817217a388671b81631c4138de2a28e2199822ee240bc1e50f2b38849f0450d84aa0cbc3da815d0c0e336435084152db222f4999879521d1057607880f901ee046c40b815d05f20c0412a8365128e10542868e13a17a2eba4a3c94712ff233c13b415d81ee046c0ae82f5085a095410383650a1b0ddc2f481e90cbe003c09c8ac510cd10b607880f901ee046c1bd8cd912fe233c0ea82770926095449885f3085a384c1b2415d81ee046c181825506ca04d40ae90bd01ee181c20a850c82bb0c0c1bc82c702b9382684791e503fa3dca09ac0f101f225fc46781dd105604d44984817926a205a6f4c0691dbd25fe13980af12fd34b69fa869a91431c8c34d41f183e22282694d5b91a525d4459f4d2986aa0cec68649a186ea0ddc1a1433d86aa0cf2450c2ad1f9e07bc8a241f1855a07f40f88f608c5b18b4704478b8b5e26821a1c3431a521e2c4504ad7975e23b47a243438f160d0c694433d867a2b5a564c355175111ee23d8d2c955337a455484731591267e45186891bad02c6058899e9c5f00fc2364e11ab3a1bca6fec46d01622b126fcc0a9126133e656e8a4b17922dd467c8bca9b875e2c1814c9589e613b46e14c31986232a453a8df91929362e46b84e695733f1425384b5227a07bc87947bd8f7a40d2379cab9240902de05b86f29a2705640a6819298f732a42408a749767362c63d937493ff29e465f84811bf9207e1a4881e8a1b291c5d88adb176633e45b84309861210520f9d8450a1a27fc37d40db9a2607cc6e380da9c133a0c6e38e4882072ec45d081031755380e25a8edc9bfb29e464b8c33197e37e60cc86269ba74c1498384b72575351e6e98d469bcb54d45cb82d58cf6557a087c10f05a934e655184811ae9344e85b896524d5340e15082ad1f0a07f491446fb8cca506a255c4ab0df51bce7a288bc88a310fc22892688b97340c69c83311a2512ae37984ab096e172a255c6f309564b4a6e9cdd3096212cc93b4dd3a53612dc9374d95b0624dd41814d7b821a139c67ac73519e91bee74f86fb25ae129c98a4d47a52a4a8425a92708c4f189c8374d378b7a1922291c5230a5e2d5267ac73d0e86164a666c523199933860b3812b126531ee63d8a928343068482a4c7b9e3a4f8a5decf53220207dc83940c380f6030a06dd161241a4abc06d92b888b7116c30c4ab99af6487a055c0ab21fa0a849134a1f943e2ae41518e5a9573489415090f8943f4a6c90382a52171235e39e87430e8a164a38ac5f71bc9172e25692c48b5316a42be45a3958a14fc78741f59bf2334a0e0c1c11c85054e0a9854482b70554466415182b6054438a41cd8ad215acace83a4810f021c0fa81cd00a2002c50f85a283eb235c043c1cd0eb6014400585cb03ea021c3288617129a256437395c70cc51ae64ae851e8b472ae4043c087039907d60e685d9009d07362d18c7b0416284435c8c7b0b4608dc32181f503992d065de8b41051d159e670856705ce0b6467a4ce799ce351a670c56719c20b7469b46b98246014400586b926f936266a1812298f7168c46b48c191820a3c64c82e118fd2f0672c932a8acf0a3c64b82e118f511e62b38bc108f1) (q (ReplayFast.packedGroup 6 0x23ea53bc003004a00d41ba8c35130f0244030805f09d516de2db8a72913f15ac44f89869427284c14941318bea0ddc9ac813114270de4161870492db284c65345b794fa29c42db8a76928f1774749494584da20d205ad361254a02d245ec0b1128a1fb23b3d1d30e1e4732335cf631fd603048a8439fa61a4c0c90e93091f7a0e7c87145179ee6030480340258cd603dc28b87670db21b8408c811b004a116cbad81888ecf145c01289f08a2f19ac0128003098603c401a945b0ece0be4bf097ab2be218642f485170bf2251c0f190bd11791d9e001866b004a130ca2d83030ece0b0485e9821117a3a6430c48bd934a5bfc8e64767800600d41da81190cd6046c261802528b6002c30398210e2e42f45b8896d19f11c5e20980471c7e4a9438b89308cd7579c00144ad9e6604bc72a445988b212b2216c26b03c100960128003006a516c1da80750bba102417a98211d7a10b221fc0a108d910b63b38ba31d2222f2151d0371f9506de0ea893680b71acc9fc4025800600d4a2d800b046e0edc03a84a30546094c12780f106020bd410395f10bd2106cbad842d052a2ff46bf8c0f006e00948f6917723b646ec8e391e91ef219ac2808c7c804b30c421f8f752012009402d81b6887f10fc3608385051d31f62698d80887f1b0421f8f73211e0fdc8db4c31a38634ccaef42a38c3217e4151820697fb24dc0f442a382360a8c12a4243a322443c8cb916904863da25dfcf6f222a46cc8b78243239112b67b7908b236647348b791bd20064724013803b2ce511668e991cd095a472202cc45900b106de8f291d722e606dc8e1489181c622425d1c00b083657c46fb8aa896e3396c1814b3786f2572a564cf451b2d268620d8294933f267c6c74189831e26840c48e7e891b0b0c18b848c951b02c42364a89952a0952509ccd3090629fa4ffc3770521275639a8d8a83130d941bb81888007000cbca89ff00060f7c2d289d50bbd27febc4800293ab000c1ef83011c19257e1a38ac89097393c763476f8d4e31f22e4c20104250c765d181e48313064c18e848c8117062418140038b92531404585c9000618b60b194b88007000c30c85f52eb608dc3b786df0c5a03523b7c5c9000618642fa85f92abe022c005860713e208044b681b104aa08045df823705ae559c04089ff02c233022e4c5c9293e000c2e486190bea5d6c11b884b0ede1caa425c08b02d206aca3885e92be25d6c39a873b29522a0cb228419293a103435483dc897b12f4afa45c98006212c2e4462d9d06257c74d45c98b92094c11b94a300c2017c31684ea9367425488f81ef1ef11dbe36f862d01a9022e00189b30ede275430c85f52be2022c129816904a22a0c38e94e11b520d0c47749d593aa1dbcaf881610f8d275600189d513670dd44d949d58ede094c001823713aa1b7c180845b0c5b3a0c4d08e9b1c0618b24eac23700061dbc12882530c32106c72c89f105ea0a549ac83431cc526ce17d845a91f714a46e8476f8ede0dd400188fb08b525eebcc8a4a91f70bec3b7410f8516043a45ec41b131236623b7cc35117a000c36f876f046e25ec0b18cc111f525ee1b2837708b5257e2a184b51d5102068418f6901023aaa47dc54308b522f63b789f10005212e36f982a8edf033c001876f0dc21b642ee8d9913aa3a423b7cc35049e000caf8876f02c63c3a3b7c6190e5617d4af8841b0ece002c100836506ee366417a8b151312043447d8b9712620cb41e680488c4f1df4131450d8a1a3a0a2dfd19523a60ab484545439d06239c286cdc71c81040e29191cc8007000c9ec810280371a2400d42738f1a01ec0a2410380060bc417f810306b210544af415d92f642f209ac8cf04e5040e001810327be17a439b82f11a7604d4128948103c6212a09ac0030206106c1788b97026904ee938843b250504d69cc93df0e6609549cb85bf0bf2019cb9f410382d2000c1ba841505e2106c4508ca713aa2e5c37940fb81e603ec21540d19c9e4a92065c16919c102de5658acd15122d44546400382ba000c05b87b51be902de0ae800302d2228420d873b0ede1562001c0b704a60cbc0ae860705ae000c20a80d127aa04d406590bd020504d617a850d040d000e05b824f04a605740d3860705ae105409a813b000642f4313400385ae181c61885e903c6079400182c1001e1fac0a58b29070a0d944e58ac5087634ca09dc415026a057405b841b0bd2093c12981a7046e181c16b81eb05ea081c6bf8c3103d2000c002800f00221fac14a8b29029600b41b280fd1396128c5628dc72ef642548488f3f26a2421a09ac41502ba02dc2f4800b049e0cbc0d3860719b25e0409d88bd217a363418181dd05821a2c2ad8365139604d42a1413b82ba02dc20d800b040e075417a824f04a6069c08c842d172e156c3458a130a8502de05b8415046e04ec04589b3166e23b47408f452342365c5bf868f17692cde05b813b04a20574ad8948091572ff445549b3816e04ec045815d082a08dc17a820711da4f6c7638d4c8277033c05bc60705ae02dc09d8207217a1054313ca4717422ec45b881990902189a1bdd3e10c8e26cc07e41f38cca07ca09dc15d034e04ec151c1c9036a04640188ad70d5d04ee05b815d034e181c16b813b254a104461881c9036a0b5c12a820f1d3e0a8c5c982c1063e26ba09dc15d016e) (ReplayFast.packedGroup 6 0x28b45288a43148a065c29986f70b6d0e3e1c78617016e002c0498ba2871f02dc02f848b12261ce430b825300164fc45d1945b00ea146c0c4c0dd0dc902fe28d80dc816f017c0c480b706be02fc32a8024817f017c05b835f0312093c00586170b9a175c3298651129a0c0c1bc89490bda19949fc8dc3184603dcaf3840c816f062405b865508b502de0c4800b0c2e0e3c00581890b9a253432886530bae1ce430b805f04a6093c3b3837506b20bc405f85ed1af635a4a0086c3108602dcaf3854510a212ac4bb8908816f017c12980b716520e142238216816f03e408d805f001617344a686510ca6175c39c861704a61024a2d843f084e227c06e8517016d210e5c38a7f17ea026463f81cb1fd203047aa476786ca3974181471788ea32ca361cfa112f519b6a2c80248313062407b933e831319b4361800b2eb660ac45082ff0dae1b740bf81888d8719b41cfc02505fe0e7a336c8df0016272433683030216017c12989130e721054361811b00ea579c6d1871701ba42f4372c51714951b0ea2d84148cdb002c02f835905e2418420a953500ea250232ac6df28a1116e012837508b516de522865514a113ee0ce81e8879f177410643c784063b1c206405f878e017c6b3805f078e16dcc15800b0cda094434b95a327e217a426580f70afa13ecbf0887d29c203741e7466d878e30d20c4c18d031116de1e3805f000613346b343c7878e516402f43c7878e017c0058087039206d423c894d0cda19bc289841488f317342d88410878f017ca2c8aa5078d0f3e1a1919a878f002c02f861711be0e3e36f869b0ca6194433789c1131e240218eccb7179903ce710908c81bb23ec5ac852716a9022e56085271599017e06e94d5199a037418e95fd04a21ce40798617071e002ca51806100be51a41e385cd0ca6194441a8479079e046c04543cf99062074aa88b86878f0f1c59b84ea878f1ce41e3431d999a03cc3b380dd0c2e0e3c00580f901e20f3c181811b02320de44a482e90b6e104c2e686530ca2144c4a6896b12ba17b418e8b708b6f0c0c1bc825518f24a940358dbd16e10f3e07980dd0e7233341c7800b2b8e0f1c2e686530ca225344fb85ed212e29fa1e3c48b078e2b745e5895f0d850f1e1478ad516fa2e341a786c2875f14cc58e40f38ece32f41d780dd0bb60f1c12880f30122017c20986e504190f1e65e876709920374c1984c3071e33344fb83c72b3629fc51c8ac1159a2b2c367971a878f0e3c06e85db0ece32f426184c9122660cc66683af13ee28d4618800b08260bd46cf86072a6a19fc4a683cf078e22e42db8843233516de2db8a84986330c45ab919a999b03dc3b344278852003c2138de9084a124c3a0851a997b0374552c5db082903ce10380f30a9127de1938b64937f15044fb89be8a2f145c8e64767abce1d9c06e838f0016185c5d1811b023253bc18183791292105420685cd0ca619440ef8513129a257437d85ed154a37545b84ba3810e105420685cd0ca619449a78b6f92160e923b3c0dd0bb64cfa372d4691afd037606e838f80162724bc08b6f0bba0e3c2e8841b138e57c437283df197a10245d18766871f0dd422d838e8ecf1b9401284a3098613248c0919523a63dbc84591c90ece099a65ec255046e000c2518031197a03cc72c4cbd801622f45988aa92f4d2dbe3748ab700491b9600586e51393185c4e446e58dca000c9968c348dcb2dbc00586e52bce57c43e34b6f80161b945b74c7d84d61b1a372c6170bae25643724c3984c610325b7c41b0bd2271c12a8161178121fe5c48b8d16de2b54520875110fd30c619386c2981f131c34c4c038bba1ba25f8c29d24550cf619e903e964f1bf460149d9a6c62762555c2532c1d1fbe2c787ee848b09145f8442d807e10b2546c35b29d9288e26586a09433288c61c426f8bfa09ba463c1bd118d271e0dd893e86cf003c1b3497180a22862485c1bd12151f2601887c8929f271c994493785ae253a207c5d50af90d4e4b8955e86a3175420785b1040d08fe1e48a8c847724dc11f823a868b5ed40bb800c825304a40b3433986a22aac19c8b26848b0d1419c83531a0d08e61228f8d047210dc7f84b9f8402105255acab52329037606e862096272204bbd433f9556321c19f8bdc84df09bcb6d4aa58e2a2a945624a77999a32f24eaca590902308249bcb130475235e46787b9925209da06ec39f01ba2cc414787b913e2232a3dcc0ef040630d42a4c1c9036a15221c9c21b12950cf639a88d681bb27544f8841b01ba0cf400195f10c325d6c2fa85f904aa3964afe8033012224dc030805f0f721fb41958aa91c223d245c3433dab460e4a19dc33d173e0cec57149d59a760e4a421c84316ad0e4e1c9802516610e4e06e802503ea0a3c4ea8393239527560fa91808223260c08889d49427106c5cb43938d8a474a0f9c4bf03e503769ec839313e2106c005802528ba1cec0d38955023a03740858109082a579c4988295212e3acc1a186c3051d0e4e0d38a130eca0e4a509c30f034e106c01289552b8e4fc406e829528ba1ccc194834312aa571c06e841b052a4fc484b828f0d86075c4fe40e581ca0a421cfc0032bce03dc00195e709460094a2d952100ea0dd453b838b06b218642f4841b14263a6438282fb05e227c43c586bd217a13444d296ff073d210e42188fb8a66)))) (q (q (ReplayFast.packedGroup 6 0x332428684eb015222b449a840d0aea15e41318da70d3600640d184d7097e4fe439a9369071d135e25183bd12b62ca46e39684892b03c40288abb0e39124622789e4867f03c410381b90e39029e00c80512896029c05480ad12620dac17d82ff0ff20c24b88833e86870d0c2e1447b837a5d2449a42158b3e406c10a89031c71116e6f98e170dfe37b21f7cc0d2cf10cfe17d82b72fa10ce619c833e879f037478842a3ac8a047213dc2a304f5006607b84cd0946068c02880f901e2132426183bd019e034c54180a7015202b449a88c70aea4f0428c83b5079e102400c81b9142e4ad45df401987de0064213930487df223495a8a16879f06e410390bd11c90f36acd836487972ce42938b3e85470f341f783f1079d09ee151827b079643d213dc27b054a3dfc1f9921288530b04a0944278fe6334a212c93509d50fbe7c08fce879f434c97782a524290f361f7840704f63df41528fb687970a9491143c7988238ac631439f8b7633c213dc27b080e0fbc7a343898f9e3082154cbab17620aa456d41dd9812149c608414f905e2d5c2788dc52c6236e2035c0f900d603dc72281dd029e0d941b5811b023201743578c40829f01ac72280e103ba01743b1838902320bc414a831504ea5af431986590c4e1032035c05d00160e7c0a797010cb2173403583cd08190f161bb813918f2272a0a7c05d03ba002c1ba87630712158432c865b26de17344a0892101c612fc248849501ee046407c840d07ba003c3be8041114e053c1e240498a3e01246ed43c581ba0f1a0eec1dd00ba105408d811901ee39142e683c5099e4f8c41183cb1a3239221e5c22104ad0f160ee80e100ba5c041cf94d501f20c0c1608a21081a03dc39c8e450a8203e408d811901ee0f2c3578fec83bb017420a839f001653541e784cf00d7103407880f902365c0418185cd11520f146e18737254a0774491897f126201ac34243cf80ba5c04a6a840d073e10542e6800b097e0f3618188a92f52370c33f92a50e4207742be858912610f2e005851109d61df40508550878f479c6d891aa878b19642e688a90cb64e1c31788231c76370a1cfc5d7073d0e9e22191ae873321dc1cc439fab4a0e9a1cccde720650d2e2ee84148197066c065434386962c4202ec05d00bd0bf6548847b1a810a6664284d7199509d64ff888880bb2a9402e41b3a3c645c4152908c82b714b461240d7b01617dcb00842880e30254018815a80bb01c413a86e10db21b7c2eb800d0c3a05dc4e78eeb0bee23e41bb81b51d063a6c0d983991d5237c47378e890072596c014805d0fba1f943b4879f01ae0a6473d87ef1c810b1e38285a884eb0034b1382c70d3e01c41638411001a0f7c00582fd06ea3ca4473827485fb1e4c39142c780e20034b4392e90c4109d63ff84a301ee02541b58ffd00fe2b220f9d469130209d2038c071061104c687787a71e9501c603880ff801a589c34d40819ed603047ff4071801a002c20a85cd0ca61944040807105e20dac17e836280e3002c00684150b9a194c328840d010204c439c83df06060dd40d28119143607cc07f83c503be17dc0388f0e81ff286c00587bd0df60b1c1e3836901fe246c40288db11160f844288ab9073e0d0a1e3c0f501de052c0c9877d0162098a163c881058d07ce006840d0ca2194c2e6800b01ee0da449381f3079a164c2a985f917d907ce329800d03e50e7e33580c12aad0d0e79b8fd105763fa2163d79902a73e8451e4131a16a054c1634081881a10543288653001a1ce41ef800b29aa0c0c1bc810b073e187c2fc85f70e0a04c435d811b010203dc07a88cd06e22c4a040c09506860dc4040439f8ca2194c2e6815316f2255a17ec12d1dde27ca163c5b1269e4a944ab82f106d64f3c37741f381fe187a0f6c17b03bd054e0e490b502a606d40ef4153839206d42fc8705058e35a205acb5f16da2d745a88b6a80e3589c0b181f306d2150478385f726c6109476f87031629017e310800d816a017c1e7800c80bf02d400682fd00be19b42ee9825128e104a02fc00d03da02d42ee80030419003602f80b5073e00340f695f104a6093c00593f112aa054c101820d006a01c42ea894b02ae00d41b289eb01c2231c0ec89a0801b0e7c0f680b500be094c127800b00190d466cd97a682a70f2c101400d8406103402383512b8e25549f8841b2eb657c40068f0f0fda01c41e3804512620c3c0a943cb839206d49f8895528be06949d2820d0e6e09dc4f4439f83da18640d8839e83db02d42ed81ed04190e3e5db8364859b491c15291f283db02d42ed81ed040e579c5cf41ed816a176c30b805f049e002c10384131afe16c41e588948313152c2a68d84816f2dbc6a140b5816a5e040f640b5816a06240f685d10bae02dc02f8253049e181c1ef800b0c3257c4bad89a5083617d45ff93f112aa571c00680710a4a422c7b791d30556567c43f8037126502d60c481ed0bae02dc40e8e692be202d455441ed816e571c4aa93f10312017c129824f065e181c00589f10c2e17343298651142251a42be8ba3190617b40f695e70246274407b842683db194432981ed103a17b46b48c37129228241684189859a02dc02f848b071e094c127800b082a00d4a2d95f10df2608408e815706ca52340c442cd816e017c1c78253049e002c0d2811d082a57c416644279cc2) (ReplayFast.packedGroup 6 0x64027895527e22bdc0d3801b10562bf42b08ae7012a2be431084ed0c1e174457d868905ba4994265860c8ba3300c26597e080372bb40d3801b2b1a2bea00dc95527e2069c4158ae7058a2bf4572801b15e6006451784f10d120b74baf925d15d6132ca9044ed809e0b1457294590992300c57d8af72a422bf41b58bf915d5006e313801b0e6a175200dc2c509da2bb4086941115de550c57a85d115f62b9400d8afc8ba30b14c188af7097e5f82276c019145e012c56884ed15f60c04b358af689db0b1400c8a2f00962b44572810d09da2be4a528aeb03320b9c57b81a70fe21d8457e840b15ea157c34486f50a421372276c019145e012c56885bb15ee1d545728019145e59ac57e82d705ea0bec3448ae715d61a9c3d98656858b00645178af115ee17443008af9058a2bb40258ad109da2bec279864715e659ac16b82fb073e2baa323c60115f22bc42e882c515da0064517804b15a213b457d85bb15fa1a1c3648849105a183c32444ed858a2bb45788af7060259ac1d88af309da2bf457c86211f510b1657e8af115ee0b14b35804f15e60c3c573864715ee1a1c2778395003228bc57582e12ae10b1657e8af1058a0c0417d8afb06860dacb9186a1251d0b1616b8af915ee2b44a2e8af7003228bc3ae876515f62bac34385bd033251f41628aef09de1264579439f873e195a323d78115f5174657b8647003217421b6c6b106d907b63b08561168607b432e46478e722be2313caf90c031ce457b45fba0de1f5c3c187f52d3a03122ead45d15ed17462408a2e8b8756c457b45b79806013a2d4cc39082909fe7e68dab04fe0a422d1d7730f1d167e12c8da1043e0d922c9c9e3117516363a98718890f121cc188b828aff0064048457b8a6a123c4ba855f0e7a5b022bbc5db0bb214fe39c81a18342325482a426b84d61bb2291c0272c45126e0dd871b046608c446786ee88f73b1c71781e88867259484844278e6a378a154c35f04bd0a8e3008230838714cc2938b3883474d0ca0786ea830310f49584103920a307a072c4332381037e25d83b681a75afc60040ad8e1e1c448f740a9a3ce1c348f440899e7235847c1407789b616b433a86bc80b70de41ba81c32b86349200cc915003100760a584928033000400c81a30039013618980e4803b03d407780cf0d221f24b0e8b2480032454a89849b0b1a068c15182a90032068c0288001003a33dc2f3934d019e022407e864701c6037c0568da70aee11c429f8102803b014400c81a32e1e52a41808abb1af21cac069871d0d3a2e5c05480ad01c6369c77d97951d7a0074a3898210e66377a00ed05508e222346534001855200640d18051081a16940008e3b2776007417f93d9276a4ea49db87f9100e2a0ca4e89b11b4e1514071847b0956148c4848bb8803b000420682a90032033c0268089003a03f2026c1a31992527438e826301c63652000c2a9081a0f7c0288003046e00640d180bb03d65c3ca5483010402033c069964515063324a4e88ad04c64cac268801d01c61aa402d87350d3a4da416d804d0002109c1a8400180ee085c00084450eea47648ba92db03011446279899685530aa424dc0cf00323ac2154c1a30546164c2bd82370032068c02880bb019e034c9e18a830106022405683b300065e242bf82a905e20bfc9ec849b01fa26bcb6c854508e2038c85e8787258614447dc42a98b26033c04480190766014400180830346034c05488c727860aa412b8ceb10990aa62bd81a300a2164c067808900320eccbc4800301a602b40418a832c3a0934071859f109a0aa451187868b3f2a0c0d193c32dd64d344d78e12855302b41d997890551164e20a858d8032579a2bdc01903460144b8794a9019e034c9e18a83015a15ec1d98003040e197c2b48a268af735fc209457981c61f120adc15b1829154636e8d3111d51536429891d06e1150e7e688808a3f35e434e4519aa0e2202288c02900021dec3bb87e50f320eb42bd8c1a89af14fc2d1820489370064442447b893615da154c32f00a2179c18196d906ca11ec3d189cb0551125616086831d8511764fe820c884b5b446158be8860f346c67482e11ab50b6e2c693d2856f0b9416d8bea814f00ec183401981ee029c08581a3019e0de4334805108ba5bac00c87f9293a24c200cc2b70032105215bc0a70216068c08e849501e2033c26b8089046e117400c84a315061c7415b842489af029c0858379019e068c07c89c288bb5c3c053404da10a3dac0269110863f0c7c07240a7814e05a406781a32c8a512c48a86691bf10d0e20583428397072c63f40b5816a2d6a22dd7952bae5e221ddcc772331029e0539726875f0ebc66b433f82de1172053c0510032029c0aec0030c41029e0678019094601440538237011203c40ae837505f60bfc54184eb126a1fe415b83092f1210920aec0cf014e0224041823700320cfc1818a8308b633241dd815d11ce1b6437085d10bf621321ddccc9269a0f7c078801909460144286944309d624d420a88d10dbe0eea22dc11910360c0c07880190946068c028845b084a150cb2589af269a11c404c445b8d7e006425181a300a25e241e086df172e116cb2586b72f29116e7418e9b1bde0ff422d44258a1a2374212449580325e2219fc0f1019e029c1268089046e006425181eb06020cfc541849507be)) (q (ReplayFast.packedGroup 6 0x355c2558a3b0a8a058c54440d7814e1944068865301260144005808b020a17b42ed85cf00ee012409986630cca015c10080d70b9e0144005895d0bb60ed497184ab0aee25dc98240d790ba2a240b180b785f60e3a024c09300ae080405386510ca60344028800b0116041433280770b9e176c44189912c1202dc06b895d0d723b2c0c180f90091035e2a08cb102c2095205bc6510ca6034404980510016022c08286630cca01dc2ed80b6814f194432980d101260144005808b020a198c2f686650c2e01dc02b82010b9e176c1278a951106264439c9609014e090c05bc3b50805029e35c818504f23c1c4a8408b80ee024c05b85cf0bb2034432980a7122101de0498057040202dc2e785d90bb60344329865100a2002c04580d70cca60242be89c7129a247c2fb870500ee137c4c88867024e054404a40d79d7a024c2ed939f0ca60344028800b0126173c06b857d0e0a13842fa85f7138e25340458651016e176c09b87391d96128c0f5800b172e611c07d85411e0e108c1b4960906e21bccbc980da81f705640a680fa81af022c32880510016024c2e780d100ae08042ed86530ae217b4b1385530d66136c4ae811503be07b4aff8cb11511022ec19865100a2002c04985cf01a2015c05b85d90bb6194c06b86650afa271c4a685f70e0a01dc26f89912c1204dc04583b12f2a0fa4445864715690fa65908dd3180d022e247847b26e2222c0ee84e301160fa498244e38a2e03dc06e41dd94ae077428b447b80e23c3a09bc6510ca617644e040d78ca2024c06885d90bb6194c06b89c10769035e04985db0762035c30f85f70f8d035e028800b01a2185c6bd40578126176c06886530ca2014400580570c2e04143328663026e0ed46bd80d6876b4e7c26740d7812601443288137016e173c1da98330bb6582410180d708070ec42bb8d3e876b194404980b70b9e176c20141378ca2024c05b85cf0bb60ed409b84038806080a09bc0930b9e194409b80b701ae080a201c6f12ab611ea1dac0570c2e194432980d10126014400581050cca35ea09bc0930b9e194402b80d10ca6014400581050cca014400587390486257435c8ecb02f204dc49242438a8203dc29e40578e7202dc04985cf0bb20344553851300ae029eb1386bc80af01440498e65016e17642ed805713225824a52939f2f2a46cc8c0908b234e3dbc48b80a680af0344028800b01262a9c2898cf50bf2176c02b8202826704cc6fe8f2a816f02dc028800b0ca2024c2e785db01a22a9c30f96270a2617dc2fc86bb19421ce42ed80512c12090a15cc2cb0405090e35d85d90bb601448e5886d0a7e050444540b78486024c2e786530ca201440058617016d090e17a809385720144121805d0812003404985d701a22a9c2899627131201d475e424380a20ae4006804e81270ae4028800d009e090c02882b9001a0174719809306d5090e1da807505720ed42048ebd076a516c20185f900a20ae400683b5009e194c06887050b9a175c2b886bd05864d643c584090bee60cc2718a2b1102128c1218e3301ee3412271c00d06e2050499644db99ea138a201c05105720fd6006861e876b0ae4028800d0c010e76ab28d8305d6092a15cc0d10ca61944028800b073a185c15c873d076a16944a6895d0cca4fe409943b581a20e7430b82b9273e19441da84db0ca651121dac3b501a20e7430b82b9046e4e7c32880510e721b0c1fa82510806119cc1a95ff0a1e1c0c4239195231e110c8cd4403ac124f048d39195211645448de8d731a420cdc1a4857287eb4e7c1ce80d10c2e0ae41fa865108051b0e32884db84a60fd4201c46d08ce01a42878e4887eb219c6b78e48876b4e7cbc9439d8c3e03443298705302a1b6402742b98ca6014400585130c2a25642f240d18572175c068837906ea0c0c1ba83791a490ae6068865302fe4da474d83b507390346329817f26d23a6c0c6818f0bb6176406894c71d2225c42018a191586347c73f40d18b9e176c0f581b50ca201440058237129a0ae4702803901a24e7c74184db1ca5034674d83fd1bf6034474142b980a2002c2e7894d046e176c0f5865302fe4da40c786512c1211b40688e9b1d060fd474181b51be20ae472044db8b22148a201c86d2d7a2c821dacdf108063a420efc5a5110628540ef40d18b4a0ed41d880051df60f6cb5e818b031a1d2c3f640579c9e194c32885a501a2151c378884b0402015c26d890b05a11ade00c86468d53162c2e8469f87fa17c228ec51d0bcd1a462c78027055607e40e24685af5e5be44a189c48d07002c21f43f387fa35f2167c24d04ed07f62c281fd27060fcc167467f8076148a33ac0191ce119b600c800c8cd73704b44465580322172323c15f0236046468c46279afe0832306c60d06aa0d3c5be460d95aa0d2456c460180ba013a2eace572631174e006825e811b02341db45d1807207bc291451da856021a19cc377067239fa250c4e909ca1cd439e851d09410f861f080791695170e71b820689db0da450083628817083402742dda736566ca9b42098412174c3ec42c581324dbcb04427580a201aa00dcafd003228bc3008af900361884240860f1f81006e57b82c515fa006c08d8ae501e200642e18561012a1884c1084cb05ba1a2457d875d09aa0bfc13a840b06d61d1a16ec4cb09922b1a00dc2c515ca) (q (ReplayFast.packedGroup 6 0x196c185945d00d222a42cc950700d618bc9b7938714220144b6383750d6e54d413f8ce501a20264125406b8ec6196c028800b0c5e4e1c4a0806b2b16339411781b30986057c2a1406b806a130ca294069864a1d8c32d805100160d041b3894100a22844035876328ba0c9432d863126de53540d28375081a0114071961d00d2052c05cc545040901a69b7938700a21df40c980b900d23fb21b3c763064a4dbc45494d51c6606941ba831527364fe4206877d0b510d06a5283250ec6196c3188f090bc90c961928051292600349cf8e331e125294328834129aa524c1ac8051001a5e246df8b7e868338cca52830b1e920ce639c83378c6618bc02883f52c11092e125888b066e400a03fc07f066f006c03d8a3c866718345d48b8d068e2b8a0edd0990afa076c14a43238bf2093c191891a864b0124830432189ce13942d683d8858b10147b84289a17a081c5b1427983f2148a06ac0d5009d098e14e917684b7006402e4245ad0e4ba20fed1ed201a46ec84a8f79192207f2056cec7144902a63e080ad0151090e22783a0845b0f7c22d42218062055404280da8413323464b8337198507b6227918e83bb33649e3943704c6082a0c7cd690c6a504a0c3c9cd09b1056602d8031130d048e00c809480b7006402d8187024639cc741885d02b1061e09181611c85048e02d8e451d06048c4738e41005e3aa473d8e9d096e585c3cd844f086e209c7528e89035a3a2c3878e7e80b74cb40bf873b26d2016c3a081870986132407b851b122a1d240c78a050fda2aa41e7405b836a07240ee820703ba048c02d41dd8e921cec0c6c0490cb5056674484391d49048e0da815903ba048c7208ea31cfa37c40c68e9b0d7e101c40988250509048e0ee815906f20dd416b95d9024507760ee86df2b8d07760ac95c7031b0de49a281b503921d141ba8dc282b306d40e482030b8607740f5818d0e7605fc3a283750dbe262c0f68e9b09ce19d43e2855f0d4203dc19c96e502b107d6996805c83db0dd4b0741dd83d608dc0ee81df03da0564116823703ba077c74181eb03da3a6c0ac83fd07c606343a284c509ce37fc00c80f719f907b60ee87451c7a3a6c2e186df1316147c9fc857683bf13341d841dda8b207ac11b83df036a3a0c720850d0b223a6c25884a70ba2381c2bc8e0e82b3128c266850c82a35234a718726826f423c803824923cd04ce1478c8505c2327a08ac01900163a1a082c245020a0452093c05506c5045664f8be90666324a082c50906820d3464340fb803207d2079c03321b9034652c8475182501de2938bcc80cf01dc5bf4055825a0ddc0cd8019001603bc07a80f701a20c0417c81190dde233c4d780fb00ce31e402a810501e65b6c151954b0ae242f45cb832902be058cbf08115024e55d2079c10501a204641bb80f50032002c0cd80ef025a03ec63c830105f21bbc46789af06ba088407983290e7a1cfcbd585b30aa103ce11b811900aa0be418080f70032002c35f93451d5a42f4079812788261c92082c0d102321bbc07d806701ea03bc46782ff025a0ddc00c800b0dbe04141ae8221024e058409980490e5e318c12d4133804a097a093c37701a2046437780f501de233c07d810506ba08dc36f80190016066c0968c7900aa02c407b97e1281e26a44c9849d024e1cbc4d68aa907625e4c2df8350824f5f8437086df06020be41bb89af00320ca406a8b970c82175cbee82c509562ee2082c06704de0a8c06a40fb8336034418082f906ee04b407a80ef02321bbc46789af0032002c05882ff01ee035c1ae815f02c65f8407d89330082015424f849d020a2e5c54d8d870e7a1ccc2ff89b51f9a045436f8126822b42f45b3410581ae0d740af812d001615c44e88105217a04545b3875b0c3609fa082c6fd02c6127c0af835d06ee002c06a86410512175c7e683b12f26077207dc0d105f2035c0b197e101ea03bc08c86ef119e0c0400c82ff06ba057c0cd8377025a26bc00580b101ee003c034948d020a365407d86df0dc2098c09389d10bda190414485d71f9a0ec422d81dc824f002c5cb8a9b0e5e26b4999845881f7002c07d875b022a2e5c54d8d870e7a26d4bd641158ae24fdc3714105a1d62a4c4e840fba17a3c3c73683b12f6a5caa068c10503360ddc09680f501b6034407b8019001625549a093c701ae127c1ad835d02be013c1b3811513ba03ec66c8dbb1629045637493fd27ee2c52082c19b06ee04b407a80db01ee019c112821f1056013c07d96ab0dd208245a9865e81f727f402740db8032002c4a540d1a682034206bc12d1bca0c92068c16301ee03d4077819b0032002c06b80b10bd61c6c0688b8b26765172068c1631bca01bc06840d782c6276406b80d11bc9035e6e58b8a81a34e6c9a28295064219dcacc8eca816f119c1378468814f3e3c1528f7a812717dc30e408b873223a203bc07707be2e1c0458b8107562e345c0852d012614dc5c280a707621a8405b95c5258902de2428486814f029c1d892d2814f2e04bc096d08127564c35096d12635022e03b959507be15743b085e70b82477a03bc077051e13cc07b8b8080ef372c5c34057adb22ba2024c7390126176c9cf80490ca2024c2ed85cf00ee022c099805101ae582420f80a70ca6034400581050cc617b4332805704025e4c06d83b5269628ec05b8a8881b7) (ReplayFast.packedGroup 6 0x73e29d81ce808314dc29d83211a3a1d7402a8527021201042a143218a6e0bbe08680190016066c2a180ef01ea053402080b108560c842b59844857f043427284e90d6643aa0e7d7811a3905d6001825e8193066c9e340c5a54a42f2029c0532f023152029c0530e723152029cc590ae631142b78c570ae6311400c8a650cae1f5441687d70f061f4c3dd856d17aa06641cf83df18b21204064807d0c260bbc39680c50c9234dc0ba809f017a2dcc02987750f42073c15f8c3b061e31522b6cc5b18ae183c00c8a6509020e7c00691d089070d2426e439f98b2312c1cf84f118a6315400c8a650ae631140cc873918ae16ec241966b05ae195c2b68c330fa61cb44228bdf18b515ce9ec8c54873f0e7c62a42ef803229941778bd4873f0e7c39c8c56873f312c1cf8c45296a190c2f38e1518b10e7e00c8a651896120c62c839f0adf0b9c619406b94f232fc64b883f195d016e02d806a8ac3016c3d6455f80b61a12250c05b0941068e02d81a28abb016c65d401d80b6007218fc05b063d155602d899c809b016c026455380b6227222ec05b08b9123602d848c858f016c163455180b62cd22a5c05b0d5d150e02d8d1286f7016c1bd453d80b63402185c05b061510ae02d842a8a4f016c439452580b6366228dc05b1c59144e02d8bd68a1f016c3ec450d80b634c2285c05b0fb5142602d89b68a0b016c4a1450380b626ba275c05b11ed139e02d87ea89c7016c3be44e180b61c1226fc05b0dd5136e02d869489b3016c32f44bb80b61fea25bc05b0c29127e02d85248927016c275448f80b6124a0c9c05b0325121eaa1848f2d9511ee0069370873748ac91890a91f0e0ad4917433180b609b43b9423580b61eb411a42ed97e62d845af8b5b16ba0cc4a9540d5800e5812011d40d0046574c0938ab700460414a0693e305f21afc59891792332468484191970b1e12a43338693107a1e7c3488f68804711ec17c86e9281a0a2c17c80190016008c4b0804e804711ec2438127156e01541a1940d05f21ac415886bf0e02277c06a93f103d63eb424e8b31233e45e4841802305da0e6cbc1447ba81a0a2c0938d4b05f2006400584b70b4e127c2be85fd08f512de17c840a893f016c2d389530a49127646194e0890f50341458d4b0032002c24385ab0be615f2243c2f9090e4ff4325875b0c41121ea06828b024e352c17c80190016169c2be89c708f74fc4a7041279e12049c1b540a38332189405185fb0cad11c67fe8453231d035602d80d488d317e41fac01907e9116e23880512c1108be02d8233045e27ec05784ea88b3001c00b81b688a3080c0ea820d0092529431a801917f62554a349497043624cca518d9c889f016c0cd88c8886f069c49241b7836e25ba211d45700924e1a202c0f50a05100e02886170eb6012400586e287e718cc0c643eb854e3d9a0f3c82b03cd0fa60068e6487c7016c001868484772bfc61742398cb22aa20dac05b0db61b544e741af9d8e4dd4a1b40b7aab6269c05b41a98c66556c735412980b604a20a1c52b0dea04940cb87d70fa21e343e6883902861414220858c82772afc11d8239027606a20bfc02703de101c6b8405b9c82016c50c8df107c63a6c7228e7b00b6387c0da873b02fe1d141f484a30986132426693f91d2e157c75486670b1e0a940d788710ba10fa6af383e380b63a0c70f84471d210f6600c8a868227169c08940c1a01603048e843cf899a1a821e2c01914810ebe67d87a883ef07dc2c043ab8b7a2ed21d4c04925d10e265238475175504ee228813a849b01242f080032f69059625d83b7000e002428540d187120144068409780c605941268096812302446d0809487430064afe439989523d621bcce4511e508fe02d8646805300a41f9407180b601c2009c013047d0dde00c855483e739e40f9437580b616721b7c03f18f90d9e00c89928683094c3354325875221320f3c1e70ad606e43dc81e080b30fac02c4169846e161a087c169021d0c2e0dd8c7880030004a51423f800a08fa125cbfb11ad08c602d8d18839b15bc0e641f38ed6288a0e5c48108ea353a0d9c5352fa906360c6865c831314d42ac41738dea1372094c7ad0461023e0b4819b025101a61928659011e05ac5088e331e1201a4a6a8359031206cc0b98375034a04343348051294505ce71994d50ec652945088f0900d2023c1ac8189036609340b9832527b2014466b81cb0c46196a0e5ccc50a96072a0b9c63502e607ca0e5cc8f051e1d3c3b7836f0dee1cc43d78b8714fe2fd40e5884e83130a3c2da82d7294a1d8c1ba80510d021a6c44289c10da6188c31a86330e7206243b78cd70e9e1b2c42087ab2b7e30b45bd8c7514e25fbc64541b3811e05aca6a835900d20c94a5287631c660144005865b270e22a4318862f06161ce44908791002e0a444df83af12122e1a047c08f00d20c943b180510e7206cc32d936f0c5e164c38b8a7e83670c94470408f80d206942b08be280d708bc1198a0f0f5901a619287630cb601440058341124218bc31897a926de4e1c50894d5034a0dd403488850ce61a8c035840d0b520114002800f002203dc0d98359078a023c95f8fec836703dc1b494a30f2101ae5088069099a2212034c76328ba38cca52832511523c24a6a80690b32541c03581b306b254d20d9ce3329aa3c24a5283250ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x124010939f18b90086088802100a22f02010c5db02aa17640888577021a4dc40a3804900a200840b08071046e053a088c05101ee04420aac5db009205549b88b2a82ab176c024939f07d900862ed93710041053e0288159193a01440ac814902be002c28980f7164204640778115075a095c9b184a080430084043414780921cdc3198a28822f47448458237048e22ec11f9194819b075434540218bb605541d8811700421764bff804900d2051c12c8fcd019a51320a3c0690bb6055408b80210bb25ffc024814f2aea22644298577028e2fba0a7c16900d217642ed97ff02aa045c066814f230905a603485db02aa0ec408b80210bb25ffc024944d17de0124010825f0bb605541d885d92ffe051c2bb83ec82ab00842ec85db2ffe01240aa939f289905560aa8117004217642ed804900a2002c03480f717de03340ec859f1261055608b80210bb2176cbff804900a2002c11b889910a63f3403480f702d22fbc1b083a503b208aa08bc0210bb6012408b9575273e391a08bc5db022e0ec4bc9414f8bb2176cbff895527e2008402485cf0aee59ac2758b2104be0964228814727c207a20a3d37510324dea08bc0210bb601242e780510016051c49881170de2606c19e8421273e3fb208bc11700a2002c0a3893101ee01a401085d90bb6012445487390b3e22da08bc0510016051c49885db004201242e7814f273e045a0a7c05100161bc4c0d85890679051e07b80690bb2176cbff802100920144005800f03aa07640218047086e051c8c2860503be0c1c26484e5111e5b9412f83c7079a053c1a9414780a2002c2ec85db2ffe003c21b81d900d2230208bc1472352114c1f3402180420144088d4a3009201942ed939f1099008601885d90bb65ffc02485cf00a2002c0af81550292139c08b80210a9202144cc825701c6276c088821d0159045e0aa8161193a00c42ec85db2ffe0124028800b0a26252c0b08065273e05b2010c14902aa00c4028800b004209ac4ed8117085509ae425826b1d8d00860aa814909ce01440059533004218d426c4021806254cc0f496131122008215cc2c3057107966c78dd705ce0bf20cec19d03c9144e07b81a084c3014400589208137098404d89288a13423c153918689ef0464027449182321a2a243c8d92a09120e7e6815f17e511ee4b1815f2ae9113e0cd856109350e9e22791d1074e479a227c44f234e11248d5444f888a322216fc897089d0ade07a844e8383070416f8023056e2d8416c8b5c88ab0524096854c8787055c00e42df97ba2d6c0e082df00462f621a9d26121620a948fe42ef9aae11fc55741819ae62cec2988d5682db060417740598092234c122875b00a2002c36f8455046e11ec006825104a64ba40b693f50c9e1a5c33883c32f125c0c02c93eb02d6151469488ee80b318c4028800b06a6016222ac24508771d6c36b84e10c3d0fee253919687df211c3e188ec848b01241224353908e0d4c47643218f6a17a449d85df064215f20f7c02703de42b21edc01914710eb627580f501610e6e2bd873507350e7e02495f087371ccc243438387f6160c1d643218bea127a183c4c30761039e3ae80e6830312440c092d085df175496642bf8e1612cc0d6420987be2264730918b1ece4204a26858b081249cc01d917c839f0f6c23084ba8397172c10440cb81ee506a020c62d0081032678680ea80d70664be240419bba01ac00c80410e72017c12f40738032002c467821b019101ae00c80410e72017c0cd806b00e218b40399521281e04147fe919f08aa466a039c0f501de01ac2a180410e720064316800b016201c402f807313b234aa039d45b27b20414045406b8c5a03d407b83b70032066c02087390306042c08c804f27da11740e7800b01ea1c6c084818b01ee017c0e58de50f86425c0828cd9019601cc0b08d4700d5032e08c93ed0216066c02080190e72017c0e7818b0212002c07a871b0b6e013c0f5818308ba072c6f287c3020a0434065882904821fa445f839a83970dd403782250395073e07b84f6839704141f7406b9986325c035834d17c105ce85e82ec822b066c08a814909c5010602094b881931c6c0c940418a7614dc0e780c92f020afc0e5804106fa14dc29d85210032002cb6c81732f96042c33c854305de03bc07a88cf016213bc3ab8c4d1a922a646af890f08ea5c4a0b9c37d2db22fbc17784ef1aca2a646528d5f03320d240b942ef851e35ac5508d77069206643a98383296e226a15fc04106fa14dc29d8521003235746a98a971aaa066437a82bf1ab60bbc18396d90906328a177cd5d06fa5f2c33c96d9103e328a15fc0410a76006454b81991aba015426a8d0919d256ec65141cb819201041be853b0032002c07780f502c2058c1d881cb0232150c05897812db21a84969905f253610ec42389d925f9072e020837d0a764d04bc096d90d422fbc92e40c98a76066c0a683b1019214ec1d897948193144cbc4404180824f6429d819b02c205341d881cb01924d0415f8dcb2f2a2fbc8c242bf8de2142404385e907d9072e29b81cb05de0afa0e5c0ef01ea006400581190a8602c429d83b100824f646e587392f2a1a844dd8a8f03964c1a020d3d900810afe0cd80190016046407780f5029a150c05884e307ad073e17782be808314dc02081cf021a13a475e86b33089) (ReplayFast.packedGroup 6 0x469c25891812116062c8e99793047907460f58213171d062e024832081c7422c8e584bf03ae474c071945b0092366c00c81dd23020aac36281df2f260d446ad81d1046e062a0e8d1d32302422c15583511162074444541dfa3a6422c8c082ab0016516c8d3802f1b36472c1ef800d047a0f541a89847171e198444585a7127d0776024945b00ba366c8d3908b0b923dbcbc982bb2229038e0eb91d3097e038c84591cb23a2516c8d3802f1ede596c3f2879f10424654b0e8c5c83af0774a2c81d7234d077633884bf0d3201241b041d79a2e0c920e7c5950b2e121a0d7c1af1edd00a63f2877b0051071634091a72396366c1c186c119a906d62d2842a835f5e54af691b283170164310417b894643ac25540ad82165432052c01900160284753401d82f6012432198210236046400c8077122601a4052830105ea062c0d780f701ea5b64350801d2342211caaf8367281d007607780f501ee0bd400c800b02360464b0e814b003a081c27388cf016202b41eb832303f906be4768a9d0356145c5b2882f06ca38a44fa41ab8062152a0c5c049030502960bd804900ee02940c1d39f2f110296c108077175e05ec03480a50f02365402498210236046403b90bd2e663ae40c183a9281a0eb48a141838f0201a448980190d42144c54e80f911da060c5558da30356145a0c1c54b16c902960bd80690092608408d8077048a0c0c5d790bd0582029419797bf064e211c1f78251281d02960bd8069048a0c0c024807730422ebc85e82c12e66205c6cf80190016046c08c8337030613a45a483d31b2a02944ca85b119b21a2c0e785151c522c8a0c1c01900160684378843f08b505ee03b8621273e000a0a0c5e3060210aa03bc1410032017400683e90016017c03a8793009260cc457817b0306375485e80770dc9060e00c805f0092104a0bdc01900be01242098019001601741f4800d00ea589caf38469006a554c07888bd049606ba0a0c019001a05040fa407d80f601f400d416f8c921e1406141078d9e2cca074c7350e7a1d0caaf84da8127024c554409b843620d2021c0e900864d9c2d38d8d021a07ac04d8f67210246148c680270b1e07143ce87790fc6202cb2d917b020e0f7c20495ed22f9041eaeb83b1060e10ac8be84a323061afc1f884f8813708240eb93670b4e36340c1817b0216117401081eb020e04340c5842b0db61b54198809b036a09ac705816e83af07749b385a71b1a060c0bd810b08ba062c0eb86730ae2008408380430372077c39b826d277a27ac0ff842b01360a520ffc01908623a3411241df83ba4d9c2d38d8d030605ec085845d0316075c3378021003206e422c849f0bbe0fe421841dda6ce169c6c6818302f6042c22e81dd03be062c784810713be06dca4b840483bf4d9c2d38d8d030605ec085845d0316075c2b880210c3107762d38d8d004200640ee800d0bbd07762d38d8d00324d9c0ee8431085507769b385a71b1a060c0bd810b08ba010c0c5837504ee077411b802103d65bec1ef81fe81d34d9c074826903be09949b38d93030605ec085845d020e0084021818b0b4e06e42ef81d70662026c2b8829587463a342a941df84ca4d9c6c9818302f6042c22e810d004207ac2d382950bbe0cc40da81df0c1205be0b782b4852b03a49b3826884cb03a49b38269041309946c985dd07be4d9c00c802103d6062c14a84a3099a271410486ed067d0a562ee86a084cb364c0749367030605ec085845d020e0064021818b037210c40eb82cf1d1a2c9c112c019001a0d941ba825681d34d9c6c9818302f6042c22e8107003207ac021818b0b4e06e414a80e905220d14195826508560f7c1128237043200340ee81ff9ece42048be81ff0cfd0996b7782651249089600c81eb07be249411281dd1ece42048c6917d0b1e00ec2918095003d0d1608581070522062c0bd818308ba00840f594cf00aa0d14215820906ee057c6f2432b9b2600849b385a706560f842ef8f090216062c0bd80e927360ec414688ff14150f860858107031605ec074939b021a00640f585dd26561554104828d010646147fd83e105690cae0858107052a19ec148818302f6117400c802103160864a4b832b08ce587421844678216062c0bd80e913be177a15acf67210246148bd82b5230510c60f5800d0411029e0538f42859f4ef41c68737059d106628d86a081370cc434b809b04ed0e6e29a839a87bb15a421543cb896e10aa1dec47f08fa2b3a049c00d01265be423342d5889210c48e2407780ee2f12131c29105aa0a520e1cbcd0a5a2ee20d5c1ab0a520f2a0d5c1c31ad9037e155826281071ce402f845100a251c40d587350e6e104c20a83bd2be2186420c85690aea1884067949d0066020c1ee80df1305114602484378032017a215c5e50042177a1ffc6f104050f9e2b0897e8437008402780490c6a0144034895526d651a4a4b85a71b1a086c08e819b2946013c2d38d8d023a066c6ce43ad875a0124bf843cd82fa281a1d6c63525d10d8636d86d50a490c8620d832086a714cc3b8874c867b078c2818e2507fd0b0e038837084d7077c373425d80421962123c27d157908ce9ad91ae8457131c1d88c0f001a589a10ec41b181d07660708ef682db003412e4169951a07320aac021040d053e35883fe828f1dfc119411186ca31041b540218bb6)) (q (ReplayFast.packedGroup 6 0x8120fec1f52f262dfa04dc09b010d033e01a81f7019e07f428e80490bc61ab40ff83212b3107fe0fe8035019e07dc0248e0d2f2a084c40e8bae83fb0764067820303ee0c842d38035000a186420d95ad03fa212c0f48b972f2a37840fa8c7b004d07f60ec97c306421ac4acc801903b207ee27a8026819f00d4bc4848b041a07dc0188027019e0e245238baf09025f9c5d841f78cda07ba0efc25903be0d920fac26901be37ac84a41ef8062078601a8c5c83bf34f418c86c70325077600c85d283b3008410641d18ae2318a0e7c29f1fa506ee39e89850a7a0b420cfc75f11ea394432583170a7905ae0dd816b01c201a49d28119023603f45cb85610dde15c446781cf093505ae3e581d080c700640b58063006254543e580e105e25eec24d416b80c6067c0b594a2833f018c01893eb037607440a487cb033e038442f81930162075e554802683a34f84b16886b121a51120e7c6190f210716b9b837a837b006417c81e1037a18a4a0e41bdaf0242f47188026835f17342be418fa69e30f4952417f89ea2644b04417797f603e449880f107cd05c63a984631135045e284919a802b1bdc655801481c7109460c40bb9af21a6a04cd29f2176092481840379c6a1a0a014c0292cb500be5bf8ba1172205c45cc402b98ba012468a4027a396009c8e7802f00561afc36083cf23a500ae017803728b647343038027102e038c84591cf0b0a3a3ca2c91d300564dc41ef8099022e00ac017803728b2009c84585bf0176094c04bc019047d00ae0178037012e45bca2c91d328b647343038035004e205c071908b239e1614747802b082e0262015d08b200600ac017803728b2474c0138817239e07ec4089603230216fc11b888b0bf20c4c11740998f361e64413876d0aca158c2e287090e0e073a04bc02f004e038c84591cf013216141528176806f009c071908b239e16148e5809723a61b0401b916f042e05deae4883d0f3e045eb148f6e806f3dbc8e58027239e025c8e986c101c6474401780370992473426191c90cce182c41b876d107a1e7c84580bb080e4e149c181f7232a1e5c0ec9114806f422c0138097017606f48e591cf23a61b040178035102e1614b168019022e3dbc20383f702fe148c8d99115006e124447140bba396473c8e986c123021ba44434097a8b200be013881701c6422c8d397891b8e08dc01788630f2e22ec2359194805f00bc00e80e32116469c0139789102e371c11b840a805f038c8d3908b004e5e2440b85f1180a1f943cf802f239e025c8c081fb0175025e8458027239e205cbc491a701c630143ef876d005e371c11b8097031e44542f887e50ef6472c7b784151c4646cc0d791d3042e21a40708ec30c8605da0d7c4cb2cde1a841f183ad0a8d063e8d3802f0b0a166c4098557038a1afc32189c523a5025e0139789234e038c8458dc710c61e5c45d91950062025a071cb451b36472c8d384a7239212c4b3791cc813351648e94027a396038c8e48027094e12940e891a6804f422c01391cd013246040c791cb03ba469c7b783fd10b5063e15580bb853a474caf9916e8133009c8e680990176132c36f82f3085502ee04c81dd2f26469c0d78f6f2116085c2df82bb222a080416081d9031e084a04cc1dd035e009c8e680e3081a02645cf81df279a132c10b4099a34e422cbc98c050fca1e7c2c88f6f222a026401c81ef10aa02ec0eb41df973e16bc39093cd165a117c20c821683bb009c0e8d45b239906be7b78027239a422c8e581d103d61a7c0d741d1804e473407191c92396074426483b1081246cc75e837283a3009c8e681d1232a058c07191c90282474c3338f6f2116472c8d397930d3e2594bcf8099046e16bc1b593d910f200640ebc05d022d07468458027239a05048e9858f01c647243338f6f03a21a4c43291d128b61afc12641d1a39620ec3f1965b035f516c8d3414189965ff2013c141035e422c01391a701c64724bc98c050fba1fdc36f91cb007a45bcb1a91b30b4a10ac2908077074d06be0a0908b004e469c01791811ede5e4c734885b180a371c14e82a705761f948b79195222a1dec0de80e10ce64d14ae985ef059606bc18b96332f1a1b6c1634141a116038c8e491cb23a6199c0a0918103ba3dba0a0c0e3004e148426791d3234e422c8e58f6f2f26596c3f08827028245bc10b82bf194601dc8e84141a116474c07191c92396009c8d38f6f2cb61f844138e5f232a148426780e12c3a3922013c52101c6472484591cb03a20124a2c91d30cce3dbc01381dd2302075c88a8099007205048d983f10b8e08420a0c5a5081205020eec58f05561b14ae7869083af01dc2e441d1806a07443d891d283a3422c8e8858b01c647248e586810cce1c2c7b78267230207443ce883b270a0e643059195042e1afc0eb911503de006408b41d781c200d42d3820105820764a12892328d2078a0e8c0e32392422c8e8870b1ede099c8c0866723961f9c3fe939f07be10248d9803b2c6a134c108916f09120efc88a80e1050613fc28084571d86003c18291bc81c707440718075074d074607191cd2116472c02481d11316474c25981d7060e17247b791a70006026434f82170cfa2e5c2ae82f713cd075e03a825a83a301d48c080e3239a422c8e591a7096207441ef8e69047a1e048e941d1809207448e580e3239a) (q (ReplayFast.packedGroup 6 0x268c53b80988073007c03784f701de03d40cd805d029a058c2a188cf007201dc02a802309be0414a9a850307220bb203bc03901de03d403784f700ba150c46780f72bca007c0b18853029a01040cd86a101c6478c8d0888116421ffca118551136500e600c800b01de03d403784f700ba150c05888cf01ee579400f816310a60534020819b05fe0bc4442806901c6140c0ce909523de3de44d9911f07be162c01c852280bb007c03784f701de03dc07a80410336017417f82f1110a01dc4678493078617ac22a80a903fe54d40ad80ab17d101de03b848302cd01de26f835b00c62a3202ec01f00de13dc07780f701ea01040cd8019001601dc0c988cf01620174047848308f6113c185826f09be269c1b7856900aa12842f090bd10a1023e02e808f0032002c07780f500de13dc0cd804101ee01dc0c980b1119e007c3508b530dba125c28593bb00aa008c2a8844f2b3a42f41b182ec80bb03bc07a806f09ee066c02080f700ee064c467801f00ba1a845a9849700aa008c36f81470aa20d8ca72817280bb03d402080f700ee0edc02e408f808203dc00f808f06c601540b3c0e302b647a2047c0a9184901de0a5845502cd01760378cc1003e13dc07780f701ea01040cd9793182a355c241830b0819007e03b805d02c60074047861d00ee017403780ef01ea13dc0cd814b0326233c00f87930aa1007e07b807700ba01bc27680551402023c0af8163008200640058d89230e007c0ad40b58296057c0b1806f01ee066c3ca81690aa1023e07b807700ba058c2fb815f2bce3c3a03bc06f09ee03bc07a85f9089d017603b808f00ba2adc17880d705e201bc07b80690aba157c07187a301690176047807701de03dc07a80410032002c0b3849301620edc02e8c0b033a0124bc44167829a04b4082815b2335023e0cd838d00ee01bc0e080f722f2041402a8d2d01c6463203bc06f09ee0064161406f81de03dc07a80410032079418082f500ee023caf281670346098c03786a1076e01741b88b21143e2f8a0d1c16701de03d40f28119011e150c467819b0ac20a8c0fe406f811e516c07b81e506021a840b380ef01ea04640478543119e0534af2807705f60bd4037819b0346104418580d70482041407191a08347189c35083e52f7e3a520b3c08f01ea03bc0f28119003201040378543001602c40f9813b801a033622d8026811f079400e808f00ee01bc077825f0a92081a047c07703ca046407a819b003201c4a07808f02760334a57413b833601dc00c81e5023201c40b3812f0256503c17d830101ee01040d182112bce2b1409d8208842301dc0cd801903ca046403881a3281e0bec18080f700820904104c10503ff1a84071815b254107f603b81e502320bd407780f50336113c26f8571025a2e5c19440778032002c07780f503ca0f0c05888cf0296057c0b18119060201bc07b8041040e189c03b836f302e007435082591f9a22040ad80e3263507ce11c802683cb01bc10641338266339c16c82e719fd03a6077942701d24df2023c6f1021a03bc07a80190016011cc0d80b1056d033600c800b019901be0f997cb0bba03bc07b80f50336006400586a103ca0bec69d93bd27924fc406d816306b61cdc148845d12fe08a4037840f095a109a0f2d7cb01de03d40cd80190016079405881fd27e2036c22e8cd90c7e01bc3f641fd83e6046410081fc83cb03dc0f985dd0d420f7c01081eb008200640f28201004e228c6c7899f05fa42547bc911f06920a148d0877702c6057c3cc801d201a389c8f741e581ee1a840208019004e07944cf918c83fb03bc07a8019001602c416f41f7801602c40ce41f3804201040f7c01903f5078693189372309076e1808c02835300840d440a388e6028a0bcc18502f1004e0088012837306e40ed41df846e09fa0e8c0df0599043e35a810e839f0ef469c417982f20c7a0e3c5710ce60e920c0c1c701be073c7f340cf97964f645e58181019d06f6307852d033f342c89340cf8082033a0c0c7391795033e5e98ae100322f3c5d38f23149d01de0cd97cb09b1015ea2d80768013065c0cc8a32800f00c40f080f5046e07dc00480cf033e00d400180f90062001c024978903025f9c76f805683035e242a28181198238248ee8f73211e0acc8d5419f819e002401a81ef0806000a0ced333004d033e07c86a10012046c08c80f503ee00d40188007000a1b7c067800325d20ce401340cf86021b7c784801904be09642868d3d1c0208d428288a503be064c23281bc801307dc01880cf04b206740ec820d0406169c07c819f13c20024287851e80130674004801903b207dc0fa81f3072a07420f9c031019e07cc0cf41d192da009a0cfc009033a083410185a703ee00140f4940d085500260ce82030062033c004800718820a4414b81d303a1067601880cf04b207dc002819d0916207441a8945300a07f40cf821b0bcd07f60ce848b000a207401880cf106a07ce07a8d3c833b00c406781f7006a06740f9944d044e4e9433c41f3806a07ccbc4419d83e600d4bc48005001200c401a81f7019e07cc0ce825f289a07f40cf80f5022250320cec2590e6e1cfc4bc8d2f2f1251340fe828704da06720fecf09189d07ce01880cf04b207dc01a800503e6251404385a083e700c4067825f03ee00d4004800501360f0414b81fd03e6) (ReplayFast.packedGroup 6 0x1d4c0378aac80e3007cb164063a9a23764a66405f93c25332023c021254a06a2019c0490056368412f8051003e528a015c033273e014400f8095006600840154033809200cc01080510016175c0238599004e017c39c80d10c6610fa02fc0470042175c2cc8051003e0254024803300be0234031404780a2007c04a80490b6a011c13a82050e721512031c8a900a2018c39c851880c75e64031405f809200cc01397a91152153c06880212ab63364a949361279a0eba019c85317e608dc01996210c6a283c0288070806708dc4298bf30c060144b3b80331099011e62e80b10092011c02f91e5235a110c01340b180be0572049c0312af5011e02384bd00be0574024815d004e475c8d6805104b6477cbc484a70e720bbc19b9061088e10bc80491c3068257fc8ce8539165e025411b8432808f017c0ae8049235a011c058900880bf024c70e801900be003421d822a8127032404980cb01a61b7436b84e107e9034e069801901fd034e064809301974dc4804844b004d024e013818b0dbe02d400c80490106024a064d1e508a2009c1cf9371238210d480340b5881206d2058c447004d02ae45584ae815346641fd918e8133078437480ce811b20d4b0f8e3a80ef023460b8c212f0201da046c08d1802308461480410036006452d982100fa14d4081408f8a6626aa046d3d9184101de03b8be5184e0e5417d8b6905e21a3402084a327c21a844d998050f4501de03b9781184d01de600801914b6010400d81951852034c298874d0d0e1f4c0b887b7183e01dc5f2836b05ce091c1574077803630a46008753032e2fdc45a8be480e70bac2de88d5070e1cb43d9406f80de01cc02081c280e703dc037c31d0a426082033c74d101a16e2031c1dd02a5017600c811b023208c202cc8931db1015600f8158808f016432c403983b2013a017c9a5004d007e0cd801901ea03dc00f802f06be53bc01c800d0766000c6e44039805e007c1548019001603bc07a803901620614023819b003e00bc1af94ef072e01bc07b804102c23a342718aa900aa3d2404685e680ab1a845a081c3261900e6023801f005e0d7c07780f50082006402a814900ee007c02a8149025600bc1af803910290156017801f06be124cad14047803e00bc56b82a8805f007c00c802f001a0172017c19b01ea03bc037803900c6023c017801f00820064023809900ba02a402a824f00e60ba409787152a6a05fc14d8e6900cd02a600f819b01ea03bc037803900c6023c0548185119e248c0e68502813303bc07a8041003207dc04c805d811e007c0318ad700de03bc07a819b04b2097c0a5805d01b5026607a808f003e066c00c800b01320e4c031801f01532b5c12a806f0336052c27381e68133007c0318ad7005e01bc07b819b00aa09540a5882b0f2901561278054811f007c07b80f50032023c04c800d0766000a04cc01f00c62b5c07780f50032026400580b106de0212047c06300de03bc07b80f5011e02a449195e708f102a600c801f001a2b5c04c408f81ee03d41d9808e81330f0c12f408f80c6007c56b802f003a0812031c02f01ee03d4047809900c60ecc00e808680c7007c03180848133018c00f80850032066c03780f5011e02640a5801f01de03dc02083b3000607dc40e819309d604241168bae8133023c020801903f6018c04780f50132007c03780f700820ecc12a90bd022a0f945d74099803e018c0248084811f018c00f8019001a0212046c3b70819021612b815f04b1018e00f80ef01ea01040cd801900c601cc0a4814b00ef077451095290339018e017801f01ee03d4031815f049e0edc01c80c880c700e4786802f003e03dc0cd805500c6021470c81510ae2125c046819102f6072a031c19b003e00bc12f805584a217e4750402f8072007c03780ef01ee03d40cd8019029a058c02a800d076e018c03b85f900e608d408481190216043440e9535045a00ba03bc01f01ee058c07795e504a9018e00c819b00de03d40a6801f01ee058c07795e50016139c499825500bb01cc2b0810b0a05015600f80ef01ee579451b40398032002c07780f5025a00e424980b1003e0d7402080550276097a02ac12d01ea066c0778039023202a4185806f00aa0174181801f06ba026408780f700ee032c00c800b092602c45f382370082094404783df00c6075a047c1a12fbe023a054c039003e0d7412a825702c2007204cc019001603bc07a812d0072124c058801f06ba2b5c1b7825480c71a8400c800b011e06bc031830d10a23d147a881f1177a1c346d984a90261018e35097a51682018a047c6a12db206840314077aa660c2c5d9405d81ea00e400f835d01ee0bc402e80d680c743e47e593210d5244fa02ec06302d500e600f80f5033600e400f835d01de095406b854901d100e610f80da803f01bc27b8039003e2554377401f803e01bc27b80ef01ea066c02e8193119e137c241803900ee057c0b1801f01ee023c04c86a101c618ac932409980ee3c241b1408f80ee03bc07a806f09ee066c02e8193119e00e41b180b51e12512470d82e280ef01bc27b819b01de03d402e8193119e137c01c801f2b4604148bc84830381017601c814b2b46052c0a6803900de03dc020810500ba07040ad923280bb04bc0a58149029a00e400f806f09ee03bc07b80f5008209042278571092e)))) (q (q (ReplayFast.packedGroup 6 0x3e405c41c183320f6a0dacf01172506c623f847d025d06be03496a281cb2f6c8f14095804e11240724019803211da048c019012101b60368094835701b44de40b180da02c20d4c06d038d018e03680628013006400441a3803207120d0c0192d49041e00c810681e70064079419d8032568203fc01900fd066e00c839c832701b4207419180da21aa0c3c06d030d063e00c81ce831b006442b418b80da27aa0c2c0191469060e00c8d9082ff01b41d2417b803224b2050c06d014105e600c86ce82e701b44ac417180da24c20b6c01914f105ae00c8a7082d300645424167803229ca0b1c01914e9058600c8a6e82bb006453d415b803228fa0acc01914b9055600c8a5482a701b42be4151803228c20a7c01914a5053600c8a5e829700645364149803229820a3c01914cd051600c8aa282830064531413b80322922098c019156504be00c8a80825b0064535412b803228ca092c01914d1046e00c8a7c822745ec84281f91ed502a67cb80a91b2d01e603c8112822b1d6c0248f0327fa513c0a7410fa4ca0a948ff40bd85ca0b9c067409f8d0e1a942778e74813b02f404e809f2c19036e0f78041167a4f6406d8d2280cf14ac0cb890500ce0d3c2208f18821b1ce42a0410580921962081c04904b903c6024862081d709840c640db80322a7c03d8ca9068e0d4c6ba40c980325e0427a409b8006317203ac07b01b501260248075019203c403ac04900060832019d39f010d00be00f836a80174e7ca2c800b0236516c374840900325f840be89df08da075a005c00b005e4e7a005d45b001603ac013400b8032002c04d8021273e102403a80350066337c21f83b681d75f8406ec019155100bea2d809b060200cca0697e10032104c9a7802e81372eb49cf801f0066516cbf089550812006400580750aaa13340138ce3155100ce01a801f2c5a516c26684c3076a00cc26689df0dd2516cbf080190016102421f81d6806700d4070801f01fa037408182f928b65f8400c800b006603ac01380a1155100ce08c8019003e152c5cb857101c20a4400180330ac205e446384930166026cb6d403382da399c019410381c20be401a801f01fa4e6cba2945b07690376a2d82f9003e0b74bf080dc805f42f401740ff878e096410f8e4c81ef000cbe140f5ae7a08ea078c003009d03be00c8a0481d7124c17c831481d3001c46340db88ea25a206bc6e9217a034e46580ce817708644e5402b8006097c015409b80063102036c01900150166676805880c318dc3f6403393aa009a010c1410dbe008401980ba80ab0e446cb4033affa1b7c01088fd0032002c00181190236133401980a1112e123c498806100da03aa01ec01900a900cebfe84cd0dbe000c0d880d2804300f403480210dbe0c0c0858019001627b401986a10d3606c43698a030d4201a41e7801f01e203e4206836b1066063a028c0512bfa026a065c0191cb101e6358941280af035c6db801900ae005469a80791562007c5a68195197e0d1c17280cb06fd01e600f85331699015e6d780db1b6e007c5a685331b6e0064558805700ee23c43eb878d003e2d341ab80790289036ea5a8d3480af015c69a94b51b5d015e06d80ef00ad036e6d780ef1b6a036c3e988450f7603a46d286a5061e33ccac481c91b6e081c65f85b517bd03a607480efaf0236ba074c0e9034e36ba074cdaf1b6e32fc00f8b4d1b6a036c3e988450f6e006455881950c765c6c35093e104fa36b40748d5909320c3c9e38cf316a2344409c8703065a124c10c86c681d3007c5a6801915620654b8d8dad278e0bd467986a716a22f7c68885b502721c0c196827b0432189a06dc757003e2d34b868cbe81af4f646d740579b6a0b9c65f40258e3e1ca4326401d891a0de2001c01d00ae000c06b81a7003256342ad93d9043a009202bc621003b015c00e40d7804e035c02bc05704b5035e00c801d09e9034e03793c10409032632c866d003a1964336939f0cb2185c336808701ae1974064895508da034a06bc08700a218cc8b183e509160e2401340d38ec20332068c4010589007602481830e72006400f806901a223b454e815505ea007439c811b0032007c08c81ab00d22d941b58e29000e0e3c5cb831501c215ac24984e717fa09c426c40d18e7203440248e1281a3007c034801d0e72012400c800b01a2151426584bf080636541818baf0de20b044a0843f08b6205a068c7390236006400f8119035601a400f836b11da00645b28a9c81934a949a786f1129e4dd2006c021064200842ee8019001a2712037c335048608ca00ac0c901a22f0c06980cf0d4a01bc5dd84ef003229340ca8b890d1a2f2400a8ba5068e0b9c73a40d39792034c00a8ba509aa2e52069d7e1171200545d283470a420064526807b028a1e245e887d11f6903460378bbb1792069c00a8ba517a214c41a780d1306212149e382d71f6a2e243e987d70d1e20043c687130972114c0a240d1979200545d280cf1b9a00645268bc9002a2e945e8806f177614c41a78fb5019709cc3eb406f80de2f22064c01f15bd02c604a83cd292d025631c89df0c7a0f42037c04115be00540378bc7011b14d4c10406f803229345d28bd1069e049403740159e12033c00a807717a25b145c44015a7d61d9400c8a4d032a0cbc1ac8bd117122e7478480cf0ab2148400a406f974a) (q (ReplayFast.packedGroup 6 0x4e240801302ba03ec0b480190c1e4f640b38041304204ac02d816d0a6a024e033811a80b71afc25196d109de5c5a009c0fb0902004c0c1849902c501469ec8166809b0df44fc8133061e2e3201ac041001100be03b802d846e007c01680f1046e214c0498bf2805b08dc0d08237017e0474093800b01ee00bc0d2804d006a21ec0168051269255d425a8fcd001602fc11b86c52aee0bec17881af03820f7c50681df09821f84413801f0232124c4628129016605dc0bd80570c22030caa48b4e809b01449a49575001655e436080f6806b01449a48fcd2aea002c05f8237005e06940269579039e1b0417d82f10716033c85e842d067a007c01a8906809b00bc0d2805126923f34aba800b017e08dc02686c52aee0bec1c58195038204ec02d831b096d013601793a5016a06940288fcd017e0a3c02682fb019e06fc05b404d92aa01340fa402f817e08dc01740bf8032214a028c23700a2214cc11837080a3014411b8019005e007c7e68237034a0e5478493bd06d21a8451187330632131405f813680533ffc80690051ff63cdc0148fe8818709240d68ff8816f3f447e6800b046e02dc22093632111027601d8c5c804b009405d8d72804b036c0f98d270eb235cc0208b3f13ae05144e982d70cae1f4c3eb87bb0f0607e46bb818f004a07dc2de8cef0d4e32b4080806b80f6030c04e806a804b063c001800b03e6349c0a280db05ae195c3ea882d1ae6010459f947d0f1e00946a88c5119b2072c1078219062234320fcd7811ae507de06d82f905ea0eac6bb41f381b607e45da81f705fe35dc2de81af1ae6010459f814500f607ca0fcd4b51ae507de1ca8d7280df00ec037408b800601741b583430076022a0f9c03d201107be0f79781179907be00a81e7821a06c6307800a8027004c0d840a5802602920f2c0132f85036e00980da8193004c06440578026015a00ac013002901de009807682eb004c0ba40f7802603da0f0c0131af10766009830881f7004c07d418f8026063a0ebc013078105e6009817881bb004c06e41838026060a0e6c01319a1072e00987a48383004c403419b802619020cac0132df9059600994248277004c2f041398026178a098c013163d04be0098c80824b004c6234115802632d2082c01318bd040e009812e81e7004c66340ef80263502075c01318dd0356009812481a3004c62140c18026336a04cc01318d102560098b08810f004c61f4085802631c203cc013199d01a60098c6480b300f4028d4590042000c0058027082a0144804844723590146009864501a2036a01dc03b007101261dc84128077516c0248095004e113422490071ee6423c9b8898d01e6162c1ef91b7046e00ec13c803d230d0126024945900a1012609c804880a300f40e74049a00e1124013401b90a6097c00f804700360d5403d8158808f40347fe82ad1fa100e600c800a80230b040084037802607ba015c01319ae183c669400b9eee00e47ae802b28b2002c01e820d0131002e8058037005600e47ae801328b247bc01c91eb23c21b042648d631a5603040b291d9095204ec0058130807300ac01a939f076e516c20480270986479c22582d5201603cc0778059010900de013844b23cd00ae8f0802b109a19541d3402b806e47bc8d783fd21263fb4102802b180a1f844048a230d7e13f201bd1af2126596c3f2879f0d22462c019c03d18b900ae25a84a723de345c8ec4013802601440248d2a8027041401b802b0436011c0158013006600de082802b006e1d6c1f940378056004c3198039076202d401b4039809200ac00981031a1e0f741d3802b00260144024963b1cee124c05084611d7a01e2015d363005601440248259007100ae00f806900924d8c0288259020a0dac01540798a7e0fb2028c03d00a201e404382bd26e101e63ad810308460454a0980790d621b9c33980ea80a3012406a80512316066c0ca806522fe10e48bd843d0992461a0cdc0070071065601c82210afd01460ca9371020a040c04385a71b1a537c028419580d2040c00987390336009a06ac01f01aa00020bec01f160104e62268026823b08dc0784109803e020a04dc109017600f404d41099ac6608205dd66b034e5e0408e975900324f64c1081091ac608b45f78b9a815f0e6c24c80ae8017002c1a540af8272069c02084bb02fa02bc05980e90175059e0ca8c9b02ce068e2408026832b1ce464c417d82fa068a03ac19500e906ee17b836c803b007429e41078e66041a0c8c01f265505e60868d1480bb007c02e4173803208520a1c34f0285041e39f81ba81ef08dc43040a78f7e029a073c1910939020e0bc81c1020d00660e1808303ae012407b81cd0396000c0fa808303ae000c0e680e70092566435685e307fe080c0b985f70d56271c358875d13be141c68184fb007e11bc00c802683af073400181cf8dd20834069c48b01a5071e0e381c2839b0124c1597810385072e0e180032eb2012450941c780060e520e1c10d0385071631f972c802f003c00b81b8838701240f7410d809210da05ccda101d10296005841080230a4414980111dc5004e3198013009221d40528037016a0412052c3f30ec2004c02480b9076d004e02483f30ec202e400f8633002602940e198350afd029600f8545014a04320e1c049040902960b8841f014902e600f8031006a) (ReplayFast.packedGroup 6 0x21bc045402f805a1054144401d812e0064050811103360e2c00e4029972e15ac18a81e9007e124a00bc013002a0bec04540158026003c00c803d01fd004e0078315172e4d1400a845d02ae004a00ac56b03c6035c0e6806103ad004e0078b970ae215aca9a8019040607a400b800503560e84088400f803e4e940078019007a0442007c02900120384027800700e2007c00793a52eb230f4009806d0c7e02f406e9180801f00a4027800700e2128c016800900324e940098015017a3d9c8c2917b056620742458835001e15fc08840158052013c9d297590212004c0858015065e0b4c9529795005e16d403080450b46036a017c48b014a2eba014c01f05ea080c0e9802f274a0dac10680278052009a017d3a5041a018410182c9020e0ae47d6801901c20dac1b2811101d206e4bac82230c6e0332015c16500c204e2012c0db004a002a00ac04b002a019ca5a802b029205f40928035189100ae00f802f032e00aa017c019008100ae00f837d006e03d4004802b00b624e449e814b005e1d6417383810fa621143eb804b090226ac02685290a5e0a0463380530736318202dc02f003e002406c802b805600bc0968b0b1e4631ca01bc02b18d6002400f803705ce0df4041802f0096051c497892b160e013632b87d70f061d64240806b0242195c3eb878d068e01ec09f403787be00da015c04d009600540158147060202ea015c04d006e017c029805b00561d740178f230332183c1be8189160a03d4ab1405f80b600ac017848103320df407a81bc805700bc24081992b2a014c01581bc80b7013404d8c6c809b007c017804d2f0231b47918b06809b051c0258015009a012c00a81bb029a002416c814b00b6031c017404d8d02076a020c02f03622c32017c08500960054017808705ea5d6404c402f80960054158806300be03ac1708099008202547da87d110721f4c42287bb0d4e012c00a8063056200bc0048689009a2f7c45985b500d202bc08295890392081a031c0d50332036c03280eb01320b8435380630082014c04a8fb50fa220e4004868912e622cc278806907360412032d7810131018e28880950082026202fc5dd06020294763820a80b7007c0a8404b83d6018c02d804b01d604b46358041161600d6032803480b707ac025805f1e1231ca025c08d03d6017c025814b0c1e071c005404b80b6012c0408079011a010458681e7160502060f5805f27b20234004813d18da020401a408d83d6017c9ec809880b7023404c808d0b7a007c0a38b0700b631b2046c1eb27b2017a040cc6d06aa2c1a03cc01f160d018e784805f80be0f7c04d806680bf017c0d1806280bf019c0098063005a005406d8077010a19b4020803b012a1d341a7807b0a661f5c4b3809d007a017a033c0990386002c3078c6c80c700b406a814f00c60504336800b0c1e052a031c03b01aa00540a5860f001605e406283e4802b2dd400a804115a5005600a8013038e018a00ac15b002a3c8c5bb4063801600543078b7680c300242ee810d0076007c78481ef00260b9403a818d101d017e005844502250116064802983ca00ec20685a512aa007c02f93d928826084a2e975906ca0114511873719ba1fb432a840d1d8e27bc00c83d90102002c229802880bf00ec00c801f00be0634426405f807610340ec80dd079201840c98019000e5134031820300ce017c0bf81a905163c340b94067838a230476384590355018e00c825880c3255400f80dd00760184210841d031a019c26b405f80be018a012c60f004901d601d944c80cf3cf40b840358ea2120430785330069016e24080668027016c6a2801300b603ba039c03700b7016c04d40678c1e05ba032c3550011016e020810d013a043400080650076213202bcc1d03a22a2a028c0df021d0136075808501a22d440434049803e048a01ac08f10622164a42402b86920022009c60f00710026015805100560024bc0828e801302cc01a80090056012400980c101e604c424c874d022a1f5c3c180748027012435f804d016600d4004802b0c1e3c8c0098b1b09322c5a026c035001200ac665804d0932028c65c40498092016c02b4013802602cc004819906fa00ac312811f0146235419982e1061e2c3a02bc0b3005603040988067011a01e2024c6a50d7e02cc01580490182015c09884ef132e5c2409789f9061e0052024c0b3001201cc32b87d3108a01240498f231631024e35284ef0d99012600480730cae1f4c4228803002613443ab80350056330c27786d1123216d45c6830f00920a62039c6bf0056024c039804c812727e41be802b17020c3c2b340738d7e1a84b6884ef0032183c9904035813600aa004c07302da00ac0049819008206140b380350206004c0de816880e700240159819008204ac0d3816702d206cc0494009805605a400480410a6604aa004c02b27b2040c009802b02d2059c00481550c220d3401a819e8013059c147802b02d202cc0958185001202d40b696d100e602dc17a82d702c2027c26e899702ba1bd437b84f3023605ac0578162816f0a3c0b38009005605a4b688073030a0c3c1ec966b013e0572039c167020605a43a8801300e60f1205ac0b302ce00ac09580b505ae5d641ec40b5805605a47da8143011a046a059c0410055016e00980268057070c015800a8027004c147978101f5))) (q (ReplayFast.packedGroup 5 0x3c006801b0062057c0ce85a700020684065818d07424fc40c38bfd03161cdca2f8364803701d414e80011439005e000916b053a45ea007c02d0012000406f80a700ae4614159801909460a34b98800e800700f402c803b00060024009c00100160e142298b2880230fac7b4400f80020604028845300ad00160009185054e0a7490340018076001402c800500060024000800f0022004c00b805d0039005e0018257043254d4ace82f90399004e008800500060024000800f0402004c02e801b002e4e6c055802e802f0bd400240138006095c10c82f52a690046004800f002226e415687a28023003c0048005002e007c008805d00fe011a008c00f001200140018017003e038416d802d000205d412b932b0432128c008833b1f2e004a00bc005000600240168001001e07ac72582072736075405c805d003602a2002c0090002003c00c8005009e095c10c95d31661001600780090002080c0e993451661000600780010006002400b84a3000a002c2c58035004200a40118070806b002400080030016162c0078017000a128c02c80712f12008e018801b005a3da42e8910e802f005c0048001001e008c0108429005f00a4016802f055a46c44d98dc6805f00b402a402987760ab407240238012005c00080030016162c016800f01c20164bc484950027004c15681f11b8e00a2009cf691e8a371c009401780120004001800f002e128c0028207004203840c8801d8016006c23840058946038403880050369005e01681eb00120004001800f00b20b6c00b8201003a371c01182ad00533eac2e89134804700b46e3800300b20b6c0098f68803b005c00083df2ce20c040f040178002016401681eb0012003c10380ed11c60f9474280a88003003c0008009166219cc05694de8003003c00480171662574c02780190002310200bc00f041a006410185a70012005c339899b02a60ae47d695d30172039c0058031003a008c34e401d8996513408b82a703d9005e0078b31001100560ee80019b420002009c5d12251003e00f80150026003c18a9345005a006407080170062001c07c808b1e12038c5634017919e124a00ac00f2a6a0c4c009934501c20054027800700e204d4058816501a50056009800f2a6a0c4c5cb867727364d140168009003207ac10181d5002a25549fc8277045a1cdc4ef945f2d260a3419f40158026080c10681eb001e54d41898cd9172e15c45a3939b268a00b4004801901c2001c0db825900e21cdc036897d0946133c1e58cb107be51046e38043055646c2009c01f001e004c0148b970cee0c549cd9345002e005424993f9003a4f84116802f039a) (q (ReplayFast.packedGroup 3 0x1da003c00300f900160ac800380e6000c00f866d0029000e001800500c2009a002c03b0cda00ca001c03b082900067e880190006003401d804f0026007c00380010196063404880fd001e132c0374001801a0004001803b005a0024002800b002e162c229801107da3fcc2e88fe8802700040068003000a2072000c00128b25e2420a802480030034004800103e90046004800d00023d9c14e8088801b002401e803b00b2004a002c5a70055000e0f58001001200b4001820d0076006c84b8011001a001400e82b307fa128c01280610d41007600e82a117e100760009203054e47ca00dc1eb0012000c10682030076) (ReplayFast.packedGroup 1 0xa000c0004005800a007c0034005801200b400240098072183c01680088007000c02440098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35693 : (runProg 6 (evenMask 217) (s35693,get4 s35693 0) p35693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h68 h74 h76 h82 h88 h90 h102 h104 h108 h114 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R (R Z6951 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z1005,Z4682,Z7577,Z1005⟩,⟨Z1835,Z5370,Z1835,Z1835⟩,⟨(R u113 Z2744 113),(R Z5995 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,Z4018,(R (R (R Z7203 u24 24) u82 82) u88 88),Z275⟩,⟨Z1238,(R Z4823 u90 90),Z7706,Z1238⟩,⟨(R u38 Z2046 38),(R Z5518 u90 90),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2965,(R (R Z6359 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z524 15),Z4286,(R Z7291 u82 82),(R u15 Z524 15)⟩,⟨(R u76 Z1440 76),Z5091,Z7817,(R u76 Z1440 76)⟩,⟨Z2300,Z5653,Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z6594,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4462,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),(R Z5228 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),(R Z5822 u126 126),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R Z6815 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,Z6980,(R u65 Z34 65)⟩,⟨Z1058,(R (R Z4720 u48 48) u126 126),Z7622,Z1058⟩,⟨Z1913,(R Z5412 u48 48),Z1913,Z1913⟩,⟨(R (R (R Z2805 u102 102) u114 114) u126 126),Z6051,(R (R (R Z2805 u102 102) u114 114) u126 126),(R (R (R Z2805 u102 102) u114 114) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4136 u90 90),(R Z7221 u82 82),(R u15 Z308 15)⟩,⟨Z1293,Z4866,Z7729,Z1293⟩,⟨Z2134,(R Z5543 u90 90),Z2134,Z2134⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R Z6388 u24 24) u88 88),(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u15 Z619 15),Z4328,Z7321,(R u15 Z619 15)⟩,⟨Z1491,(R Z5113 u90 90),(R Z7848 u108 108),Z1491⟩,⟨Z2348,(R Z5713 u48 48),Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z6675 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4510 u126 126),(R (R Z7521 u24 24) u88 88),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5258,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z5838,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R (R Z6841 u68 68) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,Z6999,(R u65 Z127 65)⟩,⟨Z1085,(R Z4770 u90 90),(R Z7647 u108 108),Z1085⟩,⟨(R u38 Z1934 38),(R Z5450 u48 48),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z366,Z4178,(R Z7247 u82 82),Z366⟩,⟨Z1369,(R Z4894 u48 48),(R Z7752 u104 104),Z1369⟩,⟨Z2170,(R Z5570 u90 90),Z2170,Z2170⟩,⟨Z3085,(R Z6475 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R Z694 u10 10),(R Z4372 u90 90),Z7393,(R Z694 u10 10)⟩,⟨Z1509,Z5165,Z1509,Z1509⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5747 u48 48),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3256 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z876,(R Z4552 u126 126),(R (R Z7542 u24 24) u88 88),Z876⟩,⟨Z1788,(R Z5299 u48 48),Z1788,Z1788⟩,⟨Z2667,(R Z5857 u48 48),Z2667,Z2667⟩,⟨Z3582,(R (R Z6867 u68 68) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3882,Z7032,(R u65 Z225 65)⟩,⟨Z1129,Z4802,Z7684,Z1129⟩,⟨Z2016,(R Z5498 u126 126),Z2016,Z2016⟩,⟨Z2912,(R Z6222 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4232,(R (R (R Z7273 u82 82) u104 104) u108 108),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1401,Z5071,(R Z7778 u104 104),Z1401⟩,⟨Z2235,Z5601,Z2235,Z2235⟩,⟨Z3115,Z6539,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z715 74),(R Z4412 u90 90),(R Z7446 u104 104),(R u74 Z715 74)⟩,⟨(R Z1547 u90 90),Z5197,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5775 u48 48),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3298 127),(R Z6778 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z964,(R Z4634 u48 48),(R (R (R Z7559 u24 24) u88 88) u108 108),Z964⟩,⟨Z1819,(R Z5333 u90 90),Z1819,Z1819⟩,⟨(R Z2695 u114 114),Z5911,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3637,(R (R Z6912 u82 82) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R (R Z6956 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4692 u126 126),Z7587,(R (R Z1020 u68 68) u82 82)⟩,⟨Z1847,Z5377,Z1847,Z1847⟩,⟨(R u38 Z2756 38),(R Z6007 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z285,Z4030,(R (R (R Z7207 u24 24) u82 82) u88 88),Z285⟩,⟨Z1273,(R Z4834 u48 48),(R Z7714 u104 104),Z1273⟩,⟨Z2104,(R Z5522 u90 90),Z2104,Z2104⟩,⟨Z2978,(R (R Z6370 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4298 u48 48),Z7305,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1464,Z5099,(R Z7827 u104 104),Z1464⟩,⟨Z2319,Z5665,Z2319,Z2319⟩,⟨Z3189,Z6622,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z750 79),Z4470,(R (R Z7509 u24 24) u88 88),(R u79 Z750 79)⟩,⟨Z1644,(R Z5232 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2547 49),Z5826,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z6819 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,Z6984,(R u1 Z39 1)⟩,⟨Z1065,(R Z4730 u126 126),Z7631,Z1065⟩,⟨(R Z1920 u102 102),(R Z5416 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2823 63),Z6063,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4146,(R Z7227 u82 82),(R u79 Z331 79)⟩,⟨Z1301,(R Z4879 u48 48),Z7738,Z1301⟩,⟨Z2139,(R Z5548 u90 90),Z2139,Z2139⟩,⟨(R u63 Z3037 63),(R (R Z6398 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4350,Z7343,(R u79 Z645 79)⟩,⟨Z1496,Z5128,Z1496,Z1496⟩,⟨(R u38 Z2357 38),Z5725,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3238 63),(R Z6686 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4524,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z792 79)⟩,⟨Z1712,(R Z5267 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z5842 u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z6846 u68 68),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3862,(R Z7009 u104 104),(R Z139 u68 68)⟩,⟨Z1095,Z4777,Z7652,Z1095⟩,⟨(R u38 Z1938 38),(R Z5463 u126 126),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2882 u24 24),(R Z6190 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4186 u126 126),(R Z7253 u82 82),(R Z379 u24 24)⟩,⟨Z1381,(R Z4898 u48 48),Z7757,Z1381⟩,⟨(R u74 Z2180 74),(R Z5575 u90 90),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3092,Z6494,Z3092,Z3092⟩⟩,⟨⟨(R u74 Z702 74),(R Z4382 u90 90),(R (R Z7400 u24 24) u88 88),(R u74 Z702 74)⟩,⟨Z1513,Z5172,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5762,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z917,Z4572,(R (R (R Z7546 u24 24) u88 88) u104 104),Z917⟩,⟨Z1798,(R Z5307 u48 48),Z1798,Z1798⟩,⟨Z2673,(R Z5861 u126 126),Z2673,Z2673⟩,⟨Z3594,(R (R Z6876 u68 68) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3895,(R Z7177 u82 82),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z4810,Z7689,(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5503 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6239 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4246,(R (R Z7277 u82 82) u104 104),(R u65 Z449 65)⟩,⟨Z1409,Z5076,(R Z7790 u108 108),Z1409⟩,⟨(R Z2240 u108 108),Z5610,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3121 u108 108),Z6555,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4416 u90 90),(R (R Z7490 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5205,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2530 113),Z5780,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R (R Z6795 u24 24) u68 68) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z969,(R Z4646 u126 126),(R (R Z7563 u24 24) u88 88),Z969⟩,⟨Z1823,(R (R Z5339 u90 90) u126 126),Z1823,Z1823⟩,⟨Z2700,(R Z5954 u68 68),Z2700,Z2700⟩,⟨Z3644,(R (R Z6918 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z6960,(R u65 Z25 65)⟩,⟨Z1025,Z4704,Z7597,Z1025⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5381 u126 126),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2768,(R Z6018 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R Z295 u102 102),Z4042,(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z295 u102 102)⟩,⟨(R Z1282 u90 90),(R Z4855 u48 48),(R Z7718 u108 108),(R Z1282 u90 90)⟩,⟨Z2112,(R Z5530 u90 90),Z2112,Z2112⟩,⟨Z2986,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4306,(R (R Z7310 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1471,(R Z5103 u90 90),(R Z7835 u108 108),Z1471⟩,⟨Z2330,Z5690,Z2330,Z2330⟩,⟨Z3197,(R Z6638 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z755 79),Z4488,(R (R Z7513 u24 24) u88 88),(R u79 Z755 79)⟩,⟨Z1655,Z5237,Z1655,Z1655⟩,⟨(R u49 Z2551 49),Z5830,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z6829 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3831,Z6988,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1072,Z4753,(R Z7638 u108 108),Z1072⟩,⟨(R u38 Z1926 38),(R Z5421 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2837 127),Z6079,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4158,(R Z7234 u82 82),(R u79 Z341 79)⟩,⟨Z1341,Z4886,(R Z7743 u108 108),Z1341⟩,⟨Z2147,(R Z5561 u90 90),Z2147,Z2147⟩,⟨(R u127 Z3051 127),Z6410,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4356 u48 48),Z7356,(R u79 Z656 79)⟩,⟨Z1501,Z5141,Z1501,Z1501⟩,⟨Z2367,(R Z5731 u126 126),Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z6703,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4536,(R (R Z7530 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1759 u102 102) u114 114),Z5274,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u113 Z2636 113),(R Z5848 u48 48),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R Z6852 u68 68),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z164,Z3873,Z7015,Z164⟩,⟨Z1112,(R Z4783 u126 126),(R Z7667 u104 104),Z1112⟩,⟨(R u38 Z1942 38),(R Z5472 u126 126),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2886,(R Z6203 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4198 u90 90),(R (R Z7260 u82 82) u108 108),(R (R Z403 u88 88) u104 104)⟩,⟨Z1390,Z5057,(R Z7761 u108 108),Z1390⟩,⟨Z2189,(R Z5579 u90 90),Z2189,Z2189⟩,⟨Z3096,Z6511,Z3096,Z3096⟩⟩,⟨⟨Z706,(R Z4396 u90 90),(R (R (R Z7404 u24 24) u88 88) u104 104),Z706⟩,⟨Z1517,Z5178,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5767 u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z6762 u68 68) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z941,Z4584,(R (R (R Z7550 u24 24) u88 88) u104 104),Z941⟩,⟨Z1808,(R Z5311 u126 126),Z1808,Z1808⟩,⟨Z2681,(R (R Z5865 u48 48) u126 126),Z2681,Z2681⟩,⟨Z3615,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z244,Z3982,(R Z7186 u82 82),Z244⟩,⟨Z1174,(R Z4814 u90 90),Z7693,Z1174⟩,⟨(R u38 Z2031 38),(R Z5507 u126 126),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2946 113),Z6298,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4254,(R Z7281 u82 82),(R u76 (R u74 Z489 74) 76)⟩,⟨(R u76 Z1426 76),Z5081,(R (R Z7798 u104 104) u108 108),(R u76 Z1426 76)⟩,⟨Z2250,(R Z5628 u48 48),Z2250,Z2250⟩,⟨(R u63 Z3125 63),Z6563,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4426,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5212,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5784 u48 48),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z974,(R Z4658 u48 48),Z7567,Z974⟩,⟨Z1827,Z5352,Z1827,Z1827⟩,⟨(R u49 Z2719 49),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3680,Z6938,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,Z6973,(R u65 Z29 65)⟩,⟨Z1051,(R Z4712 u48 48),Z7606,Z1051⟩,⟨(R u38 Z1873 38),Z5401,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z2800 u102 102) u114 114) u126 126),(R Z6034 u82 82),(R (R (R Z2800 u102 102) u114 114) u126 126),(R (R (R Z2800 u102 102) u114 114) u126 126)⟩⟩,⟨⟨(R Z299 u102 102),Z4126,(R Z7216 u82 82),(R Z299 u102 102)⟩,⟨Z1287,Z4862,(R Z7725 u108 108),Z1287⟩,⟨Z2121,(R (R Z5538 u48 48) u90 90),Z2121,Z2121⟩,⟨(R (R Z3012 u114 114) u126 126),(R (R Z6379 u24 24) u88 88),(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4314 u90 90),(R (R Z7316 u24 24) u88 88),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1481,(R Z5108 u90 90),(R Z7844 u108 108),Z1481⟩,⟨Z2343,(R (R Z5704 u48 48) u126 126),Z2343,Z2343⟩,⟨Z3201,Z6662,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z766 15),(R Z4500 u48 48),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5248,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z5834 u48 48) u126 126),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R Z6835 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R Z6994 u104 104),(R u1 Z91 1)⟩,⟨Z1081,(R Z4764 u48 48),Z7643,Z1081⟩,⟨(R u38 Z1930 38),(R (R Z5430 u90 90) u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),Z6095,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z4170,(R (R Z7243 u82 82) u108 108),Z349⟩,⟨Z1357,(R Z4890 u48 48),(R Z7748 u104 104),Z1357⟩,⟨(R Z2161 u10 10),(R (R Z5565 u90 90) u126 126),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u127 Z3062 127),Z6438,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4365 u126 126),(R Z7380 u104 104),(R u79 Z660 79)⟩,⟨Z1505,Z5152,Z1505,Z1505⟩,⟨Z2381,(R Z5737 u126 126),Z2381,Z2381⟩,⟨(R u127 Z3251 127),(R Z6718 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4544,(R (R Z7537 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R Z5294 u48 48),Z1765,Z1765⟩,⟨Z2660,(R Z5853 u48 48),Z2660,Z2660⟩,⟨Z3572,(R (R Z6856 u68 68) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3878,Z7025,(R u1 Z200 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4795 u48 48),Z7674,(R (R Z1125 u82 82) u88 88)⟩,⟨Z1978,Z5492,Z1978,Z1978⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6214 u82 82) u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z420 1),Z4208,(R Z7266 u82 82),(R u1 Z420 1)⟩,⟨Z1395,Z5062,Z7766,Z1395⟩,⟨Z2215,(R Z5584 u90 90),Z2215,Z2215⟩,⟨Z3106,Z6522,Z3106,Z3106⟩⟩,⟨⟨(R u74 Z710 74),(R Z4404 u90 90),(R (R Z7409 u24 24) u88 88),(R u74 Z710 74)⟩,⟨Z1528,(R (R Z5189 u48 48) u126 126),Z1528,Z1528⟩,⟨(R (R Z2501 u104 104) u108 108),Z5771,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),(R Z6768 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z951,(R Z4588 u126 126),(R (R Z7555 u24 24) u88 88),Z951⟩,⟨Z1814,(R Z5327 u90 90),Z1814,Z1814⟩,⟨Z2691,(R (R Z5870 u48 48) u126 126),Z2691,Z2691⟩,⟨Z3619,(R Z6907 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z261,Z3998,(R Z7192 u82 82),Z261⟩,⟨(R Z1180 u88 88),(R Z4819 u90 90),Z7697,(R Z1180 u88 88)⟩,⟨Z2037,(R Z5511 u90 90),Z2037,Z2037⟩,⟨(R u113 Z2955 113),Z6346,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z4264,(R (R Z7286 u82 82) u108 108),(R u76 (R u74 Z500 74) 76)⟩,⟨(R u76 Z1430 76),Z5085,(R Z7808 u108 108),(R u76 Z1430 76)⟩,⟨(R Z2266 u12 12),(R Z5639 u48 48),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3140 63),Z6579,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4452,(R (R Z7501 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5222 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z5817,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R (R (R Z6805 u24 24) u68 68) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z984,(R Z4672 u126 126),(R Z7571 u104 104),Z984⟩,⟨Z1831,(R Z5362 u126 126),Z1831,Z1831⟩,⟨(R u113 Z2733 113),(R Z5987 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3699,(R (R Z6946 u24 24) u88 88),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R (R Z6952 u24 24) u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4684,Z7578,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1836,Z5371,Z1836,Z1836⟩,⟨(R u113 Z2745 113),(R Z5998 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z276,Z4024,(R (R (R Z7204 u24 24) u82 82) u88 88),Z276⟩,⟨Z1248,(R Z4824 u90 90),Z7708,Z1248⟩,⟨Z2049,(R Z5519 u90 90),Z2049,Z2049⟩,⟨Z2968,(R (R Z6362 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z529 15),Z4288,(R Z7292 u82 82),(R u15 Z529 15)⟩,⟨(R Z1442 u90 90),Z5092,(R Z7819 u104 104),(R Z1442 u90 90)⟩,⟨Z2304,Z5656,Z2304,Z2304⟩,⟨(R u127 Z3166 127),Z6598,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4464,(R (R Z7506 u24 24) u88 88),(R u79 Z747 79)⟩,⟨Z1629,(R Z5229 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z5823,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z6816 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z6981,Z35⟩,⟨Z1059,Z4724,(R Z7624 u108 108),Z1059⟩,⟨Z1917,(R Z5413 u48 48),Z1917,Z1917⟩,⟨Z2806,Z6054,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z4138,(R (R Z7222 u82 82) u108 108),(R u15 Z309 15)⟩,⟨Z1295,(R Z4867 u126 126),Z7731,Z1295⟩,⟨Z2136,(R Z5544 u90 90),Z2136,Z2136⟩,⟨Z3018,(R (R Z6390 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z4342,Z7331,(R u15 Z621 15)⟩,⟨Z1492,(R (R Z5114 u90 90) u126 126),Z7851,Z1492⟩,⟨(R u38 Z2353 38),Z5714,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3234 63),(R Z6678 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4512 u126 126),(R (R Z7522 u24 24) u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5264 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z5839 u48 48),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z6842 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,Z7000,(R u65 Z128 65)⟩,⟨Z1086,Z4772,Z7648,Z1086⟩,⟨(R u38 Z1935 38),Z5451,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2859,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z376 u24 24),Z4180,(R Z7249 u82 82),(R Z376 u24 24)⟩,⟨Z1371,Z4895,(R Z7753 u104 104),Z1371⟩,⟨(R u74 Z2171 74),(R (R Z5571 u90 90) u126 126),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3086,Z6478,Z3086,Z3086⟩⟩,⟨⟨Z695,(R Z4374 u90 90),Z7395,Z695⟩,⟨Z1510,Z5167,Z1510,Z1510⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5748 u48 48),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3257 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z887,Z4564,(R (R Z7543 u24 24) u88 88),Z887⟩,⟨Z1789,Z5300,Z1789,Z1789⟩,⟨Z2670,(R Z5858 u48 48),Z2670,Z2670⟩,⟨Z3589,(R Z6870 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3884,Z7036,(R u65 Z226 65)⟩,⟨Z1141,Z4803,Z7685,Z1141⟩,⟨Z2019,(R Z5499 u48 48),Z2019,Z2019⟩,⟨(R u49 Z2914 49),(R Z6226 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4234,(R (R Z7274 u82 82) u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1403,(R Z5072 u126 126),(R Z7779 u104 104),Z1403⟩,⟨(R Z2236 u108 108),(R Z5604 u48 48),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3118 u108 108),Z6546,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4413 u90 90),(R Z7472 u104 104),(R u74 Z716 74)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5198,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2509 49),Z5776,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z965,(R Z4636 u48 48),(R (R (R Z7560 u24 24) u88 88) u108 108),Z965⟩,⟨Z1820,(R (R Z5336 u48 48) u90 90),Z1820,Z1820⟩,⟨(R Z2696 u114 114),Z5915,(R Z2696 u114 114),(R Z2696 u114 114)⟩,⟨Z3639,(R Z6913 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R (R Z6957 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4694 u48 48),Z7588,(R (R Z1021 u68 68) u88 88)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5378 u48 48),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u38 Z2761 38),(R (R Z6010 u68 68) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z287,(R Z4034 u48 48),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z287⟩,⟨Z1274,Z4836,(R Z7715 u104 104),Z1274⟩,⟨Z2107,(R Z5524 u90 90),Z2107,Z2107⟩,⟨Z2980,(R (R Z6371 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4300 u48 48),(R (R Z7307 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,Z5100,(R Z7828 u104 104),Z1465⟩,⟨Z2326,(R Z5668 u48 48),Z2326,Z2326⟩,⟨Z3194,Z6623,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z751 79),Z4472,(R (R Z7510 u24 24) u88 88),(R u79 Z751 79)⟩,⟨Z1645,(R Z5233 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2548 49),(R Z5827 u126 126),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R Z6820 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R Z6985 u104 104),(R u1 Z41 1)⟩,⟨Z1069,(R Z4732 u126 126),Z7633,Z1069⟩,⟨(R Z1922 u102 102),(R Z5417 u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2824 63),Z6070,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4148,(R Z7228 u82 82),(R u79 Z334 79)⟩,⟨Z1303,Z4883,Z7739,Z1303⟩,⟨Z2141,(R Z5549 u90 90),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R (R Z6399 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4353 u48 48),Z7345,(R u79 Z646 79)⟩,⟨Z1497,(R Z5134 u48 48),Z1497,Z1497⟩,⟨Z2358,Z5727,Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z6694,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4528,(R (R Z7527 u24 24) u88 88),(R u79 Z793 79)⟩,⟨(R u38 Z1723 38),Z5269,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2633 113),(R Z5843 u48 48),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z6847 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z160,Z3864,(R Z7011 u108 108),Z160⟩,⟨Z1096,(R Z4780 u48 48),(R Z7653 u104 104),Z1096⟩,⟨(R u38 Z1939 38),Z5466,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2883 u24 24),(R Z6194 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4188 u126 126),(R Z7254 u82 82),(R (R Z400 u68 68) u88 88)⟩,⟨Z1382,(R Z4899 u48 48),Z7758,Z1382⟩,⟨(R u74 Z2181 74),(R (R Z5576 u90 90) u126 126),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3093,Z6498,Z3093,Z3093⟩⟩,⟨⟨(R u74 Z703 74),(R Z4384 u90 90),(R (R Z7401 u24 24) u88 88),(R u74 Z703 74)⟩,⟨Z1514,(R Z5174 u48 48),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5763,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z6758 u68 68) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z922,(R Z4574 u48 48),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z922⟩,⟨Z1799,(R Z5308 u48 48),Z1799,Z1799⟩,⟨Z2678,(R Z5862 u126 126),Z2678,Z2678⟩,⟨Z3595,(R (R Z6877 u68 68) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3919 u90 90),(R (R Z7181 u82 82) u104 104),(R u65 Z237 65)⟩,⟨Z1167,Z4811,(R Z7690 u104 104),Z1167⟩,⟨(R Z2027 u104 104),(R Z5504 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),Z6255,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4248,(R (R Z7278 u82 82) u108 108),(R u65 Z450 65)⟩,⟨Z1412,Z5077,Z7792,Z1412⟩,⟨Z2241,(R Z5613 u48 48),Z2241,Z2241⟩,⟨(R Z3122 u108 108),Z6558,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4418 u90 90) u126 126),(R (R Z7491 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5206,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2531 113),Z5781,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R (R Z6796 u24 24) u68 68) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z970,(R Z4648 u126 126),(R (R Z7564 u24 24) u88 88),Z970⟩,⟨Z1824,Z5341,Z1824,Z1824⟩,⟨(R u49 Z2705 49),(R Z5955 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3647,(R (R Z6932 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,Z6962,(R u65 Z26 65)⟩,⟨Z1038,(R Z4706 u126 126),(R Z7600 u108 108),Z1038⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5393 u48 48),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u38 Z2769 38),(R Z6019 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4046 u126 126),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z296 u102 102)⟩,⟨(R Z1283 u90 90),Z4857,Z7722,(R Z1283 u90 90)⟩,⟨Z2113,(R (R Z5531 u90 90) u126 126),Z2113,Z2113⟩,⟨Z2989,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),Z4308,(R (R Z7311 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1478,(R Z5104 u90 90),(R Z7836 u108 108),Z1478⟩,⟨Z2338,(R Z5692 u126 126),Z2338,Z2338⟩,⟨Z3198,(R Z6648 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z757 79),Z4492,(R (R Z7514 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),(R Z5243 u48 48),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,(R Z5831 u126 126),Z2594,Z2594⟩,⟨Z3465,(R Z6830 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,Z6990,(R u65 Z68 65)⟩,⟨Z1074,(R Z4754 u90 90),Z7639,Z1074⟩,⟨(R u38 Z1927 38),(R Z5424 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2840 127),(R Z6083 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4164,(R Z7235 u82 82),(R u79 Z343 79)⟩,⟨Z1343,Z4887,Z7744,Z1343⟩,⟨Z2148,(R (R Z5562 u48 48) u90 90),Z2148,Z2148⟩,⟨(R u127 Z3056 127),Z6414,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4358,Z7360,(R u79 Z657 79)⟩,⟨Z1502,(R Z5144 u48 48),Z1502,Z1502⟩,⟨(R u38 Z2368 38),Z5732,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3248 127),Z6706,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4538 u48 48),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1760 u102 102),Z5275,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2645,(R (R Z5849 u48 48) u126 126),Z2645,Z2645⟩,⟨Z3561,(R Z6853 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3874,(R (R Z7017 u104 104) u108 108),(R Z165 u12 12)⟩,⟨Z1122,Z4784,(R Z7669 u104 104),Z1122⟩,⟨(R u38 Z1943 38),Z5488,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2896,(R (R Z6206 u82 82) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4202,(R Z7262 u82 82),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1392,Z5058,(R Z7762 u108 108),Z1392⟩,⟨Z2191,(R (R Z5581 u48 48) u90 90),Z2191,Z2191⟩,⟨Z3097,(R Z6514 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z707,(R Z4398 u90 90),(R (R (R Z7406 u24 24) u88 88) u108 108),Z707⟩,⟨Z1518,(R Z5179 u48 48),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5768,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z6763 u68 68) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z948,(R Z4585 u126 126),(R (R (R Z7551 u24 24) u88 88) u104 104),Z948⟩,⟨Z1809,(R Z5312 u126 126),Z1809,Z1809⟩,⟨Z2682,Z5866,Z2682,Z2682⟩,⟨Z3616,(R Z6904 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z247,Z3986,(R Z7187 u82 82),Z247⟩,⟨(R Z1176 u88 88),(R Z4815 u90 90),Z7694,(R Z1176 u88 88)⟩,⟨(R u38 Z2033 38),(R Z5508 u126 126),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2947 113),Z6306,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4258 u90 90),(R Z7282 u82 82),(R u74 Z492 74)⟩,⟨Z1427,Z5082,(R Z7799 u104 104),Z1427⟩,⟨Z2256,Z5635,Z2256,Z2256⟩,⟨(R u63 Z3126 63),Z6566,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4432,(R (R Z7498 u24 24) u88 88),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5215,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z5785 u48 48) u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R (R (R Z6802 u24 24) u68 68) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z978,(R Z4660 u48 48),Z7568,Z978⟩,⟨Z1828,Z5353,Z1828,Z1828⟩,⟨(R u113 Z2727 113),(R Z5978 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3684,(R Z6939 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,Z6974,(R u65 Z30 65)⟩,⟨Z1052,(R Z4714 u48 48),(R (R Z7613 u104 104) u108 108),Z1052⟩,⟨(R u38 Z1874 38),(R Z5402 u126 126),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2801 u114 114) u126 126),(R Z6035 u82 82),(R (R Z2801 u114 114) u126 126),(R (R Z2801 u114 114) u126 126)⟩⟩,⟨⟨Z300,Z4128,(R Z7217 u82 82),Z300⟩,⟨Z1289,Z4863,(R Z7726 u108 108),Z1289⟩,⟨Z2122,(R Z5539 u90 90),Z2122,Z2122⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z6382 u24 24) u88 88) u108 108),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4318,(R (R Z7317 u24 24) u88 88),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1482,(R Z5109 u90 90),(R Z7845 u108 108),Z1482⟩,⟨Z2344,Z5710,Z2344,Z2344⟩,⟨Z3202,Z6663,Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4502,(R (R Z7518 u24 24) u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5254 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z5835,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z6836 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,Z6995,(R u1 Z92 1)⟩,⟨Z1082,(R Z4767 u126 126),Z7644,Z1082⟩,⟨(R u38 Z1931 38),Z5436,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),Z6096,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z4172,(R Z7244 u82 82),Z353⟩,⟨Z1361,Z4891,(R (R Z7749 u104 104) u108 108),Z1361⟩,⟨Z2167,(R Z5566 u90 90),Z2167,Z2167⟩,⟨(R u127 Z3063 127),Z6446,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,(R Z4366 u126 126),Z7384,Z669⟩,⟨Z1506,(R Z5153 u48 48),Z1506,Z1506⟩,⟨Z2387,Z5738,Z2387,Z2387⟩,⟨(R u127 Z3252 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4546,(R (R Z7538 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1770,Z5295,Z1770,Z1770⟩,⟨Z2664,Z5854,Z2664,Z2664⟩,⟨Z3575,(R (R (R Z6864 u68 68) u104 104) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,Z7026,(R u1 Z201 1)⟩,⟨(R Z1126 u88 88),Z4796,Z7677,(R Z1126 u88 88)⟩,⟨Z2001,(R Z5493 u126 126),Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6215 u82 82) u108 108),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z4210,(R Z7268 u82 82),(R u1 Z426 1)⟩,⟨Z1396,Z5063,Z7768,Z1396⟩,⟨Z2229,(R (R Z5585 u90 90) u126 126),Z2229,Z2229⟩,⟨Z3108,Z6526,Z3108,Z3108⟩⟩,⟨⟨Z712,(R (R Z4406 u48 48) u90 90),(R (R Z7410 u24 24) u88 88),Z712⟩,⟨Z1529,(R Z5194 u90 90),Z1529,Z1529⟩,⟨(R (R Z2502 u104 104) u108 108),Z5772,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3295 127),(R (R Z6772 u68 68) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z952,Z4624,(R (R Z7556 u24 24) u88 88),Z952⟩,⟨Z1815,(R Z5328 u90 90),Z1815,Z1815⟩,⟨Z2692,(R (R Z5871 u48 48) u126 126),Z2692,Z2692⟩,⟨Z3620,(R Z6909 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4002,(R (R Z7195 u82 82) u104 104),(R u38 Z262 38)⟩,⟨Z1181,(R Z4820 u90 90),(R Z7698 u104 104),Z1181⟩,⟨Z2040,(R Z5514 u90 90),Z2040,Z2040⟩,⟨(R u113 Z2956 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u74 Z503 74),Z4266,(R Z7288 u82 82),(R u74 Z503 74)⟩,⟨(R u76 Z1437 76),Z5086,(R Z7810 u108 108),(R u76 Z1437 76)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5643 u48 48),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u127 Z3162 127),(R Z6582 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4454 u48 48),(R (R Z7502 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5223 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),Z5818,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3359,(R Z6806 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z985,Z4676,Z7572,Z985⟩,⟨Z1832,Z5363,Z1832,Z1832⟩,⟨(R u113 Z2738 113),(R Z5990 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R (R Z6947 u24 24) u88 88),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R (R (R Z6954 u24 24) u88 88) u108 108),(R u65 Z19 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4686,(R Z7581 u104 104),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1837,(R Z5372 u126 126),Z1837,Z1837⟩,⟨Z2750,(R (R Z6002 u68 68) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z281,Z4026,(R (R (R Z7205 u24 24) u82 82) u88 88),Z281⟩,⟨Z1259,(R (R Z4825 u90 90) u126 126),Z7710,Z1259⟩,⟨Z2083,(R (R Z5520 u90 90) u126 126),Z2083,Z2083⟩,⟨Z2976,(R (R Z6363 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),Z4290,(R (R Z7293 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1447,Z5097,(R (R Z7823 u104 104) u108 108),Z1447⟩,⟨Z2316,(R Z5659 u48 48),Z2316,Z2316⟩,⟨(R Z3175 u126 126),(R Z6611 u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4466 u126 126),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R Z5230 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),(R Z5824 u48 48),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R Z6817 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z6982,(R u1 Z36 1)⟩,⟨Z1063,(R Z4726 u126 126),(R Z7626 u108 108),Z1063⟩,⟨(R Z1918 u102 102),(R (R Z5414 u48 48) u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6059,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4140,(R Z7223 u82 82),(R u15 Z320 15)⟩,⟨Z1297,Z4877,(R Z7734 u104 104),Z1297⟩,⟨Z2137,(R Z5545 u90 90),Z2137,Z2137⟩,⟨(R u63 Z3024 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4344,Z7332,(R u15 Z622 15)⟩,⟨Z1494,(R Z5123 u48 48),Z7852,Z1494⟩,⟨Z2354,Z5715,Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R Z6679 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4514,(R (R Z7523 u24 24) u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5265,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z5840,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R (R Z6843 u68 68) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R Z7004 u108 108),(R u65 Z129 65)⟩,⟨Z1093,Z4773,Z7650,Z1093⟩,⟨(R u38 Z1936 38),Z5457,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2871,(R Z6182 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R Z377 u24 24),Z4182,(R Z7251 u82 82),(R Z377 u24 24)⟩,⟨Z1375,Z4896,(R Z7754 u108 108),Z1375⟩,⟨(R u74 Z2172 74),(R (R Z5573 u48 48) u90 90),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3087,Z6482,Z3087,Z3087⟩⟩,⟨⟨(R Z696 u10 10),(R Z4376 u90 90),Z7396,(R Z696 u10 10)⟩,⟨Z1511,(R Z5168 u48 48),Z1511,Z1511⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R Z5749 u48 48) u126 126),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3259 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z888,Z4568,(R (R Z7544 u24 24) u88 88),Z888⟩,⟨Z1796,(R Z5303 u48 48),Z1796,Z1796⟩,⟨Z2671,(R (R Z5859 u48 48) u126 126),Z2671,Z2671⟩,⟨Z3591,(R Z6873 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z227 65)⟩,⟨Z1142,Z4806,Z7687,Z1142⟩,⟨Z2022,Z5500,Z2022,Z2022⟩,⟨(R u49 Z2917 49),(R Z6230 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4238 u48 48),(R (R Z7275 u82 82) u104 104),(R u65 Z446 65)⟩,⟨Z1405,(R Z5074 u90 90),(R Z7788 u108 108),Z1405⟩,⟨(R Z2237 u108 108),Z5606,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3119,Z6547,Z3119,Z3119⟩⟩,⟨⟨Z717,(R Z4414 u90 90),Z7484,Z717⟩,⟨(R (R Z1549 u90 90) u126 126),Z5202,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2515 49),(R Z5778 u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3300 127),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z966,Z4638,(R (R Z7561 u24 24) u88 88),Z966⟩,⟨Z1821,(R Z5337 u90 90),Z1821,Z1821⟩,⟨(R Z2697 u114 114),(R Z5935 u108 108),(R Z2697 u114 114),(R Z2697 u114 114)⟩,⟨Z3641,(R Z6915 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z6958 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4696 u48 48),(R Z7590 u104 104),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5379,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u38 Z2765 38),(R (R Z6011 u68 68) u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z290,(R Z4036 u48 48),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z290⟩,⟨Z1277,(R Z4845 u48 48),(R Z7716 u104 104),Z1277⟩,⟨Z2108,(R Z5525 u90 90),Z2108,Z2108⟩,⟨Z2981,(R (R Z6372 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4302,(R (R Z7308 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1469,(R Z5101 u126 126),(R Z7829 u104 104),Z1469⟩,⟨Z2327,(R Z5671 u126 126),Z2327,Z2327⟩,⟨Z3195,Z6626,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z752 79),Z4476,(R (R Z7511 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),(R (R Z5234 u90 90) u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2549 49),(R Z5828 u48 48),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z6826 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z6986,(R u1 Z42 1)⟩,⟨Z1070,Z4751,(R Z7636 u104 104),Z1070⟩,⟨Z1923,(R Z5419 u90 90),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6071,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4150,(R (R Z7231 u82 82) u104 104),(R u79 Z335 79)⟩,⟨Z1306,Z4884,Z7740,Z1306⟩,⟨Z2142,(R (R Z5550 u90 90) u126 126),Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6406,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4354 u48 48),Z7350,(R u79 Z647 79)⟩,⟨Z1499,(R Z5137 u126 126),Z1499,Z1499⟩,⟨(R u38 Z2365 38),(R Z5728 u48 48),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3241 63),Z6695,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4532,(R (R Z7528 u24 24) u88 88),(R u79 Z794 79)⟩,⟨Z1736,Z5272,Z1736,Z1736⟩,⟨(R u113 Z2634 113),Z5844,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,(R (R Z6849 u68 68) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,Z7012,(R Z162 u12 12)⟩,⟨Z1110,Z4781,Z7661,Z1110⟩,⟨(R u38 Z1940 38),Z5467,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2884 u24 24),(R Z6198 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4190,(R Z7255 u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨Z1388,(R (R Z4900 u48 48) u126 126),(R Z7759 u108 108),Z1388⟩,⟨(R u74 Z2182 74),(R (R Z5577 u48 48) u90 90),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3094,Z6503,Z3094,Z3094⟩⟩,⟨⟨(R u74 Z704 74),(R Z4392 u90 90),(R (R Z7402 u24 24) u88 88),(R u74 Z704 74)⟩,⟨Z1515,Z5175,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5764 u48 48),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R (R Z6759 u68 68) u82 82) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z935,(R Z4576 u48 48),(R (R (R Z7548 u24 24) u88 88) u104 104),Z935⟩,⟨Z1800,(R (R Z5309 u48 48) u126 126),Z1800,Z1800⟩,⟨Z2679,(R Z5863 u48 48),Z2679,Z2679⟩,⟨Z3613,(R Z6881 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3963,(R Z7182 u82 82),(R u65 Z238 65)⟩,⟨Z1168,(R Z4812 u126 126),Z7691,Z1168⟩,⟨(R Z2028 u104 104),(R (R Z5505 u48 48) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),Z6287,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4250 u126 126),(R Z7279 u82 82),(R u65 Z452 65)⟩,⟨(R Z1418 u12 12),Z5078,Z7794,(R Z1418 u12 12)⟩,⟨Z2244,Z5615,Z2244,Z2244⟩,⟨(R Z3123 u108 108),Z6559,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4420 u90 90) u126 126),(R (R Z7493 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5207 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5782 u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R (R Z6797 u24 24) u68 68) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z972,Z4652,(R (R Z7565 u24 24) u88 88),Z972⟩,⟨Z1825,(R Z5348 u48 48),Z1825,Z1825⟩,⟨(R u49 Z2706 49),(R (R Z5962 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,Z6935,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z6965,(R u65 Z27 65)⟩,⟨Z1046,(R Z4708 u126 126),Z7602,Z1046⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z5399 u48 48),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R u38 Z2773 38),(R Z6022 u68 68),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z297 u102 102),Z4122,(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z297 u102 102)⟩,⟨(R Z1285 u90 90),(R Z4858 u126 126),(R Z7723 u108 108),(R Z1285 u90 90)⟩,⟨Z2115,(R Z5532 u90 90),Z2115,Z2115⟩,⟨Z2990,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),(R Z4310 u126 126),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1479,(R Z5105 u90 90),Z7839,Z1479⟩,⟨Z2339,Z5693,Z2339,Z2339⟩,⟨Z3199,(R Z6655 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z760 15),Z4496,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),Z5244,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2595 49),(R Z5832 u48 48),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,(R (R Z6832 u68 68) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3842,Z6991,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1075,Z4757,Z7640,Z1075⟩,⟨(R u38 Z1928 38),(R (R Z5427 u48 48) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2841 127),Z6087,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4166,(R Z7237 u82 82),(R u79 Z344 79)⟩,⟨Z1355,(R Z4888 u126 126),Z7746,Z1355⟩,⟨Z2150,(R Z5563 u90 90),Z2150,Z2150⟩,⟨(R u127 Z3057 127),(R Z6431 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4362,Z7361,(R u79 Z658 79)⟩,⟨Z1503,(R Z5147 u126 126),Z1503,Z1503⟩,⟨Z2375,Z5735,Z2375,Z2375⟩,⟨(R u127 Z3249 127),Z6710,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4540 u48 48),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5276 u126 126),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2647,Z5850,Z2647,Z2647⟩,⟨Z3563,(R Z6854 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3875,(R Z7020 u104 104),(R Z166 u12 12)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4785 u90 90),(R Z7671 u104 104),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u38 Z1944 38),(R Z5490 u48 48),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2906 u104 104),(R Z6210 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z4204,(R Z7263 u82 82),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1393,(R Z5059 u90 90),Z7764,Z1393⟩,⟨Z2192,(R (R Z5582 u48 48) u90 90),Z2192,Z2192⟩,⟨Z3099,(R Z6515 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u74 Z708 74),(R Z4400 u90 90),(R (R Z7407 u24 24) u88 88),(R u74 Z708 74)⟩,⟨Z1519,(R Z5183 u48 48),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5769,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z949,(R Z4586 u126 126),(R (R (R Z7552 u24 24) u88 88) u108 108),Z949⟩,⟨Z1812,Z5320,Z1812,Z1812⟩,⟨Z2683,(R Z5867 u126 126),Z2683,Z2683⟩,⟨Z3617,(R Z6905 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z249,Z3990,(R (R (R Z7188 u24 24) u82 82) u88 88),Z249⟩,⟨(R Z1177 u88 88),(R Z4816 u90 90),Z7695,(R Z1177 u88 88)⟩,⟨(R u38 Z2034 38),(R Z5509 u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2952 113),Z6310,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4260 u90 90),(R (R Z7284 u82 82) u108 108),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u76 Z1428 76),Z5083,(R Z7801 u104 104),(R u76 Z1428 76)⟩,⟨(R Z2263 u48 48),Z5636,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u63 Z3127 63),(R Z6574 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4448,(R (R Z7499 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5218 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R Z5787 u126 126),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R (R (R Z6803 u24 24) u68 68) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z979,Z4664,Z7569,Z979⟩,⟨Z1829,(R Z5359 u48 48),Z1829,Z1829⟩,⟨(R u113 Z2731 113),(R Z5982 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3686,Z6942,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,Z6976,(R u65 Z31 65)⟩,⟨Z1053,(R Z4716 u48 48),(R Z7614 u104 104),Z1053⟩,⟨Z1911,(R Z5404 u48 48),Z1911,Z1911⟩,⟨(R (R Z2802 u102 102) u114 114),Z6042,(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩⟩,⟨⟨(R u15 Z302 15),Z4130,(R Z7218 u82 82),(R u15 Z302 15)⟩,⟨Z1290,(R Z4864 u48 48),Z7727,Z1290⟩,⟨Z2131,(R Z5540 u90 90),Z2131,Z2131⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z6386 u24 24) u88 88),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4322,(R (R Z7318 u24 24) u88 88),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1483,(R (R Z5111 u48 48) u90 90),(R Z7846 u108 108),Z1483⟩,⟨Z2345,Z5711,Z2345,Z2345⟩,⟨Z3203,Z6666,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z786 79),Z4504,(R (R Z7519 u24 24) u88 88),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5255,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),(R Z5836 u126 126),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R Z6838 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R Z6996 u108 108),(R u1 Z104 1)⟩,⟨Z1083,Z4768,(R Z7645 u104 104),Z1083⟩,⟨(R u38 Z1932 38),(R Z5439 u48 48),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),Z6098,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z360,(R Z4174 u48 48),(R Z7245 u82 82),Z360⟩,⟨Z1364,Z4892,(R Z7750 u104 104),Z1364⟩,⟨Z2168,(R (R Z5568 u48 48) u90 90),Z2168,Z2168⟩,⟨Z3068,Z6454,Z3068,Z3068⟩⟩,⟨⟨Z671,(R Z4367 u126 126),Z7387,Z671⟩,⟨Z1507,Z5154,Z1507,Z1507⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5739 u48 48),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3253 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4548,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1786,Z5296,Z1786,Z1786⟩,⟨Z2665,Z5855,Z2665,Z2665⟩,⟨Z3578,(R (R Z6865 u68 68) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3880,(R Z7029 u108 108),(R u1 Z213 1)⟩,⟨(R Z1127 u82 82),(R Z4798 u126 126),(R Z7681 u108 108),(R Z1127 u82 82)⟩,⟨Z2002,(R Z5495 u48 48),Z2002,Z2002⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6218 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4214,(R Z7270 u82 82),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1398,(R Z5069 u48 48),Z7775,Z1398⟩,⟨Z2230,(R (R Z5586 u90 90) u126 126),Z2230,Z2230⟩,⟨Z3110,Z6530,Z3110,Z3110⟩⟩,⟨⟨Z713,(R (R Z4408 u48 48) u90 90),Z7440,Z713⟩,⟨Z1534,Z5195,Z1534,Z1534⟩,⟨(R Z2503 u108 108),(R Z5773 u126 126),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3296 127),(R Z6776 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z960,Z4628,(R (R (R Z7557 u24 24) u88 88) u108 108),Z960⟩,⟨Z1817,(R Z5329 u90 90),Z1817,Z1817⟩,⟨Z2693,(R Z5872 u126 126),Z2693,Z2693⟩,⟨Z3632,(R (R Z6910 u82 82) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4006,(R Z7198 u82 82),(R u38 Z263 38)⟩,⟨Z1235,(R Z4821 u90 90),Z7702,Z1235⟩,⟨(R u38 Z2042 38),(R Z5515 u90 90),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2958 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u74 Z510 74) u90 90),Z4270,(R Z7289 u82 82),(R (R u74 Z510 74) u90 90)⟩,⟨Z1438,(R Z5087 u126 126),(R Z7811 u108 108),Z1438⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5648 u48 48),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u127 Z3163 127),(R Z6583 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4456 u48 48),(R (R Z7503 u24 24) u88 88),(R u79 Z744 79)⟩,⟨Z1606,(R Z5224 u90 90),Z1606,Z1606⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z5819 u48 48),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3392,(R Z6809 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z986,(R Z4678 u48 48),Z7574,Z986⟩,⟨Z1833,Z5366,Z1833,Z1833⟩,⟨(R u113 Z2739 113),(R Z5991 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3704,(R (R Z6948 u24 24) u88 88),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R (R Z6955 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4688,(R Z7583 u108 108),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1838,Z5375,Z1838,Z1838⟩,⟨Z2753,(R Z6006 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z284,Z4028,(R (R (R Z7206 u24 24) u82 82) u88 88),Z284⟩,⟨Z1260,Z4827,Z7711,Z1260⟩,⟨Z2084,(R Z5521 u90 90),Z2084,Z2084⟩,⟨Z2977,(R (R Z6366 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4294,Z7296,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,(R Z5098 u48 48),(R (R Z7826 u104 104) u108 108),Z1452⟩,⟨Z2318,(R Z5662 u126 126),Z2318,Z2318⟩,⟨Z3183,Z6619,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z749 79),(R Z4468 u126 126),(R (R Z7508 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R (R Z5231 u48 48) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z5825,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,(R Z6818 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z6983,(R u1 Z38 1)⟩,⟨Z1064,(R Z4728 u126 126),Z7629,Z1064⟩,⟨(R Z1919 u102 102),Z5415,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6062,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4142,(R Z7226 u82 82),(R u79 Z328 79)⟩,⟨Z1299,Z4878,(R Z7736 u108 108),Z1299⟩,⟨Z2138,(R (R Z5547 u48 48) u90 90),Z2138,Z2138⟩,⟨(R u63 Z3025 63),(R (R Z6395 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4348,Z7340,(R u15 Z634 15)⟩,⟨Z1495,Z5127,Z1495,Z1495⟩,⟨(R u38 Z2356 38),(R Z5716 u126 126),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3237 63),(R Z6683 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4522,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5266,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z5841,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,(R Z6845 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,Z7008,(R u65 Z130 65)⟩,⟨Z1094,Z4774,Z7651,Z1094⟩,⟨(R u38 Z1937 38),Z5461,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2881 u24 24),(R Z6186 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z4184,(R (R Z7252 u82 82) u108 108),(R Z378 u24 24)⟩,⟨Z1376,(R Z4897 u126 126),Z7755,Z1376⟩,⟨Z2179,(R Z5574 u90 90),Z2179,Z2179⟩,⟨Z3091,Z6490,Z3091,Z3091⟩⟩,⟨⟨(R Z697 u10 10),(R Z4378 u90 90),(R (R Z7399 u24 24) u88 88),(R Z697 u10 10)⟩,⟨Z1512,Z5170,Z1512,Z1512⟩,⟨Z2401,(R Z5752 u126 126),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z889,Z4570,(R (R Z7545 u24 24) u88 88),Z889⟩,⟨Z1797,Z5304,Z1797,Z1797⟩,⟨Z2672,Z5860,Z2672,Z2672⟩,⟨Z3593,(R (R Z6875 u68 68) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3886,(R Z7176 u82 82),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z4809 u48 48),Z7688,(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5502 u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4240 u48 48),(R (R Z7276 u82 82) u104 104),(R u65 Z447 65)⟩,⟨Z1407,Z5075,(R Z7789 u108 108),Z1407⟩,⟨(R Z2238 u108 108),(R Z5607 u126 126),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6551 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z721,(R Z4415 u90 90),(R (R Z7489 u24 24) u88 88),Z721⟩,⟨(R Z1550 u126 126),(R Z5204 u48 48),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u49 Z2524 49),(R Z5779 u48 48),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u126 126),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z967,Z4644,(R (R Z7562 u24 24) u88 88),Z967⟩,⟨Z1822,(R Z5338 u90 90),Z1822,Z1822⟩,⟨(R Z2699 u114 114),Z5947,(R Z2699 u114 114),(R Z2699 u114 114)⟩,⟨Z3642,(R Z6916 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z6959,(R u65 Z24 65)⟩,⟨Z1023,Z4698,Z7591,Z1023⟩,⟨(R (R Z1867 u68 68) u104 104),Z5380,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u38 Z2767 38),(R Z6014 u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z294,Z4038,(R (R (R Z7211 u24 24) u82 82) u88 88),Z294⟩,⟨Z1280,Z4849,(R Z7717 u104 104),Z1280⟩,⟨Z2110,(R (R Z5528 u48 48) u90 90),Z2110,Z2110⟩,⟨Z2984,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z550 79),Z4304,(R (R Z7309 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1470,(R Z5102 u90 90),(R Z7833 u108 108),Z1470⟩,⟨Z2329,(R Z5683 u48 48),Z2329,Z2329⟩,⟨Z3196,(R (R Z6634 u104 104) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z754 79),Z4484,(R (R Z7512 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),Z5236,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2550 49),Z5829,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z6828 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z6987 u108 108),(R u1 Z45 1)⟩,⟨Z1071,Z4752,Z7637,Z1071⟩,⟨(R u38 Z1925 38),(R Z5420 u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2834 127),(R Z6076 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4152,(R (R Z7233 u82 82) u108 108),(R u79 Z340 79)⟩,⟨(R Z1311 u10 10),(R Z4885 u48 48),(R Z7741 u104 104),(R Z1311 u10 10)⟩,⟨Z2144,(R Z5559 u90 90),Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z6407,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4355 u48 48),Z7352,(R u79 Z648 79)⟩,⟨Z1500,Z5138,Z1500,Z1500⟩,⟨(R u38 Z2366 38),Z5730,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3244 63),Z6698,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z811,Z4534,(R (R Z7529 u24 24) u88 88),Z811⟩,⟨Z1753,(R Z5273 u48 48),Z1753,Z1753⟩,⟨(R u113 Z2635 113),(R Z5847 u48 48),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R (R Z6851 u68 68) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,Z7014,(R Z163 u12 12)⟩,⟨Z1111,Z4782,Z7665,Z1111⟩,⟨(R u38 Z1941 38),(R Z5469 u48 48),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2885 u24 24),(R Z6202 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4194,(R Z7256 u82 82),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1389,(R Z4902 u126 126),(R Z7760 u108 108),Z1389⟩,⟨(R Z2183 u108 108),(R Z5578 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3095,Z6510,Z3095,Z3095⟩⟩,⟨⟨Z705,(R Z4394 u90 90),(R (R Z7403 u24 24) u88 88),Z705⟩,⟨Z1516,(R Z5177 u126 126),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5765,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z6761 u68 68) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z940,Z4580,(R (R (R Z7549 u24 24) u88 88) u104 104),Z940⟩,⟨Z1801,Z5310,Z1801,Z1801⟩,⟨Z2680,(R Z5864 u48 48),Z2680,Z2680⟩,⟨Z3614,(R Z6882 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3978,(R Z7185 u82 82),(R u65 Z239 65)⟩,⟨Z1171,(R Z4813 u90 90),(R Z7692 u108 108),Z1171⟩,⟨Z2029,Z5506,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R Z4252 u126 126),(R Z7280 u82 82),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1425,Z5080,Z7795,Z1425⟩,⟨Z2245,(R Z5616 u126 126),Z2245,Z2245⟩,⟨Z3124,Z6562,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z731 15),Z4424,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5208 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5783 u48 48),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z973,Z4656,(R (R Z7566 u24 24) u88 88),Z973⟩,⟨Z1826,Z5350,Z1826,Z1826⟩,⟨(R u49 Z2707 49),(R Z5970 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,Z6936,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z6972,(R u65 Z28 65)⟩,⟨Z1048,(R Z4710 u48 48),Z7604,Z1048⟩,⟨Z1871,Z5400,Z1871,Z1871⟩,⟨Z2783,(R Z6026 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R Z298 u102 102),Z4124,(R Z7215 u82 82),(R Z298 u102 102)⟩,⟨(R Z1286 u90 90),Z4861,(R Z7724 u108 108),(R Z1286 u90 90)⟩,⟨Z2116,(R Z5535 u90 90),Z2116,Z2116⟩,⟨Z2994,(R (R Z6378 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z557 79),(R Z4312 u126 126),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u79 Z557 79)⟩,⟨Z1480,(R Z5107 u90 90),Z7842,Z1480⟩,⟨Z2342,(R Z5694 u48 48),Z2342,Z2342⟩,⟨Z3200,Z6659,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z761 15),(R Z4498 u48 48),(R (R Z7516 u24 24) u88 88),(R u15 Z761 15)⟩,⟨Z1659,Z5245,Z1659,Z1659⟩,⟨(R u49 Z2596 49),(R Z5833 u48 48),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,(R (R Z6834 u68 68) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3843,Z6993,Z88⟩,⟨Z1076,Z4762,Z7642,Z1076⟩,⟨(R u38 Z1929 38),(R Z5429 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),Z6094,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4168,(R (R Z7241 u82 82) u104 104),(R u79 Z346 79)⟩,⟨Z1356,Z4889,Z7747,Z1356⟩,⟨Z2153,(R Z5564 u90 90),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6435,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4364,Z7375,(R u79 Z659 79)⟩,⟨Z1504,Z5150,Z1504,Z1504⟩,⟨Z2378,Z5736,Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4542,(R (R Z7535 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5288 u48 48),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2654,(R Z5851 u126 126),Z2654,Z2654⟩,⟨Z3566,(R Z6855 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3876,(R Z7021 u104 104),(R Z167 u12 12)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4789,(R Z7673 u108 108),(R (R Z1124 u82 82) u88 88)⟩,⟨Z1977,Z5491,Z1977,Z1977⟩,⟨(R Z2907 u88 88),(R Z6211 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z406,Z4206,(R (R Z7265 u82 82) u104 104),Z406⟩,⟨Z1394,Z5061,Z7765,Z1394⟩,⟨Z2214,(R (R (R Z5583 u48 48) u90 90) u126 126),Z2214,Z2214⟩,⟨Z3101,Z6519,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z709 74),(R Z4402 u90 90),(R (R Z7408 u24 24) u88 88),(R u74 Z709 74)⟩,⟨Z1520,(R Z5188 u48 48),Z1520,Z1520⟩,⟨Z2496,(R Z5770 u48 48),Z2496,Z2496⟩,⟨(R u63 Z3271 63),(R Z6767 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z950,(R Z4587 u126 126),(R (R Z7554 u24 24) u88 88),Z950⟩,⟨Z1813,(R Z5323 u48 48),Z1813,Z1813⟩,⟨Z2690,(R Z5869 u48 48),Z2690,Z2690⟩,⟨Z3618,(R Z6906 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z258,(R Z3994 u90 90),(R Z7191 u82 82),Z258⟩,⟨(R Z1179 u88 88),(R Z4818 u90 90),Z7696,(R Z1179 u88 88)⟩,⟨Z2036,(R Z5510 u90 90),Z2036,Z2036⟩,⟨(R u113 Z2953 113),Z6342,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4262,(R (R Z7285 u82 82) u108 108),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1429,(R Z5084 u48 48),Z7807,Z1429⟩,⟨(R (R Z2264 u12 12) u48 48),Z5638,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u63 Z3128 63),Z6578,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4450,(R (R Z7500 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5221 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z5788 u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R (R (R Z6804 u24 24) u68 68) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z980,Z4668,Z7570,Z980⟩,⟨Z1830,Z5360,Z1830,Z1830⟩,⟨(R u113 Z2732 113),(R Z5986 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3697,Z6944,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,Z6978,(R u65 Z32 65)⟩,⟨Z1057,(R (R Z4718 u48 48) u126 126),(R Z7617 u104 104),Z1057⟩,⟨Z1912,Z5409,Z1912,Z1912⟩,⟨(R (R (R Z2804 u102 102) u114 114) u126 126),(R (R Z6046 u24 24) u88 88),(R (R (R Z2804 u102 102) u114 114) u126 126),(R (R (R Z2804 u102 102) u114 114) u126 126)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4134 u90 90),(R (R Z7220 u82 82) u104 104),(R u15 Z305 15)⟩,⟨Z1292,Z4865,Z7728,Z1292⟩,⟨Z2133,(R (R Z5541 u90 90) u126 126),Z2133,Z2133⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R Z6387 u24 24) u88 88),(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨Z618,Z4326,(R (R Z7319 u24 24) u88 88),Z618⟩,⟨Z1490,(R Z5112 u90 90),(R Z7847 u108 108),Z1490⟩,⟨Z2347,Z5712,Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z6667,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4508,(R (R Z7520 u24 24) u88 88),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5257 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z5837 u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z6839 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z6997,(R u65 Z126 65)⟩,⟨Z1084,Z4769,Z7646,Z1084⟩,⟨(R u38 Z1933 38),Z5440,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),(R Z6174 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,(R Z4176 u48 48),(R Z7246 u82 82),Z364⟩,⟨Z1366,(R Z4893 u126 126),(R Z7751 u104 104),Z1366⟩,⟨(R u74 Z2169 74),(R Z5569 u90 90),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3071,(R Z6474 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z692 u10 10),(R Z4370 u90 90),(R Z7391 u108 108),(R Z692 u10 10)⟩,⟨Z1508,(R Z5156 u126 126),Z1508,Z1508⟩,⟨(R Z2396 u102 102),Z5741,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z875,(R Z4550 u126 126),(R (R (R Z7541 u24 24) u88 88) u108 108),Z875⟩,⟨Z1787,(R Z5297 u126 126),Z1787,Z1787⟩,⟨Z2666,(R Z5856 u126 126),Z2666,Z2666⟩,⟨Z3579,(R (R Z6866 u68 68) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R Z7030 u108 108),(R u65 Z221 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4800,Z7683,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2015,Z5496,Z2015,Z2015⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6219 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4216,(R (R Z7272 u82 82) u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1399,Z5070,(R (R Z7777 u104 104) u108 108),Z1399⟩,⟨Z2231,Z5598,Z2231,Z2231⟩,⟨Z3112,Z6534,Z3112,Z3112⟩⟩,⟨⟨(R u74 Z714 74),(R Z4410 u90 90),Z7442,(R u74 Z714 74)⟩,⟨Z1540,Z5196,Z1540,Z1540⟩,⟨(R Z2504 u104 104),Z5774,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3297 127),(R Z6777 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z961,Z4630,(R (R (R Z7558 u24 24) u88 88) u108 108),Z961⟩,⟨Z1818,(R Z5330 u90 90),Z1818,Z1818⟩,⟨(R Z2694 u114 114),Z5903,(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3633,(R Z6911 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4008,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u38 Z267 38)⟩,⟨Z1236,(R (R Z4822 u48 48) u90 90),(R Z7705 u104 104),Z1236⟩,⟨(R u38 Z2043 38),(R (R Z5517 u48 48) u90 90),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2961,(R (R Z6358 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z512,Z4282,(R Z7290 u82 82),Z512⟩,⟨(R u76 Z1439 76),(R Z5088 u90 90),Z7813,(R u76 Z1439 76)⟩,⟨Z2295,(R Z5652 u126 126),Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z6590,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4458,(R (R Z7504 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5225 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2542 49),Z5820,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R (R Z6813 u68 68) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z990,(R Z4680 u48 48),Z7576,Z990⟩,⟨Z1834,(R Z5369 u48 48),Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R Z5994 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R (R Z6949 u24 24) u88 88),Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35693 ok35693)
