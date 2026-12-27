import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s39681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 103358119936036) (lf 57349)) (node (lf 29140078370853) (lf 9298275985030361579536) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 9298122896727891165262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942187) (lf 7305577260705321746440) (lf 942187) (lf 942187))) (node (node (lf 11342585993) (lf 3342663) (lf 7748515307749944885286) (lf 11342585993)) (node (lf 33538393350187) (lf 981877083783725096) (lf 33538393350187) (lf 33538393350187)) (node (lf 8191291231262545068174) (lf 108864469516300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 9002893888271801679880) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 3441021) (lf 115455969345584) (lf 12013723795)) (node (lf 1089973376418857106) (lf 8043708252224643252268) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544200348022960848916) (lf 882796792805621798) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147495) (lf 828760191729549324) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 7600815242275805528080) (lf 936852083834486844) (lf 8043618171440365453450)) (node (lf 138001394393267) (lf 113261912113206) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 1004418178778546244) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224522429) (lf 828743699055116308) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1098976173398310948) (lf 1335435)) (node (lf 100617059377319) (lf 954848888547082268) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 74773166129160) (lf 1663051) (lf 1663051)) (node (lf 8929278100447367282850) (lf 936823494652755976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3490133) (lf 7674728333653995716650) (lf 24740957921293)) (node (lf 59926403915789) (lf 1080956277062434856) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 134153237331980) (lf 7583965257) (lf 7583965257)) (node (lf 8855513644349823500462) (lf 9003001974662858768392) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670547) (lf 10940022812) (lf 882803390747803698) (lf 117108525670547)) (node (lf 64325255864357) (lf 11677532206) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416725) (lf 122606955888682) (lf 16443416725) (lf 16443416725)) (node (lf 70926621122617) (lf 945859281344233484) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 121506840682645) (lf 9297933711458680799248) (lf 8117504248913009967172) (lf 121506840682645)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369941) (lf 1098987168514957382) (lf 8389369941) (lf 8389369941)) (node (lf 2105591) (lf 801722104780570644) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 936856480001851428) (lf 10000343173)) (node (lf 31339370061863) (lf 1134992876326420508) (lf 31339370061863) (lf 31339370061863)) (node (lf 6241738821) (lf 1004413776705437704) (lf 6241738821) (lf 6241738821)) (node (lf 16040911047) (lf 828737101985349640) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3440993) (lf 990893079265738800) (lf 11745222791)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898670224) (lf 990873288258060308) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443662515) (lf 3221520396) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 1597492) (lf 8117414170323392626744) (lf 14429642887)) (node (lf 101717107859607) (lf 12482723892) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1004403883919212594) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 936859778536783884) (lf 17249018041) (lf 17249018041))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 936859780415881290) (lf 86441664369572614215221262)) (node (lf 1135011022429847708) (lf 136353267253326) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9298167940976811344028) (lf 115455969452114) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067569) (lf 7674728321559367811092) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 120953527566372) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 7822194198753371848744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 105014769303564) (lf 1695823) (lf 1695823)) (node (lf 136355549855912) (lf 7231952413996934955016) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 114909770817673) (lf 3178869) (lf 1098986069003108400) (lf 114909770817673)) (node (lf 91882494582086001678942224) (lf 9150422824656682041388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8043744303020015894674) (lf 122608834625572) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187076642734132) (lf 1098969576328445964) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 828750302433935496) (lf 16644595832) (lf 9002947957855609290808) (lf 828750302433935496)) (node (lf 11511308765289750364200) (lf 131948912115764) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 121510733439179) (lf 1004418177973239864) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 81367081975828) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 8855364976076177129488) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 131956428636256) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095471648) (lf 846751500762972168) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3482023) (lf 1098959680724369428) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 114354578391076) (lf 155659)) (node (lf 88255274414891845003001860) (lf 7822176177757792567324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 9150666041026793046100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990885) (lf 8117233999950018412552) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3490121) (lf 8117459196424061763622) (lf 5033271307)) (node (lf 24741897609229) (lf 100066832859176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 111057050353676) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 9002902895471056437256) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161436819) (lf 3359103) (lf 134148204101680) (lf 14161436819)) (node (lf 31339638579221) (lf 9298113870836938735660) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916741) (lf 1004423674323501094) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 846777889042399244) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 9150341744470226436112) (lf 9003002003250161090620) (lf 51131384569877)) (node (lf 102816351084699) (lf 123157516910646) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 107759388057668) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345000124) (lf 909808493555744788) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 909828284765110308) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 102265050841116) (lf 127004935774343) (lf 127004935774343)) (node (lf 99740291233317385788735498) (lf 1004384089891045384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693605) (lf 1098953083654012936) (lf 7315693605) (lf 7315693605))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 936842188229836842) (lf 80999653353768227677749252)) (node (lf 12617883818) (lf 9150539916047970631720) (lf 12617883818) (lf 12617883818)) (node (lf 7583965201) (lf 860278798225293332) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991998988336) (lf 801722100888010764) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525670533) (lf 783720904101576748) (lf 9002902918560800620594) (lf 117108525670533)) (node (lf 64325524299797) (lf 119858445107246) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470204565) (lf 107758515421232) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836756623416) (lf 891820483057057804) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 990879889489084564) (lf 8264925050528321617936) (lf 945863681135755332) (lf 990879889489084564)) (node (lf 33538661785629) (lf 14227767368) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890978005) (lf 990902975072010314) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 7674674278363839266836) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3227955) (lf 1098986069003108388) (lf 1105927)) (node (lf 26940786647049) (lf 8855401011470265925660) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241738765) (lf 74774039224328) (lf 6241738765) (lf 6241738765)) (node (lf 15503777959) (lf 909801896485978120) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3539297) (lf 891816085010481200) (lf 1187857)) (node (lf 1071961176664227982) (lf 94562832252972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 1098983322371915796) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 107756703219724) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237141) (lf 13087752250) (lf 7453367412465659838520) (lf 1237141)) (node (lf 135801968320663) (lf 13825065012) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950551) (lf 891817741525762098) (lf 16711950551) (lf 16711950551)) (node (lf 8389615731) (lf 1098989367538040844) (lf 8389615731) (lf 8389615731))) (node (node (lf 1564833) (lf 117657408552976) (lf 9003002010946742485066) (lf 1564833)) (node (lf 516151) (lf 123159530176596) (lf 516151) (lf 516151)) (node (lf 794719) (lf 120959097733212) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 9002893894868871446548) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40133315338247) (lf 3506491) (lf 828753594659766310) (lf 40133315338247)) (node (lf 102815948431499) (lf 8855211866882985787432) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 14965669900) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 8117396129536604045320) (lf 7315742763) (lf 7315742763))) (node (node (lf 114359947894926) (lf 3252619) (lf 108858899480624) (lf 114359947894926)) (node (lf 63225878470707) (lf 117659287601196) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 122609640030244) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 93465736462348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959660571) (lf 6420169578360718196752) (lf 990893080339775544) (lf 3959660571)) (node (lf 16711622839) (lf 981901273039798324) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1099000916973879352) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 882786895388770324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805813393) (lf 9150539902853831098384) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115941660810297348) (lf 138554572243056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304993) (lf 945830694041518088) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 882796790993436708) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 134148203610148) (lf 1204357)) (node (lf 56627600613383) (lf 774704901304713244) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535120453701) (lf 9298140915524447191126) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 765686706262540296) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3440975) (lf 1098969576329019430) (lf 11476885643)) (node (lf 33538393350181) (lf 116559507521576) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465169) (lf 115455096930316) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 7748569334452799012872) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801122309) (lf 3473791) (lf 7674674294856513683506) (lf 46732801122309)) (node (lf 64325524299827) (lf 8855446056262632734764) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206611) (lf 1099000915765919782) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 936849882931986444) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280084) (lf 94567664025616) (lf 8117459212916736180292) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 12482838586) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241869853) (lf 1099000917779185732) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 81371108605972) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 1098979471933243428) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 117658213859356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 981897982089117834) (lf 105012487651336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 8117315064743311228936) (lf 2007269) (lf 2007269))) (node (node (lf 3154239495) (lf 3359067) (lf 882803388063301680) (lf 3154239495)) (node (lf 1433647) (lf 8855419032465845207080) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 1004400583371014164) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541456) (lf 891794094777597964) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5838921751) (lf 11543273516) (lf 936846586276347954) (lf 5838921751)) (node (lf 31339772796967) (lf 138550143057966) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672278) (lf 115461539381296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 990899676335603724) (lf 2040055) (lf 2040055))) (node (node (lf 270363) (lf 927820693310439440) (lf 1098986069003436100) (lf 270363)) (node (lf 11658900734476825231388) (lf 16107044936) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 121510733455517) (lf 122609103372362) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 9002839851673342902292) (lf 2023663) (lf 2023663)))) (node (node (node (lf 79187223900077411688054791) (lf 3424565) (lf 1098987168514752548) (lf 79187223900077411688054791)) (node (lf 12416524455) (lf 9298167905236374257692) (lf 12416524455) (lf 12416524455)) (node (lf 5436383245) (lf 1099000913752653832) (lf 5436383245) (lf 5436383245)) (node (lf 16712081637) (lf 74774038839304) (lf 16712081637) (lf 16712081637))) (node (node (lf 44533509398537) (lf 3244397) (lf 103361341259824) (lf 44533509398537)) (node (lf 62125695688749) (lf 981879282806980652) (lf 62125695688749) (lf 62125695688749)) (node (lf 102158438020455122562727954) (lf 122607492284452) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 115454224138252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319061) (lf 13826023502) (lf 882806689282687032) (lf 1319061)) (node (lf 9076653869361651826838) (lf 15033172020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843413) (lf 1098983324385181746) (lf 1843413) (lf 1843413)) (node (lf 16980599027) (lf 1098992666072973324) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564827) (lf 136349106503696) (lf 9003002014245277368400) (lf 1564827)) (node (lf 1564847) (lf 119861129461846) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 1099000919389798492) (lf 1843423) (lf 1843423)) (node (lf 17249018097) (lf 909808495837659156) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 91266713255974) (lf 9740205138888510980100)) (node (lf 129205167022219) (lf 95668786282536) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967751) (lf 105015708942348) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 7305757404690416893960) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3449251) (lf 990902974870536240) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 136350985551916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 12818677796) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 107756703318028) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537361547) (lf 8264843985735028801552) (lf 7453367414664683094076) (lf 10537361547)) (node (lf 33539064487979) (lf 1008923970718318644) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 1099000917242314812) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 990873288056274964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813457) (lf 8855401004873196158992) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 1008922871206674504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101206689) (lf 666607514057605128) (lf 15101206689) (lf 15101206689)) (node (lf 3375377) (lf 1098969576328445988) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 891810587452260388) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 8264916049926136627228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477224663142154308) (lf 8855446081551400173658) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1925315) (lf 846751500763168776) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582155) (lf 3277139) (lf 1098971775351783466) (lf 24740152582155)) (node (lf 59927477755949) (lf 131952670539816) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192783) (lf 122610311200780) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 8117513223126915891208) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371454885892) (lf 774708755769425936) (lf 7453367409167124955186) (lf 83418980840616371454885892)) (node (lf 33538930286629) (lf 954858784151732270) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443482325) (lf 882798991828877354) (lf 16443482325) (lf 16443482325)) (node (lf 16577781943) (lf 1098979471933243404) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186389) (lf 8043555114444149587984) (lf 8117477227315245695044) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 119859250413626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 108864469827654) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 7231925398996240449556) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 103361341259812) (lf 4630618117)) (node (lf 1384489) (lf 136349911810076) (lf 1384489) (lf 1384489)) (node (lf 5436432453) (lf 860290892048072712) (lf 5436432453) (lf 5436432453)) (node (lf 1958119) (lf 7674611221371986198536) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 3539291) (lf 846777889042399280) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 9298167911833444024360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 1004410478975811604) (lf 132506252353681) (lf 132506252353681)) (node (lf 7718199347) (lf 990873288056143884) (lf 7718199347) (lf 7718199347))) (node (node (lf 1761431) (lf 13087653934) (lf 990889781804892210) (lf 1761431)) (node (lf 93696104730989123407757334) (lf 9150512897748741242926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134423) (lf 134153237332016) (lf 14430134423) (lf 14430134423)) (node (lf 2040053) (lf 945864778902454284) (lf 2040053) (lf 2040053))) (node (node (lf 221199) (lf 1134986279256490000) (lf 990900776921169990) (lf 221199)) (node (lf 139100905906333) (lf 117661569302606) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218653) (lf 114356457824336) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 846758101054357524) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 114356457701412) (lf 13355786375)) (node (lf 1400875) (lf 6862963506918730334248) (lf 1400875) (lf 1400875)) (node (lf 7315628101) (lf 12818087948) (lf 7315628101) (lf 7315628101)) (node (lf 136355549855972) (lf 7674647250169005228040) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 936856480001851440) (lf 82209907429036952849072140)) (node (lf 26941055115281) (lf 100067101294636) (lf 26941055115281) (lf 26941055115281)) (node (lf 133605361377491) (lf 107764957872164) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 91262686642188) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12416458889) (lf 14631329882) (lf 9002902921859335503928) (lf 12416458889)) (node (lf 66524279136309) (lf 113254932742196) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 882806688410271800) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 120953527566348) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826967) (lf 1008885487811231760) (lf 1098993765584830546) (lf 1826967)) (node (lf 680003) (lf 138552827412566) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 666607512983797768) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 8117513229723985657876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9731907719) (lf 3293509) (lf 7305739406784581795878) (lf 9731907719)) (node (lf 8633913990596238000266) (lf 92363808997416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 113813078204559) (lf 103360468844556) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194667) (lf 7674728314962298044424) (lf 7584194667) (lf 7584194667))) (node (node (lf 10134659219) (lf 3219847) (lf 990906273405468720) (lf 10134659219)) (node (lf 133603213598867) (lf 1008900880974020652) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 134155384815652) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980628) (lf 115454224236556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698111123) (lf 6715371526736136437776) (lf 882808888305942588) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1135030259721961524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 909834883244310596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 7231871355800711905300) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 417827) (lf 9298140877041540218896) (lf 417827) (lf 417827)) (node (lf 43435608825863) (lf 1080987063388209224) (lf 43435608825863) (lf 43435608825863)) (node (lf 876645) (lf 6567707497755597504520) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 936842186350477348) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 107756703318052) (lf 90117)) (node (lf 88253503491431971867082756) (lf 6346436651858344083484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 8265123246295321624660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 7453151213295266594824) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756683911430455428) (lf 3375433) (lf 882796793678037030) (lf 756683911430455428)) (node (lf 26941055131661) (lf 1008898681950601256) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 108858027065356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630956) (lf 7453376393276635529224) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161207443) (lf 3473789) (lf 1098993765584617520) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 8265069181109560524844) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262509879316) (lf 1004410480183771174) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147479) (lf 936846584397053964) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 8043537100045640073232) (lf 9002947960054632546364) (lf 1286173)) (node (lf 103916399583387) (lf 116560447045686) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321755) (lf 990899676537126980) (lf 6510321755) (lf 6510321755)) (node (lf 139104664395965) (lf 846758097833033748) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597579) (lf 3326245) (lf 846777889042399268) (lf 1597579)) (node (lf 96218610196615) (lf 1008892084880834588) (lf 96218610196615) (lf 96218610196615)) (node (lf 6107553867) (lf 122604673400840) (lf 6107553867) (lf 6107553867)) (node (lf 1876069) (lf 945830694041714696) (lf 1876069) (lf 1876069))) (node (node (lf 1946296333) (lf 3539285) (lf 8117450191423830261802) (lf 1946296333)) (node (lf 59927477723149) (lf 8855364989270316662824) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416017) (lf 134148203995148) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 1098953083654602760) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 13087506460) (lf 9002893911361545863218) (lf 10537312389)) (node (lf 64325255864341) (lf 113261375242286) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 105015306240048) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836756623476) (lf 990895278289027084) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 121508719763613) (lf 95667175669776) (lf 936856481880997956) (lf 121508719763613)) (node (lf 33539064438813) (lf 8265123232001670463546) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241820701) (lf 1099000917913403462) (lf 6241820701) (lf 6241820701)) (node (lf 2105583) (lf 9002812830075578630164) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 945863679390810148) (lf 13221568645)) (node (lf 26940786663433) (lf 8265096193911231774748) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315480645) (lf 990896930509520904) (lf 7315480645) (lf 7315480645)) (node (lf 16040911015) (lf 846751500763267080) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706439) (lf 3473761) (lf 101162317971504) (lf 13892706439)) (node (lf 855780147877691534) (lf 7822203208151649861676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1080987069898670224) (lf 1004423673115541524) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880275) (lf 97859890610188) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 12215148598) (lf 846777892263657528) (lf 14429905047)) (node (lf 135802102669479) (lf 954865381221548084) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 882810542271004722) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 945866977925742604) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319067) (lf 9664266256) (lf 8117513259410799607882) (lf 1319067)) (node (lf 1135011022429847708) (lf 138552290541646) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1135030266232520860) (lf 122609640243282) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 7748515297854340235284) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 1098999263142838308) (lf 13356032135)) (node (lf 102816082665643) (lf 7895981175048344272936) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 93464864047116) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355549839528) (lf 7453313342881852227592) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 87970662170760) (lf 3277173) (lf 936857579513495600) (lf 87970662170760)) (node (lf 11216124826914660876304) (lf 11543314476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8929188018558074372242) (lf 111057050353700) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 93461709930508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 16912769148) (lf 8117513249515194957880) (lf 1269787)) (node (lf 1405189058262892584) (lf 138546787188788) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 138003542139091) (lf 101162318291000) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 801722100888141844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6509830173) (lf 9150512881256066826256) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450596896) (lf 882780298318807048) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3383707) (lf 91262686642212) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 115454224236580) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 8043537106642709839900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035941177349128326) (lf 9298239993616737894484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876163) (lf 666607518889443336) (lf 1876163) (lf 1876163))) (node (node (lf 5033517067) (lf 3162443) (lf 8117504232420335550502) (lf 5033517067)) (node (lf 59926403964965) (lf 102265856147496) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 122609103093772) (lf 5436465225) (lf 5436465225)) (node (lf 7449927727) (lf 8117477194329896861704) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 6936804531906789441586) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 8043744281021662281772) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443416787) (lf 105014501408806) (lf 16443416787) (lf 16443416787)) (node (lf 16712130803) (lf 882806686598234124) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569869) (lf 9297915697060171284496) (lf 1098981670956924988) (lf 51131384569869)) (node (lf 138001260109995) (lf 131953610063926) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 122608700719172) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606779068) (lf 936830091722620948) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1089541) (lf 3309863) (lf 936849882931986468) (lf 1089541)) (node (lf 100617059360903) (lf 10469572636) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 105012487553032) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852564549) (lf 747672308155727880) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3473751) (lf 1098971775352274986) (lf 1171471)) (node (lf 1417386) (lf 9298113868637915480104) (lf 1417386) (lf 1417386)) (node (lf 62128917192777) (lf 105013292957716) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323012656) (lf 828743699054886924) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 954848892909928580) (lf 819749701120606252) (lf 8117477217419641045042) (lf 954848892909928580)) (node (lf 64324987297813) (lf 123156980039726) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 108864469516336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693423836756607032) (lf 909834881834975244) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 990895282853224602) (lf 9150368766067990708240) (lf 9002956971651933814852) (lf 990895282853224602)) (node (lf 68723570810925) (lf 14362001480) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218715) (lf 1004423676739420234) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 7748461254658811691028) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 936857579513495588) (lf 2617319431)) (node (lf 31338833158153) (lf 9298122869240100470812) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315480589) (lf 122604674187272) (lf 7315480589) (lf 7315480589)) (node (lf 16712081639) (lf 936823494652854280) (lf 16712081639) (lf 16712081639))) (node (node (lf 26939175837705) (lf 3162467) (lf 909830483788398640) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 927836086473228332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1099000914557960212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 108856349065228) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237129) (lf 1335368) (lf 7674728341350577111096) (lf 1237129)) (node (lf 7010591510958326464662) (lf 14227767348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843415) (lf 1004418177570586674) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 945870276460675084) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826977) (lf 119856431841296) (lf 1098989367538319434) (lf 1826977)) (node (lf 516143) (lf 131955623329876) (lf 516143) (lf 516143)) (node (lf 778331) (lf 120953527591004) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 891794097328144404) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 40134925950983) (lf 3522875) (lf 882796790993518630) (lf 40134925950983)) (node (lf 129205167038635) (lf 9150359772062875484200) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 105015306240012) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 828737105475076104) (lf 7181262891) (lf 7181262891))) (node (node (lf 936836693155233928) (lf 3375481) (lf 1098987168514752560) (lf 936836693155233928)) (node (lf 92484965266054652776169490) (lf 119858310889516) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51132995625029) (lf 120959097602084) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 1098971775351734284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107144219) (lf 702640710196887568) (lf 9003002001051137835064) (lf 6107144219)) (node (lf 16711622825) (lf 1008922871206674484) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139035) (lf 882808887433527356) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329235005) (lf 891794094777729044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15100813469) (lf 9298113855443775946768) (lf 15100813469) (lf 15100813469)) (node (lf 125358554259650) (lf 138555109113976) (lf 125358554259650) (lf 125358554259650)) (node (lf 141302345474257) (lf 990866690986311688) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293449) (lf 936839987327189028) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 828760191729549348) (lf 1335429)) (node (lf 30239724199943) (lf 94568469331996) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 8855446079352376918102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 74770012209160) (lf 1892547) (lf 1892547))) (node (node (lf 13624369291) (lf 3457359) (lf 846770192460939306) (lf 13624369291)) (node (lf 26941055082509) (lf 117659019165736) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 122609640030220) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 8117504215927661133832) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 9002839868166017318962) (lf 10182981046450943836164)) (node (lf 29140480991253) (lf 9298167914032467279916) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785941) (lf 105014769352746) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 945857082320945164) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 774698305577123856) (lf 9002902928456405270596) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 113262180548666) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 1098959680723877908) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 882808885621522468) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 119857237147676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576127045770) (lf 860285394489851912) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1876165) (lf 747672312182259720) (lf 1876165) (lf 1876165))) (node (node (lf 5301985295) (lf 3391835) (lf 936846584397054000) (lf 5301985295)) (node (lf 26941189349415) (lf 9298140890235679752232) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353743) (lf 1004403881905946644) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990771) (lf 909808493555515404) (lf 1990771) (lf 1990771))) (node (node (lf 1237139) (lf 13087637548) (lf 9002947954557074407474) (lf 1237139)) (node (lf 30239992635415) (lf 927837185985019950) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 122610311200816) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 107759387836428) (lf 16712130745) (lf 16712130745))) (node (node (lf 270359) (lf 954842291477315600) (lf 936857581392625734) (lf 270359)) (node (lf 103916399599773) (lf 16643981384) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053766813) (lf 1098989367538212938) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 7231970434992514236436) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 990902974870536228) (lf 9597689991)) (node (lf 11342766217) (lf 6420241649148895789096) (lf 11342766217) (lf 11342766217)) (node (lf 7315628113) (lf 105013292728332) (lf 7315628113) (lf 7315628113)) (node (lf 16175112361) (lf 1098953083654111240) (lf 16175112361) (lf 16175112361))) (node (node (lf 44533509529617) (lf 3285391) (lf 1098981670956531760) (lf 44533509529617)) (node (lf 26941189333009) (lf 1008900880973856812) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020456222074355730) (lf 105015708942372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 120952453365772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416360585) (lf 14228676692) (lf 9002893914660080746552) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 16107044916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040021) (lf 1099000916571226162) (lf 2040021) (lf 2040021)) (node (lf 16980599019) (lf 990907372917112844) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826971) (lf 138548129792016) (lf 1098992666073202768) (lf 1826971)) (node (lf 565315) (lf 123159664394326) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 134153237332076) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 8117504222524730900500) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 1098969576328527910) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 819747494782468136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 101161445556236) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 7674692286165279014920) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3473785) (lf 111057922768944) (lf 5570207763)) (node (lf 102816619585683) (lf 138550008840236) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 7248535588) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 108856349163532) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 7674728343549600366652) (lf 12550643867)) (node (lf 67623924949019) (lf 1008926169741606964) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407790235) (lf 891820484734795844) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852565098911132447113276) (lf 81371108507668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 9150548910053085855760) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1117009263874179144) (lf 1630279) (lf 1630279)) (node (lf 17248821409) (lf 6124985639985762959368) (lf 17248821409) (lf 17248821409)) (node (lf 3408145) (lf 93461709930532) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 936846584397053988) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 9297933718055750565916) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101424440460528091144) (lf 9298167939321234718810) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1925283) (lf 882780298319003656) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888523) (lf 3293523) (lf 7231925411090868355114) (lf 24740957888523)) (node (lf 59926672416781) (lf 136350717116456) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412305) (lf 12818677772) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 945830695786921992) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981059645553156100) (lf 10939924496) (lf 7674728338052042227762) (lf 10182981059645553156100)) (node (lf 33538930286613) (lf 1008901980485484590) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832803989) (lf 990896932791222314) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 882808885621522444) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 8264916043329066860560) (lf 909834884116725828) (lf 121506572230805)) (node (lf 1548349) (lf 123157785346106) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 108858899685446) (lf 8389402717) (lf 8389402717)) (node (lf 974959) (lf 7305712375291212873748) (lf 974959) (lf 974959)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 1098981670956531748) (lf 2483200005)) (node (lf 26940786663461) (lf 138548935098396) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241787979) (lf 882810539452432392) (lf 6241787979) (lf 6241787979)) (node (lf 2023655) (lf 8117333079141820743688) (lf 2023655) (lf 2023655))) (node (node (lf 13892722831) (lf 3318163) (lf 882806686598234160) (lf 13892722831)) (node (lf 96218744414351) (lf 9150666016837537234984) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430990) (lf 1004411578487455764) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577896691) (lf 81371108376588) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 426019) (lf 9003001997752602951730) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 12214255668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650887) (lf 134148203995184) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 990900775847247884) (lf 16712114361) (lf 16712114361))) (node (node (lf 778267) (lf 100065222246416) (lf 9003002008747719229510) (lf 778267)) (node (lf 103916332482716) (lf 119860592590926) (lf 103916332482716) (lf 103916332482716)) (node (lf 139103053717661) (lf 1098992666073096272) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 9002857866071852417044) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 1098992666072973348) (lf 11208351879)) (node (lf 32438747504683) (lf 94569274638376) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241689613) (lf 6375637004) (lf 6241689613) (lf 6241689613)) (node (lf 1117024664420122792) (lf 8117369107938839773192) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 945863679390810160) (lf 82209907429036952849072136)) (node (lf 62125695672361) (lf 7822239236948668891180) (lf 62125695672361) (lf 62125695672361)) (node (lf 133605092909203) (lf 107758515421220) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582258228) (lf 882796790993436684) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1319049) (lf 15033720928) (lf 909828287046959160) (lf 1319049)) (node (lf 66524279136297) (lf 116553870278708) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 1004410481391730744) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1098999263142838284) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564815) (lf 1080943082922901520) (lf 1098999263142969436) (lf 1564815)) (node (lf 1614019) (lf 123159932829786) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695248) (lf 74769206706184) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3260675) (lf 9002956945263654748180) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11342520455) (lf 3342661) (lf 7674674288259443916838) (lf 11342520455)) (node (lf 8633913991695749628042) (lf 927833887449972776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 107764957872140) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389533805) (lf 7748515291257270468616) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3375485) (lf 114356457701424) (lf 10403094675)) (node (lf 837769598262853778) (lf 1080958476085690412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 860285396503117862) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982748884) (lf 120952453464076) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550627467) (lf 6862945479326081286160) (lf 9002893916859104002108) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1135039055815114804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 1004413780731969604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 7748380189865518874644) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1368227) (lf 8855446040869469945872) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 1135030259721961544) (lf 56630687899719) (lf 56630687899719)) (node (lf 942181) (lf 6789068426640514777096) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 93465736462372) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 108856349163556) (lf 155653)) (node (lf 88255274414894044227608610) (lf 756690502795198492) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118211393151111) (lf 8855419056655101018196) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 7674512142180183867400) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3424585) (lf 9002893904764476096550) (lf 1138699)) (node (lf 59926672416811) (lf 1080956277062271016) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 122608834625548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 8117459179931387346952) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3506557) (lf 120953527566384) (lf 12013756563)) (node (lf 33538930286643) (lf 8265096202707324796972) (lf 33538930286643) (lf 33538930286643)) (node (lf 12544308438262509764628) (lf 945860936248999974) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 990889780730806284) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 8264898028930557345808) (lf 9002956967253887303740) (lf 33537050976269)) (node (lf 138001394393259) (lf 117659958689846) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057755) (lf 1004423676336767044) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 882786895388868628) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335443) (lf 3162407) (lf 882806686598234148) (lf 1335443)) (node (lf 127005338443943) (lf 1134992876326256668) (lf 127005338443943) (lf 127005338443943)) (node (lf 7181295691) (lf 666607515869544456) (lf 7181295691) (lf 7181295691)) (node (lf 7852630117) (lf 990866690986508296) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020038157) (lf 3359063) (lf 882798992701292586) (lf 3020038157)) (node (lf 90673421238059478307602444) (lf 8265096200508301541416) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7584096337) (lf 134155384815628) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 81366276538380) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295474325) (lf 13087604776) (lf 8117459203021131530290) (lf 14295474325)) (node (lf 33538661720085) (lf 116559910174766) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 105015708942384) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515448) (lf 103361341259788) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730837) (lf 783705504831881232) (lf 9002947964452679057476) (lf 121508719730837)) (node (lf 68723570860077) (lf 8855419042361449857082) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 945866978798223434) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 6936804515414115024916) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 990899676335603748) (lf 13221666949)) (node (lf 31338833174537) (lf 8043744272225569259548) (lf 31338833174537) (lf 31338833174537)) (node (lf 5033730061) (lf 1004423672310235144) (lf 5033730061) (lf 5033730061)) (node (lf 16577781959) (lf 882780298319101960) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892968591) (lf 3490145) (lf 1098979471933243440) (lf 13892968591)) (node (lf 1071961176664260774) (lf 837764092583641132) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131956429430928) (lf 81371108990996) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577880243) (lf 101158828146700) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 13087719478) (lf 9002857885863061717048) (lf 10134659209)) (node (lf 100617327796375) (lf 1008908577555300404) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711868629) (lf 882803389875388466) (lf 16711868629) (lf 16711868629)) (node (lf 2039993) (lf 990902974870536204) (lf 2039993) (lf 2039993))) (node (node (lf 1319063) (lf 113259361976336) (lf 945866979670638666) (lf 1319063)) (node (lf 138551150084252) (lf 117661971955796) (lf 138551150084252) (lf 138551150084252)) (node (lf 1135028616763703452) (lf 1098993765584724050) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 8117450179329202356244) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 134148204101668) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 8043555127638289121320) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929465414) (lf 122606955347980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 7674674271766769500168) (lf 1925227) (lf 1925227))) (node (node (lf 936836693155233928) (lf 3309941) (lf 945864778902454320) (lf 936836693155233928)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 122609103093796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 882798990016725004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946378259) (lf 16913031292) (lf 945857084065988664) (lf 1946378259)) (node (lf 12416639145) (lf 1008919572671742004) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 122607895412792) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 828743699055018004) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 8043735258429244735504) (lf 6509830161) (lf 6509830161)) (node (lf 5704851525) (lf 138553498501216) (lf 5704851525) (lf 5704851525)) (node (lf 15101305041) (lf 909801896485683208) (lf 15101305041) (lf 15101305041)) (node (lf 3408135) (lf 801731996492808228) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 120952453464100) (lf 1106053)) (node (lf 1368103) (lf 8264898035527627112476) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 8265123247394833252438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 9002677715489687502856) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3359055) (lf 936839989206581286) (lf 11476787339)) (node (lf 59927477723179) (lf 11274879016) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223439) (lf 114355585286156) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 909801898767892488) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 3408255) (lf 7231952437086679138354) (lf 1220629)) (node (lf 33538661834789) (lf 8265123224305089069100) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295916693) (lf 122606687453222) (lf 14295916693) (lf 14295916693)) (node (lf 16712130791) (lf 891813885987192844) (lf 16712130791) (lf 16712130791))) (node (node (lf 85835946946058649289785356) (lf 774698304234946576) (lf 7674737355146901635140) (lf 85835946946058649289785356)) (node (lf 138001260109979) (lf 136351656640566) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294557) (lf 1098986074036666436) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054572732) (lf 945837291111579668) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 872488965) (lf 3408169) (lf 990893079265738788) (lf 872488965)) (node (lf 127005875364007) (lf 113260167282716) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 122604673597448) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852564517) (lf 6789149491433807593480) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154255887) (lf 3490135) (lf 828760191729549360) (lf 3154255887)) (node (lf 12617883818) (lf 8855401018067335692328) (lf 12617883818) (lf 12617883818)) (node (lf 53331750363153) (lf 122605479002132) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194321) (lf 846758097832804364) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 11543085091) (lf 909824988512075826) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 122608834625584) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 936856480001851404) (lf 16712130805) (lf 16712130805))) (node (node (lf 990895282651873428) (lf 9664102416) (lf 990899677409542212) (lf 990895282651873428)) (node (lf 68723570810909) (lf 14630469704) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977949) (lf 111063493083210) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 8117396136133673811988) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 945864778902454308) (lf 4764803079)) (node (lf 31339370061833) (lf 8265123215508996046876) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241787973) (lf 1098983321566609416) (lf 6241787973) (lf 6241787973)) (node (lf 16175128745) (lf 945830694041813000) (lf 16175128745) (lf 16175128745))) (node (node (lf 44531361882121) (lf 3309923) (lf 936852081955274800) (lf 44531361882121)) (node (lf 26941189365801) (lf 954857684640104492) (lf 26941189365801) (lf 26941189365801)) (node (lf 102157552558725185994768402) (lf 105014500835364) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 111055640756236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515671) (lf 1597512) (lf 7748515317645549535288) (lf 1515671)) (node (lf 9076653869361651925158) (lf 14362001460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040023) (lf 1004423675128807474) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 990906273405468684) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269911) (lf 123154966773776) (lf 945870278205522000) (lf 1269911)) (node (lf 1564859) (lf 136353669906516) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 122610311331932) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 9002902902068126203924) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 40134926016521) (lf 3277117) (lf 936839987327270950) (lf 40134926016521)) (node (lf 102816082649227) (lf 9297933724652820332584) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967755) (lf 97862910623756) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 9002839845076273135624) (lf 16040943819) (lf 16040943819))) (node (node (lf 114359947894920) (lf 3408249) (lf 936859778536783920) (lf 114359947894920)) (node (lf 92487031319406406334308386) (lf 123156845821996) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045651) (lf 120952655151140) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 101158828245004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107389979) (lf 85771570872336) (lf 1098979471933669432) (lf 6107389979)) (node (lf 136351858475176) (lf 1080980466318344244) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003407855819) (lf 990896933999181884) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 936830091722522644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319057) (lf 8043744265628499492880) (lf 1319057) (lf 1319057)) (node (lf 116561454579844) (lf 1008919572671742024) (lf 116561454579844) (lf 116561454579844)) (node (lf 123709890896033) (lf 74774038544392) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 990883183660941348) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 846774590507466788) (lf 1597573)) (node (lf 56628540203047) (lf 774704902646890524) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 9150593984532266614870) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 801715503818375176) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3490127) (lf 990885382684278826) (lf 13624500363)) (node (lf 59926672416805) (lf 119858042454056) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434569) (lf 120959097602060) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194287) (lf 936823496532164616) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981059645553156114) (lf 3539327) (lf 9002857882564526833714) (lf 10182981059645553156114)) (node (lf 64324987412517) (lf 9298276000423524368428) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 860288695306485802) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 990893079265738764) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 7600833256674315042832) (lf 7674755369545411149892) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 116560715481146) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321749) (lf 990900782491205702) (lf 6510321749) (lf 6510321749)) (node (lf 1056879) (lf 6789203541226405904404) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 936852081955274788) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 123155772080156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 860288693024784392) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443547845) (lf 9002758780282980319240) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 3440987) (lf 990889780730806320) (lf 9731956875)) (node (lf 61026184060971) (lf 8855446054063609479208) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085573265) (lf 1004406080929234964) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679251) (lf 936830091722391564) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237127) (lf 1080958479508570156) (lf 8117513246216660074546) (lf 1237127)) (node (lf 93696104730989123407855654) (lf 1008901980485648430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134471) (lf 12818677808) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 1098986069003108364) (lf 17249018101) (lf 17249018101))) (node (node (lf 270351) (lf 1008885487811067920) (lf 9002947965552190685254) (lf 270351)) (node (lf 139100906021037) (lf 16912449608) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218709) (lf 990906273606893648) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023615) (lf 7674692292762348781588) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 111057922768932) (lf 10134560903)) (node (lf 12416524425) (lf 774711498374479912) (lf 12416524425) (lf 12416524425)) (node (lf 6241787917) (lf 81370235961356) (lf 6241787917) (lf 6241787917)) (node (lf 16711983273) (lf 6789203534629336137736) (lf 16711983273) (lf 16711983273))) (node (node (lf 82209907356971112272592904) (lf 3408241) (lf 891820483057057840) (lf 82209907356971112272592904)) (node (lf 62125695688745) (lf 1080958476085526572) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410953392339) (lf 122607894986788) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 7248052236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220745) (lf 14362632278) (lf 7674737348549831868472) (lf 1220745)) (node (lf 1515577) (lf 16643981364) (lf 1515577) (lf 1515577)) (node (lf 2040033) (lf 1004406083345154104) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 115455969345548) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237135) (lf 927820693310603280) (lf 990907373990936658) (lf 1237135)) (node (lf 581699) (lf 131955757547606) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 134148204101727) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281824) (lf 936830093601931284) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 9740205152082650513412) (lf 3195205) (lf 7231925408891845099558) (lf 9740205152082650513412)) (node (lf 8633913991695816810658) (lf 837761893560385576) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405666967695) (lf 122607894986764) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 9002857859474782650376) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570256915) (lf 3506553) (lf 1098989367538040880) (lf 5570256915)) (node (lf 133603213631667) (lf 927836086473392172) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 14966161444) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863572) (lf 111055640854540) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14698127515) (lf 6346436645261274316816) (lf 7748515319844572790844) (lf 14698127515)) (node (lf 94902964506261946789871642) (lf 1135026961187029044) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 1004411581708681284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 1098959680723779604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 319523) (lf 9298122862643030704144) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 1135023662652096584) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445746397716005126304) (lf 6272559592575707807752) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457297) (lf 846770192460890148) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 990889780730806308) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 95667980976156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224663142154248) (lf 9298276037806919712880) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1990851) (lf 891787497707962376) (lf 1990851) (lf 1990851))) (node (node (lf 1946263563) (lf 3342675) (lf 846770195682263082) (lf 1946263563)) (node (lf 33538124849165) (lf 138549740404776) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 7248535564) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 9002956938666584981512) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 13087408144) (lf 7748515314347014651954) (lf 10537312403)) (node (lf 64325524332597) (lf 100067235512366) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443416773) (lf 1004423674591936554) (lf 16443416773) (lf 16443416773)) (node (lf 9150697582724241866934) (lf 909830483788398604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730843) (lf 8855211853688846254096) (lf 9002920942854914785348) (lf 121508719730843)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321693) (lf 122608834936902) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 7674647256766074994708) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 891820483057057828) (lf 4630683653)) (node (lf 31338833174565) (lf 954848888547246108) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529803) (lf 882780300131205128) (lf 7315529803) (lf 7315529803)) (node (lf 1892551) (lf 765686710691774472) (lf 1892551) (lf 1892551))) (node (node (lf 11745222795) (lf 3375457) (lf 891813885987192880) (lf 11745222795)) (node (lf 131403384971431) (lf 9298275998224501112872) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329751184) (lf 909808494965243924) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846332147) (lf 1098959680723648524) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 1335348) (lf 1098976173398786098) (lf 14429642899)) (node (lf 101717107957927) (lf 954863182198259764) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 134155384815664) (lf 14430036119) (lf 14430036119)) (node (lf 16712114361) (lf 108858899480588) (lf 16712114361) (lf 16712114361))) (node (node (lf 188431) (lf 8264961079325340647440) (lf 1098987168515063878) (lf 188431)) (node (lf 138551150198956) (lf 123159127523406) (lf 138551150198956) (lf 138551150198956)) (node (lf 1135030266232520916) (lf 990907373118521426) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105473) (lf 7305793440084505690132) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 990907372917112868) (lf 13355835527)) (node (lf 32438747488267) (lf 774711499716657192) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315431437) (lf 14965571596) (lf 7315431437) (lf 7315431437)) (node (lf 131956832239784) (lf 801715507710803976) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 990899676335603760) (lf 82209907429036952849055752)) (node (lf 62125695672337) (lf 102266124582956) (lf 62125695672337) (lf 62125695672337)) (node (lf 133605361344659) (lf 122608700391460) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434528969722038816768052) (lf 936839987327189004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1515681) (lf 15033983072) (lf 9002920936257845018680) (lf 1515681)) (node (lf 66524279119913) (lf 119852807815220) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961242) (lf 891817741928415288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 134148204101644) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826959) (lf 1116971880478736400) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 136354072559706) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600452128) (lf 74770012012552) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3285391) (lf 990873289130475540) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907717) (lf 3162439) (lf 828753598149492774) (lf 9731907717)) (node (lf 1417261) (lf 954855485616848936) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 107758515421196) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 8117450172732132589576) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3391869) (lf 1098992666072973360) (lf 12013707411)) (node (lf 1089973376620322978) (lf 1116987273641525292) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 860288695038050342) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 7248150540) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 92368640737296) (lf 7674737350748855124028) (lf 14698111115)) (node (lf 103916399648939) (lf 102266795671606) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 936856481008582724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 9002758786880050085908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1400995) (lf 9298167898639304491024) (lf 1400995) (lf 1400995)) (node (lf 56630687883271) (lf 1135043453861691464) (lf 56630687883271) (lf 56630687883271)) (node (lf 876647) (lf 6936642379230459625480) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 97859890708516) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 111055640854564) (lf 155655)) (node (lf 88255274378863047984037892) (lf 92369446043676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865442498) (lf 9298167936022699835476) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925349) (lf 7748299118475156291592) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3457353) (lf 7674737338654227218470) (lf 2885787659)) (node (lf 33538124898341) (lf 1134999473396023336) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 111063492804620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 891787500258377736) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 3539325) (lf 1098999263142838320) (lf 14161240211)) (node (lf 31339638579237) (lf 9150539918246993887276) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832804051) (lf 1004418176765280294) (lf 14832804051) (lf 14832804051)) (node (lf 7986798679) (lf 1098976173398310924) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237020685) (lf 8855193839290336739344) (lf 990895279363031100) (lf 51129237020685)) (node (lf 138001394393243) (lf 119858981978166) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555816989) (lf 107764958199876) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 891794094777827348) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1597587) (lf 3211559) (lf 891813885987192868) (lf 1597587)) (node (lf 100616656707719) (lf 100066027552796) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302214667) (lf 666607518017028104) (lf 5302214667) (lf 5302214667)) (node (lf 7315693637) (lf 74774038741000) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020136461) (lf 3408215) (lf 7674737340853250474026) (lf 3020136461)) (node (lf 12617883818) (lf 8855392010868080934952) (lf 12617883818) (lf 12617883818)) (node (lf 6510223377) (lf 122605478903828) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161132323242064) (lf 81367081844748) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14295408773) (lf 1080956280485314600) (lf 891810590002561074) (lf 14295408773)) (node (lf 64325524299813) (lf 117659421818926) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206549) (lf 107764957872176) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693419988264583224) (lf 1098981670956531724) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 846764701413228692) (lf 7895990169053459496976) (lf 8117513256112264724548) (lf 846764701413228692)) (node (lf 68723570860061) (lf 13825065032) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369885) (lf 990902981514461258) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 7231952420594004721684) (lf 2105535) (lf 2105535)))) (node (node (node (lf 107762072748165) (lf 3162419) (lf 107759387836452) (lf 107762072748165)) (node (lf 31339370061861) (lf 8265105201110486532124) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315628107) (lf 105012488142856) (lf 7315628107) (lf 7315628107)) (node (lf 16577781927) (lf 891787497708060680) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 882808885621522480) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 11543150636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 122605479493652) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 103358119837708) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416376981) (lf 12483584058) (lf 7305793459875714990136) (lf 12416376981)) (node (lf 135801968418983) (lf 589876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761493) (lf 1004410480989077554) (lf 1761493) (lf 1761493)) (node (lf 2056315) (lf 111057922768908) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 116557896908816) (lf 990902975944425546) (lf 1319055)) (node (lf 516155) (lf 119860995244116) (lf 516155) (lf 516155)) (node (lf 1135030266232471708) (lf 1099000918718709842) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034785) (lf 882786898073387028) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3440955) (lf 801731996492890150) (lf 1122313)) (node (lf 129204361732267) (lf 8264916056523206393896) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929465358) (lf 12818186252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 7748461248061741924360) (lf 7315742795) (lf 7315742795))) (node (node (lf 114358941237384) (lf 3342709) (lf 990900775847247920) (lf 114358941237384)) (node (lf 32439284441139) (lf 116559775957036) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 122609505796132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 936842186350477324) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378251) (lf 6198808649475800924176) (lf 9002956965054864048184) (lf 1946378251)) (node (lf 136901614297257) (lf 1080977167783411764) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003542139083) (lf 1098983324787834936) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 846758097832935444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319069) (lf 8265096187314162008080) (lf 1319069) (lf 1319069)) (node (lf 55531042054213) (lf 136355548954736) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821469) (lf 936823494652559368) (lf 17248821469) (lf 17248821469)) (node (lf 3457287) (lf 828753594659684388) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 7248150564) (lf 1138821)) (node (lf 30239724216359) (lf 9297915703657241051164) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 8855419057754612645974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 747672307484622856) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3408207) (lf 9002956955159259398182) (lf 13624270987)) (node (lf 59926403964941) (lf 113260972589096) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965263) (lf 115461539381260) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 9002920909869565952008) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801187861) (lf 3441023) (lf 7305739413381651562546) (lf 46732801187861)) (node (lf 33538661834773) (lf 9298140892434703007788) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330785989) (lf 1098983323579875366) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 909828284765110284) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127537679366701088780) (lf 6862963493724590800912) (lf 7748524331441874059332) (lf 85837127537679366701088780)) (node (lf 138001260044443) (lf 138550679928886) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369947) (lf 1098986069003329604) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609204125884) (lf 990873288056373268) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 101162317971492) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 116558702215196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173398212802) (lf 860278797419986952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 6778560549) (lf 7674593206973476683784) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301739535) (lf 3539287) (lf 846774590507466800) (lf 5301739535)) (node (lf 1540269) (lf 8265123222106065813544) (lf 1540269) (lf 1540269)) (node (lf 62127843385361) (lf 860285395295158292) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952529) (lf 882786895388639244) (lf 17248952529) (lf 17248952529))) (node (node (lf 5838659591) (lf 11544059948) (lf 8117504239017405317170) (lf 5838659591)) (node (lf 1499191) (lf 136351119769646) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 111063492804656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130805) (lf 945863679390810124) (lf 16712130805) (lf 16712130805))) (node (node (lf 990895282853224596) (lf 79169669464080) (lf 9003002007648207601732) (lf 990895282853224596)) (node (lf 68723570745373) (lf 15033172040) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766869) (lf 111057922941002) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056383) (lf 828743702544842772) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 108858899480612) (lf 4765048839)) (node (lf 10920724719606218129416) (lf 9298140883638609985564) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7315529797) (lf 1098953083654496264) (lf 7315529797) (lf 7315529797)) (node (lf 16711999657) (lf 990866690986606600) (lf 16711999657) (lf 16711999657))) (node (node (lf 44533509398541) (lf 3342691) (lf 990895278289027120) (lf 44533509398541)) (node (lf 26941189365777) (lf 963864884029063212) (lf 26941189365777) (lf 26941189365777)) (node (lf 102158438002440724053245970) (lf 12818186276) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 114354578292748) (lf 2007157) (lf 2007157))) (node (node (lf 10805747849) (lf 13825761358) (lf 8117450199120411656248) (lf 10805747849)) (node (lf 9076653869361651925142) (lf 14630469684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 105015306715186) (lf 16711950549) (lf 16711950549)) (node (lf 8255135803) (lf 114356457701388) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269903) (lf 131951059927056) (lf 990906274479308880) (lf 1269903)) (node (lf 1564855) (lf 138552693194836) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 1098999263142862940) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 8117477200926966628372) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 990883183661023270) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 783718697629237288) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300559) (lf 122607492284428) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 7231970428395444469768) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3424633) (lf 945866977925742640) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 131952938975276) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 122610311200804) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 103358119936012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537361555) (lf 702640711539064848) (lf 7305793462074738245692) (lf 10537361555)) (node (lf 1531963) (lf 1135023662652096564) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 105015977803836) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 945837291111481364) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1843361) (lf 8265105194513416765456) (lf 1843361) (lf 1843361)) (node (lf 125357547602052) (lf 1080977167783411784) (lf 125357547602052) (lf 125357547602052)) (node (lf 17248821457) (lf 1098953083653816328) (lf 17248821457) (lf 17248821457)) (node (lf 3178765) (lf 91266713174052) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 882803388063301668) (lf 1138823)) (node (lf 56628003266567) (lf 8043555121041219354652) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120437257) (lf 9298167937122211463254) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 828737101985251336) (lf 1990891) (lf 1990891))) (node (node (lf 909820593553129611) (lf 3162451) (lf 93465736511530) (lf 909820593553129611)) (node (lf 33538393350157) (lf 123156577386536) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523123217) (lf 120952655151116) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943823) (lf 9002947931467330224136) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981059645083369476) (lf 774698303698001936) (lf 7305793456577180106802) (lf 10182981059645083369476)) (node (lf 64324987412501) (lf 11677368366) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832804037) (lf 882810541734133802) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 101162317971468) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736230924) (lf 7895981161854204739600) (lf 7748542345840383574084) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 117660227125306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057749) (lf 1004423676470984774) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 6936777493816350752788) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 990895278289027108) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 131951865233436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1004403881100640264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 765686706665242632) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3490139) (lf 1098976173398310960) (lf 9731956871)) (node (lf 91277957943850287122169870) (lf 9150593959243499175976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595473) (lf 882786897200971796) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 945837291111350284) (lf 7852679219) (lf 7852679219))) (node (node (lf 1499287) (lf 1135001675037114412) (lf 945853785531105330) (lf 1499287)) (node (lf 93696104730989123407855638) (lf 8265069182209072152622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650899) (lf 7248535600) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 936857579513495564) (lf 17249018101) (lf 17249018101))) (node (node (lf 221207) (lf 1080943082922737680) (lf 945864780647383110) (lf 221207)) (node (lf 139100906021021) (lf 116562057658446) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890928797) (lf 1004423677142073424) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958111) (lf 8117414150532183326740) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 990906273405468708) (lf 11208302727)) (node (lf 101166412513416) (lf 6715389554328785485864) (lf 101166412513416) (lf 101166412513416)) (node (lf 7315529741) (lf 122605478772748) (lf 7315529741) (lf 7315529741)) (node (lf 16712081577) (lf 7231925392399170682888) (lf 16712081577) (lf 16712081577))) (node (node (lf 82209907429028706310520840) (lf 3441009) (lf 909834881834975280) (lf 82209907429028706310520840)) (node (lf 62125695688721) (lf 1135001672419278892) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361361107) (lf 122608163455012) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329169461) (lf 134148203511820) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1515669) (lf 14362894422) (lf 891813888537444408) (lf 1515669)) (node (lf 31339772813353) (lf 16912449588) (lf 31339772813353) (lf 31339772813353)) (node (lf 136354475983060) (lf 882810542673657912) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980598971) (lf 1098993765584617484) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564823) (lf 954842291477479440) (lf 9003002015344788996178) (lf 1564823)) (node (lf 614467) (lf 136353804124246) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 134155384815724) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 9002947938064399990804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083120300036) (lf 3260741) (lf 7231952430489609371686) (lf 9740205152083120300036)) (node (lf 8633859947400709554314) (lf 11274715176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532717255) (lf 105015977410572) (lf 131405532717255) (lf 131405532717255)) (node (lf 1126030764498567338) (lf 7453367386077380771848) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5570453523) (lf 3187075) (lf 945870276460675120) (lf 5570453523)) (node (lf 133602945163411) (lf 954857684640268332) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045637) (lf 134148203995172) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117027414004498644) (lf 114354578391052) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550627475) (lf 756683905725431824) (lf 8117450201319434911804) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 1080987063388209204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 909834889686761540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 747678905225494548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 352291) (lf 8265123208911926280208) (lf 352291) (lf 352291)) (node (lf 56630151028807) (lf 1008926169741606984) (lf 56630151028807) (lf 56630151028807)) (node (lf 843877) (lf 666607514862911496) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 882798990016725028) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 97863783039012) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 10469408796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477224663142137864) (lf 105012487356424) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1990819) (lf 909801896485879816) (lf 1990819) (lf 1990819))) (node (node (lf 3020005387) (lf 3424597) (lf 9002857878166480322602) (lf 3020005387)) (node (lf 59927477723173) (lf 1008898681950765096) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223433) (lf 14966161420) (lf 6510223433) (lf 6510223433)) (node (lf 16040714415) (lf 990866692060708872) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408787) (lf 774708756574732316) (lf 8117450195821876772914) (lf 14295408787)) (node (lf 31339638464533) (lf 102266258800686) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295802005) (lf 105014769844266) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 936852081955274764) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638229) (lf 9150359758868735950864) (lf 7748569367438147846212) (lf 103914654638229)) (node (lf 33539064504349) (lf 136351925076026) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 1098987173548294214) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 8117369114535909539860) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 909834881834975268) (lf 4630814725)) (node (lf 22542605918217) (lf 1008892084880998428) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436432397) (lf 1004410478170505224) (lf 5436432397) (lf 5436432397)) (node (lf 1892519) (lf 9002776794681489833992) (lf 1892519) (lf 1892519))) (node (node (lf 13892706443) (lf 3408225) (lf 936849882931986480) (lf 13892706443)) (node (lf 131403384971407) (lf 783720896652492844) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422773392) (lf 1004418175557320724) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 93461307228172) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 548916) (lf 7674692312553558081592) (lf 12282159239)) (node (lf 135802102669491) (lf 1008906378532012084) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 860288695843356722) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105593) (lf 1098987168514752524) (lf 2105593) (lf 2105593))) (node (node (lf 778263) (lf 9150404794865009737744) (lf 8117504252211544850506) (lf 778263)) (node (lf 138551150198940) (lf 131955220676686) (lf 138551150198940) (lf 138551150198940)) (node (lf 1008927827197329564) (lf 1004423677276291154) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 7453367392674450538516) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 1098993765584617508) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 7600833269868454576168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315628045) (lf 122606686879756) (lf 7315628045) (lf 7315628045)) (node (lf 136354878750888) (lf 9002812823478508863496) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 114908697059465) (lf 3539313) (lf 107759387836464) (lf 114908697059465)) (node (lf 62125695639569) (lf 8264979109117012951084) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206034056162730178) (lf 108864469516324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676543674628493180980) (lf 91266713174028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1515657) (lf 16107724912) (lf 936849884811231288) (lf 1515657)) (node (lf 1405154423445291048) (lf 123151745351732) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 104576584825608357357895706) (lf 1004411580903374904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 747678904554389524) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627507527822) (lf 8265069165716397735952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 138553095848026) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695200) (lf 828737101985054728) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 9003001981259928535060) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11342520453) (lf 3293511) (lf 7674728331454972461094) (lf 11342520453)) (node (lf 26941055131685) (lf 963862685005807656) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 122608700391436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194605) (lf 882780301003620360) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 3416479) (lf 990907372917112880) (lf 14161191059)) (node (lf 1089971177395601554) (lf 7896134299634698403884) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12544308438262509879364) (lf 882810541465698342) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147507) (lf 134148203610124) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698373275) (lf 756683907067609104) (lf 909830486070214716) (lf 14698373275)) (node (lf 103916399648923) (lf 12214403126) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 945863680263340100) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 801722100888240148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1466531) (lf 9150666003643397701648) (lf 1466531) (lf 1466531)) (node (lf 98530627489893313900199942) (lf 8043744299713359953998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942183) (lf 7231790284410349322248) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 101158828245028) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p39681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157298ec1ed02c14c6e3ab83928bc717242f143f180860fc298cc5d50ba2155a98bc63f0cbd4c56348868f0c414c4e1e7813706954c460f18599261f17243e385df261b1c8c985c8c111df23c447753098b92078c2cc85dea60f110c22e8f48a3af3f7c8d784f323ad4c163d087a90f09423e1e9803d022e4adc1f444e38d96138a842c7cd0f0d3df67be908f09e64212981cccb1b8e13cc6c853019f764614279917aa5ff43847c984f32205138e08484e2a5fb1f3492f92ef0c413c867908ead09e63c6a97dc3df0cea18821cac3cd07294be60e181cd02c120de4378836a5ef072c0ec8160a5eb03fc27252f380ae08d2978c5d30baa137a977c6470c861eea976c26307250bbe0fc82eea5d7079c0b052e985ae2cba973c29905463b02972c3e101fe138a971c7570729497e3e6925ea5c30f8427147eb91761faa96fc13706a14b761ee863d0815118e87590f508c643f296dc1fb0c7e08c21cbc3cd072d4b661e68757072d4b5e0b981aaa5ab19d404a8278a5a716e426252d18f7e1b4c3b752cf83d203a2164c3d105914b36065897ca5970b14964c69d0d321882963c1f7010e0982962d2c5258e3cc42218f58a58f4b1496384411e654b1e22392c59e8e3d1422c8f2aa5871154228843f23314b0622484452359022e0fb808b04c121e645d8878a57f03cc01d832b09ea48c495ed22b022d200645d8800a5771e0c95cc5190de94ade43d880390de200a95ace991d4213c473e52b388b2116c6f652b18c1e18443b147e38c921f8a957c10f03214ab634483cb05ae02b415b52ab8f821d2c33d858f0ee21aa447e88ff11a94aa605c80e8a54f17243e484b10bc14a96314866903ee021c921825f105e2062951d0030d4a4102950c0ed0ff54a7e94187cb0f754a761ee85d70baa103a423c7330e821eea076c8f7108d039e07681c701cd4a6e16a89a2a53302ec0725297a52e18b431491b0a52f411c3129048a52b09241218fe8a527400c11f906aa5234a448d1862b23a54a46312862723494a3e08484e6866f0f2419b48758fd221d2946c029240a0bdc1a7528b82ea05c4218483d921620f2944c5c90bc2063c943c8bf250b23fc40352838ea61d443105281a01241b411f8e4a846707ec11947e383f61f8a93fd0fb088643b2938d27d234649c48ca527da4fa11142218f4ea4fb470422e8f40a4f719c4219842f00421d643105279847e416293bc1b901b149d63aa85b30f1549ce0b5855ea4e3112c2218f2c8907175c0628482a4df1d6426b8578a4db39e474a845d1bcd49ae3e587bb0ea219c43105269a4d2468c22d8f4ea4d3116422f8f2ca4cf423422e8edca4cb3d348e7845d2341231646388c4a4c71d3c0b68378a4c30f343af925f8d1e1eea92ec5d3079a1d843dd43ef808a0fba92dc6eb0f114966365810905fd06be35d86210e1a1bda0d6c1ad038606ba92bc31709fa03c408c5255840e01cc929c81b0fd323e43f452518d2a1ac2927c327053e082a926c04d00e9492e3ab87baa4931f343c252478c16181420552458ece13ec36f524383e600dc150820aa4830e0c0ef48d191d2234291fc327247b1da436f523b8e36050c1a752398046003c1f75237829e05140ef52358d921d84180523389ea03cc08c52318c5a0cac105522f87b21ad407984d0a45b0464915c81f0fff234c3ff52298e5a1cd43dd52278d261ac2912c6950591488e42a890b11d548863aa8578a43f487c14a82931bd9487e6ed829b1c4d487632c921b8e621cfc3dd521787be485a90cc63f04a20d0402f8234a42f19d404a843281f303ec07c81de89071a7c241521587a21a7c16442c787a20b1a3c7c5d70d3e121a3c6c78d0f3e1e3a8fac1ff23e9222e2eb848290ff22ec43f487d91ee222a3ecc7d910f914a61ed8528905f23dc41748998272077a3eec7dd1131212e3ee884aa4270f6c28f83ec904f23e441345298c6a14a2908c3db0c660fba294c52907e10b0e1e882c2a41f209c47c8830a41b0f6c1f8520b8c663b22412c8f7104921261ed83ee906721244748832a413230c3fac8db0fe9481e0f481a8828304f40a08028a40b04fc09d8028826b04d40998028a4071d540ba85788fc7018c11a47e18d1212943e485cb015a07942f088bd11861f8c3f088b10fea23642af80d908961aa237dc0fd05fd1bd637d86090de948069008b8d06ae2a6a900c35906ba2a22771cee91dc60a8484b4ee9852a0a4c13f8ee89fe73b04807828f1fe547fe0fd82bb04e547f6832901105363b5a8fdc2a1052a3bfa8fcd1f923f60e74575858115d947ee5cd8581173147e657391f7873a2e528fac0fd0d820bfa8adc17102ea10d28a4d1f522b611748a451f5889611148a8517188ba45c28f9c1c7039e06aa8f8d16b064e40b28f6d1ed1e4a116c8c351ed88ba1164791420783e6081a889c1fb0c220bd411b510ba226442c8f6903b060e4452889d113063a0c1418c9020a3d347a418e8319202147be3d3879f02e60e528f6c30b064240528f5c95f123a0b5c49c510ba216444e8898311064e404a889d031061a444a8f4cfff064e4312885d02322160c548a251e7a3c6277c8f2cbf9094e276a4efc49f0946122c4ef51e3894212942478beca3c3016c02f81dea3bf477c8f0802d00623a928f0d1df1be200dc6ec51df805e00d401d8ddaa3bb0a3414c829f1fe5) (q (ReplayFast.packedGroup 6 0x230c0dc87f501b14e3e1fa8709026214ca9c6c1690b3e078c45f92850146064a9c5c081271307b40715387826e0d3a17cc75b02ee0be41cc538584c60b1a9b4c67b0f82169c0b5874b08461dc49b4855ea70705fc2bd4907901e241a9c0c2a11dcd4dfe0b6874f06f54df60b6855ea6f70bcc1a5537984f60aaa9bbc25905554b3e05c92cea6eb015c11952cba59617829b9c63f04654dc60f585b90be94dbe0ba857aa6db13d48cf536b8c921032072c1cf01c94da64448904a6c3078c9b0536783ce04940d4536586f60964163536381720b1a9b0d2a726bf4a1c0c9535d81724d1a9adc6310cbd4d6686e84511df54d5e2278ef0a6ab064c94385e0a6a71a1c1fa8468a6a3052c0ef534f87ea10729a6c05501054d2e0b5874b099215729a4c8c511b94d1e34a82c6a65b1a7c16353218c7e4bca98fc63d0cbd4bf60af80e69017078440552ed8c660faa405c0a3032603743fa880aa5cf1f7443b52df8e961572965c7712583238c45f52bfa412036a952c83710294a6e86190bb08ba3bb246fc81711790156029805503bd204e0058812919b070446647f981b21aa43fc88dea52b1a4c24252938c564cb2946c74b118d4a263e1859f268949ee2788f84a4e71a54162526b90c60de2934c1090d960c02932c00d003204aa92fc1fb25f9496e1ef926a85830f441605257879e4a323f0c5830fc149161e792dea47f0f44965523183c64a2248ad2952525177e3e385de9227189492249118c5a48fa487d26924c924362e993209217172c98f48ff88964b0247ec75324bd23e614f92e691ef0f4497648f185be4a6a474c1f3257d236e15092a4918f172c93948bb807648c245bc3df24f521c601e925685d71f2c92d41f983f20baa101c1f304050ade1e582b684c307dc130425f83ee097a214c3d7085117862e485e086730f2419c421f83ea087a10dc1f5043508760fa821c843307d410c433b87920cea19ac3c906690dde1e3837685730f2c15c420983e60822102c1f30409082e0f9820a85e307e417842ed83f20bb2267c3d9099d0ffe1ea83fe88030f54200440387aa100a265c3d90995134e1ec84d2899b0f64266455f8b96157a233c5cf08cd2046438881090d721c4435485d90e221723fcc8710ff1070646381c09143231c450480d918e203244ac8c71129222646388b68fef231c3fb486f918e2222411c86f10451fb643787ec801722ec005489b9176226a3efc8db0fbd236646d88d89127236c449488791b6221a41cc8db1071227e478889e90a323c442848a991e222a2442c8f11109238e47f88fc916723fc459486591fe219240bc90b102d1f9648587e49163242c45848a592162292446c90b1119218e485886290ab242c42a48d391a6238a436c8d310d921864698860908b23a4422485f91f2217a421c8f91085180e47b86028faf23dc3eb489791ee225a3cec9110f39242648a879c919f24343ce48cd92261e72465c90f0f39205e484879c8c07232c3014815919e180a409c8cd0c05070640a81c09023205c0e047e7902607023f2c811038101463f280508fbf1f9c028400b8fbe002a3edc7db00151f5e3eb800a900f078c2e485e1117e23fc4038169032223f43a6876f117a242c431831706f1493e0f98625249d0dd61e3837486f30f1c1bc437b878e0dea2aec5cb0ab914be2e6852e8a63173429845338b9a14ca232c5cf08c911a62e7846889a30f6426853458b92177a2edc5c90bb517762e485dca6370f3498d43f187b60fc2910c5d324414bce0fd92f2a5f707f497d52e3879a4b8a97ac3e125e94d0e3199046a54f0794953408b8cd6022a945c3df25154a3e365928ea48718a4921534180b2491a91ac1ff2469498e1e3926287df0f6c1f7526f8ba649ba912c3d12449480e2d99202a427011490942c587a20b12165c3d10595121e2eb848684e707f4139427783fa09da13ac1fd04e915d62e9857487db0f6c1f643eb87b60faa21bc3df086d10c61ef8430885f0f7c21746fb83fe1bea240c5d7090111fe2eb847e890b175c242434d879e0d321a8c3cf06a10d4e1e7835289bf0f8426f4399879a0e621c9c3cd07250e461e68390846b07ec11a423183f608c211bc1fb046d09e60fe8278a3ff02348ff42fb83fe0bea17fc1ff05fd139e1f084e689c30f84270422f83f608ba206c3dd081915062ea854086970f3c1a5434f879e0d3a181c1ff06050bf60ff82fc860307fc180427b83fa09ea205c3dd0815101e1ee840688130f74204443387be10ca21ac3df086913961f084e48afb174c2be45798ba615e22bbc5d30aed15ee2e9857aa2b70f7c8ad45f58ba217d2207c3dd081d4cfe1b49324a5e30f8497852d583fa4b5292cc1ff24b148ee1e7923aa43307ec90c4529808a14a299ec6310de54cee075805b04654ce60cc81dea66f00f41f453358c221bca999c85b115b231c456485991e22162998c1ed01d54cbe0b981a6a65b1b74995c3e910f223927bec0f1211d3de67bc8f7ca653200447242c18f760b040ef440f80c619242075327818202f401443e987a60fa2992c3cf0e2204dc1a750819f1e433c0c28efa9ef70b6416d89ce89c70f842714f799ef23dec27e90809ef313d42788f78a6470f4405c9224a34f13d48d3532182fa02d40ef48c98f8e166498481e311920644407c871101d4c7e0b6874f0992) (ReplayFast.packedGroup 6 0x74428485170af153061e783d1297f19240318236a97b183c00b8236a977011429283eca97311ac90b54b78a6a52ce02c840ca95318d41f554a783061d941e05499903e234c36c54978a460faa687c3cd079e042436583029a1718cca4f483391a21a0a001c003000a098441982f09a0b12dc0754cff93a20b3c5974cfd8d6e03c4426835b19f7045c99486dc999b075c0e4816099531b0417e4c2f999a52a467d8c2f062632a41839498985f33f46828255185e00c46878cff0c66055c65494971a162084400811709d20faa685cd0519fa09546178031047208243148d0a9a1f341467e8255185e00c411c862f04122084400874502ae52dc6544d0599fa08e4a598cff293613a4284851d0a3e34146878ca901e6529aa52c03b2949526e31981d70392526aa59ccfd047218bc01f820910422004a598ca9292e045c27e8d0f0e7252cc654803f19fa08e4317820910422004a5bd497022e13f468784f31a0a1afc27494b58c621bdaa59ccfd02aa095aa58c53525c952be29a94ad8c7a1032a55c6b901ee133a1f8c6350a3a0fc2a54ccfd04720f341e782fd05f64964a1086c101de34146548d0f09ea0caca53c03b0c5a529695e8208a947082c36e949591a6207a67ecccd292a0f3c67e8b3a909b0bbc4268801022d527e0218848a92f0f341e780ef01e20bec67d4cfd99fa1d14a4b4cfda92e075c0e4855319fa33fc319949ba41a5004022816099fb526c67e9497293e154c5a58d0f199a13f46548155185e092c53b54a18d7e4bd2a4fc739292d52769049468a92f526c1e78b5506da33f41ad8a76a92b525467d83cf292d526ea4a8cfb079e3334a4bc307062a33f4a4b8d0ea933055c67e54978e7a0db2a4ac3cd079e0bf4a1086c11952343c1958ccca9270f3c1e8949180ae08ba94ac4b72529523e1e3874d102d52365a383a117214e969d28206a91707f40fd82c489b7136c2a046c58d921b12a44cb8916fe12b44dd54878e0a0b9c1ac8334a90b1d343b854839f524584195902aa903179425e540b80524c9ca05547f8076080a3f0c2d70fc151f605181e1032550a63818722a7ab02cc9ea52c1918a22242f081b10abd22ae2c2874b0f86078c9e183ad2581224e0f280af2852178a3cac0af1156229444988bd08d21e54a34547b8062092c316832128f301d49298208a8ef05fc3b08578a83f1f0ca0f5475816a02dc014547382e205bca38c07d00f200a20b3c09d02ce064a96cc3b525b151be38c8352a8db160c211848d237d51ae0f2849b27ed51a60f284ad0bc5219e42c8866a8cf219446754658c5e0fa29afd35f26892c3e5878eed052a3b12587c2a105363ffa50dcf17052640ba50bca17161e161c50d4a178b0a167c50b546382861502a30c74b2595517e3818724a8bb05bc0d35199a58a23fc8cc845d238d516e083810303bd293e2cd859d0b06293aa2cc29b20c1515e0d592d702e209e25d2c74d0e962e92a2ac3cd02e6077aa29c5ad0be951460b98396a89f1e7c358544d8d3e03142425093a0023bbc1449092a82704c4a09544ba842442aa24c277011a03a29f1c3b727c54df63a7937c93ab1234253849f13a9511e0b992e2a88b1b0437b54438b7207ac96b544182d6163495746618cc21814331543fa78650f690480d8838304c438481c110b60cdaa1dc0c104560b2208fc11f024e00a2a15d42b02f20beaa0ac69f282950e699684bea86f0b0ca1ac1d506a550ae92c942b05f950ce3398278a86312fc2fa542f898a4332a16c74b0ee150ae3648578a853119ca13c893118550961a587150601508e1739262a83b04c4a0e542181fa0beaa0fd34525834b043b7541d8b9a0f1c38482e7066e21744844b39815e02b459c541b89ce14aa965c7c32595506699382c8a82f0f841ef8576a82b031416454138e120cdaa08c48325aa4cb29d8d3b11121233609887091199503e0bc81dea81b203443448078b3e201aa05c265058d502611082c505861ec40ea8350a80f098c996c0c526594ef60f593bca80b1d7c1358396a7a70f349e9540380820154014540180860fb29ffc0610a7a191420653fd816a03a293fd27f21b14fee30386170ded4fa613493e8a7f322cc45f53f7815e03629fad3a507d14dc63e79370a7e7079c0d353f18f9a49429f7c7ab27094fb609c8540a7d708ac9f4c2f300510dee0b4837aa7cf05bc0b8802886f70e9c1bd53e59166223a9f1c17325b14f7e3e793dea7c33bec77884411de94f7e3ab878aa7bb111486f53db8e261eea9ecc125034d4f5e21193d58d1a119a9e9c75b072a1b1636287ba856f1a3415b53d1a2b6121a9dfc173277d4f3e9e7845b0892435a9e7d0dd088a43c29e6c67304f54f2e3af8396a7931d542d5878aa78f1f5c40c820aa78b098c9c281cf25b14e361d3938ca787167c3e185e0a783098c3cf87a3072e073c9c253bf84c64e143d5839686f71d341bd53bd8fa617d29ddc635241922662ea8898a773221c46153b78246047401453b584a6379a9d9c5b10aad4ec64548532a75f020407353ad815606e49b253ab85860b2434c8278a75305a49d3c193250a22fc2ee53a5904621ea9d1c83d0fe14e8604081ed27164e7e0ea8160a73b154437b539b8e9e108c2af5399a40a0d429cbc0b308d14e5605c938aa72707bc2fa53918ec215f29b0c1e309620b7405092a726c2))) (q (ReplayFast.packedGroup 6 0x2463b82ed192a18bc01f83b110fa30bc1098c8f0d7e055ca588c7119020cc411e8637009e082410f88271035084e27580f7042521f664a87af03a210842bd94a1191e13aca5b42ed879a0694a7f4009a9ea00fc317820b103220bc07694fb07620dc400483310437055c63841f98ac24bd2004c2ed03f218040048260842b3164621821509d231ec01f862f043621f46358c5318ee53d418980f10416206441080ed100204640c494fd192a0bc428886b9191d21f62748b3d0c5e00fc6358c5318ee53d465080f104161adc40c8821103e03b440088d305e221c41d386de843731ec10a84e918b2310c43e8b1918d6314c10d8ca0963318bc01f83b118d6314c63880f106260cc411e8209103203b417786b90a16323a43ecc5918f618bc01f821509d2310c6358c5301e20c4c10d8ca110fa48ac58c421b8d6e0c4c078862f007e086c13e8b4284370ec4a62821a968753441054b3d999232bc1958d5096330f341e7820b041209f411c83bd0dd60db243ec4e9022d085610a8c7a8bff18b435b820905de10a60768818843700ec31694a704110856a758c5918860ec401f862f18d6314c18980f10436318410a8c71066208f41048819104a03b417785ff0d661ae410f8c8f0092013c64083cd07a214d420692e10c1e007c13d4215842a13e427e8c9519420ba63c194c8842b310c635821b18c203c4189862f007e0f4c1d883cd079e0f4459e8b4316320ba410782091032208c10a421b81e20c4c10d821387620f341e783d1167a2d0c1098b18843703c4189862f007e13cc27c84fd191e325465086bf043631c412ec73d2575086e1d88331047a082440c882501da21f417781f90c0217fc10d821f04ba01240278c810a6a102426f84610ab215842148c86a94f0f34410881f1002234c08c94a70dbd534607892bc842709741094cc9862a0c4c66442138c5e00fc1e981f5041e084ca6854ff8f060efaa75cc7718b2310c635830d29ea53aaa7ec37129f730bca7bc443193508561d881f5079a0f4410a8213102a1f5c332808504f553d614f8c9aa9c7002417854c98e7a1bd2a5bc55b16d14a964018116909b03c401e884c9b3f18f4a5b4c439886316266cc82504390a061d883d105023362621c2e5188618bc3168d9e9887310c63d8d1518a6343c647803f254a0ec4a62c23b18cd4a961958d49041148f61038d8da9ea20826abc3cd079e32a26a4c4f501e64af26a1c4f50d6a48f268ac3cd079e508266cc2b315811fe633d87f8988f083412b4c43879a0f3c6548ca09877185c17e4c398542081a001c371000530ce1678b2c985f3184a6d8c86983f1afc970486d8c621474906466b81e648cc36f859309a10ec661783cf07a2531496d82531a2a307c3358c3b076200fc0198c2a87630f3c1e892db04a653041d88cdf1856104c61581db0392038ca7b89c287630f3c1e8863f046e012496d823904a6530431783b1060e538c6a48c331a46104ca648c6a876318bc1e783d10c7e08dc02492db0472094ca60820910421fac1d88d2b1862104c03a43b18c5e0f3c1e892db047208241d8827d052609fca5e8c60876320843f583cf07a218fc11b804925b608e4a608d57103e21b41e783d10c7e08dc00c800d25b6094c6268c431872148439c812b0dea060c3b283b098871ce495d8c46987719ac60f8d15079e0f4431f823700924b6c11c825319b230ec6938d8d006247d46a18307254a080c41087eb188553b630b827aa54b09f413f94bd1a2d365639c8658983f0f3c1e892db04a2094c60f8ccc90eb493443a83e8983f34541e783d10c7e08dc96d823904a6307c66c862d187600c4190820910421fac6938049188731ec065806e983f0f3c1e8863f046e012496d823904a6530460f92a509ee33ac62194ed1b294a963158c4700664a941f4807310f6208ca7b8321041153de66780cb18b14a962098d9508b23662623cc4308b2311a60fc3cf07a218fc11b80190092003496d823904a2094ca608c1f254953d63f5806e80e700cc03952a58c564a9466f8ccf185631640198413019601ce1f4887500e54a963158321007e082441087eb1aae53da60fc62b0d9e0f341e784e902560694a2592a5007e082441087eb1aae30c460f829329d70abc5634d579aae01d2952c1db0392038c6678c2b18b2032c4d64d5780de104ca7a8d2a9a2b0f3c1e892db0472094412994c119a634946ab8c351aba18bc01f84131a2a081c41087eb29d5345613e827f297a3452335c3cf07a24b6c12882531999022e33592a5011553e604e87d6a9ef307c22e8c46a9eb032c64054eb9aba3494638804d29d552f61e683cf07a209d4a5e8272a9e7179426054f185ae2c92a77c56109bd53b6209947a9efb13f47be54eb819601caa74c7ef0151539e35f80ff0a2a4b82a72d3f50411538e1e683cf07a2538617e82fb0c22006411b4d49879a0f3c6a44d9f879a0f3c6c68ca91a8535266a48ca91b3d537e2f284c4a9bb117463354d5809a5352a6dc3cd07a2536633a809504f5535ea658206a9ab1fac03a54c58c665312a69c011241953463eb88190411533e3078432a98b30bca628848a99b03cc35a84ce8fc305b43a787e0a997494c03a54c981960a4c92a54c7a4a6081aa62c3cf07a200345f6c63f046d277e268889b104127564ea89df17da12444ec54c38f5e) (q (ReplayFast.packedGroup 6 0x175c218842f001e181c9064e758baa174c46d4e3f86fa0eea71ed3290dbd0ade05982b68f5b14843c247a58f5a1e940d285290f0d38ee70885e082274adc0894e358e56387e98585da9c330ee43c54e11a6921aaa701c74f28ce508a700c1b30bc501de01680cb0526531c03b4dfd8812101c0068605109137e6159821c98df17542e980ef01e603c46498c6f0d96139a6fac5d50ba62392613c4e909fa13cc6528c93184b1afc97848e7834e16fa472c0ff09c1236e1f0928e91370cac104481580b210223cec7c30ee91c1e3b0817f072d1c069e793e08cc7018c9b543fd8b92165c36885df05e34c2c39240f58f9a492a072c36506a1022e07886b7062e045c95082f080a3070c072402b80860114015800f25da13a433186b500a2022c6f880f30a2e38940c383fd1c3e10d42ac80f509a10ff602180451be2145c712818701e61ad4274802b0e0203d644e88030225022e015866325da022c021800f11d20a8407a82a129fd03d628b8e9e8163013c10e408b87fa198c31680510d6a4bb42748043008a00ac007808b189a02c41498df681170ff4331862d00a21ad497684e900860114015800f01ea022c6fd8321016302c4105408b801e0114021805101ea0ff4331862d0d6a4bb4274802b0022003404582070163206444b84d10ab210d4701855b0161022e11c87072576022a383c61105fe0cf4045c08b1be51a2e32e865f0d26211a1fec045008603cc9768e0b0086011428b845f1c110846a3b857902ea0efa097c4b3086503d613e829d051237f4a838df480a3198c9768043008a03d402880f31c061124058c5171c11022e11d8df680a34bb433180f50c2e199435a84e9008601140158011001a0f640288df11c0607cc3168089025e20640588c4d064e0c8418082ff1bfa37ec1b7837d067a37d46f98289258e081c04588350422002a097c60f0cca0f6444b86030fae133c29683fd1c0102c69218e0a80a34bb433180f5008602c433192ed00a20c5c274802b191e198c474804305263942028c79d0e0e18b4195804300a21a2c07a860f0cca1ad4274863300560f6444e88e7102a133c36e871f025e0ff444d82090472197a44dc8190fae0224746412f801a183c296840d01ea010c7418449025d1e76015870709d20cac9524707808603d4058470189d2010c268855b1c691a2e0f98e2680a303d4021805103e602c63458e1e80a3189433286b507b20144058860280a30144015862511ca185c02180111032085c7088e1528c63862345c4491c69085e15088ba816300ac07a860f0d6a13a4021800d07b2225c267852d081a02c43eb83fd1c3a3a0c1959509025f145c74240b18112387c195809d24590146015862511ca199435a84e907b207dc14780b100a2180a058c28f03ee206445d80b080a3021c0fb882f258e014412f40f5808603d471380b1808638fa028c3d9112e1f5c26884cf025e02c410b83fd24c6219402840f58f3a0b94006801100560114021863309d2226c33a86650d6a0f640f9862d0e0e3a3c07980f51032207c6138c251c1637d4417860311a60a8448888db258e1b7c36e868b0e9a1efc38088cf0fbf21941bc479d8086011473a870701ee03cc6fc470789d218b4006801100560114021863311361ad433a8e8f103e234c36e86df0f7e07cc33283d91032180c44b860f09a2133c2e5852d0e96103471e845f0e0e145c71d47078e0e07cc04388db0fae0f2c345812f0162085c1fe87df0f3938f671e8e87010e0ff43eb4e8fa486082c1448e3c9ceb010c7138e3f88be38d628b8e249137226c626cc4d062a0c5c6f84c4d9bf20cac70a489b8cea185c30786b507b20c0417f836f079a31346f88e271c2203cc19181f7010e4af470b8835067a226c0058e0f099e013c296840d1c39313633a86710cda183c195862d064230a47058df51bf60a8495e882f1032081c11c95108cc74bb42748633008601140158011001e38347148c51189a03cca878e8f1d460a8431495031cea38fc40c9243040e0c4c18f82391cbe39b43318e350c1e19b433895109c6b08e46268c51086610d43499235108e4c5c71a823b1ca538fe021802b008a38340798e2925da13a475186292a0639d4a878e8f0022003c41788972a1a0c4c72f8e3f086a156426886b32a1538fe30b8675060238fc1b792bcaa1b010c01580451c1a03cc71492ed09d23a8ca86922caa23211c32f550f8086112c751550d830e145c75046638cba198c308863906020e04423550b86020dbc1be92bd1c7d540e14e9502a45b48b4921550989ea1ad407981870ab648cc26887fb912e1fea700c40d1c01541e1be8278aa0b1d542ba5503864a0614916820aaa03183c11954ff865607cc27a86b501e6061c91987fb0ffe225c40f84d1117615642ad82891d1a38f4a7ec675086953ee1dc82aea9eb179425d54eb87660abaa64c04d00dd53160ae814d03bd52de2de81750b8d52c62de85c7294f05d42be546386fa0c02a21c5bd0b7e0edc1804d438bca155a472c3291a860614472880124654af6334828f258d4aee19e82349aa31d5c3c34cc9a54a2272657c5e50b79323e95e924298a71c6ca314c2f8c0e1814235840b1687005c2194b3d807e082a58cc3b7288521f601b80311bc5086e07b830d05e210a4105400998d60024183821a842708ec10340098a42) (ReplayFast.packedGroup 6 0x4a8e0af92a2abf311c4031840aa547571495182552b554a8eac9869f158e56ac30286310c66195457895f72bf21a94afd84bf2546152c20355fb8d4a57dcac9869f09864a8c82d84070daa57caafcd5ab2bee195457886310c0a4d0c71395f520ca104c36a904f15ce150c20355f7a252264aafad1e709864162af9c54715cd57c60409592abdf38a42099050a547388495195ed8826412aaf4d5ed208d562e3198631205e4094352902b2052562c34f80812bd140a6319902504ae385caf786a52056181c30286a108da110c81455ef8d3e088c96e902708262b8aaf6c2571c4e104c20b904f20b211c4af5c06325b9562e30386050d4211b4ac555e9a05e1a94815903129e640b4a07876715e5579e2099026abcb44a40408992abc713f42788f6b25ca4132af0cae515c60fd457455d994be576452e53b9a772178aaefc88711e557761c180912755576e1c18278abb30fd453155d78f8e56e2aeac0b92711574ead580e52ba30d6456c55cf8cf62b5aae6c1e32b71572e1fa8532ab93296c16a8ac0ab8f1c1439255c583da5626ac495c383aa038aae0c5b50f0956fe34f84c0ab7b1d3c46f55bb9e9e032c74a4b07959a2c243698b06ab272b0416b8990a38f163c21191c685330a64ac955b9a6d6178aadbc22106a156d611080e4ab6711b490b42998c620a62ac4c6070c0a1ee4ac380e32a7e02e435042998f561e8c3c382992b1156c63828728a07f56c48228447207d56c6221845920a5567e07987d685330a6457782992b3d56be02c92dcab5b0b6454c55898c665622ad5c99105be296aad4d30b0bc5569e0b98394ab3f19ec5795593a07218c4acf9577205e564c832559faaee567aad2c413209d567e3d587a30f0e566c83286552b3d568e47788d6ab4302e4161559f95e62bc43698ac6ab3b230c46c86a6ab371d1433055998d022deaacbcb1707562cc2acac2bd0d41564e18e8ac6ab232b1cac7cadd07422bca78ecf1d08863c6aac6d58b207e112c764558b88ba110c7665589a06611747635581ab0245e258ac6d70daa2c52ac3c1c3039e038aac2d1b1239611147ae558382020bfaac0cf25088a45faabfc44f08ae3b22abed055088a3b52abdc44f08ae3c6aabcc059081555deabb8299052e3b52abbcec7053640e29a0c471268155ce30386052ae555d60f480e2aa4b03c4a925573857a08cc00b8276aae3024413b556f857a09d2ab5c16f021548f6018923c9c7b13d471e421b8d72086a916c0372459323e01b8c8e99fb0c8c67e540ba916502a0e0c5cd0381513e3d5944ea7d707fc9f552578c3a495a004cc4300114fe62c093f8aa1b13bca864077849201da2ffc3150bfd0ff63df83fca8c31614a304795892e1e52449c49b1125201e1d08806aa870414aa1553d83c654f2a1ec1e5287954b62c3952c987300dc61c55198076546207ac3cd01e9085e0f98216a7af02cc9eb53bf87664efa9cdc16d27354d4e24a9352a69716349a545df8b92177aab1c28f2ad5551e1299562a94304fcaa340e5826e039243ec03f10f9136e38984daa8a707aca2953c383c64f0a45dc1f31175145628a94a0a52b02ec94a52038ba6480aab6c1c3039e03a2a93c4f52a4d55ae043866904bd55a62b08434aacf4eac139556581f204aaab1c6310e724c5aab0c6390c761eeaaabc5b12aad557e3828336aabb16b49de555b8bc25566a138468aaaf1354aaac1750af1554e18f83231c5155463d887ab0d9a4c52aa7c061081155360e681c50351552e320840aaa9301740ef49fb893e128c25089faaa8f089c1a85133977a125c5d7512985ba2b8a7e6cfcd06260cac8994fcd9fae0c547ce4f9b9f360c541898fcc9f373e6c1959128a47b08fc91e4009801231eaaa2c3b1047e08ec618554383a60744aa0c6c5060154fe2eb80bb03bd54f62c39344982b17242e68c14aa770b9c19655398cea02542d98434aa6f3f4c82b832b23a154d634b8620a87b0b5c05684b1287a4a9a354c67d0f821aa2a99c0af093a1a1c2345531812615a421a540f8f461eac3c2490d83da2434a3885d3281d54be0f884b901d14d960b181cf26c954b60b5952aa7f3242c9fc85dcaa57078c0c955298f8e517aa93c03b065638f2a92c6b705dd548e195831719a154864778724aa3f1b04379551d8976479c938551b914a23aaa8cc31f04114b6613192d8aa2f21fc4105515805e4932a86c3292a194a762ea85d32539340e2ea85d71a05544e07e812aaa2348ac6834d9d88ba3672a87cab509262a8aa86c1890ed638f2a85d4950411542637583c49a0f00ec08b440f8baa175c683840f1b25541e08692f6a9cb00fca725479809651e2a81c51b0b7d30962888c2498171b5460546dd8d6a1b72a7fcb9d05ae2c7aa69c1a50b7d48d60d285d10ba6149c91a4df58a2637d2a63c5170b7d340e681840f1ae934462ea85d71a22103c6d14d099a12103c6cb5467a6921aa2a31c6c127c303f41804b3d8c5e2cf29e7c72311de232a200c04f0c6e100271ec6b51c7a48ca94ec4e125e20064308929ca6d74c2c39453298dbe3a160c18e84a57b1824a6952bb8e7a4c6295bc5d50bae2052947c519251d4a9628b83eaa54317542e985d7086210bc00f861709cd4a3e2e885d30b79492e2e985d7012a19d421b52358f061702747c6c106013a1e28e8e829d0b1d942e14e838ba6)))) (q (q (ReplayFast.packedGroup 6 0x238c476562d8f92178ab08c7c90bb540663a7941c9f373e6c80c4e1f96762e245c18b850daa165470f945eabff1b5439255e1837a11a2ae9cc332b262bbaae4d50f2b922bbaae2d5dd03bd429e8538e9496130e240ef49e18b421dd24edc59b16110876306821d13c202044ed5573820a077a787d1491e2e3c2c2218f0ea47b39ac22e8dde93b71834ae2821c91af012c91e44658c6e100a14cc17f02ee139210ec29913c2087434f8c3308c9087614c89e1043a235c14a82930c0a18cc79989db097e3d3a4edc9db243e55e479e84112c3d276e20b80d113b5499e0a18350956311a4446888291af0a644f0846595de0876232821d1dd230cc15e869f05ba27141688293052a08e431186052c3e55e4ab98825103218c431982551eba3ccc78b83210cf300fc104421dab261a7c57282b108ca08e431186052bee2ac4abc88d70c66095432a825315e2087461c8819104a574c33c84bf24ce41faae9d5930d3e2ac425f845d23190876ac9869f156257dc57282b10f6257841fc83f72bfe08744128819040a081cae9803f1e1557fe25f8edcabc3564c34f8ab1097e3cda46bc4652b261a7c55895f700ce08e431186850f62095432a825315e21f1435388d7110a1074af088251032081410395d3006e3c5aaf0d5930d3e2ac4afb8ae5056219e425f908caae73b7c33c8f3c99b3336440c4aa790de237233cc3f907ee0872232c465052a3ba41498c332b4a487c15e869f0c663cccb0f841708263d3c79e84c30be257fa232d5930d3e0ac411c86070c4657dc558863310fa081c40c882f08ca12fc33c9271242e10cc04280bd04be2a9c16144658caa2bc43e286332b261a7c55895f715ca1a1435388dd112a12fc7a78e95234611142098464a3672b948d98ae8a683125c5b351b387ea54ca553c69f057a088caa58aa695632ac457a849d132545563d587a3076e1e2a419c8331039429e8d190a1882646ca71cc1e50bc6035690480d4816318dc0584ab1895e12544ca4aada29639942099154954f428485384131c712a8e082961093c3482c14c87ab155a0a5477482932b4a543cab982bf0d3e577476f921704763d1c9a08aa308462ac42bd950f0d3e57f4b0189e10b522a9ca0083e51e654d0614982951dd2543c34f92171e8e08ec3d58a8f091e108c7a78a9529ea15ea556caef2b921a7c52d8ae50532092490580b90d0a2b8cb0181ed00f2552c55695e115d2123c20e888326822234452879326a606f4299560381c6580c0735341891e220c442888d11ae1194353844b088618cc7944aad8c1618243dc87b70f6204e448685410a8e516c27249e195461ee44f08f4f2682038479e83f511322ab2626cc4d1c1a0c4c72f562ba30e17948c04197821e06560ca81b1032d58a601d8206932f152c4cb56278aa21bd2b12c1692b57043c46455a585220a541498f24a687167c9e19287032d482e4c395ab15dd201e3e18806a053102c06082c2934b2efc031869f2a950a6614c89a5010240a44d28c330d3e56bcb0f95a52416104425f961aa417482c9a1560b93760d644d655f985ba271a9a8c2dd13a10a664d2902905321ee43db89872a1e02e475f95732bba57e40709350abf3261ca8780b92bd307b407449a5934a40a430296252c16095c319921f1d7e57e415e95a52c3a104c90595e8ac1758944c3958903e2582ca87562581ce261c6198257057a3afa619cc3305ba0b444d1562380be08d27fdc1ed01d5383e12682411c1d3afe75f8ffaa4170a6c90556218a2e0fb280cd0511ed60c5c80c561f97620b744e15619ac32411aabed57d208d586614d8ec8ab4b3b2c7bdc29b209d261e4c38f7b05ba25f24d2c15f134955feabf904708a23b524d2d0290c0e18144d286332c321a84073847108da5874ac695a4ac3b2ec41688b20ac3326949ca959aaa1f543c16882db14e157f65d882db151956b681f9055208e1104830550fab5a2a625dfc06304652a865df849317c12786a878aa0934b40a414c89a513c257f461949a593c20b7416886070c0a586435089a508e219fcad25619abfa27827fdcffb05063b5275fc29b050a3afaafdcc4d1c5157d682c82851ff12786b0e8c330d3e261c5d886310c660944afa95fb2bfe57b4b0f848b13c157d634f91e72c3257d2af6ce212bda4102b0fc497177d587616882dd13461a7c4e189c5092a586e82c961985363b3aae0c7ab0f465702b0bc6d305e2178a605c6d31815585638283fcabf707ac2f495faabbb073caee82c2ac27018429e840cac230dfc180560f90a22022619cc33139d56b61668b2c930f56b47bd8986ac1b1d34a0e560b8d3e12eab04c2e72abd581e0f480eb897603aab01c1f10975578e3df86d30e49502690c81dea05340a457752a38aaa12ea814c29925465024814558ba0b60c2c80d54098c121ec4af1865504a6562c56395f12c0a50241a8834d06fa04ec18055e38c625724563869f0cc256bc2a681552bc23dac813832320a140a695195e30caa095c8148ac72b8a580ab02d5d115e1580eac98af104425742814d029205d578e95195c90d3e18cc31886090c0a2b8c33085530a9a101caf095e71c3a40f482895e3049a2982af3d0252bce385ab00c89511e956969a195a51c4d57fe3dc87b70d3e4b7400b80c100c24eac92082c2a41f483c10e55fd8d3e12faafdd40f0789) (q (ReplayFast.packedGroup 6 0x2314b4ac5952c215a4e56c95d12b8d5a2635195c906aa0d94392870515b1581e0758ae715da555c35195c92be22bcc2cb96930a9a2ba457184a52c2222f445f888d250a581c5099695158d581e576859715c6584445e888d0d465a24572960701564d4ab4ac5970d4657240f183ad255e06e49a9938b01762b92b49cac701d61a8cae48ae715e62bc42cb81110f721eac3db87a30f621294b0888c111de57dcae8969181ca4bbc32c548785ce230445e885910c6521c1598374ad1f078cb33568983d202ec071568582d20e7c95756818dce1e12b3cc1fb03fe0d32b38d30b0e4d599e1d6859f0da6598eb3c9344acb722cc4675641a2c217948b555ff8c721962afbc6d10e4d555e35180eb2b2554d634d9534a8931efc3688724932f125c9d840eb81d61a5457740eb932e15540754ffb875a284a26bc4d72aa9265eaab939501d6555c34f87b12bee2bc4ada8ac715b21c143e28ae52ba256c447a88ad112a3fec4cb91b38262572a7fdc54b23651cae477872b0d9e517a075caed1ff602e4aab86950d3e03aa7fdc69f15ca3fec4c887c928d222f4446953307e646cc342889302221a7434c94490f6204e42a084d92bcb108c57540eb83da02040754ffbabee02e4aab86950d3e57947fd5449925e5122afac1ff07c21b2c31055578d2a044434e865ca89324cc310472b8e1204c43d587b111522164395455d8e9e05b42ae50878c52081a825c4971c6b02bc9d8493183fa07ecad0472b8a62504c26382e50d991c9e39587930e4d08763c186f4822308743298110925b2c8416789c28223087434a892d0d2659640889667059a122c547492d8222087434996528223044410e86930d2a181c302892d03da194c3569449267624c4b3195f492632bb45728ae314b6152c2038ae907ea412c11d9086925b087434a86532c7d21064e682cf16551e7657383e50f561a143d8854b0bca2ba41fa93b123222b642c485a306ca4e1c5758a1309c65552088c111043a1a543ce884104721944b2d4841843a194c10e81110ca22a6a3cec111043a194457843f98f865a12088c111043a1a541fc879d059a2c5a3cec21d0ca6044453b47498a8e2ba237fc17503510fe60888ac6832f1b443b74111843a1a4c34a81110472065c1fb82cd2cb2124c59143f795c6124c5724197843a1a4c34a811106ba1f1c3d58685032e0b3459183f916625a2439588f5118a22542f185db036a078c2c18467143a2ca4210964c832f044410e86950d262b8c1ae87c715822b940cb8af30dfe2b9c36a85951c69065e3e387ab0d0a1b4c39588f5118a22549e185db272e284c2cb858507ea2b9c575955715d1044610e86930d2a04440cb86532cb2124c5474197843a1a5408883f72c821a4c3e386530f561a14b2c8a8f0e92176c45e88bf111a4a149ea939727ae10841fa8a95152659342a38a0715220ea405381968e9315fc2ca940f0dde2a421fbc21d0ca60fda213c17526cd0fe61d5968087ef590408887c70e3e087434986950d0a1ec45fe8a8f0da60eac059859b0f3a59f41068355248a4802088c21d0d261764b2a821d07ee1a4caff80c92c821f1c351868515ca0b8c496893115c6210437f8ae70daa16541f285db118222f444f888d09fe14149ea939701e6044421383f90fad1bfe3d587a30dde1e142bf85af2ce2176a1fbd5ff07ee5902212c277011a4e2a1fbc21d0d2603241e587c70b921a8c311868515ca0b8c496893115c62bcc420859b0bb622f444693d5272e10941fb86030e921bfc40b568d918a22542ed930927aa16044b684212c9a272a3cec5db117a22fc41e88e305720a143ce568b83c625b2178c7c70daa16541785641ac820872b44c7ab0f461b3c36a87870f0a2c941cd857f0b7616bc50e967716512cce2ec849f1665590634a865314e157fe10e86950ca65902935c8ef2bfd06c647d81b124d55a1e36b810f0a055a162cd85daad071b543698aaaad03166cb3ec7c70da659f2b3fc74d291e23ec96855cd8f8e5732b3ed6790bb559ee4ca8493132559e646088bf11de238c392879725a159de0f185dd117e029c942952caceb131c2be5673811a09dab38caeb2cdf509c9eb4bfd95e62cc41668a9c96c72ff45fa86d516c559b69cd93e5a7ca4f5a59ac57d039a1502599cb35091a2ccab31c2952cc559ae245966981664ec609893b0920f1dbc4838190accf122c59156658dae2d52b31d0a904fe4162b30cb2b059a2a5ab2fc48d093e2e9a960c4230e9650b49608904a7630fd438493b0acbb141c2be565b95360b345975659951a0b34590565784ee02340715655acaa127c2458b02acab2be42468af485e30bc42ed565395ca122c571533ba6ea4cea774c843103527863df86d113c13afe7748ebeaca30a44abb564f8b3e165c2c2896d138e555c4e5564d8b664dba4f1c9e309162772b25c995091a266ab24c705291d591e34984bcaa43548448056458f8e178a50ac0a31429590e00f8019018d0dde1598376ac7f58fcb208991059a268ab20c97d2c7f58fc16c82d3158158fe52d82cf14e158f60a18352ac7716642ee56398afa141c2e3563791de571aafdc1310a61380e1e48e0295771f1c55d4fcd9f9a416c7b683172035313662695faac6b1f0c2cb9344a7634ec423456338da6460aac9cc332b2558c61f2841eac5f0f942d18f3091db) (ReplayFast.packedGroup 6 0x59e434a80eb125a1a4c3d587a30d0a20fc49c89a316462c9c3108497015e1c0c1fa82f50d8211a458b8b1f1122223c1ce88a910ca572c93181b716520de43a68b310b56480c1dd8788907f1ec409b834f2cf203ac088883f213d2cce2a58695125a1a4c3428b33134638d658e8b2320962c9a599c695125a1a4c34282cf138a26ecb3589c88f3b1e74212c69501d604443d88b33084a33fc71a80e506ca20fc420869513461a4c591849b015e1f1c347869102221a14ab88b21164e51a41fa9558907f1a3c34887b1270e57d4172820d0d261ee43d587b70d0a0b3c4e2891d0166497c17a89ad13820e7412d82b9107e21949318375139605a4901896ca4d713642a04e3581d6583c34a884116421f1c34a86930d0a268c58b8b1d1c6a51a41ac87050a8e23049358b24ac1f03ac16789cd135a26ec38283590f8e1a4c4e287ab0d0a270c24996371392151c4e386d52d1a23d43924b338d2a03ac2128cff0d5a2ccaacbc15b03bd2cceb58868f0d221a5434980eb02221ec4b0793872cf2427c49c86210d820bd41de8b312b2e2c5c5999632a13f1a3c348869501d6044416789d3123a26b431083ab0da61b0417a9593077a270412d909eac1f1a5407596af2c1e5ace58b835916395abe34980eb059e27344e989c5135a26ec1d583592d5d5ac61b2835501d65ac4b07c6951082583c34986851642151c71a56b186ca0d5434980eb059e27344e989c5135a26ec1d596af93861eac34284932c6e59f4b2789c89c6b268c5918b1d166638d2212c68f0d2a03ac2128ebe96672ccc59556ad852a427271ace35164d583e4d18b31163a583c59256ab8b0a2ca2b54c30106a55a9e75f80eaacbf597c5de848b175d5a960078276ad47597c4ae56a1891a17729a9c1c526a55a7e1f98540acc7219c1ba55bd8b9256f4a9e48df91be178ab0ac6d30f8e598a9aac59d26a9583e0f29614ab47568c39355938cde09d2a1bc6a32b2547062478423238106360b486d5021e54ecb07818ca6d70a541498eba94372c3c50d52318b3a48c226bc5b109ad2296b22870326d50b6e4af82db124906c60fe81fb03fe50da075c1b1114a195c07542eb8b760baaab8c7b1294248ec0a1954b2bea1502075c0eb03622294349963f0aaa2bb4342969f2ae207b434887b1026e0d4499dc6ad26755a7e0d880eb114a0da434986852ae31534ab8569d9c5e09247f5569b89260fd4b4d85e287ef18e432e41b195e206c42a888a507ee5a740409608aae32b9457184932ae15a7645286930362151c075868515da2b8c57487c72cf62b04572899107ea581cb4dd427272d59ee256967aad2f1a4432f56378166124c9d841b183622bc23cec4b9275d06c63ce81b1114a12e49d783f6aba33f3462684151f351e7607581b1114a2b8c34986850a96574445283f703621ec434280eb0d262b8c5738ac70daa152cb1b9679270e1a44203811112662b945748991262a0fd424b86c1236a0fac2448ac115ca02cc3ce563786ca57465728991092e55c65608ae515d259a456c43f7914a1a44088865e836306c4578432d83f6095a0d8caed158e0cb44528ae70d221a4c34780eb02221ec41fb83552ba259e49c38ac112662b9417295f50c420bd456e81b124062bac2c0939b091a4f920d8cadd0daa2bccac785970e9a4b440d8941e87ef0fdc4528ae7065a044436a869315ca55c456c8705091a0bc2b03c1e52bcb126c2f15571925e1a4434789330c421a4c3d8813706ca0d3cafa86c105ea581c901842f2bca45721fbc8a515ce0cb434995712d2e2b641fb870505e155c6573969701d61f1c34886930d1e04443d58ac1125e24cc572862107ee55c42ca82f10bb61c0c45e8ae9111a5a249eb8aeaaae35a5c5fe85972cfa0e6cab8958e865b229457380eb02225a6c1968ac6ac131ab4073432d8d221a3c3d587b1065a0d54ae893872cf252844998a1301ca1884b0491132b5605a456e432d865a284c36a87c72c6e4c22196c6910d1e1eac3d8813706ca0d3cb3c82e514261b543e3810f2612230449988510c425824196569b958e5a5cb4d8a12ac6f2304b1b8ad8ad371b543e3967126115a5e1ae8a5a914b229457756958c22185c350569391c64b42b2dc5cf27361d3cb2d56919596108c56855e5abca2b92b47c57d242e0e62b44c4d9240558261cd839f2ae22b72b03c3bd2b1e4512af8c34f069a04fc119557185ea0e4cab88394aaaf05ec13b535383aa03a2483c5a5120d45563df968e914b22942aa81110d4657fa452c8a50aa62b1c45280eb26a6049435195c92aae4e8407586a32b922bb457888a526a612943e4835506ca2b6438295f115e616ec39495b911d606cc8aa88552c122b72af8c6d30f925a2447a88c50b3658429a9cac701d62bb450981e3094a2bc4b1688c10f921a8cae481110f721eac3db87a30f625a44ae89696a68b4d14a0f88c10f2e23bc39148a595da2b9cb03969301d61a8cae48ae32aae153457484a506d657c49a98a132d362b6438481312d3a14c445288bd2d295a7626384c924062baab4dc1ed0f561e8c09b81610e721e1c0d28784a6a71f24aab80eb0d46572498488bd111a4e2c05580bb26a62b92b49caed2d262b1ab4cc1390aad5a5e47795b115b15a4e5738af10f921b54252969711ea5a4c07586a32b9204443dc87ab0f6e1e8c3d89690ad2f))) (q (ReplayFast.packedGroup 6 0x1b3c2bf89090bc204e409b88c117aa2e2c47783592a5153feac492e906ea109cb7c96f70f8e5c3ca7f8169073e4b1625392c4a6ab5bdcb7c87c70b921a14b86935503ce53fc1d0874d10ba2e2cb77c1372c9f0aac484c7b90f6e19bc13d96ef011a077a42ec3c70e0a0d64173890910ba21aca43d55f036e0de29aad70d2df20efc15694ff2e5609649aa4427ab1247ac21296cb0d4a5ce421346a58f561edc3d881e702e60ecca2881a7072a09a4091811d276e04d4b9e9454884f0dd421287b1084e1a94a0ed387268b0aac1be82ae8d4b562497496f72df207945c583592e35109eac492e92dee0dd4b7c81e506aa5c6a1bad5892dee1094b9f842713a653ecac4896d0b3a562421296cb25d226b44e0896d268a0e7c0b495ab138e5a2c34287b10d4a4e1c1ba82aa9c0716bc3c24375a4d20b944e089ad073e05a43e387ab04b25364b7783750afa21a44e588c52a791a964e789a3135a4ba43e385c929122e2c38294871c0617844e586a50b5e45a29a2c9cf134627044b6839f02d256ac4e3968b0f8e17248f5868506ca2e2c38294871c06272c2d797352d8254d44e284990bc5109eac489c1135a5bdc974934507421d34a0e88fb25a215fc2cb8585138e109c4e5541d935a2704a0e874d07421f1c2e487ab0d0a1ec4431948f0e061c144e48b8b02724e1ca5082e524d2498c1bc85411396058caa584770af950763a683a10f8e17243d5868506aa0d945c58705283a523c4e488fb2c9e4b42b9fd589135a47ac21296cb0f721eac3db87b12e76274c9a281e702e60ecca2881a7072a09a4091811d026a4edc0ef973d80b6030c072969505fd4d1697486d32dee1f1cb45896d0b3e0eb49a2573b884a5ce61da82aeae6f052c12b56a183ca129c2f05355adee5c3c2cf94ff06f605a443488c5101a4f0c067952aa58b07949aa51998da2165ca0f48ffa58a466447f845f08b6466aa13d3d7284e5a829aac0a326a95cd62d79680ae670abc212560187ea5804a2f56f185f6007cb78573183fa0a9ab97c6850f6215041f987252c0358049cb572d8f8e581c46088ef2b6138e60518e38ad1f49a46294b358d0a11a423383f308422cd210fc04f043d215e0bf968e8fbf1f7c42b4b8b971626eab7fd6ff17695bc617d80192de15cae1cf83a114754dbe2d6936ea0330e845cf4b37815e02b459b4b2986b21f1416b8b2920322c7ab94d1a50bca46bab93c3251fad53c6a788bcaae4b23acaf1572396ae0d645c74b998e962e62b22c1e52c89592659d964916815c8658e8b8127ae2e1ab33d68b0f8e274c4b6966713595c7e1f28504ae3b0e845ce571b8f8e5c3cb33970c81ab03542f048a58f8e2292b78c0c72de15c664e1848b13895c5e08484e4ae2b16ac3c257139cda104c8a9570b8e0656e2b81c9d11386268c4e289cd139202cc700c4930f8e3802b80d5ed064246d68d291b508263a5a71ace351641582eb818b3a97175c2c5c55489ac162742069d1332912034cb805711ac661502b7fcb8f16622f0cb7f8bd8ae1f28dc16b8a1cae1b2fa416b8b3088cb013c232570b85ae2c72b84c7c32ab55c1e36986d513d556e60f295b8ad5f5abc0f287c72e022dfc5c08b1d2d362e12b82c5b72779488e3828bb91786504c91195e2ae072c5c5a38b492dfe2d32b80c7050f8e56e4ad88ba711ea2314b0355b98f8e12b4adc56ff8166265ab7ecb392d7a2f0424b8bb2adf71f144e756f996a60b5c58b56e9add22ec25eacbd513915bdeb7b89cc97ab2c9c16b8bd4adef5bdc5f052e993a24ba45f356f785ae2caab74c2d71641495e3d89257069e5ba498a56818f561e8cb4055898102562259ac7ab0f622cd2b7ac7bf17c95bce1cf8b90ade31ee43db81012ae538663d587a30b723862b77c0912db94ee69dc841caddb2d045a78a1f078e56f2b75c6f70f095ba60138300adcf11147e354618cf65182965c67b2595407e7b98317203d4fa69f496d92db95b9636082feadc702ec24056e196a62e741cf8a369f430c547d05255809a00c492a56df80be1e72b6ec66f04f557fe31895feadb7003c9bc56d9803e0c02b6bc641080d570e0e295c2adab02dc09f8064ad931814b64401b8036005c0068227240a0192b69c0632a95495ea509256ada325342458950ad9f25044b086d312c95b3615582af076609eab65c1fd05554d0e0f19342ad93181c35056c794562ed48aa8baead8b2ea45e28b8327622edab61c10f1f895b06377940ead7f1f1c34987ab0f461a143d890850f161b3c37b86bf0afe15042ed83f3118222f4477888d0e4a1c1458e939717015abe5958bd3177a02ccb57558983da5824ac495fead7b2ecc5eb8bc127622e323cec7b90f561edc3d1879cad7719b421956b982d20702b5bd38b2d6b02ec25d4e018e060fd42348891111a22a445e8e012b955ac64a2893912a22534b1b8956ad5f2ef45d793b117115a5e5bf95e1170157163dc87b7057a0afcae252418f721edcac9967324815a36006800f018d59ae082837f05f558ce02e840aabc31c0c1fa95e10a65583e05c80e2aae319bc13b483f85ce504a212c83f02221094b4b55598122077a9a4d6571d7d427e54982cd164d2cce9a49610907f0444aff442582221094aff479da5de08da212c0eb0f621a54212879d19fe152c59980e506ca044434786910f6204dc1a795f505ca) (q (ReplayFast.packedGroup 6 0x2f2436a872b17b6216c51a81e110a1216e0f383b9115d21461cf9263281a5102395d68909b228d459a839f021e2244428953a878f213c1b98b8916a209a40dd869301a6204421286532d96257498a8b9b05ce2cac5de83590f56504c42d889527aa10849eb8bdb2e6a5934b998bc9146a0e6c0f080a303190dce42784a7084a5b2c0dd8269109e204432983c70f8e079434986850f620dcc1ac8945163a2e045be93150e562e1409c85471706178c45e888d11624e5c1f98541098e13645c385810ab91cae0dd8b1d0d262e043e381e50d0a5a6c5bf4373884a5b2c0dd8269109e204432980d3078e0dcc09c85470d265afc1cd83b90e562df45c19625144d1cae3e381e50bc6230447787050e4a1b54b968bb686e71f1c0f286930bc6230445e888d119e0f2c0568373128a4c54b9097351c3d0dce3e381e50bc6230445e85c90d261cac09883730fc91caeb968bb886e7216434287052abe205c1b989490e562e5a467c939164e2c74395c72b26290f1e3e381e50b921a4c34287b112822d0459d8b49162e233c98a83c70e0a126c09c85e3117a223440b93970e9e0fcc9358b4e915f24241564811909e09a406981bb0d261e8c2128be3094e2f0459c85c903ca2e7c5c683c7174a2f545eb8131102222bc9c78bb297ab2e345978b9f16aa06ec3498bc112c21094b6581390ca64c542a38bcd17aa22f42ee87ab0f4615fc2cc878b077228e25eac7ab0d0a1ec4431888d272e0fcc2a084d90d7e2f74842839b28452e960b4816d14722f74594c3b924e9213eac489cd084e5624a44826901a606ec3498425135a27544dd87051382268c1e58693138a24743e396cb0d0a194c98a82f1138e5a042d7857f2cb6272a134d73b01a710940698269109d237e21088cb82fa15f2432ce6d01963c621bbcb9706ee2e12134c4250f624d5413480d303761a4c21296cb10ca232c4ae8be516a22e241e4870506b2237c59591330d262ef436996f52e5e1a4c5de85cf2dea1a14af188eb102e1d2c5ed84d90ca64c5246fc8cb04d206ec349913311962cac0dd8693177a2f4c5a8886517120d645f286d32dea1a14b008bae9197219413480d30376109446584a703ca1f1c3498ba517aa1b4c5948359163a2e0405688df144e0eb42cf93c3118222fc47788e325a21e5c3914b298d262f540f287c7182a02bc46f91551652289a60ac69317022ca63828b2897ab07943e38b3b16921c1405788df143e167c2a38b4b0da24c3a5d2c693171e5c8cb968bc291bf1eac34287b103ce0ecc96b8173072a15fc92c969f2ab5232e43282690376232c46784a703ca237c5c28b9d8e0a0d64594c7c72c2d237e36981e50f8e1a4c342885d0bc60d6446088bd11522234b4b48cf83ca1f1c2e486930f561a145a68b3b16921a943818131079202bc2109607118222f421188a90fca2d3c29881632ce9232e34986852dfd219613480d303761a4c2128be3094e2fac5e08b3916aa079443288cb098e5ccc1d98a390b3e4f0c460889f0a8e5a1c5e648cb8d0a1ec42a0854707e62f342cb970890cb09a40dd869316722f8c25386852d79214e092855684d310940698269109f0abc15583bf03ce24223efc7b12da615021bbc3a1109d09a621287b126aa109c06981bb0d265624212948904d227344d189d513761c1434989c5135a274c36987bf2e5e49641bb83b322aa25b21bbc7ab2b4e599a134d5892912109c0dd869313a627344d689c90da654a447a88c513aa0fe2069c1bb0d261a140968139026e09a43ef837710a6034c1ac972317122df45c08b850f7e17240f283c70e9a126c38188de81a706ec09c813704d21f7c342812d01a60dda42ec7c72b5254a2069c6932b121a1406996ae90a71a145a885c90f8e07945ab9649169222f4af2437797c62fac5aa9019182a1f0c5cf8b2f17ae2e341e3874d05ce1c2446588cf10b221941bb833a909f1d3442e47df837604e434995890d0a5c0a134c1372dbe06ec34984250d0a053413446a596a2224c5a44269826e04e4b6582ab04ae09a403f81352d622572213d58913a10dd617f861d026906ee212837503de06ec213964e88fb11b447f4427826e5b7c0a6973683775cec0dd96f906ea07bcac491eb084a5b2cb8684270d4a593cac487a325d21eac3428139026e1f7c5ea8b8b08fa514c9b7842d097d11f62e687bf16525c745d2885d1739109e212842708eb0efc157442783765be4ac492e92e1a1b4c212941d084e1bd415581bb2df256249748b8b06b20dd421296cb04d21f7c33781ef0f721edc157837d0706077c350847d08ea5ba44279161019e3c62427c15f101b055cae847dfab1247ac09a96df00fe053412b44278aa20dd219bc1cd03aa025c09a41bf8cda11b421741bb86ea07bcac484250d0a26b421389c1066e38644e983a10e9a5bbc97496fb135a52245c582e710ba06fc0dd87df2abd0cdeac4842713820dd40f7842512da15444e385a32dde26b408792e90daa0e7c0b4948917161c14a9d82e710a6213c4068855255e06cc19b4427884a5074b9c8426a83b1ec49aac3652839109eac492e9135a274c36984252d9647ac352896d06ea52244e78551138e1bd408784270cf645b2350c6390d41109e33d81571fc10dd6ac487a325d210943d596f70f8e0dd4b7c81e5084e4d54a7f81e707721e1c3c582ad094e) (ReplayFast.packedGroup 6 0x192638d926689b719245df413d827a136a4d2c3b7288d1a2e2eb868a909f213cb1646438c8626927f9c23d2bb13fbe238954a9dcb49c47fc844f08ae10f47954ee39dc63b9422784571e153b96788845d22953b8e8af915108a23c5a719c69f07be3fbcb5d4bdd9fe62f7477182891df93056021962095b730547198f4f05124162561cadb041e2b0a145c28b05420a3c7fb428b9dca0a2c764507d8cda10ba7fccff9087e11448cd4ff99e6610e47a34fef80424b227ecc10503013eae02c954a954312845504f2980ae2df274ec4411e812c7e27a8f2e946728cc58f8f74946713c427e8f6e884f28cc21392fe9c8f115422d90d89c6b38d47c984f71f0938d627d84f921c138ce60a90a89c5707c425a92989c3f1f24a3396109c33190c11843c78f920f1a706c7c92b3a1782703c6432b29305660a828b27013056767828f1ff12fe60f680e30172595a5f7cbf9205e2fbc7134bf997f22fbc11e8e3297f339ac11f907c97df092c1228fee97bb3fcc1458ee297ab423493c8e9497a313dc2758e9c978b013c4094bbba0ba3dc427a90629773494c1014bb7967a18bc01f93f4974b03cc31584f1211d2e7e7d38fb109e23eaa5cbc35b15b12e4e1258e2a970f13c49494b7d8c8608ca59cc03325252cde59b84fd09e6459a59bd15309ea453259acb351bfe381c2788e0c966b2cd427e84f31d392cd674084f51cf52c7e279905e94731adc36f4a33a5fe13d427e90da94631ad436f4a2da0863da427a90489197232c86c8a2d1c89232e4658a2d0822391a465c8cb1c9528b620a841721a9289e0f193a693e724944af82d51271278e9f68556937f12345f749ab9d92104c76549978d965c5a46fc03b1bfd233e31392969197104c87148afa17642f42098e409143437c87484131ca1223eb0d82951e9e0a4cb0d486fa0120a8477b485790ae424a42dc43d089e435a42bd1dd212e0a1c807484f8f9238421cbc397094a12845d74811ad3205823efd45b09c11a96708962c8b53478c5fc44ff9fb213c47e243358e0a0cd2213d27b1f190f1ea3385dc872f2ec424f8be086ff4c6caab92e286f7098c0b983b3072d0ae613183b5055109a61bd934f10de21a20c6c6d30daa2f3a069c42501a607bc15c96ef031906ee21788fe831b10940dd868f05725b6c069854b03de1a4cb6595890d0a5bc4329826906fe582c0c6835916fe2df44a28b1d17022e1424b83f5015a1c0c2348891111e22a494295cb0a5e06cc26395512c4e38642a88a2717060dde2d19684831b1a4434984070d0a0ddcb7f8e190aa2483471a83cb015a0f1c2138b85172e28c40c68bc4884f109c5bf8b83144e0fd41f280a31e51109e4cb8b9114560b9c0f096b8878f2e4c5c08a2d176e06360f080a3073e06321bbc7bf0da60f1c2e783770e06173c3df945f11ea23ac456948f172246cc5be43c797262e04b068bb886ff1a4ca4489c1135a27144dd89c913860b9c382813128264cccae542b9884a1ec49aa82b886e70e241bf82ac85735cec0dd80d30a961a4c342826905725bfcb05837309220ae40dd869301a6152cb9d82690d0a5bfcb058373015e1b4c3df83c706b22dfc5c283f508d222444779428878f06ec34980d30a965cec13481ef05721a14b7f960b06e61b4c2128e35078e15441d992d702e61bd40d3857f02ae59021e3c3cb015e173c36987bf0f561a141e38b8514621c14a9083ad0e4a23d447588951142205c9ea874b08422f440bf93830afa15fc2d484c70eea5b1422184fe878f0f2c05785cf0f7e1eac34287032c02517c5bf8a2b11ea23ac09881e1115a225440b87e50a624f543a58163098e10842be8bac86e71b4c3df87ab0d0a2c8c5c08bb907961c141ac81310b9a488c39282e511ea23ac45688170a621d2c263885717750ae6134973b01a606ecac494890a961a4c4e989ad138a26ec4e489c30e0a04c4ae5951b2bc509a60dd80d30a961a4c34296fd2b1206ec3498bc1135602cc069854b13e627744df89e30d0a4ec2069c1bb0d261a3c21296cb0f461eac3d880d306e60d9409b938729420b9413496db10b649a42138811078e495c00f8e8f210a1e141cd82b9166e2e6c5de8a350fbe201489986a48fbf05a42bf947c8d4b1eac3428863111a498c23388df17b50ae63d187ab06ca1ec49c396cb026e1a3cb6d94a1078e495c00f8e8f0f0a15fc842839b06021a4c07292690fbe216c172820d0f8e1a94b5088bd117e4a142538863107a1f1c0f286850572498c427868510c6498c3d58893084221444658a3290a3079405193a8909f28b45dd96852e6a2eda15ccb1f015a4ddc15c43c78c160f1a352c7c724d21a3cb6d87b129421a4cb6587ab0d0a25045a686a5078e1c0c210925711965bb2408c4270f620dcc07281bb026e0d949c38269084a034c42d868f2db652843d187b90f561edc4b08be3094e28e41e3925f0d8242143c2839b173e2e942bf872b83ca028c9d34427ab12273421381bb0d260dcc09b87b101ca0d949c3826924d21f7c21280d310b61a3cb6d94a12b121ee43d587b70d0a1f1c4d1891d138226b44b689c907960f1c92f8169073e1c0cad595bd138e5cd44e543c7ad9618249f482aa86e706ec349884f06e644cc427837317122d4413481bb0d26034c40884250ca65b2c4ae931517360b9c5de8359166e0f1c5e981390a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x113c7a85725932e314ab44c45508a63ccab34c0f72d114d6e9ad84512ae711748e9535ba362115c8d2531f8c9e19543104009801231626a6c44f1a990a8e1518ec4a29b069415750a5ac9a448c1898fc89d0f114422e90589ba3183c3038658859707f41654dcd87a21f4c34a87ba9b7f0f3c09d95731b6f1c441a74dab8c664c7a6cbd3e7034d361e25993bc85170a2c852904705123cca6bbcee518f7179447f428598f60aac1424d2788d656ba63dcd87079a0f44a6c8c7a9a2f00c403742859b0e0f3414292d518f735dc2258c7a850b361c6938d171b2e0a141e88ac09b2f0ec41598d169b0b1f443584d4d87c6243c228844d1eb134ce39c935a9a3b0104ab2819b246d342609b83cf0f760d4c1c6954299df1a34b344cc3a29a3a9c0c48eee83ef07dc04387d6978b07d45e24c45988a33ba64cc5d50bae5cd2622ccc3188a32646858d849933326422e8dcc9987326401b972503e617542e98d091b6e37443168cc31b56492c68e80871a66081c40c882110f235346c283d31b2e0fa43eb84e909e203bc2708dbe9a9b174c2eb842f0862181c91c4cc39b6e37443168c99198634ce1248d32998702241eb8d09006e5c940f98207088a20646c287d71a9a484c6614db780ce32640ee85d10396175c0718e871b5610fc25e8db69a1317542eb804b009a3422743cdcd08ba3a1c6c24d978baa175c20997351b2d542e316950b14615c966e682951a65353607980f11a9a39d46df520f81e613d42fec6b509a117e6043825e8bef05e4085425f8bfa17e42fb920f04bd17f61038cd9103217f4417825e99b33364103548786b20b9c382874d2e4a215443194869167136c06295ea914f162c48546ed9166229a372c6ed0dca188234ec3d10d3a1eeab9bc1e903554d7e0f1935eae6b18f420356ff82fa5bfab99c2530cc15cbe3188658ae5b1f3437a56fd88fe5bf444557238a32300ab90d6eb0c4210ac2bd54d1a8fe00eca68571ba41a3b92b8bc3bf2e27171ca3b570f82fe1d841ca57098c7a52cab81c6310de15bfe0bc8028adfb073c23c857cadf7488c3dd56f988fe12043d881d50a815bd60e7857cade31d542be539182fe4e42b77c54718055bb629d87baadd71d643ae8620add31a4c44556df8a8e0faa973c62b25cd5b5e0498434ad4314f423c81dead3f18ec3898620ad335a8422796992d3d5b4e29a85070ac255a430b84dead8b03bca525699ad325a842298457192d5a86b508dcb08aa3272b50d6a12d335a6495256a1ad423622b5fc15518a95a6631996989983147c66056bd88f258cab5cc4fd06560012b58c51325e95abe28981f8a5cf13c497356a188a23272973c3e925ce132e2e585cd0d6a132a3fdc7fb24655a66b4c8d892d3f115c63e569988a2113c64e44cd8b96173407984ccad2f03fc01456898d720bba109c62f04251a9e343859909321a9ab43d59329b2222ab3ac6e30dd254d2b33c3cf0e221eeaa7ec09529f95996328864b0c41596e3e986930bea071c24251e1a3c208dab26d64d06560c547cc4a11a42606a24b5ca11131a029c4b54a11814602945084a15814a2852782ced3062a3c12b2bc385286559367b48317202d592634a92252c0f581c162562d8c1e181c32f4bf38d8a0bf25b1cb632c3e2d6c3698bf2a94718b4a515409a8124892b12c017017a08d4912561f8da25992b0dd10521e2112c77d56178d8e1b0c3dd56118e261eec3638540ac1b13b4821505d89e24172b05c0bd058d581e05e8278ac034b7431e963300c64892afcc63f0469579635e86bb0f7557661289316ab97179492855bd83c20ebc0508192ab6b1d5c1cc55a78fa24942ad1c7d309724942386c70d0e161882acec3692489565638895b4aab71f24aad5589885a121aab7c7cb0f09556e0f284b10bc5555e75283171d85552e91b94730c36456aa9dc7cd0d6154a610082a489bb13742be5441a8822a62a78d4f1138d549e20396d72a3719143dd54ffaac219629f4c6070c2e4fa2999d3330cc12aa6b418aa897170d645c554e7a91a2ed2a33d6e913854566b899158a8a7104c8705447adf226b2a20ca7105ae25f2a0ed2030eaa539c3c2540d8cc60b2434f96d6a7eb048c08e83d1264e077c0b893b6a7d31d4cb754abda91600a4993805705912aa65aa8aa90dae2af2165c1fb05954e9e257849d16b14e5ead19380a7070e845ca53818f8a1aaa9b7c13702c14d5686c90f909f23e2a9a8c6bb29694cce12b863f0cb144a6308865895f7587c4c9912915f547de57391f716954bfe57395f917954b8e578935117cd4abe5a982dd13594a6630896329c6b38d486e910709fa3e3a949c4f921b549ee041805300b21212825c68720950dd60ff8133026e0dd293cc40d00ba222a938c059010549ae86e90ff09e63e3a933c04507d9495e338842e8d4b1f1425586a4a44719443259282a3c704dc1a94bb98c9a194c941411b8c5e13cc07994a4822b032c1498bb900dd001608d80050229477631e865ca3670944acd4e3b849230e2353c7c903c638ea2afc4230d0e1f0433d858f0e961a9c46e8889112a157c0dc8466a33703cc078911ca2cf18e46ca514d830e062c7c151338f921f0c5f450e989fa2eda86ac62d2a4d2f7675f8bdc9c0f19bc70350a98f8e5bd284bc68d272d3fe6337956e987318a461c44d78eb2135a5dfc7552c99) (q (ReplayFast.packedGroup 6 0x112c88c815308da11840549117009e18dc1ea81f500423e6401a82851a8e117c88f80870e821abc858974b106a21fc005840301de466c296856104bd1d06043845d08ae277c88d844b2232054c23684610152445c027863707aa07d40108f99006a0a146a3845f223e42c4ba582b3106a20c443f800b104e100c077919b016214b42b082390482139c330910d0e82585a12fd61709cd054e22e845713be446c054911702a612fc2259119242e426c043828f009e0f540fa80211f3200d41428d4708be447c85896032e960acc12f8835106219840058827233602c42b08241037e495c423910c82a7277c22e844b2232485c84d8087009e0f540fa80211f3200d422b911b050a351c22f911f0d5a42c4ba582b3106a20c40058827233602c42b08239048210bc92b910d108e58b2054c9df08ba115c88d82851a8e117c88f844b223211ac96e801700c210c42b481df0bda02a2010c153004107e6047846f086100860fc80208d875d2c85841f993be117422b911b08be179488f402193be117483a845722360a146a3845f223e112c88c80210ace00b490d845d13be117c88f844b223241d40108567203a188c22b911b01521184235846f085610b488b8637009e07e42018881106e208c3618661047230e480b46c393be117483a845f223e112c88c922521625d2c84d94d904ee0e541d983b50b8d07e629685568153117422b89df2236112c88c9217097612f484d86a301920a3c85882b32e9620c442182e10476405a016c6ad08da12ea010d01d08ba115c4ef911b08be447c2259119004200b43d086af097611ac054911d03f2180e30886090cb102a626389e2805b00844ef845d0896446422f911f203a16fc0d285bd08ae446c0df82851a8e1b0c01687bb24ae11ac4f1402da03a1ea49a887868043117c22e89df223e40742df81a50b7a1f2c01087a90e5a1e1a010c45d13be112c88c845f223e351c142901d08ae446c0df85bd0f961b0c88e83d929fa426c3348087051e16fc0c181f507be1eec338877724ae10d4891846b08de008431286b5222e5bec31b84c50c060324aa587ef1cae00b405446c3ac2e07e20a9c45d13be407422b911b050a351c22f911f089644640fd863f02a644742b081f9037e1824b0b86c30d5e17ac32c925b0b79054e8978152985f159c92b46238ad2066c2df415393be1174225911908be447c6a3828508ae446c0a98e570c7e40746578c2f1f3e1c7c22e845713be446c1428d4708be447c22591190c46445432890170bca1d1439f873129ea4434236824b06421eec61c8567103e16f446987650db130be016845d08ae277c88d844b2232197c6179017222e42c402680cb0492363471d4caf93be1174225911908be447c6a3828508ae446c0a98e57005a08e480b90b11872032c41087eb195e30bca649116995f112c22e89df2232115c88d90b1202e0a84990863f03f640741ef845f223e44d490e92832dd632ba90ec2851a8e4872990c0eb2b660aaa89ac23908ba277c80b8c39103a2114225911908be447c6a3828502a6395c85880cb05421a8c171512f88ba277c31f81fb203a112c88c83df050a351c30085fb0d661ad488a91230c424bec33686710516405c914865f0cb21bc411c86a30eca20cc61c4f9f8cba1abc3568f9f0ce219d4b339125846a4b6c02d82c69f3f1ab4357863f03f60f7c38686212df61eec3ac88b7096616f20a9c63f04a6054c7cf86072a61407622e89df08be146c88f4f9f80ae01049ba8083017248da0a9c15304a64c84992865e84bf021c11c825320ea405c02782b3006e097a4efd21308be277cbaf8f9e9cb730bc2358849001a003ca67840a93bf117c225845725da277c0078e5b1092145cbb1912e9cb74bb428b92ed08be396c28e913a9cb7117c80e86331cb5407622f92ed09d2013480e94f92269277e97685092ed2277c976845f2ec9277ebb389df009a4bb4274845f0a3a145c89d94f92039277e976845f13be145c89249df93be181c424800d08be112c976860f081611ac28b912aaed711ac2055769a5da115c22f8517225d5d9e4ef860725da117c28b8e5ba93e396a4efd2ed0a2e117c4ef92ed226b142489a49dfa5da13a426380f32ebe14744ef57658a2e44d2bb1d12b185e4492a7cc0f307b200d40f9832b042e48b4a7c881893bf112c22f912b203a44ec89a84350d6a085c2ac89deaec3225c2684c8f8656323abafc63325495d7635f975b8ac2139288ac6310c66448a7cbc315064e0cac7cb4fa39f460c4c19291149f473eec1868fa2aeb30884164559d8e225672babc5530df1064e0b483a703255d56349840509095a3eb47923aad0f09cc05f9686adf71f2c35696faaea7181c30b86f8aea3152ca59574fabca18c437c86f30c961b943389228ae9b2a7416f89d2ae970accab15749943e5cac51457478ac214529edc5d527b55d1630886090cbd5a5e25b9216a6731b1418147f98f821fe267dc6b501e633ea291c523277506d607c812b02924ce206ec0412d2d035e06b81b501b951862529460ae870ec46158243199d5d0616780ad01b15cfe18b9010aab309cc13a801f2e75521e1d09486a0d309cc04695589c8308f411f8e4097272e4c8344e1185ae1a243e4955b09623842b9ec56309bd2e7e59b8b9eae77183c30b83012be14d6e9ad8f5d1e6a) (ReplayFast.packedGroup 6 0x1f8c90e932b009e1eec35794110f7a37349dc838f2916050c02c83f307ba426403394f922330b645718aed03ca4462a7cc9912aee0df4a72404f8fc648747d5838f0ce6013a938d58d2af9013e7d5838f2772522c1e892b7009d0e3e93988b3058d013e45987e3028649c413c838b071e013aa72c15f069d4cae4c190b1299e22cc9a387e3243a4ee47d5948b00b20f7484c932b1306533c3f1921d277222cc85893471f56522c93893852bd60164041804100860abc47f802d08d61bfc9f883be8dff079c37f532b930642c4a6788b3268e1f8c90e93b91f56522c02c83dd2132260c85894cf116657ac7d5938527720f4402c8083055e5394445815b113215a499554e5855e22cc9a3826727721f8c0a1921d1f564e142a683d1256e5d1435787bb0ef61d8c2b59596a9c7458482d83192305533e4c194152b5d504e22e8f1888eb098c23a53b98cc6505440a50b1a1621982938c05907ba003c84c9270a74b41248a9831f1f914cae008800f033a0602897cfb920720cac8c55021a0420c9c7d15021a0423dd41888f62a0430c3c1949020a1330f440f6807d1132057c0489099270d15b63dd856d1c711076aef841ca23312b49dc4983a232260c43380592232020c31e95af296642c4b16963f055e0aac89796db0d5e0e0c88c932b00b2020c02192b702b65a84772512fa2324cac02c80832c7e18f485894b31f564adcb7682af05560e14897532b93060ec4120823b02be334a4c1d0b1153644644c1963e9c73585c2724983a232019c4c1932b152e25f425387c714e2281c0568e38a6a30aac992d4d911fd4c862a385c6a25f58b4b6d4983a232510402c80830082079c92d82af07360ee454e9351035205d44c18d87225d260e9908985130616149925321952e4c849afc58515294d4688c857f264a2a5c995c63d2ea14c964be932183ca2a2c3a68a770da6507a92dc3b3265d4876322871b296548560b4859d0746029c9af519b8f924ee289ac31f023544be2a58814a23f02ec25b80e8a23b170c47f5119a1621984ad790a5896e429288bc215050a36b622e84451b594456339838504f542de2cd85951555106e1f2841aa16318f42a694b2a14b02ecaf4509b89262dda7d5c6931f55159eb268566a13304140144e578c5e395a584cb53135a0b7c53b4345868a2c2280ed4152d76407283ac4311dc9407690b82c4a02f1afc2724f9f811a023c33b4f998dc61ba43104e57807e395a76dcb77094e26da72bd3a507d132be2588806991f505490b4b2d85be2a4250ac3d1017a024c0ef49df875a2e824e7c7ab058923e622b8eda91e34cac36f487f964a0b4c4e343498c2e0d22433c8f1165a0b4c4e74843817602d421948378d2a034a130c37129c6098241ac62f29c920c605c82c8904f02ec34984b711151fbe31f86c28abf123c2af435b86b62cea3a0c4b30a96198ca2646c3826e588a345c39b2ca223e4807829d1df917de38d963c8bdb42dc1898f928acf429482445118ac2265a147d1091dfe0a3c84c434984ce48fa0acc3a105ce508c43394128043516c2b085070fbe5d6c29c86170041054e50a899281531444bae409d9062210c170404f83be05641a7402d886a07d4a804021aa62077a005c9df08ba112c88c84572236002c83a825f222e117c88f8021009e18fc7cc90b10536054c0168017012a08cc99082c6805b11744ef80211f32002c83a844b2232115c88d825f222e42c40a9845f223e013c1428d470152015c04e80e30bda00b41a4921b080719c42b38434869358b433084b7086502a622e89df00423e6400590750896446422b911b04be445c85881530536117c88f804f0c7e07ec1ef82851a8e08cc11a81f50ac2159c2b480a9069248642fb81df005203840234349a1620a146a3840301c2077c1a493210f761abc90d86608807570c98e4153806a08e412982511cae405c886804d02a5097e23595ea813b277c22e90b1001641d40108f99006a012402b8e57013a08e41289017221a054e18f8114813b054c4ef845d001641d4024844b2232117c88f845722360084027863f03f63e641ef82851a8e08c40fa85610ace027488e846d0856179426286af0f76097c32f9115202e13d4a7c425f8ca21c320fad4fd265a10c20a9c9df08ba002c83a806300be015c225911908be447c22b911b0042013c31f83df050a006c0548431086a181c338962d0d1636da054c45d13be112c88c845f223e115c88d8021001641d4027863f1f320a146a385610ace466c88e809d08da179426286af2cce197c88a901709ea323a04ec5690ace18fc90b96bb097e12f416386af0bda47843dd834903bd013e0fd83df039e075402d808f08de07e42b0810b0052520406f80468017277c22e80211f3200d422b911b08be447c225911903ea0274047846f03f210cc90b85610c1e426c8cd911d2c66021c1ec9117009e002c41a86c2813b11744ef80211f3208340549117009e054c12f909b0806112c88c845f223e19d404a9569233653f42b38457223654c41ea81f5006a42c490a94d904ee0e541d99017047630e440c87d7013a281c2f2938b0989100e22e89df0896446422f911f0cea0254ab4911d29fa159c22b911b2a6207f423683df050a351c35792250966536413b839507660ed4b8b974f202e13a4a7c912284bf117422b89df2236))) (q (ReplayFast.packedGroup 6 0x25742cd83c712be1f0c2468923091e0a4449c88bd117e223447193d70ee21aa64a8839b28d6073c0e393d88c17256420d895d0b361f0c24785db117e238c3b883e107be4e444a483a112810f1e1ed83df1dca182c351841b12ba4cac2bf83c705225adc4f9460b88362574995857f078e182c14889390d12387a33ec2d11c3d182e1ee83df09121264b718950878f0a4449c86890d4624748f581e509620f1a20dc48d124655e44ac932b0b6e254c30582db12a2108c20d460b891a248c99585b712a655e44ac83dd07be0f844af867b0bca47044a896f92dc6255c48e84c909524732247c3df07c21d34a7c448d87ba5944247860b091a4a544af460b92ba078c3e185a7052224e41ef83e112a25a8c2f088bd117e223494288e327ae4f544ac93911292064c225954a891f59444ae81e30f86169c0c1876507b60f7c1f0891d094e23fc2f085c3117e4e44942959712911236b28895d03c6169c14889390d1219ec2528e0c85b70f741ef8693096611fa148c941299e2544247895d0522124c4a6429185220b6c49183e107be12349c8895902d625943a5848f12ba1f0c1d681e3120e254c455855f8aa65b3a247c60b2b460a4416d83e107be12349c88959124625941d694cf12a24da44af448d85220b6c4918965075a0efc24682db0c160a444b28923299e2544ad1895f0b4e19ec247962a891b0a4416d894912ca248ca67895d2d46201a16dd4cf12a20b6c1b3895908464cac2da895308370f6c1ef894d2da2580a1b3c5ab2a090b6e1ef83db00460a4416d8ee5124624cc053895d0b3a533cb5181e30c1618641f084bb26ba177413c88bf27224a144ac868b2a590b6e4ae8291124616740f182b91292533c4a8848d0bba22fc94288bd11624e6c4ac95050b5e0a5e4a9968512810a46305829101724efc4a483df052e2efc4ac94cf12a24cac2bf939b116a22142dd895303d2583c03392cf091258c44a6429785b625644b2829712be533c2af895085b7182c4b28297259e533cabc84ba852f182c14880b9277e25240f4960f00ce4b3c24494cf12a20f44ad1895d129a166c1fc88c1117a2214458939b12b2174c9d185b102ea077c4a9841b07ea04e44ab4291a99e182c4a880230c320f7c1f08933052e2594148935d2b4609e44ae96a327221a0481c859b0f8625641cd92c08523182c14b8965052224cca67895103d202e401183df07c2257c34387c10cfa0b6c11095a110624eac3d8939112b225047d183ab207215fca16837d12060d3407488d906ce122421286a885b724cc14b896512be19f4a67895107be0f8416d88d52722256421190f291ab24cc16d896512be1f043438949074a123c35492ab11aa256447193a30afe521214bc60b01720f7c5df8959052224cca67895103d20f44011861908460a5c34a932326ba5d6413c8925134a25041a2820119c90a5ea67860b12a20f7c5df895908460a4449980b90046257c33f829721e60edc16d822127550a4649994cf12a2471c14889650d0240e2148c60b0522008c30c935d04f2187401382ff13490a468e38933299e25444af82910cfe0a5e1ef8bbf12b224cc21190f322fe0f7c14b8f468523533c4a8895f238e24cc1ef83e112ca19f414890d121e60e94ba74291a99e2544499867d07be0f84148860b299e2544011861907be0f848bf909d04f24d8c3d594a72d414276a67895107be0f84b6d50399266008c30c83df07c25becba8903922fe09fcb76909caea30f7c1f0829185220e9482a974fadb62522b7dc933004618641ef83e110ae43ccb76c2792db74e44b50c42312b1471e3058933017200740118613238e249411a93232756257c16d83b712ca250433e8201201d471e9ca860a9f470f7c8e34f979f2e3e8ab28c3db07be35daa42c67d290959363e385daa277418c189913a9e0b3c147ad550587be0f84a82563da71a4f0aabecf5b1d42032c883460b87b60f7c47f957d12ba572c305560387ca17948ca55df923a0f6c1ef85b90b5616d4491895912a62534051842307ca3caaae5c7d32b95565e0518192ab1b0f741f087050e0625146298956aafb533c2ec83db07be12f4772551da7462562483c10f0dae241a305d4cf07b60f7ca8e860b0c26155432c55798b5a4e8aaa5c3a7290954f60f280db0fea230caad54cf8d3e533aa7cc9490e9653969c88958a71f0fd43ca938ea99f0f741ef80c5090d51ae1ee83df0d26121aa0bc1e527f14ee6349847ea74705d4a0b5365923a24cc1678938a6570f6c1ef88fe856f51ac9d182b68f1f03143c7521d9d1e49a40829220a1331c441a6863f2be1260e0b481e30f8e54f446088bd117e23bc431928524c60644184831728bd22ce36384de8f7b499c0d4438f9fba44e418b91da809f260c3de90b11f560e3c9dc948b00b20f7402780b9264642643f1404f93061ef40ad804e8f7b191490e95790e831f8ca0a404f91664cac52d92b713060f448588fab265622cc9dc95af282a0314027874111321eec3de87cd151a2a5c4be8a9d28d222f443194cf15161a2c3a69364a99f0f449dc87e302723eac1c792b7068a539288cd20114ed22ce4c190b11f560e3c99593b929160f4495b805900ce0fcc1ee94cf11661f8c90e804f0f7637343de94f9223242644c88201135954060f39454a9f342c47d594cf116657ac4c183d1256e) (q (ReplayFast.packedGroup 6 0xc247b646ed925e258c1d289468597031434f82ca8c3f1bb4485441b8e12106a2fac1fd03f62474161948b038e02ac3d1868524e65054498861f0c1a38cc2fa9431124616d4b658bdd126a247c48c80eb126e028c0f084a90ff1248e009860d241a2474a45861f1c663b9448e893103f650540fe927329161e8c16181c70bca50c22fac7a3097e183400985f50b6e5c6a48ed6cb1252239e0fe8bdc84ff07f4473827f1d8e0a0c7fa427f84fe5ab2473c1fd21251e4600a81ed01ce4ff4a38477583d616dc0d447738eea1e443b948d58f8e56c2415c41300660cc401194d5105522d631f825325e522ae29a8662914f00f43158cfc90cf02ec6824113807a044c1f4485f8aa616f241ecb5b095a26ca413c1c7102f073c0d448078086020a3f8c0150eb61d7cb3247e18c6e2f123b8ccc321010e9e1d38b568e03078c0f089cc81ab078c2ce84a701460352354c7d1244d19f643394408cf315f42bb87550b8d187677a90d708ba43ca30ccbcb165a271a309c62b07d1182e346963687c31c241f045f98aaa13122f0c5992d09157e7208b928ab718dc0798bc48a83217c40d45018d6a13c4a51448f8e0a0d64a2441b7899214c40db92de891b1d5c1da908488d35614983919d08963cd220dc3e10dda229a1edcf2d07b63d2a1f0c4c92bf50f7e7988f5309e23d6a1eec0a30bca58ba1edc4f11ea10f1e27891cc86eb0e7c2c3898286cf1a34b4d434d8fa612e435843338976131405d848685d70fd484b42db88464a3215bc1d30f750a5e317867885231c441a6425b82e60e42044c1f3006e02249e3421f806e17e2013c62f040d008e31b821e803b1ea43c34015aca22574011892303c60074244894d052224e401383db002a16742ee88bd111a0a5c4ac93d712a2250412d855312a616fc09583e52d85096e1ee825b01760f7c2438685252a257cb28895d0046248c0f1894d0522258435280d313e50a5eb28895d0046248c0f1801d091216742ee88bf250a0f1c4b283df07c24e44a8285af052e2522011c01d091259444ae825b078e2594148893907ba0f7c5df8959056e254494a895f0d12160c01189330cfe19f2011c29112720f2c1ee825b056e254494a895f0d1259444ae87c907be0f1c4b28bbf12b200742c184890bb622f42e485d70176121c01189490e9e205cac689610f560ee417583c712ca096c15b89510bae02ec1ee83df090e008c4a48bbf12b259444ae801d0b06122494a895f0f92176c45e88b10f620f844a9890b27da255a011c1e9004600544d2837528a90ade1ef83c712ca2efc4ac825b03d200742449651052224e4230836712921d5c1db8173066612ec2dd82db27ae42144a98891113e0ada1b3c29112720f7c1e38965177e256400e84892ca225742c1966c86670edc0b9973685b725341e382db12c900764a6965112ba096c1e3896507b60f741ef96e312a2124c00e8923177e2564211946d232a0b6e2dd83e512a50076b28895d129a0f7412d83df2dc625442498291127202cc34685c9078e25941e5861d004e00741ed861307c2078c2ce85dd117a223423493d707ea25644ab93912a0a16bc2468c530606254c0b18237128a0f943f2907f0666446a12dc91d078e259420d895d06ce096c2dc82da84b70a4412d91eb07b60f7c3804367878e259420d895d06ce2564148825b23d60f7c1f0848f1dea156c77c448f88362574247829104b647ac77d448f878e25941b389590522096c8f5895f12722474056857f0b7216d44918953095207840b580d90fe64a140c7810f1281106e12d895f123a0a4449c932b0afe50f448e83c712ca0f8420d895924060b6a20dc91d08361564148893904b6257c48e857f254e22f441e92ad04b217641e389650b7e1f849f1894888370f1c4b285bb05b7028c491425b878e25941488939123a02b4995857f05b625740f2848f04b62544a3581cf038e07544a685dd117e230c94287f5091a256420d89530b76248c051816b2a5603641cd82af26c912361ef83e12de1106e1e3896512ba15fc24781e50bba230444f83e5056e13a41ee83e112b216fc24681a7083604343d485010a8213244ab448d8b7e187401383db034a510c2b3894088370f1c8428964856f13a42bf83df07c21b3c3bb87830a0a15f408688e684b7247416d895d091e0794995857f052224e412d82b7284e256215bc3c712ca123c0f2857f0522008c30c83df07c24e44901827b1292248c05182ad07364ea212dc91d091e0794148893907be0f844999365014a5d0415b87f104b622344a493d729c90b6e99583c712ca0b6caef8950878f123449185e10c160f1c995841b0b62254c36b894088374cac2f0860b078e106c3b2855f0b79182e20d895d091a248c2bf85852a39178620d895d07ba0f7c244848f123a5b8cb51448f891212c424d895f0ee225421e3d32b0bc20f1c20d895d0f86123c3b28291004618641ef83e10b7a1a049c88933100e09ec45f82ad11c60e6c3b745e1878e1234491829112720f7c99585b112b219ec4af85e1123a209c4a8966f100d17861e3848d12464cac33d895f0b62256420d895d0f86123c148893903ca178445e88bf111a238c9eb86a90edd0f1e1e3895f0836182c24487712d45182e305932a8ee30f741ef93b88c171d9420d860b0ab216f43b8880788360fe44ae47718836) (ReplayFast.packedGroup 6 0x13d462883f3196231749838c450ba21ecc4f1851702be4cac66e8c2d0c56013420983e910f61fb403880c919cd01ce6288cb511b63174039832b0c5a057c04c8c292656335c026841309e20fa443d87ed197e01d2039cc5d00e602669838c450a2e17442ea87450aad01ce65a8ccb0076236c07981f318a20fcc1ec8cb118ba335c981862f02be30a467a804d07d221cc3eb8d3d1cae01cc04c8ca49a7b32d469e4c519a8232646284d4199323382628ccb519760cac6d14c29996a31441958c2899af32d46c8832b197132d665a923518b932d665a9307188a146465a92bb18b932d665a8cf91ae20c9466b4d3d849234f266bcd55199532d66a08cd7065632d26aac15718b935061938329262932c69838c45098e30946fa88da98eb1464a5a4c5d98ba4da46b48c751aaa0c9c66a4c7598ba4da46b48cb11a824c1c6228cd5065632cc07e81a518ea356c2928045025531d662e8d6508ba31d2658ccb1061a31741888cf9251e33526e3c52725e132c662e8dc7062e32c46aa8d71251f4c1c6228519257532c66e38cb118ba0c5c6b49307188a1e0c9474cb19b8e043417293071962311291ad30704ba31126e3c2e518ba4c1c6228cb51b8e32cc658c25d1961371e9838c45246a31740ab8dc71ad14c5662e9314996b32d462e81571aa933d66288d910826368a62ed307188a17442e9936918ba33d29b4d307188a14649784cf599ea33e41918ca699eb0c7c1908cca98bb146c9098c5d06420c64a698d7098bb337462e845d19e93df618b8f7ca6cb00c4125950aa6574cac01e803318514cae65c802f187d39d619883072cd1354e31f865c80070dc40014cbf849232b246dc5d30baa32c446d8d53197d28e631683151471334635a86b719d239d466853278aa60db298fc76721a94bc639c93189a971acc35a86b725e2352a4f2c9e50b2e27e298ad315194d339e2e885d713aa12f4673531b802e020a98ac15719a9371e18a8cd49aa7371c1958ce89963354c6658ca7062a32c26a9d5231aa60c4c67c53078bae174c983842f2629351e35a86b71b0239d46a35307a60e4c5698a8c9f089236c298ac45f088e322a983c6070ba6175c2189239260e362c22f8c7ea60f116422d8c9ea48f0fb41f5800d248d4b7e36b85a50edd407e3298cc30d6106de4828889120222a40db4fa1a03e0cac7d052cf9d760cac76a42618d6e18943b486690dbe238441780ed04c14b2605f80c3023d4b0607984f3099d23c6317803f09e223c2956c50925d94aae318873b2a3d4a9e050943ea53f117c86f52958fa64a3634984b30d614a0e0ff81fb06ca4c4a92fcec51e320c547804f9586563e52495c1ff03f64c4c4955241a18a3ffc18a90aca47f079406c52238f921aaa902cf931efe0c547b051fda50a56f216dd3e505b51be631886f880c30184aa4439582fe1d84a3b84e3072947ae7a381a8a38f025433a8276a383079c97c81a6a33b0c048855015a0760c5c80a5199818600a2165c1e523310a0e3a682ca800300040038116813b0a0c04e9562a2ff00fc12594cb052d134607984d0a2cf0e1c1df50d78eaa1e1a84ecb17168e2d2459d8cef1699425eb4795eb0c91424e31088fd0cb13e661dc81ac8c8318fc0fd86310e6a48a4af286730c41187e320951a87c3187c1f04015802a3e62840c01528310d2600a834881bb005406e5039802a4c7a372c0150dc9408600a9720a0370054b754ff5802a5a7a7d1c0152dfd365e00a8d96957b005455e4f47802a4f9a5dcc0151771390600a92228e1b00543864e33802a4fd270fc0152731383600a96749c070054b324337802a0cda00dc0150035373600a9534921b00544864dbb802a55426dcc01528e536d600a940a9afb0054a3a4d4d802a4eda08fc015023d341600a92c899fb00549f54ce5802a500a661c0152629323600a925e978b005491f4bbf802a4a7a0d7c015035d2e4e00a928296b700549024135802a04d20a0c015028100a600a80288c430054310495f92be47f2596d21703ea41f4b0549f3aaae3b5a4c1c015245219cc3724965857a258e15596a692c30a4c14a8f3292bf0a4c14a8f5c92bb5cfc7fe49198dae165c3b742b783a20ada306c60d0c2a197a229c453123117860f185e085b7163c16d495b876a4f124acc39b2041255e2448d4c92ab08ec72049538eaa380a109c03f042525463189166929f57144904027807e009a4a6c6c72e79252eaa297429293030cbaa49478d2a5d624a2c51d2951250e2e88dcc89bb12ccb2d417982f213724a0d6991af924f6b4c8db492735a646464937ad3236e249ad6991b7524ce00a82b103624c9a494c5832ced16a655085a8924319bc92041c187920702473c55f04ff3f8c7ff82451c25096e47396cb125d086e10d825b04fd24760d681ab22b623fc294878c84b7096cb98892f073a24f248dc4b326e1241e30686150cb91bb63e793c884b707fc0fe825b2636251a12dc25b04fe086a12dc963043609f40ff81fd075e1bb412d89208beb05d42d8936684375cc449740038d72000c10d42cb82d2241a0d8c91d036224c448d41b1923a522c3d881b1128624742fa82cb03fa07eca4587ab0f6e1e8c93983d10c1a252ca7f938f0a9a2552165c2cb129d24960fd81fd24e5248eada83ba8beb17d44ad491f82d24b1248cc44708be3d023fcd01b2056)))) (q (q (ReplayFast.packedGroup 6 0x2be244dc62d0076226a587cb0f218533963b3950a99c351dca6c4cdd8126023c2e94cd7859a2c8a66ad02b217e08ec83d4cd18482091c7f54ccb86563ed2663d2cf1eb932fe5648ad309262b2a65dc55b05fd2d9e922959d0c76197a24cc49916ce125484d4b6789322d9c2558b64886f19c421b45718ae20ada47ed59d18de197c31d88fc9973406c2bd4cb585a62c9a659c65f2c5a17441e6827a996315543304cad879a1fc404f4ca79db23bcc7f98eec994b0c941938f92993f027c3c283cd077d326664c831f060e3e7264ccfa9062644425acc319060e42ba24ccb6116b212645af417b82f605dc0144c938d260fda646cd0b01cd216e93f885b21e610e486f4c8b896e489a16bc68905ae4e02642c1e700f236e404d80b51a9a06a263fc1c7273d31be1e78137013531a631e961298cb0f4409c81e70f7622640b0807f1e8d317e0f680b9013531767cb90151ecd1d76215875d2dea121a62bc05f00b6026a628c1cf2516456c34b848498971ad49604c458712026a620d3130c92138a61fc62b266d211e18b952489ff13fc4238fdb09ee3f0a423c4eb09da3f2227fc4ff1fbd0d1607080df026e0da499f809b121a211c1a28db90122060261bc091013530b619590e8984f10cc21886710af11aee15e96dc80c31bc403086bb0d7a1ab4612c6af013d018689486f0800f001c0304641800e190230fc0070c3d308e00390929307001c4c14bf3800e2fca50ac007142915b6003856c977f001c71c4bb7800e54021a2c007068906d600381b4974b001c90d4b87800e53125aec00720d12ce600393388043001c010469d800e1a7247ec0071a1123c60038d1c908f001c6df47df800e1f7a401c0072c211f8600395408faf001ca7f47bb800e38ca3dbc00728111ece00396168f4b001caf246d9800e549a362c00723c11ace003934c8baf001cb3345d5800e55922e9c007246d1746003956081eb001c07a455b800e1b12292c00728a9103e003945a87a7001c67242c1800e4f4a02ac00700a90a2e00382c083e7001c47e41df800e32320eec00725dd0766003884683a7001c5df41cb800e48a20cbc00724c103e600380f8813f001c3dd409b800e077a042c7bf032d01ce16989c880e3001c030840a800f001c2eb807107a61edc0ee85d300e64da404d809f010a36c464f8cc71bae492c01c862b1a420b1c950842f010e02646e186651a1a1ad42ad408580e201cc9b4809b013e1174038862707a6001c3db81dd0ba6175c6528c5718de322c01e924b18ca0b1c95084310cd20264649808518be1ad43f0409f80e2110c0388445193d026e03885d7000e56bc6ce8c848133015c129937280e301c40039307182a3112039c155000d01c60398071013235ec925828b05562b2204cc07300e2175c5ac85d308462d72039c007256e35d403885d700e617540388b4c80d71844304865c800f1f5c0358355260e31140ec81cb000e146c0b04007800e026c0358099049600c41aa80710ba217542ab871f25ee32649098cf50c5a082440f88d310c20d8419780990c5a01ac1aa92f700e24c1c62285d10ba616f42df8765023a1b6435982ff1a95001e0358355260e31142e885d3000e16f42df809f0f4a4bda04fc09b00d60264125803100e2074c14b88210fd6027c9268cb0813f01c40358099049620d42e985d1260e311400385bd0eca027c27e8071052e20843f5862f00624c1c6228c51249a103c6fa929d1975074e04d806b0132092c01880711b2218b410488210fd632649268d74800f026c0358099049601c49838c4509d2145c41a8d9100d60264125807109d220d49838c450c5a51ec6288007009a52946818c990a4a32ea04fc6b511e1026e9838c451b8e01ac1aa92f6813301ac1aa81d9039630dc04c871f185a01c46538cb319321ce49098ce119f2337466884f108262ce204cd307188a17443d98c990132329c6fa851b13c5026603583552a0d01ae0358b870136026466e409b970e1d1498c806b185a2e1c64c8ce10826055c6538071260e311428c850719f22e94674406b970e1f5c0e987451846055c035874502ae0f4c01881f300e24c1c6228c99013e013498c84e90a32141ca328bb710e621ec1508293100632b461f8dc30136567a04fd307188a317465d84fd09e6368c6128d9280d70f8c1e9803103e601c49838c450ba21754209855709d214642838c9919ea364c65d80f311d2046c08b806b0ffe027c3ed4c2383a61f5c611841319323212611cb870fae074c0ab8c57184e01c441a824918d1074e5c381d30132055c65c41d3970e01c49838c450ba2174c0e984e90a32145c2838c7f1b16364494b8d812486351c079881f245a234c99441d3821a4c1c62285d10396074c2e985bd0b7e069c1dc8c23013231fc1508d8a987f01c46e192331bad308e0388ac68faf4c1c6228c230fae30fc28b8e831882112c625465b8c12196a659d307188a33a46fa8ca6996301c46888d910c5e314262ec071106a09246964b87839607645c38c37821a05825c3ccd5186e4c1c62285d10baa32cc28d8b870aad3146018823f28f12e1e9838c45196637d46b0803100e21c7c39c8c99242635a46af8d5b0d6a104c5c34c298c563df246dc62b211d1f5e625845d184501d630886f680e70fd45a4407198ba055c62e8745196a236c0398ca719f2) (q (ReplayFast.packedGroup 6 0x195c1e1921f022224b413e84250ca6193450d825719ae449c42943c3822224b413e8657084a194c3268d7510821f4c35884b319fe0d941e283bb078603d267fc27d0cae10943e986b10966095caf593990aa24bb2420c1110cae33fc496827d084a35d442092f306aa0f141dd87cd01ea1ac437e84892b7257344b652f38cae35d413e8ebf25e2487c088892d084a194c3268257224e155c33193990a2e14748fdd2490789449e13e8ebf297a35d49788547213e4834006800f046e47ec139509f92c20a5420b853b184a223a66bc1e726de0b3e0888cff29120b3cb5943c39d7e09f41e184070e3a4e6430b96a510910f0e2a1853b07d64e62136c15704ad097e329864d0f522ee41e141b1a672095a088d09f01720f4413e825f1d7e335c99b826d03620444164863f25e60d14af4425fa13e02e407181f12aea4a840738cd704da4cdc6ba827d2bfa0444164863f0cba18cc9cc940d04be2e942a288ff0ef6171a84fc26d266e543a66bc26d266e1982136ccd7264618fc9ae893101720f4499b826d2b4e4e241a292f284db335c991863f26ba02e41e893371aea09f40f693890d8658b403e8c5f04da024413c4cd7a66e35d413e91270fa2322c0f685552cc2596466b8493111e1ab475f92f12692342c06f804f0a9a427c1fa8155260608541498cdea6934a845d25127a66e35d413e842503da58b4ba291270d5e4d2406f8ebf25e209d41c183cd013e174444c8c6f0e394d260f6827d2691449e13e93692bd13fb612482431fd9448698b946e822304441fb43c18c9632b40e983c0a0f30f941424e5d9cba449c2099120919f18ac31788cf20c91d6e31887790fad0e661cc875b20f14dae31887a50de54cde9c59337016e4dac05d80b90102484c96e961d27330a5490f536ba71602e499b827d27420dac6e89369ace63afa9a6cf9b0ace104c62653398c7e1b1299bc1ed010235d413e86570c9a10949c580e72b86561c95080b9016a1abc0ef83651d7e07f4978827716ba027c30b837d0e3a4cae0ab826f810214dc2a3810b25da011c6be41df8102039c25c86af03da219c326938b2c6602d405b92a12b86194c32b832d2742353408f855710060f141dd8257177209bc0ef43c3a1260f0a994c6210e3a07cc84983bca6330af412b53159f96104c70553078eb61d7c81c5093879a027c7bdc197212526ae33b8ff484df3fd438d823704de4d72493c7a9124d0a564b084131ef6258420989ab052a3cf28abd1511cd6104c8ab5303829635841c18b5ca5ef10e47a252f18ce64bc2493c67718150b460808cba859b48d42eb41b183620b441668926a5e30e1413a52ef8f664b82967c15d02ae06a2960cb510da62f8a95dcbb5256f2d1c3698bb2a54307240ed80e2a53b001c206528f803e031a93fc7a50dee181438e4f7b85263dea930cc2711fd40563bd9014a49752f40e396730c1e1b1291bcc0b013d48d63d48381069d48b654b82d9139948a602d82349beb005c6fa521ba062404c18b8f64a3f70df491d51e18b8e170c2839390a2fb485c6bb516f8f96175a8a2c1dd0469262e1a1809e9313262c368898893d327a48ed512989f213fa874c4ff09fa475a84dc10b0051424e3ad86209beb00346fa4717a7b61c5c31040d583720352696cd2d17c5423e30b8278925335d41cd8a2f178e24a45e443fd83ca0b2c3cb83fc97bf162c5ed49eb8b02165c5ef49e593ca16042c289eaa0f71ecc29550798ebe1882834cf3f1e6a104c6f74b6d8c1e2db281dc4f309fa3d5a207c40f25c1409e7578ebd09e23ada80ac781013d3fceb738fd09fd73abc75d84431d653f6e7ed84f909f6454a7edd14f09fa45aa60ec61f0815302e38c87150c4109b615881b107a209b41c181350135302626191e7111d0b7637a82dd12bd2dee338809e92c32584b0c4b6d8c2e1c72500d36b1d4a0a6c7b949e989fa13ec8d649b9894a26d24d9c09f0732156c38e42dd937226cc4f482dd181126ce4d982dd18162db24d9d707136526e6b0f89b914020b7460e49b98daa587c5bd82dd137139c63dd809b07060eea737c6c90ec5362e6c58fdb1ce210447374fdb882a105c8b74fc3968e2dfc1ac8bb29f6b0f4409a8c5e9f532ee43c54f0d9bbe3c2c2098f0c9f3b0234063496f814e02944b74f978292054404d4f7da42e3b92739cf1f019e032c7394ed98b86171c80d965c9d0719e42df4e398f961e1a719c2351e8e2d6c04d4df580322af26ebd62d04f1371e2a286629b8703d492e85bc9b7f33d47b64db1894e2eba6d1ca8d05b2270a6cec4fd065620d26c9c1e7113136468a2832b1f4936061e882bd0c7e3602665cccb2305362e8be8e73082645ca6c0c6591af71c340e94cd799ae2a3a6bad5a52aed35c62568b509ad302446b04d65864640ea6b0c15b1abf052c04d4d5b9e8e026a4aec0fd00511db63b3876d21a517b62f6895c9aab05cc0d44d4b8f96351e5c987849a830c7c1919010886f406c21b4d3d863e4022138c2f304e200a2696c3591711348680891fb22113476b028ac69a235444a3f449b8936592a437c88f10de43ea686ced328b24032684c1c903b603a2681d01b0ae933e63d087b10d6133d618f832320b533a61698b1696070aac1c182ae89372c0c24d8af4960759ec24b8b028bdb0cac2f64ce7a04e41e411d90bc961f286c587449b8936) (ReplayFast.packedGroup 6 0x24bc6c2ce411749339e03e807903da08e46738d85013258b4afc935d017205dc637517586ba2bc26c2c23919ce33d4a49807d00f21f4432580992bf21b0c9ae8c5f0bae19cc0bb4ce79b0a03a40af8ce7079e0ec45cb90779a4a08ec6694ce7829601e46c290a525ba08e4b16860d1a1601f40f680e922ea2b8c5cb8ce720ee334406f809b17863c3a8bac14b04723614306974500fa01e40f68351069633e406f809b16b6041418050779a1642f42089025047641da8b9c38105f9361607485551b0a45c634986ad0e8a59546684d85ab3a4c8c0748651293e36141d8828515c60f942a98ac29b0b03a46c2892f0ca2527c06f84b70aaa07b40a5809b0aa62434a5b88ff19ab024c2184cd199aa334466b4e3198ae08ca231c6d508c538967f68e3104763892582c9db1609449e1c087e0a23b55d488e45638ac616f285ecd0b2b5e42ec20890bca2331e94a5a50cb8eae421284fc7ab0f153f5e8c08f1f08ba45ca615c4fd09ea45d24d5c7a91355248e49183c4848b0ec47eb8245047a30aa83dc41520792e5e5cb8af096b70f345ad4fd7876230d411f8cd29e571c6c2ab4f299e32117c8b54f1d9066082a74ad6c11d293afe106823103bb0ec40ee4e95ad02330a4edc59513b539c68d092c31e6136fe1198017086d2d6e0bd8d60812f073404b8b5a9aeb24a450f43a38746287a67fc59b1ae90026004821497b31d8467f4bc39f465b5a5c7c59f147911565da8bc3171e2f643058b308877115421d844d1e55368e3d286f09aeb169c5064d5f807a3a9267fc57b0afa141c9704cf58d2a3ca266bd00920da08f485f4c45879a026a1add20106b527a610d80150f0d13e627c89e89813147437a4b35853e43ea53dc67304e924862198ee48fdf0f3c3108c0b0ab657c214ece95049641620f4c29d1e2d077e14f82a11e1103a63f7827d26a62f7434580e90fa2569c35881ed124103a613e87ef0d162f740ef8a7b24a202e43e680e903d20f1253dd62d2ce657a21c3c0f5070e0f140d485171b851fbe5ee8a7b0fde1f4435685d70ca2192c1e781fd0ce618842ad933e9437286c78e4a7b97ba077c3f7864b04fa1a2c6048a3b166929be53f8a7314de2a0c3058a7a9867005c1174c09acae58949784b358d5a2e9251dc11118ce34d41508cce9437112c8b84a01879e050c622923a86b744641ad8b54930f18ec38e47ef83be58b45ee87ef04fa2fe20bbc09104f209dc0bb869515791fbe07080df0d162f743f783cd0706357a3f7cbdd0d16038406f81df04fa1fba4b0d62504e91fbeb16867904ea0f44b2487ef0135251e7c1832b21a524b670990050826400a0efc1df0d150ebe1d78b56887343348638439219524a61d483ab1475215e08888568d17044434590011dde0a8486841df8cae077a415c2851a5620ac69141df83be2f72147c111051d223e67c834e83bf4e540f6808104fa4bc40fe92a12716570cb398b5d129e183c303861706fa4e2c04080e72b0e570c950827d03be1abc1b2809f26564ca2429cdbf19ea0c847eb473398160d3a249cc0b270d0b3eb94936d1f8109b659a8417166a10548c98fbd09ea463a12fc15504d90446088825f059e261a1e0c1d524320b22167c25f0222096c6ba827d2c7e0f4434a82cf0c961f443288ebf0e622e9416e83c12cae1b0c15d81e7186d0b6632887d10c961ccc0e98cad07790b3e75f82cf02be097c088827d2c7e0f446ba962d1b4619e45c380bd018a595cb0093990c66197c31d869d12861abc4478111245a12b424989c4859f09f46ba811104be58fc75f82cf05760f44b1693170c6619e47cb8d6105b119e604895da85b3258412f863f1a66257c50084fd0222368c361827d2c7e4be490f816125d64e6420b81ef2c02018c2068535111e11ac2a3867912510b3e12f811104fa58fc6ba8a1b1d7e58b4b24837d2626044488c82d929110a6ea1a922484bf044412f829b059e15342aa8c09018a5034262944c85bb0f4416482c5174a02f4b2b42cf85360f4412f81111aea09f416792e30aa24bfc95782dd0daa1f3c3ad895e878731fc16442cf8536097c08883c304a20b3a1e1c29b04be04441e18253059d0f0e12b921f0c7e097c088827d15f619643198961082e131444742cfa82a302214dc25f022230ca149d2f926de4ce212fc29304be094c685941524e645f4149825f04a65054088829a84bf0a4c6ba827d07861f4c92884b304be094491295dd24e602f490b96571aee0b3c97648418f8e4c34a3443c38526044412f8251282a0a6e25e829a859f145c28e936723f50a6e08889d5111d097e149829b18fe251c12f429b85260f4412d8d7504fa05240a88ebf04ae088c15d8e7084bf195c50d8fc304fa195c212921f25f2096c6ba829b059e1abc1e185170a3a4d9c12f91fa87874bb414d42cf9436044444780d129110a6e149827d0cae109463f82c9243e0f44326825b1aea25849cc84172c26198c44792eb213e1abc12f42958a8e1c743d2907a85270a5412a82530cae342c13e8ebf1436056c0aa814b1aea0a4c5ae837d26260b3a14ac65304fa3afc8e382950aa20fac6bb42958786079c6ba827d1d7e4bc490f8111125a195c21286530c9a21040a68157052a0fac28b851d26ce49240b983bc852b35d413e8ebf25e20a541498b5d213e05cc94e4293842a0a4c14d8cf09083))) (q (ReplayFast.packedGroup 6 0x9ea603cb712c124a84122856b2d9636125fec105013515ae122856b01ce4a843578bfd180e18cc42482af05564c5c32f800f264644542e84c0797fa2cfe1ad8b3e97fb15acae192a12b0e317c12282af0ad6582495080e70d5e0914b658731195a2e941df9575016a44541554bf9848a099c9ae456b848a0abc5b8856b06b52f5e1d8823d0482333a5e0c2851782116422d8c9a9783372422e8c9496bf537469a456b8fa2322c328864b1a160914b6588b526460aac90b88ff1dca1ab406f87310ad62d7c0d2911696e3342c59f4b65a0ee0ec25afc09f1ad2445259fc0c9048a0aac77196971e1d2c6e4a288fe9037086c6be4595816a09ea22aca9b15122a2c54e948714ed09be730845d1cd503263d68bc1019103a62d185a7180d032606484b925f9032612282af0f5a09bc1df836b047209140af80e7271202dc95081ed2c1e447c0ab845501d2032415591df242e0df48f086532c121abc96e936b0b2a31347cd804d00de1fa440d8b1b210e27cc22f844b20a52c6e1c78fa1198e11248e5459596365b7c59f426f8f5a0dac122815f029a055c1d982452d964e2405a95872542039c0f6960f0556165413d91150c2e0bf4357826e967f2c6c99088fe96372d7c5b2848b163515ae76c856b056d2c6e5b28b3f163633bc5b844558f5a11545e0c1ed02be0dac0ab814d2c1e4a84ac38245271602d40f696cb0f9a0abc15583b5222a242413d8bf304df027c1378b8c8b875b7400b879c8ad715ac2e143a7874e2d0222ac455055e09122f6c5ed11fd277eb9589de971b185c339860b930e027a22ac39b0f5a0d5412286570c9a194c12882552646039c95095872b86582424484b70d5e5b2c15581ed2712055c03880b508aa200c88a8621013e09ac5f9826e88ab115484e859b2cfa2ecc5978b8d17ae182c5e04bef951a2c841078b7e8aef15dc6f284431bd915de22e84451d190fe62bb83f89787024413d4af79c4a393c837823f201924ae8eb90e9234e13fa3d6c74506d9187642188fe8bdb58e42e14595848a570cb2745778c3a110c2258ef087f318749ee8efc867339c496192f6865b166c2ca8bce848b03a4122892b09722bb2122c1ed0aee0204433824501d20cb457a892b0672195c5718af115ca2b04059868d1c022ba438d90970d5a03d219cc32d1256122412281ed0aee02049b7810d15ea219c0748af715c62bc45798ae5158e2b042cd83f90da602cc34688c11c02227c57485472e3e2b9a196c32d01d22bdc68e432d848a03a457b857701020cb449584b90d5a1abc2f68bb90f5a0ce457648558daa45623d6c08103da0f3c9b7809f0e36155c28d87ac867303a42bb8081048a2bdc495848915e22b6438288d52bae23ac0d98855188e0ce257ed30b11a917b649584b901d22bb457e80e90aee07b40408af71256122443385ed15ea2bc45798ae515820fe4059868d118238044778ae92bee57ca2f6c92b09122bdc07485ec95fb03a45714af78cae15da57ac22126452b0e661809e94a710548a3495581c2037c04d4245848a09442bb47178e2e027a48ace4103b10bc631f956d08c5014610683b100ae014462b42039dd2080a122d32306aa0914074892b091212dc25c891514b60d945718ad915822bc45638ae515da1c1430582f092574ebc2bb42f195d20bc4af9491586d20dac5338a5714a6297452f860b0a9a298a2f6cad915e22b1c579870507f24c2caf14577848a03a452d4387821a17b213fcffb15e5091611c8ac3070e091413f863f2b0e118e36181ed18ae317c119427f95860e1c122827f03da219c0748425172e0cbc495813706a24dbc32487a10f521ec436c834d2daa155c08f80b5271110962af8fff1c2e090c7f3438784fe2b0c11c83872c5a10945fc935c884b4dcc05b9388870f03a413f89552646109425c86ad0d5e08e4b16860d2e8a0f3c0f68ac310ce561c07180b710864b740ab8ae3070e2b9456384630aee4bb431989450a2e4d9c605878d01ea0eea2bbc8ff18ea2f0a231cac704724dac5fe8bc325da145c956857715d6108c2c78fed1d150e1e11c962d0c1a5d1409b83cf122a4bb43198517255a21249b3865f1816586c2bb80110ba25aa41c380f50ee2293c50c442583da2b0c4339331016e4b7411c827f2c5a5d140748c8d10862fbc2a894b508c610941a6446391962bf457a8ac908c62bda5f7d65525022b8caf6823b049238ba5e1c46924e20cac11d82491be52456450861d0886112c48a8de292ab08e41b6827f83da08e413f864b12aa1a5499d495595865754325865104fe07ec10683b10fa22b0c11c86c30e8a1cc404f901b03a64c74909855503da219c9b98dbf016e447213fcac325422b0c07487450abe2554075827e92ab2b0c3a280e9125e192c328855503da219c2af8bef0aa61cc45d292ed203622dc81f81d30b79157e2af89550492091c7164ac383da08e403c807d19ce1f3456181fb292633d404c95f926ba02e463786b102ee0d14b164ac381d22b0c5e183cf07622e5c0af907697872b0c074815f214a2f0c3d880eb0d5a491466b8d1d217a2b8a5e1c0791586057c85292dd047258b43068d0b19ce1f3403e80e90d62037c6b08bc31e1e2e5c324823924e2091c11e8ca720e211748354ac3a64603a4ace91710762057c5718553293641e456151718aaa03a48b88ce701d2) (q (ReplayFast.packedGroup 6 0x27c30f871c83d357c496d41df83be41ac0f4902e83bf41ac0ef82a28bf71b842fd86daa13b0c9c89f509785ca48ea843d161062a40aa840cc5726e51cb69b980192e751be639a872d03a61e9437c50778c6a525a35ec6bd0eee1be2811c30b1ff936466c89022a0e70c84800507182020c02837d1e9217141ae78490230542450a4dcc4a9137140fe6e6847e9ff714642e34feb88a245e21d6cbb5075a28aa74ecfeb081939c65da8baf0b0a2eb21d0cb9b07422f92665c3272e4d28b66659034921f243c4abc9572d1246b422b8f30867328cc51642f185e20ce474e8e709fe72e245ed8bd307c22e6a7f6c4e309fd31768d28315223525664ac8c5c96f755fc5bd4feba562187a74ec45b1d3907160e681c49fcf068c0ce809a9fc7127c5bb4fd98ef217427dfc0c92b9203ac4184fb59a82109c53e49278f62249a717c6052669309618096950fc12ff67178f60820304045fe492ba4164894b1f44ff925613fc27d8c2485ab0b5453b4fb19fd63fcc225845d1f7d11d623a82aa9f3719b42174f8d9f0a13ac7c64f87aad2185cbad4e659f0e39948754c45adca1b04082c1050202311417e4d419a823ffc7c0832b21893e4e33684349dd30c947744f779eee3bc494f90dc9eef3ddc22c845b1df93dde882845d1df53bd65ee837d0d153ba618990ae96f741047438ece85ab2d4c16a8b168cdb19b45bd440188023f8a746ce8d1c69211e13e8846916f5aec45b4ed981d64d8cae44e8d8ac2109a745c56109c1325664a803d00723a9a738cf2d089246526a0cd411ec20c847c94e6586564012717c329202134f669e8f8a9c5b175c8a24e2584c60efa4a3c9472001387e0e983be9c031ba40e94df3890211fca2681c703aa24226f2d3450601339e7c5832b21f90e1e1c39204887f339c8e3443d9bca10f421f8efc887b115c21e8ef49bcb3bdc876844b21f510fe21f90f2995b00fc6564a418b3a29026dfc3cf246d3236a268f7c916f22dc04f47418e82513251bcc8d146d0b3e167919f09da46926cbd6bb1b0b100c04f4d698b6606b26afd68717b934d61c494ed0605348638c937499f7419c8358f77114e41ca677c60f0c0e1972673d44d242d335e2cc85971481331e01c8d5e995b00dc01d8eae908f471c5ee44298852211a32dc6110cb5329e68282c8992b3bc401a8f84991b281c16a8a1c838b07140d34c8b8fa232b2138c1fd04e1257e4af8d2098eb0c849b24311826e5aa2130c31104c10a0e1d0828298bf0eb496f41b78b1606da48cc7c312310a260889528843f0a2410f4c078436365a3ddc1e70f7504561248114925319fcae742f189120bc2074c59d01d109fe494827e85a3075c1684bd78576492a16bc4af05ad229e27e88a6978b522c84043498c0e0d22492c92517712d9612d8bc4854b044415242e382220b8a170c11105c12cfe5eb8b64957b1b248b9475d83c64a2234bc6970eb923361e88c5e827704ec9bd4759807e5192109c111042505e63ac817889cb15842878607086a007c30484e483bb08340ee43d78b9a2332044c3d7011121fe27a8cfa8f6f0f443db4115806204523c8c4ab23351cce2d9941c81d704440754721864a0c9c7d8460da006437c1508ef08bdb04447b08f9105423a9a25cc87f15210d36870900306563e1217bc853290509164e182d316410386007931a819303242aa80c9069a58240648d0b2b46026407080c9097233e49a9835301022cfa070c0c9069a1a3cad182452a5e02d44aa40c981920bdc99f80e08b2b1ab435782b68ad72f942d08bc8896f42a43e18bea88c7086c6a693f288771ccc0fd834a86730bc48df8f4d088a4682178c43b0671038617b856b01920f3c12280e101ce561cae184b72c5a041c30286310c660aac1578463242e4e2462f8353016a1ea413d83b3091a17b2083d1210cbd03862b580c9048a0bc406f80e12c5a31bc08382ab16062f0a083c56b05e2183406480e101be31bc25b8137079e243403e95af0d5a1224685824526ba4c8c1328abd262e041c07c863118a63354033815f0aae14ac2bf927108d23c3c1908b550e4216542ed8b508b2b23044428b4716924d3c5a642f185ee4d4c0648cf90ad60f3c178835285ef0bdc2ca80c90e220f3c3c8495585564d1413d47918fa207fc32582450d5a194404f855b0c4219cc15542f783fe03242ca87d10d62194466182f70f211656603856b01920914b169345026e0f3c0f682ab12aa4e24b07859492ab07fc06f8955121a02446dc8fd8984b13bc89491aa980f15ac0ff8791003e0324179810500223ed4122962d26f12fe65fc8efd26ae3bda5fccbf921b2117487d4bf988ae114486f4b71a9b20aa257ace65049240aa218c42f0862183c00b823292634b045f24867acf2387a2b5c65701924a0c0f6808101c602d41b2813702c202dc08f80e710ce2bd41e785572476192438d90972bd6278c88992f50ec2582461240c98ad603240f680812c1e561c95081b08ad72dc41ad856b0c961944498856b0e62194432582452d962fe4b0492a103a52fe62b58b710e720914b65848d0e62194432587cd1916342c15594d91dca49c423486ad0642074c5eb8a8d0a9a29ba498c3d112621a545fc8d7a96e32dc4ac392a12b86317c5b88c072c5a5d14ae182450ad65b2c0649389263a02d405b811f296a12349bc4c47876a) (ReplayFast.packedGroup 6 0x28b65378a2c937326e476d4a6f9996416c1948f6c905708ac41548d7a0d6296a415c1370f764baa212cd4d25d50f9e9598e7f08be378a16ec19925f101c62af80710cae1ce439885550aa6153416e827d0ca2192c212959d04b60abc1558c710d5a322c5e181d307722a3454883d103b60ec41428ccd29b60f9c9329421295a121c5378e151056320420988d719bd2f0e03886570e62096cace82dd0abe31c43568c8b05560abc2a987d1151a2a441df8bc3244a099463f80c11a992f0e0f3907929b21ce42aa854d174a2fcc3399115178602348398f97090e4d345374c718fa2489c61acf7d05550b7661a86ad00e2195c39885530a9a1944325959d04b6157c16e81d3083728ec52d42dd8e62032412d8c8b0ca2192c32b82dd174a0f44142963f16bd0b7680d841b17ba1a2c16e8a7a986b01c43e891748afb406c2be460b87ca12e2212ccd3084a0abc305855f00e2195c21282af0e62032494d8d3f1aba31c49668c349abb1944325825b1916387a69fc6ad1dc5334e63f80710cae154c3258d332b3a03242af9225253612e41228a77173e49641f28566884b2c3c2124c2998de3f0a58fcb1f204d0d665a58b8306b22f3258fd03b163e3cd25ecc0a7227d2e5e0888b96822707949534071a3421abc356807103ce044c2a585510966179436d811d029230a40cc8d771782211604d92ef011e309a36dc1e725f206a2305c1a51cbd044e038860b024a155c324811318520ecc1dc855f04ae1152305c07103ce044c8d086ad01924be463f8ccd244a364c92d81a920e6520424394d9055501c612b807085c31f1cad487c70e450b46a6c8f0e84df0b0488e86da80e3044c351962d2e8a30a4305855f00e20ed49f0931306b60b445ec82b125362a348ab95e71e1a30e440e884504de0b825ecc0c917b20a146ae8c351a4a104c12242d185a23106a0a960085a318f46998bd91ace34fc1688cd297b30aac13d8bc3155302347cb40718c1630a48d0974502264cf41df80710abe2aa49a2931295530d6c5548a8c80e30f340a8863d16063e5c23980709553456453b8c411535182e8d08c7f244a3334614962d02261ab4357860b076a0aac13d94d9003e1f84989835b1e1d26ce7ec8d328c1746842af8ccd18525d1435686af01924dac1df8bd91c1e2aa44d98547070a182a707c55f248a4dbc54686fd03de2a5c53b8a9b1c1e25f24d9c3bf199a4dac55489b3151a29dc7c085d095530d6c5469159155229da4d9cccd25f2151c54689b314ee3e0655e934c97b330a48d083bf199a1ab4357936b0abe31fc91292f92e8a032431e961302c207bc7c094ad080e155c00c846b23c22f64a0d4f818a8e192429a8fb506b62e7c25c4e0f908231063698a9c98530abc0894627a1ba393c20990e6822746840648e0f0226047409181252222157c12b962d2e8a58fca5a8627262619249228c4127c2155c3d48173096617942bc842f07f1189e37d835b215a3ffc86282d1862a29da089ce0f03ce060c8d086ad0d5e032497c8c7f199a4bac9b78d9305a241cc12b835b125642b48618f81217622bc0788c290c4e044c86284e9223139ce34086de9c1f39cc2af82571c1e0d6a640c0cb08263202415c82b0761487e25984069d63104c75852199de6104c6ee520583de4dba900c413219147ee5c98786a3d314ec2434e738abe095c7394e0fa626383c52d4e73a536044452d4d2d9a5a2d426f0ce73019e03446f051d782222b8a8dfceef219a033472151ab8f9a3ea28d0c25723420d6c77151a7981649128d0ccf9248930de0468c36a0f7127c251899a8db70b0436d4e1d9c3a41ec70d4e1d8822105c70e519b8c7603d28cac0fd0fc12d0e1e694771f3525be20384090c1e2d0a0a9c96f02a5460622891cd09e63f528bcc44f1e9613cc75a4c4d882e31327d4c25b1f5145d65fc8a6d81d61ac2532cbb9249115b629b856c94c7032c73e4a618bca3dda52cc5e51cbd295e722845d1bb9106e52b8a6d14b22984532841b14c535c66b889aca2e711bc04d51718ef2072a8b4d70f0b7928163e8825b19161f823aeca8714ea2a0c3ae8a048b83146c2e05161a1a643443b390ce9d131044744515188ba39f28a7c3ad168d09be065826e884b109412b8a5aa28f023c21a51458946127c4c2409783aa025a72fce5f1e2f3c5c22d845d22d13c5e78b84591e29029e05280a712d9450e3ab83baa27f284c0518990a253514438392569e3747b478d917908be45da892c51b0b8d44862e38578a23f1b9c37786209cbf45448a7845f1e1509161228a8c9bf739b41958dfa9c2b397c190830b1c29397e72f83071c5144761358620a22f091c1268e20a22739840658f0aa2231a545e250f3801a1032837d06f151943a693c9734906720cc1034b97972e296a85ecddd005639321b1c3630a82082235ec5270d7a072a718c1dd1c611916af58644a10f421c88850afa7fe121a4c1c1fd1305429606484bca0e718f494e506f97660d745a3506ba2ea2b1a707c68b1dea0eea534d1e920de41cc869498393061be252fd5f90abd1d769c6875c940702b495f46a794ce29a452f8a030d4e298254fc48512ff030c9b948e7a012392c12590be8abf239c212855f1c1d259e2e886208c8b1924203954f0c8a0d4238ec0a7014a259a370c97f094e2a7a36dd3cb0c41187e31f91248547)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x450c3c652538e7219828f8c5730869478e324959d0aad46261ab8ad880eb181403a438981220e248479070a25345d482d4d65ade628aa1d7c27f075d0ea657183a9145528966b28a24a24f08149298d16a21b2284313876721d5294e5298e60875f0ebc5634c99ad2a32ea3fccc990ff142b688690aca22f2d7c142510d810203242a98660a2072b741cf8a1293bf561c4ef81fd03fe086c155892290fb0c5443e4a1b94365602856c551213b07b4653c0c9194e039a1cec39d07452de628f8160944b28942ce8b78a06340c458640038cd2000a61dd34518762552653d6b501c5286604d8101194d285e50b8a189fd705c48ad8b6d1f253e960ea810b1acd32fe8499194819f033c4d649bd997e3e924d4c9bd13522612792d57b1fd63c9284dcea308b23a8273bce7f1cee112c6f14f7f82222bc2186c30d1efd418e07597592ba537de11094149aeb37dc9448e52875f0ebc6ba4bc381d6574c1e8809e8ad70ef45e1432d865a15aa81acecf1ea20cac75a4ee99f063ba48004cbba3c632ea7d2cacb157e2b44b368ac493b7276c2d08b129f3b04445734cff89ee13ac8814719a68e48a4162417782ee426a34ec7190d3933a68a983152219239e4738af5a22e2bd206ac0d5258925ce1698b2e92e325c42cd89728e1b0054386869c94a3402486683251f15293e2c78bda949b40d45a84a0f99fe33a450749f99836293c528858f1499269e03989a693ef27e44fb858f13f935962cd85a7144533a62ce8ab8819f33a453b40cda15a033c06649f98b36160c4fc4b75a1fe13c4883460d85763e72148c22d05210c668f88d65063a0c64831458b81e634422c2c58516ea2de42c58b7285270444306428781320a4a089c1110225000e14380029c3b3874af64aa1a8961c822d4caa10b51306e2ce8c1a8f3b1e3c3ce4d35a42e44a2653c0911a69298e12d8ca6851b1e7c5314261851a0982094c1292b1d149e293821c97af073c5eb434984b60d2215fc66f057d25760ff895c852b1e8414a4e3383f638ca6c0c32b023533363d0927e974307ec6c04345868a56724d5c7b113552e363378b8c8eb71dfc3ad4293999a0a4a030c63100c10f5e1e483d680070c340014a638f56449a4f4c7cb13d116162c28b6a9453028406b4a1996262c342c98a1883171c8437d910a83133c240c581891d550eae5318f30873b0ea41ce8a2882530e741d58ba0824304a409080289e133e948a081871e11033e06880cf1bd540c62c88a189f7703ac16295d287472d041d18ac6991f04445634b11991e471a15fc2bf2ce526761b2936e894b2c4425284a713392c464cd84a916213d9e9f086fb026e2eda7b2c6110e2a57c26c8c4f11461359681b832123111c863908fbb1b2235947b34d91863a0c6c7ba47219b221c8481883291ec940d60f289aca05740aca71831d064240d2815d4e3213a40aa94cc1e52d1547c68f89140a52713048f382f69f770c7c18c83211f7548c6051923096d32da495a422984520192947c10105f5306e2d38c1a8b6f0fbc1f585b703593a466f3802b1d213fce7db903706564622445cff31791120644584810d361032944c32b1c254a0e6ed8dd9065637ba89dd13b1fbd439e15e9372a1bb015c4034e0f8fc61e3c7074fd98906136c7ec4495892a4e9c9a049b1954606a224ac9b1092a26da3cec47f0902016c3ce4f6d9eda00d401d8ece9edb3db401b8eb493f727ec86e4e4fae9a2fa2066ce4f019a3bea6dac2231b6927964f290e6a4f3067c0cc8054a49717bc3ea49099212121a91bc33f0702027a916cd67090947967d9832b22f5317662e9040895f12bc4db84ad16ed12be25784ab1369478e1e682faa3c3099488e51bf8d6e0c54a4c8204a1d743aca298e52a3435c344e94f81a65a3e02814d4152052416a8ccc263287145d6a0680c1018a10225b2cb6505f24472814c54b0cc53e067c095eb0c0a40a2710ca2b0b222eb260dc591183537866f091be8477090c11d8e209be753646f9508b991e5362749ce931e9a43e48459057009604528b9ce8101963cd288ec9330585439e87389e69f1f078c2f14e099c123e3a873c9fd0b1627da86ed1e5095212944ec50ada1f23d340658e92a0f3179427f506ba4ca1754947812a9c1338240658eb8a0bb436c87084ed21b936162f38d849063505441884be85bf2a3416f89c2a0b74cb4a7e878ea07749ac2779292a04f07f411282bd1af526fe07f856c8b5316a425289be861f0c3c7748ffc9fb3120423f80c316f93ed60658ed685bf0b7c5d84f81a65a57ac5b2929905851d0e3a187d49c8f391c9ac90f89c8f391c778844d1ded3b6e0e781c7034d387e49982c693bf35f49c443a7879a0e9c4ef97489c1f136c1178e1900b6121a1d3c3a72e9126a610789a89acf02fc8cc487d90fa18b41059495147135768f1836c9a7f54c48b94cdf82ae4fca5b0c1a10336026a4d7cb61095226ba669c325064e3f22665d04120fe08fc73c4bd18952275a1c6c09b071a41c25e1c2fd12b122ce3aa88b296df2dbc5e18bd099031ecc9724c718b4616845074bd1ac1a41225b7d06320ba41125b4cbd11cf613b4740458596de16145b44bcfa7062f3a5bac5810b2e2dd21c9c1e718e10a66383899707260e44363829897bf2f7c5f24c71835a4b5c9f04bc389ee13ac82f4a6f80723b3a082c10505fd) (q (ReplayFast.packedGroup 6 0x1f3c3c28733102f096c720473396324dc420d80c90e6617c43e785b9102e246c3c6878507721d4453d891d163658fc1c38b2997ba2b1a58dc41b0b72246c3e7878504b62ee248dc41b12361ccc2dc93710be226c42a8854b183e480c74c8b1a902f106c34a87cf07a2205c3d28551296920ce31488329363096c008801923d524764d881ac902f16e43c6841b07a24c140f9903326e21ccc34a85f1102e0b1a302c633262d106e3999371091217c43e785b9165212d40d681a916323e640e781d102e205d448e83e3128a503c98287852a863e4cb2b848707e6181499695d321022f745aa8ac915aa106c55f5081aba60e1a302c54f0a920fac1f6860521e5247639985b926e23e6459484b511fe247499695d31eed41763198d52a0671ccc9b885f10b720ee45e050318f0a3f8e3a9875120712f0633c81a896534dc44dfc079097d1cce9098732923b1f3ca7e927516520edc96a4733a6e217c43e785b90e661e2c3a9891c8e6716e41dc8f7701d62f042a88fe30f9e40c490189bf0e6540c60cc85511fc61f3c9b885b920624c148b893fb085e11bc7cb5031813e495c2f8846f1f26003c0da4cff8a2a4bd43a8878496eb417467f8b749fc7484c6bb4fa5823a359a15fd657057e027a76cc73d28893a6666a81a894ab2634564806d14a939de0ea90ae9c43215c3b88a129627169c2ce8b129b4718c404f8bb91b45380692c947728550b6612d82d88bf301e42fc4dadae8a4cf20a3c147038908ee11d9280957708341d881fb1c0112ee85284ba956f094ca0a4ab5956a1f2455d4ab5956a1f1455b4cc785f60bf400f908e91f341fc47c9082995b32b46634c879b5a53dc6434e1f888a45726fec3310bfd36e6aff86a69afb3884b364d218f46427a684c6ad03964462642d20901ad30ce064897c96b70324b234b3f802e003c041c07901052c1631e976a955303ac70f963e954f1b44b38963494a7027c19f8bf2931700dc103490d8062535a0fec1fd026a24324a6c123023a07f40148f471551243613c827712662eda483c5e5214a53d2030c73900c1182e3058244818f004400c808280a7014c06348cd839e3e921e4c3c916fd206e82d8c3308691db674c802b1bd5063e0f080a3031d1daea0a869f1315196e34493968c371e6caeb45259eaa46a422291c488c712847f14425a3ca40ca20dc68927022a9c20c43f7a48e150c6fe439d838a2d740e2852483db167481840e3873a440c1d140b78ed61db488440b5a20a1da488340818e72187203cc07902aa038a03ec73905a901e603e81d100f24fcc03e80e302be020405a8b3f083502d60718079077201f40e8920702be020403e83cd0f72076c1e783d1215a03246848b3f0bca11542a6970919de186c9bc407d80f203242318907016e36e4856807d0cc207b40af814b02aa35842a68731190a2334a9f8edb050e02d46be886707ee2e944a68abd021502de06484630cc2241c3a280792aea570c05a80b70849187632d94b48c3712ecac485bc88c7020403c90ad2aea570c05a80b708c6499c091811d1036353430d861c88c701e40409575016a02dcac3846301ce570c4869206946f15542d449db934a45a240dc1a510362d82486c07903da03240ce953f29e91a9e3d187ab0f0d15de1be928e847708ecb4e434b869634849c3440f93b62c121a2cd65168d0b5630194b4817315dc73b407980f2342403c81ed25521a9c856840f280205540a5855500f2294c05c81ed019255b4a9f85a905aa420466842d58b522a3454883e521b23f0416a8a3681bf5a0c3688a8680f3294c05c90ad081e500403c8285167e4a24546407981921a9c2aa84bb081e037c0a5854d00f2096c486912880f31a9c2aa840f029642b4a0080df00fa01e41a296cb16b624342df9350881f103c3534c3b88da30ea6a8c4871877024c8f882b697072d2c1ab8b8294a71a9c2aa815f2139277e3ab8e38908745f415546a7819202e433042d5821e0b522bdd1b11d46104c8de40b9810202e4207c1ed108502e604080b901cd02ee70e80bb081e0c8470a8307082e448a207d15914a60c54208910e81775c0484340b98192103c1a28081271607b485681cf03b602d405c80bb03aa05842bd854b0c064b9493385e524c115ee2ab81b11ba2255491d440f8102103c0734499876a3542207c157271602ec05c80b503aa073c1a2840f0a9617941b28081215a0324976804713be0abc1558c3b222a485c085857b0c06137a207d38b01764a5a1a2d29d1db215541a280e302aa057c04090ad03da032420781cf03b602e405d95c90e7242043538d41093233427bccf79047a0ce294ec0e3081e02e404080c919de59cc5ee4ed981c602040648660881f57a41a2c0e301be05540af8081215a07b406494010cc21ce4035854d253a4a7c0fd9493116a0d142078ed9084e2b9a94fc081215a3efc94f8cab050a34e427e8ae6a53f350406f90ad03da103c2138acca53b0204064806b215a500406f81ed022228ec6a0840f084e2d2a76cc0c91db14a5e06484baa5130f945484ca7ae4a48ea071c1ed01c6210e2aa8ca681c742740f680e3215a03249768dd1108635da58ad61f162a2b5a917c77d0eee0ada7d0cfa1227a41941898fe0919f233c94b4cc9999248ba93fc1fb00c600a2666cccd013d326664c82fe87ef5b241fb51438f0a) (ReplayFast.packedGroup 6 0x9123f2c7b121e504ce0998b1a8f331ec473b479787c632b22e1c2bd0b85183602d860c851b1ebc146472d87c6216a394c07925310a562a982948df318c437c46bd8e5a4b6a2b6c3d1204d149e2b692ee89af1dfc4d9446788ba460221dc45d22f10b3e83c82ce879718b48df43ad93d62f7a1c6c6c907190c3e1cd830e863b18f48744305843647ea16dc63113050b0635e852685070c8c46d426f80f20642122c7552e2906461828bb328ce091441b8b210796096c0c88baf0fa64a3435886530c9a2e9c24485cf0d1a09bc515841b176a4aec3df8283175a1d2c2c793cf2cda1bf48498b9084df2d1ca338191175e1f4c9468ba70b9e091418288370d621224483864d0ca62ecc59083cb138602b48eb825b030607841608bb5177249247d4826f076a2e4416d921d063a0ddc1cac55117510c763678809100a23bc3f28727025a0d547e1843b0aa24fea16dcd7d17590b06a338245060a20dc0c88baf0fa61ac4244928d174e2c8414182db175906461828bb31386475c2ec81e5094e064451594fb176a0b045bf8b9d168d06465a389c3060a2ecc2539645117e238c94287c728ce091441b81910dfa1e5c3818bab0a8e2ea462f85e1176a03d45c841918b3a270c25383051766591445f9285118223bc0f29467048a20dc8eb825b03224aec17041918f8e1f34329864d04de1ca41708323063a0642182d4670cae0912137c16302d22e441da826e850715545909467050616b46c38ba70d1a173c5d987bf168e1d948eb85510a962ea45d583050b421c0ca73967f17210a0e5d987bf0eca4aeca338245106e270c5a387d3075a28ac2d380a303c207bc2a886f517520a0c0878b91032a34341e6925d02fe202437e88ef251a41acaf1968d18510c6e1da86ec860b16b41d9839485831d9495b831b07360b0418294e68637475c18d874d17220ecc18282c086372ebc4e181e50b36507a182d1ef05e60bd46f291d685831d945d99467048a20dc12d8b4713862ebc95d81e5060a119c1cd94e702e60b0480f848910ba2eac38d86530c9a424a182c9c3175e07943b292bb168e2ecca338245106e475c12d84d717521bd42cb9635117e238c1828bad0636507c3cb930e86370d541cd94e72e1e49741a391e2860b0f3c3b2874b12320e6ca73831b060a05cc6868f070ca61934a028c0b197d135e4e181e51766151c5d58703094e0b82233c9c3175e07943b28bb307fa2ea42338e712c29119e4e18baf03ca2ecc122946704b6135c80f848910ba151c5d54423815e05ac211818f100a223445884670f32231a891cc3704ed419e13a8279078230da7bac20f05ce419a7b7c55109752eee90f85568e3b1c7450980a312e913b65dd84ed1eea13bc82f44ed89da13ec7b751078a7645d278ac53522e93c26a0a84ba831306247848f15030a3eb2881c1e723d53f865d987c7175d3f7e5d784b117613f26256949d247d311e1578c4705551a6e34d863d08fd3af623589069cdb1794710c079098937d62a889fa9b8749bc8104d0d9fc23af46868d6d9d7a3f84baf845f1fbd355623584ba9a6b37d40414d0d88ba3f22183c3071e0d334629a8f52948329042d3859b147d29065208bfa993306b47104c8b8b5a4eca0f6c1ed14252dde0d68a1295871ce49b5492783aa0d3c91440b7a35a3a7c20991b8816b458405b80b490ff1ce437a4789924e4e1a397c7a10f521ec40d743a79ada1e9c3d78789074d1b8e0888d0d1df60a84882458396ae0ee450f44bd96ee03244da43a5abfe18c435f8cc2825304a45ab87652b220e945a042bf811a0afa178c5830b1e2ae2045c173079a096c2aa854d0aa6022c08e81231f2e24cc6b382f1034a276c69a84e3272216f43e593e30dc6253402d959d19310bc62aa807904b6022c08e8173079a3e5c0918d67097a24cc2a9926702ae05540f3872f10fe567462b8d4d011e0bc243fc87f267201c243fc4bd2ba6391a397c1e707664b5a045c1e702e6154c045855500f2131425d87d10d2606a43988dc28c5745d4a26428783ce3552045c1e724b6154c976817303ce0f342a690730e621ce43a2855506de01e412d871f050e51344ea808b01d62e9464593072415022e7c590bf21fa436431584fd064600f4045887f2166138c87b42878e7e154c97681e70e621ce43a28555030601e41438cd100f22b0c3974cd184b603ac64595d29587275491389fa8e5f3e2c87e90d92012334444d922b2d711ba68d491b109ea3f1a371c7d1079a432c3bb86e30dd21cbc5614e559cda0c5472a4fd783ee53a2792cf251fad43ce3d0833f197523de9f788f69717275c2538bf086a34ba45c59446812f025c4938350987f13f461f50af84a24172856c24b2269429696e8251265a4dca6cac6311b29427e07987ff022d4276330931700e1423e31680310642092c1044f07a27a002c78350838ac253f2819c0931ac132967df963e98a71f3490545f786da314c93485f697fb1e846ae4947928e32945fe4f998c621ce428c890d2e0506be04f81cb27f606ba6b7c0710989334e22e8d6e983f2d049be8b4e9707086c3e5864f0caa47ea58dc11d2ad52c663719038803b1e8400e496797062a4248dcb51168229345a793f9169924363be87770f4a259a399d44f210910966698424847f012c11f890c8b7318c403a865e88371ccc39c841b0b72))) (q (ReplayFast.packedGroup 6 0x2a5c9c78a8c841f0b4c107483d952632d4107c20f20d9202606487d10d621a1491395a71386268c4e280b3101202642a6959d13924ec44dd48098192195c4be875f8e8a239a39bcc1b263d190600482bd0c81078eba297028327167c0f193c3250e064a2a0c3211a190d860ea9710859b002461b827a8553581c53141858012096c0c282cd2b3a1c4431f82a91c8207cc4f442a9ab3a06142a982cd267e2d6c1b082a923ee1ce400492690f962e0c353905d232a109a1b0c7cb0eae175c39c86a685530b345ad807906d215544f589b9285d061639c8079267e56740c2873f05da0b340948369065e1c7c15482390cae2d6c85c90d3200229a472183610a82423a154c079267e56740c2873f05da153433182cd02520da41548b5b20ba42e480090c914d2390c863804d082645fa154c00900f24cfcace81850e7e0bb416681290aaa0da4388825b0ca20aa49f08e03198631fc35e8ba50ce60b1a154c0090ab603ac7fc86930d5a0aa486642ed8012094c06383010fc233d4035418581160ebc17687371a16022c166933f06d215342a9815509c61c841d38ef514260614566473785da0b3404583af267e0bd4ace836904b61cdc81c8e0320ba2d6c2a690c714d2390c3319201168d1cde00482ed059a0da43af8ba501d619bc5348857158d0bb699f82f50c625d5a166c2cd026e567499f837d23fe3fe471f83bd03ce0bb48b742cd859a4cfc360883d0aa64cfc2a684e30e6e25142aa813706d21c4412d808b246a0f1440485d71c1a2d0c47f483d877a0eec18093e10f0626c2166c5530aaa04dc99f836900f21cfc976883d15b60024166919495b703ac0448bf8907b154c976873f267e1534271855506d201e45af80eb011235042138b6b159a20f456d4b5f80124cfc38885d707020ef41dd87e1202a26c60f389b096b701e490595952ba52a7e5308bf890bf155442f4a3b80122e92352c7a91ef5186e39d8dac89571a94255861a932f416c25d4909801e24224b7ce2f2e5d076600481d8929700240f38d5a9213007c8f048f79b6a2f123fcc2f719521fe23dcc0c706010c16004864d04b61f340f983048ee31a2c3b88b768b032b3456985990b02284c9018ad08f6b11ac4b747af8112121a3d3d4d9121115f6283899689373ddc1eac00907f234fc5fc43d180f2033a1e7c1e7180d0f360e7846f0af90ec603c944687270e4ca8942a98552215c24d43a98d26513454f43a79d5a0e9c7d9863307524a947db43a988be3ee21d3cfb908ba3ab21c8c0710cf90c768658dd68583104c92a42b380f2264a142c3a9168d0a06004912284c3098c5b2421f8d260c749dc421384c60e440e788f683ef01ec03f817a83af088c88e41d1aafa111c22f8f4883931a54adf408996b61312004c00925da02240e483cf264d022600481c91a1618cc03c8089079a0f3c1e8836b2426145c28e94c30aa209bc0e894470c06196417e863d098a57420e8c1c9011204443d787b90f4e07443da9249259e327c1d382af142d072600481d7039207dc6858b7883ef526c004408983ee1c7c1098cab199e022469c8d571a460c4c00483d10a3a21b40078a3b18124fec6238ac683ef084c6558ccf043e34940448d391aae348c189873b16a90226667821319560cac31682610112348c6878d3101e607da044cccf042632ac130832b0c5a03c40448d3103ef13d4a5240898762087c692815f1862012c66782131956098444d8819001218cc195862d00760f341e88509241a319c51d800d011252bc6978d2b29b20f540fb8d1284c30024685894a843f084c1aa800903ae072468581608427484c004cc5904260a140048cd318ed002614283cd07a22d7c64394d904de0f9410f8c4318d6326c630800904c2328210fc3d1079a321ca6c845d0502347a10ac07b00fe00a2109d11705820a141d8820d079a1ee43d383d1042a117403c8c59194a574c11c86b1190e33c4a6c82131a3e20641598825043e02c40248b051b31316614283cd07a23162160d117050a0f341e882c1191e316615594d9190d0b061608d15050a316422e8ceb1ba60c546784ceb9a2a353a62ccc6b18b20c5465042c1850a0ec41e687b907a20b040048d7d19d6084c40c882f1b925d2c68d94d90896369a6bec28508b600221a8c07906a1337e03c948888e3179428c84710e72155a238c5190bca3af429a890708e214ec6be8e8308e6251403c84c51b261ebca6094b10f06361c66f80709b0f05549f94d7da45e52da0f4c63f03d133267e581871e7932fe74f910501963d62656c1871d3d317e35786ad26d530a629a8c2898574d6ca5c84688487013431b82431bf130a62838e8b003e5b4a605c0f319912f7e01a802f007a378a0c2cb1f030a30ac9804b598da22682598cb31153a0b4c4e94b1b90720a921cecedb073929ee1f380b71cfa11746f54799a38e2d7453d95930f32027a4f5d0b914d240045ac831f28c63e0a182d1ab0ca6243418249b397261e2a4c1c0190022020a488c8d312211396272850f241a003c0088f8691b718a444e88971046238446d820a800718a4001492b811e359c21948db8d0228c2463c5bb0b66265a404c7831ff500060009126871b0cac31286b509ea483c44e88971046238473988ba857f01e433e41db83b60afa176c7af07190b0617682c0900b3efc49542458f9e) (q (ReplayFast.packedGroup 6 0x11146d78ebd173100e62668039082631240af8d63161a370427884cb113a208c69b8111131633ca586c03908263124266845b1b9617942838b0d09fa2d0a586c5cb0b92111460185611b5d00e601c84cd088a4b9c6d78dc1161a2e6622d8dca968705546624b0d8b9617242f2856117ed2c062e785cb0b922c042598b0c96571424648498b8c5a091c4c54a198a6a1ed24ddca9705a62caa266c4cd1ba924d625d8c2f0bd626ea266ccf7099a34ea1ffc5cf0b9a013420983fe899b24d42668d8f088636cc5a186291432368422c8ebd1b9d2d7e0888249040d133665192ed242613a46868b5f1032225c26685091b892d7e5a18e3b1a752d0e6278ca3168611746c7408f811e30925a1cca308be30546e74a19822200fc2e785cd0492013420982072a2e0ffa494c74d173123e662b88f891fb24a4acc8ad4908b017c1138a188f7b409422e902e8f1316bc4cb45d5abde41222e9c61d0de9137e0ba801b03ce5bf44f18481881a11e4297447792b22b1a217c123023a26949f18f67011a07f2204c2fb257a0bf2167c0171299019627492ec803715449768065081212cc0f382cf0bca006c2aa81a902e210bc6e88434885f31ec032440980ca079c2a8801b0bca0b3c9768e9911fd06465e78b4a80cb006c13680650aa250040a581910aaa37443308cad228e35da032c2cf0036079c0c885550cc226746e8855125da01946bb8c51085e451ca2687e103610b3e00d826d8b5a1bfa0c8c4090fa655749de80650036152c2aa8551083601e4baf847703c65d1426f84810322494425c860b04da0b3a0c8c7d324a20642240c8cb084e2ea2204c7d32aba15542a880792802102423bcca50d62489c83e885a88135004aae80e12c5a10d46bb43f7939201c2032c1e70a962d0c032854b0cc616b40f3841b0bce0fdc00d8555039a073c0b98b5f00b205842049531174a11dc303836511f9102603285e70a96106c2d6817316be0034b108d7687ef102420385d502e64ac2032c01b03ce06a41fb85ef0a96106c0b9817516be154400683ed00c90fde2a5855103ce243c1fb87bd07da0fac0e7817102ea003430384350901006e2a58cab0ba6066c00d890f033601963da88fe8037174c0cd8cab11fe052465585d3033605d403c85550a9605540ab890f0bde048c12d8f47039e01945d2928b1056006c259867d153d174e6558123023a096c4f58d670ba616b42f287891a9a023c7724789802e41d22e9c1e70a9633343078607024604744f5893300f2096c6b38cab02ae05540a48551199e12fc2f780710d1e226430685d3108a35340d58f9f0f1248d43af4ccf9956243a666c25b023a048c4f5892b195623fa664c2cd055532a612d893304ca32a23d3c78f0f4d32b612d807f00f6252a655c12524cd32a609a809a8813001c204461980f21862652c8370d61328600392dc820304040144c9f8e524c3a30ec61d19371f345bb4c8786265342640ccc9237131de0ef8189142531ae07582c72ba5318690d8c611a1a319e1898f0698c30c547ca4c5f9c1632b46f64c59942607844c848159846595a34dc8152966183c34d953108f2272262bcc5708a211748464c579dbe113c76e47af8bca241ca9887ae80130024833479980121e62621c00918bd1cbe004872e958700245614c3780123372618c00924f1309600490329847002461b41af801206ba486c009121930760048f9885b3002416c4c098012368a1cec00907390186004806094a70024529476b80121daa4a6c0091299301e0048d0897e70024666438980120e222bbc0090aed06c600481b097df00249474bbf801248da5d2c0091fd528660048a18971b00246404b87801236125b0c00916c12e16004906a8a4f00242934b81801234fa502c00914092de6004919496ef002488c44d78012135a422c00910892d960048e3096bf002474e42a380120a8a37cc0090df12d7600492ee96b700248384b43801241ca16dc00905b52ce60048f92820300240804b2780123f9a58ec009184922de00488b68cdb00243364adb8012365a547c0091f352a260048e2c922b002448a4a7180122e3238bc0090e2d298e00490148eb700243ad429580120a524f5c0091f2d27260048d609377002460e49b18012364a478c0091af522660048c569123002471940078012001a41ec009184520260048bf2900700245df41b5801206d23f0c009170d1f7e0048b5c8faf002459c47b380124f6a010c00900411e9600488f08f2b00243ef47938012200a3afc0090fc11b6600487d68d8b00243d946b380121e922eac0090db1174e00486c48ba30024359455b80121752297c009113113ae00485d287a700242e843678012156a175c00907a50156004805483e700240f941d38012074a0e5c009039503e600480f8813f002404f409b8012026a107c0090f9a1d542e8409981921f4491380992e32128c2488ba681331f4491395a70cae155440480992b4e083c32b875f14e1083e41e88090aaa1f449138657041e2a5c0f28657151e153454983f505d60d9c448888d0f2a1e4c44288bd0aa614bc20c85dd09d62a4241ec7d12b4e195ca27826f151a20f475f8bef20d920f61b488e6841f0b4c0368e4a813356bc04c854d2b3a083c5448b85163a2dfc5c082d307ea438a107c20f16422c9c595938f1645083e41e820f151e) (ReplayFast.packedGroup 6 0x4c140cc819f076e53ec12d8bdd161e069c3e581db83b627aa0d3c35b026e31bcaac80c10f75041e08387cd0f961982083c39d29f6041c0d387852a9a2f740f38814873b53ec0838111034e0edc2dd8bdd25aa4bb41fc4389a62e357216cc2bb164e1e1214dce411475041ea7d80790712314c075920b034e0edc1cd825b08362bb44c88add020e0b94934880924062bac5369263091221a4462829b1c82175a14dd64515e1041ea7d8a5b071201e49058ac701d658fc0d383b705b20e744029649053607543038711020d0e76a7d81a700f20e2490580eb158e314c52d963f05b2096c1db822b073a235c3028c61068607cc0f38009214a475c0af934c873b390454442d9a312318416c836c87130e241c381a7076e49a423b839d29f6154c573439da9f601e44c883890b9253ec20d839d15d917260d383b708ee49a41c3447780ca109a1ced4fb11ae2b9c578854715d25c2c5714389a9f62b1a0d3c1e70d4e0e7476d82c729f6069c1c4868b08ed0e76a7d80792c7e0e7442b85ad928e2b1a1cec1e7073915f620d84c48aeb40ec7c6926a8a2704444974511918e109a278cb8b093e128c4f344ef8d2a3d9470c8070899b14342ba44cb89962fec51f85a517e1132e66b8b8f17e912d649382c703d111b610b846d11fe342c909894524224bb48ef800d09d252b4296844708963ae46688ed31eb60cac07986b511b6133a236c2170c7a1ab4357825b11fe18cc9098945293e48449768dab255a351c8ef800d09d208e468192dd295a12cc296846d022212d4829845f1d9912d6064825b1a06351c31482071032225c25a84cb13ee1d9c0e844cba392470ca668fce896b18a4103881f11a6032412d8d031a8e1a8c41986650c420d9c25a91c9147244aa25acc1b13ee117c0e88f4321aa3aca236d0f11f1243bc87a8737200d0dc629a8bba853318c43598620842f1abc582846b002e5cd429d837083d714ec3da40a9863e03cc27794a4807307ac01c85e5053100e62368299042e02a401c85c9014612d406489d907ca14644f344b59c4207aa236c21708da172414c8039147e0f9428c8a4288db0a6423685b10b6607ac030803888db085c01c85cb0b922fdc1f2972288cb0abc509444580f202221c9c01b24c90dc633684328533085c054845d1731092ea3186c12a260e4c1db808b0de907ae0f580a8842f00e44a280a9042e36244a080a9049603243fd8cdb05320dc461e80e1088a11b4b5d444592820324070840300720ffe31886af03960e361e9865e86e303244a085cf0b9234a412480cb130212cc4c242998152336c150824b0ff603244a080390b9e172411c8c3910321f6414c8c3d0c62193435686af1a521acc06592fb0556266c94a89948533250414c8d7308ca094c680429988d6016449a424b80f2537c4a042179b06117c6c440a9807202a462a82170a5231f210bc0a918aa24e401c8c9d08b2325c2388c83042e308401983ff082622043f68157249a31cc1258c5a842f5afc054c21718fa0a6405485190071085e054851d007102a601c80a9192e327422c894518f902a601c80a920ee31f2054c21709e6324449c85e500721afc64e8443191202a42b094ef003e16f429b877d1671085e10b8c7d06e2308464e8443191224e42e585c90bca241c601846f0ad227221b8c371190624e4238803886e3085c63e89390b92104c2f28bf0842f41dc01cc21725da00e410b8b2b00720dc462a84cd193a172c1c64371a426085e01c8c7d042e00e414ccc9d08b2325a10bc03918fa0a6462a8039193a133427e84431912085c2e585e506e232441c6c38d18b50dc62e585c90a0e158460142998072327410b8c5b088a32442f283710a261584a698298888b00fc01c8c9d099a13c426588db0642055c63943718886322214cc03918f2144c10b85cb0b92158484185112d5e06fc631829918da1b141b885eb1745085e49c8039807207ae49b845d1282117cbaf893c807300e422e857d255a15f43118445007213340f58da509962274411845f1b5252ec65e821719c507ae2be8445007213342e5867f25da07ac25a845f0b5a36f4676838d198116b62e685c90b6216bc4c544b58a8e4bb20f5c543048a00e42e785cd03d6485c600868105562bfa0f5ce5b0b9a1a5c25984b503d616b44fa867b13e116b62e680a3149619ec52441eb8b5a456c0f58a108cff173c2e585cd0b9227bc6068bff096612d460789ed0cfe19ec0518b0b182253ec52249ef93de150c97649ef8b961724b77498b982e291c33d80a3182603244f7457d8c4635e42228039099a336c22f8d83131635fc2b08b010afa3512580c4cd19b600e422286231af2262c6bf845f1b062c3440f88d30ac20a842e585cd0b9228e433d8b01183230142a18c0e9603158484182ab16012c3610b9243196e0c5428985111a89262e01b85cb09960e3446d8cb70642055c6ac4623889600e2222c4e9099a00e403284450bca12ec4c58b0d1afe13d465b80390bca12ec3fd846f0c4627aa586c5e50b9617243fd85610a22420c23785bd0b7e002c4d28d1900422e8c0d183711ad5262e22e803888cb173c2e68464888b0194222803908ba360a3fdc44b08ba35e2222c45f007300e46c48065007236249098633198a4a9401a8dcb030e484c66284cd255a33cc6e0832b0ff6132a01cc0391b36)))) (q (q (ReplayFast.packedGroup 6 0x79ca7d8107038a069c5db809b02de0a0474781a103f2253c5ee8ae7020e000c0e281e7034e026c0b78bb71d1e53ec14081a103f203ac3c18175202e01942ba41a1a9f6041c34581ad245e03ac0d041a7839e3b6c3c181a88007051ca7d810700f2096c08e81230292000c2d9877d0eee2d8429189331ace58fc0e48a8f07f1000ea7d81470292048c08e81e7020e01e420d824b134a0a040d38d2123e606ac0ba81710a2a000ca2b95670c1e2aec9fd40038d16076c001858123f2434422f8eee834f26940a394fb020e1dfc3bc81f90332069c075894f223a0d4c5ee8a5b158e2b0456e8f7515b10a0608382758f421ea40e44003a01a43fc8829095219e000c85a40398072523a114c0390fcd07e63bf8779013d07160e287832a99051e0a381e729f6041c0fc8577035a0dac11493fb04ea2f045ee4229828e07e42bb815f03ce06a40e78107035a1de43bf836b06ca5534a7d825b0dce151c28e804722060a0415b82a304520a52140c51d01d63dda13ac14703f215dc0af810704ea52a4023427583f2051c0d681070aee0dac3bf8b77028e07e4a7d81e7020e1bfc0d4816f202e03ac436857515cd07e60ab81f883fb079c61181fc83f307e408387790efe049413a81c98f62072213ac1f90332041c3bc877f0246051c092824b03ce096c9c3809f02aa06c431886950d323414386860283f3051c08381250e7246ac16a4147820e16ec3be877703f2051c0e485bb29f6041c3d88275030a4e1c9fd86c1085e518a13ad4fb01d6066c09181070a5204740f3807904b6106c8fa89a504ea0bac0448c3710b509d63d881070eee1df40f394fb04b6095c0d88ff90a7e0cdc145414783f2066c09181070a5204743c185bb0efa1ddc0f3825b06d6051c9fd809b125624cc6b38ee516ee301c35041f9820e1e0ca7d85bb0efa1a2c0f381c51db6517465691c1133a1cf4b7281a101d62dda0e4c1cb16ed068656381439dd20c3c1868f60820f53ec0e4810700f213ac0fc81a502860074ae9414389d607e4a5d81a109d616ec0a18b4a834313ac0fc81a50a2229a20a1c4eb03f206942d981c900f2106c0a184730afa185c0d0830504ea215a0d0c61703f213ac0cd81a10392144414081068afb4f849f1953907f111ce03c841b134a1a2c182cad315a226345628acf094e505a0a1c4eb03f2066c0d081a50b7616cc2bf81c90a22041c12d841b02860c144d2923b036201043d281d50fbe215c7d289bc860b4f8437d93e31402192402d894c82870c1427581f9033606842dd85b30392144408386170ea21c4c366814305034f8c17a8281028a06c20a1d4210286329c5b08645228e11cc42d430589d607e40cd81a1034a16ec2d9857f03921444083825b08365ac407f88c709c2185c4d2923b04ea215c0d889bd0082359c3d241f989d601e40e483052ba616ec03c92d325da2fe2010c1f900410ede5698abf131a384456a4305820e0edc00ec6a7003a0c121dbc511020e195c27585bb0392106c1db81a325da15f46478f7f1f3a1b5413783e5274915f66a0855702721f7c59444eb89d614442bb810689d713ac03c81c90afa574c20d84c123ce16b687d90f908be3bda275c78d0b5a30c40cc825b0b9213aa2d6c78d033e06640838511039216b405f8c6f036116b6083851103921e3498285ad04b635322e4c0bf1a9916b60cf8199186252840d8457d84b6299408341c9820e14440e4878d0aee066408e8123126627aa2bbc1e7035255340e78cad25f10b663e5903083930b649f882d90a7e120ca7d81c90b66144403c841b23ce40ac64790ed219a402459a96908a7f16cca9c932d16590b660e4810700f24b4c4929084839301e420d85770392298c3bd87810b66106c25d932d282a416c894853f05b115de3c083b707724944a0880790836479c0d283b90a224a4c4378ac68a2301e420d81570b5a0ee41db85110b9215f4a0885770f021dec8f385eb191e03ac5298fcc8aef17242d683b7077215f4a08851102ae041c03c841b281e079c0d481cf2bba0b1c110857723ce173464785ea8b9314442d683b70772055c083807906ca172496981e72a9a06a43ef966b17ba420456345c980f214442d683b92ba60edc20d85c90bd716b41dc815710de40246738ac68b9312946af91e68afb01e42be85118f9a16b41db83b902ae041c20d85110f521ec49828cf914a616ec0d1825125da12eca0a879917ba2b9c57183e50ace2b1a288c5ad076e0ee40ab810704b6106c2e480eb281e1a4c34a857f0b6616ecac98bdd137a2b9c1c392ed0a2117265318a648b5b041c353801d060a01e40ab841b055e1a2c0d685bb1db635a42e485eb098216b464792ff2ba64b8c63586d500ca30ac82d45eb855e1a2c2528a2d191e2b340328bf88a23144471a45cf8a8e52b22e6c4c51f99172e2608f7c8b930dac08344778246252a1cec8d7158e06141ce41dba4164d1cb1f41a785162d92083c10702ae041ca7d8079034e1a2c353801d03b6027c3a8875727c2442c56341db98a629a456341a7820e53ec03c81a5034e076c3e58c5311ae430c860845f1dd9076e0d38107034a503c98283b729f62de40ed8ac7270e0e768c48a5a83b701e4a7d8107076e069498281a7281e2de43c281db0eaa066420d9367023a048c67f8aa9218249042c041db8332076a0d3c107034a) (q (ReplayFast.packedGroup 6 0x261c30b86c506ce04cc5ee8c2302ed07de329864d04b6027c8498bb9077a1a2c3908ac6832f055408286ad0d5e062412982550ca6195c326825b0c92065c36285370c4220f404f90930ad619cc594419784a60954324854702aa342c0c4865702660444587842706b104ce0828d0b04aa195c68e821125350416155864d0ca61abc356814b032e0c3403f807b04b6056c611802904a6095432481f702aa0abc0998621069209ac3398105013e14ec29b810b039e1e9c25d41338d5a1abc12d86c506ce1ecc08581331772459a186cd270f264bea0cbc1f70cae065c2ab41f79a164a5442141978296056c0aa807b00fe09f435686af1a16062412986530c9a08e412d84e903ee0c340cb82ab18464bec01480ef1f6249c408f8d1083ef052c0ad815500f601fc12d86170d8a0d9c1558c230052042c0e781f7244a09ea186c6af0ca6195c326825b0c4229c415541979a16094c12a86530c9a039438a82ab25f63c3a082c0c904b6193432986af06ce188465d8809020a007c0cb826b00a626aa108c2551a16296424482530cae0444329807f061a3dfc576833704220d4a029c46f00a50d4e088825b11fe025c2bf8ad915fa593219bd1c71e1d0c3612a82531a162964784422786ce1882108c2ab011e095432b88371a16397c7718403120e179424486af013e11bc37e81110192096c03f807b0296252c7bf8aed18b2575a0bec5570a6e1b1441e8563013d047e18f8540817f342c129827d02222f7458883f88127413c82384131c4d01de12986572426024c48786ad0d5e1224064825b0976152c00d8551171a02fc4678a651eee044447f92170556284c7ce8b6f0b46047c5b4807707bd047e2d1962f07ca028cb948b59133d024e32b86930126148405f972d0d6102fe32b86af16ed024e90986570ca657640498e5f017e0e7c1c640bf9cbe052405f81cf16c20dfa05fc15104b627ac44c80bf1a9a0dfc72f4093a52a054490986570ca65764326825b023e0d4c08f822706de05440a492130cae194caec825304b603ec16e833706fe060404988fe823f4a5434992130cae194c326825b20360e340e7839f14ca047c1d18556823f05f480d850d023e08442664227a52a1a4c32986570c9a096c186838d039e05f41cf8a6507ee198c2ab84870a1a047c108c223044e08444238d1c87ef096c32b838d073e073c326865320361a4c90983a3874610ac7fa8595121d0e8e24385351a050e7e0e78175252a1a4c28d91250ad2155c00e91e914c50e3612d864d0ca6406c94a869302a2195c4f58899259202fc0628d4d046e155c38d809f0f9a449480d857909b24082186d29502a2484c32b86532bb2193412d830d06a727ac44c92c9017e03146a682370aae0dfc653848111fd0c3694a81510292043432b86532bb2094c12d80fb05ba0cdc186837f14ca0d4c345838317b90d4e1e2835286ff4a54a814353803a170450b8319158d0cde0e7819908ee1a2c1138d1c861b073c0b192950192060404980912dd22f742448ae1131e2b7c50987c724610b7615782ab16060b7461181808423406c681817f04222dc2170c92d1142189c87584590ece436c63a8e4484eb016c42241df89761a5c2df4189861a06240ef864d04ea148428c83f10192096c39c86cf035a1a2c3b88c59106e23fc4ab890f1efe1abc14c866d0dfa0b84187c55115d9077e0ef830d831209d428c83f10e720bce15582958c9a18c47bb890f11fe20dc35786b325f5077e13a81892a8e057c14a93130356077a14ac6310e7209d429081890c9a14641f8825b05e6447c373883d0d1e0a52179c2750312057c0efc5210a3215dc1e241898e7218c4ba286f302be18c439c954716ce09d4290851909ae0d6c00181df0312119213ac7390b720bcc13a825b0c621cbc3e9825b0e723024356939285e709d494a87d307e2096c39c86310bca1ac46528cf924a21a3c66182f30d82000c3c185ab02aa0abc0a18a8f06fe0e8c21c427590fe09d4326825b0e7218c43e6883d18121afc7d589e2860b26345698abf03ca280cb2242f38cae1bd215bcc9b0de90a8e39c89511ba2180c60e428b92e62a6a140d44704c6323a125ca77140e0e7c5454235803e0bcc13d41dd867e0d1c12b41db9f8a3f1c22f8eae835701e40d541af967223fa0d5c6c1035e0ed4180801f0f0648740d581db03ea23fa0edc1af03560ed43c19350839327ac4e48046835f000c1dd81c9035e061471f8631035606bc3608aa30efe1de40ff86f70aa212ec04484c503f236fc5df8677068e11bc1fb41c983561e0c48741af80f21b04551878305fe007c92c81ab24c21b0417f801f0f0638048fa81ab0efe1de40ff81af0dde1bac6e681f90392076c81f84350c1e0a520edc53b054507260ff86c1035e1bbc6e681f923ea06ac55187830efe1de40df8c450fc217c414a89c903ba35ba0dfc46f11fd06be36082ff003e1e0c70081ab03fe243c3c1877f0ef223fc21a81bf0c0e06ba0e2c44908be47120d5c6c103560c04008886c83571b040e28011076a18d400181ab2a124eea0e2c3b50d820bfc0c286c10c6a06ae28e86f6834f18c41e9865c834307741194107868e191c11a80190fad000e08380030b7604940d081a7020e000c37581470f9a19820d3c10700061bac3778147071906863bc81ac82df1c3c0e940038006) (ReplayFast.packedGroup 6 0x9c40c8897104220040a38e9b08ba37a2043c03f119e021c40c8821103e225c400887907d212ec068846b21d6051c87284131c99051e19586b509a2542c91985591d09034601f80d10656051c221909f2201051e84f90ee81a3442422190f4810f009c44d895e807b0004029807f0a32233c283851b09d2007401e8c952006403c7b09011201603cc0438443200d021e80185e51d7a12ec496900508c20fa414188731ffe1f641288400807b0004029807f0a32233c28d84e9003a08e40688ebd010e00f47b58df10066071201ec01d00a601fc00080d1010e3af428c88cf0a0e13a411c803d03be051c8268e23038b104c43a41479d7a17940e2814683bf00f42ea8e2920a20fa443d87ed2a29051e07984bb0bfa312c2ac852d2252051c13741c5807a3af446787dd10ee0fa40a3c09308ba3b2c2098dda810f3af40888519119e141c28d84e90472032470d8f692086412481e802f01e6013476480cb010e051c44e40879d921ad41ec90470bfa133c2ac94fd05563fdc4c989170cd2021c1fd8812828f00bc3f6806e81a3014c938400180a62dec0e2807f0a36014c00e80010062237a000c05300fe1464000935a809352b4024806e80030074029807f09d2146c2838519028e04440e288cf03a200047e08fc708ae3aba000c1110472081c4108801103e0cac84f919f01a200020e8cdff1cf623a474041c5828e0444029807f0a32141c28d84e9003a08e40e28027103e0744108845d044e4d6c75a803f03bd089e2838f4a842300fc8e68fd523a6077e195909e83a3044472b844f082e382c74d88e91d4507160298b7a832f46948c984151d0105f62da89d480ff01fc2f286570fa632940a3c05317f101fe02986570c9a051c25d817d0f9a01fa0bec4bb19f2155c2e385bd296e26c41b085611dc9051e0e286570aae194c326825b0d26065c357817d013e1c5c29d81df0d2e051c2de41c58ca6193412d901b177216f20cbc6930aae33e4a27922712921f342e385bd09be14d42b093b882ef00ec0cb41018a4e2d744018cb90a6e15c2054ced51d763d748ef81971ea9014e909801d0ca6193411c80c904b6484497692ad2ebe25148ef84e914ca014c0bb8211015204040fb8133038a03240fb813303a2112422f9055032e3f420fbc2ab17ba26842cd85a70b1e266c509826d133107461ec8d6d12be03cc0c3845f0892472c72d91bd009a04cc85580871fad04ce064825b242e53f494a901b0265040611c801d24264844956894525da13a40bb82110152014c35686af04b65d7c532801123be194c32b864d0d4607dc0808f5d08da089a080c1d102023b520fbceb71da207dc7ab422784b6299497684e924220044329864d047204046b6895f1dae3cfc314804d1b1a58a2080c0c90ece189422381d11d4a3b04766950d02223b1c4d08271055638f490b9295020107460cb85ed03a108468ef8211250637b46f48def19ca376a108c02b08be3a6a054c17700a61ab435792ed09d2484c00e91df128a194c3268239015235b42f682111ec2032c752421183a2032c22f8f9083a318b4103881f11a6096c3518ebb0ece20cc51c8665044e3aa2054c17700a61ab435789452ebe4bb427492110022484c00e91df255a195c11c86a30422257c13482731eba3bfc7ab846d0c5202a479f962903a23ca440c8251104a3b841218eeb29fa51dc84542738196117c88442699f6a4042108c2390406084407986b504d23b543b386252a1a3b1c1388e3d12261644bb088e084e30c8c4f98ec519762efc3af42698196061c80787670c4a38f46a0838704a232ec3f280e48423402c0658ed08407065c0fb80cb08be44020fbc89b103e234c1958ef91eaa1d9c4898601022220ca0cbc89b1042200440c88970656542c9078593246505de956975f128a484400e876d0dc6484c0bb957d1c12065c47490ff01963d4a0cbced3019640320bbc0532ebe1b8c35686af019225149088011242626444d68177017e0e3a0bbc6e3132202fc782913b00160c5c18a8f70817f0d9c6f24053928a5d7c9769211001e0034909801d23be194c32b864d047202fc0bb86e3019a065c3e98052832f33e40cb4177a4264bb4956975f128a4844006800f017e513c67c80c904b6299432986570c9a05dc09987d3032f329445b843c82ef484c97692ad2ebe2514908800d001e02fca278cf904b6299400e86530cae05dc3e989432e0a3294358868f1b762554ab883c5193105de06489d510de05dc613921725160aac5898a1282ef10f422995ba817f096c532801d0ca6193411c8693252a02fc0bb85470b9e4d9c628821e82ef27e46e181cf0b9e1212099c9f72aaa04164b881018b3a169c4fe40bfa52a477c37180cd00a7032435189cd1386127c87c90572a6e080c171401d9a160074329818900a60aaca278cf904a61934772890f2106422c97d93450d99025ea7e88fe80a7014c05f80c913222b8c24b84ad15ca4a54576407f994a2fe2029c155003a09540c482f7017e2b1a00ec14b02b6055403d807f020a12240c4825304aa019c32980c904b6065c09991a7262602fc00e9273012e023c0298100803b4c4c12c8c2304e209cca0a801d077a1c841e78ac9159e2b145658ad704d2284a00ec00307760072099c25503121abc356810500fe01ec0aa814b032e07dc0ad865704b6))) (q (ReplayFast.packedGroup 6 0x58fca0a8203007a314c28980eb2c921d5c34e8299120e1e12030c03d2416144c075829a807b482c030963f0a2603ac0c287d10ca2192c51d87190d4a19cc01e4185830a018210bc01b1425018610184890222085c2748af115e61b441138aed00364bb48eb8a1307ca168c0309728844f0444579821702222bc44c881e52c6a23044428a5b04061224113824d2c62475a113c1111322079455342179f3a044457882270222264400d8aed03ca080c2448216844f04447ce830f040612240888c5915e23e7410bc39d114a1d22101d20b040629b43e9811120f6475a101c2030e8a080c1aa920b022229b462987d315e22bcc4c88aed03ca22945538ae90a8e3e72101d20b2c7e569c101804f289a342cb16821181c22482101c11115ea296a0fbcc7f242601c20f5c1cf1aa1077e0f480190601076e0ed811f1bf5076e70b95531be1074640d8e0e832f065c20b8e88838b07942554187937627320a9d6730fc1051e123831f28fd04ce9ba86110f7104066a08b9718c103a685f8e4b1f16436485690f681a3259406940b79c0e0aaa054cb33244502761fa8ab10831024e4278aec810f3214b22407f8b362aba03bc4870f1e25fa037c4ff12cd014e11886bd0fdd01263e38fc8807b258413c4039877e4d141e24027813e406c59c401d8d461224251849f194a1f4c25e400585ce3c1a000c0530002009c002800100a6195c00e803d1eed0076002806f00720004029801d0cae193411c825b1eee243c14a88ff106e1abc15582990cda07ac62184e90f2e03240018a130092320462f84131cae054c76a404988b211740a38ed2807b20dc0684005800a0004029802782223dda002c0390002014c0028027007a012422c844d2b5a413c6aa905880930fcc00e80530072001401388cf0472012201ec01d00a600e40028027119e08e401e83f3009311648328e27012613dc0198874807b014c94a87d300720004329864d08b256b401e904e804f0014013403d8092101a013c00120c200e422e8ed2800b00e40008053003a08e4002844300de1164013845d089e01dc01e807f010e3f3c6aa8fd2810f23a47a68f4514323d4a03fd1c91aaa474201ec45d1cae116401e4077807208e472b800100a6007432692950a96101c01e40498a764b7400b88b6804f00e432b801d00a60004002806f07ca113c27f84e904721164013844310421fac01f825b14ca2d8c75091c923a2493450c91ba807b3cec2098a7a800b00040028049007a3f72024c0050072116c0378eba800b08e401c8027103e234c41088010002014c00e84f91cae0014024845b1eba1104226817700ee44b489891371432397203bc8710b4e28e2024cc872271001600280390472014c00084f91cae043401388211002233c12d8a65003a194c32b864d0092116c05495f509c61a3c29a80e9065615ea024c0b71d3e476c20b88e9239e0dc48ea4005821a00e40008053003a194c326823909d214ac72b81092bea1b2c3478005023e0cac192926905fe426c8c5916d177e105c35791d2800b00e411c84e91cae0004029810d0a56009c410880104b6299400e80050092150c29a84d5183602da024c2390072009c410880109d2001472b800100a61fac01f825b14ca007403b80b71d3e32fc02440778306154451240398002014c7bb813300ee00740298bdf00fe043400086530cae193411c825b0d4620dc47f890f0d5e00e453288cf013a0f9c22f81011d923cd4b1484fb0656080c3b3881f10fa234c043409d80a600e4000890f11fe085c03b801d208a39f479891af23220cac02681148073014c000890f0d5e23fc32b8837026601dc00e8bdf00fe193411c80c904b61a8c367829505320aac332866d0dfa061c8228f310756428c4198c39133e027440c87bf0e460ad441788eb00724b1a0c3c64d0cae20dc12d80530002243c35782990cca04cc03b801d17be01fc11c86a308be3b244198765188504ce03f8077021a0004029801d0ca6195c326825b21be46b473f8f33106e23fc0658187121e1abc080800314ca0bcc5094101819207dc97d86c5026503a612d94a5000a03bc07487d30201051e12d86a30eca447c332883281a3195c15b40879066180433286df2bea3c1a03fc053052501de000803d00a600040ed406f800200f603b825e8003014c00e823900fe146c28c88cf000200f4043806f1f0a37fc2f68031040e20843f58fb11d5e3af406594c91f7901be02980870526014c03f8519028e11a4043805300fe141c28c8147047213a400085e5007a007428d803b119e081c06881d110421fac75e9193009a00ec8b9806e828f08e4029807f09d2141c28c80010bca00f4043801d0a3600ec467820701a2206444b81d1104220041958147038a3af48c7804d022a3cba0e2c053010e01fc28391a9232e112c79740d19042200440c8897007643840a390da810f00f411c807f0a36000404385ed09d2395c00e80d11d7a4c5422e8eb11bb1034603f80530a363ec4043c07f0a32014c0688469003a01fc27485070a32000401e823900a6179404381111cae034475e857b08ba41a2068c03d04720074029807f09d2141c28c80010bca021c08880271042200440c8897097600fc0a380d108d61494221845d1e85034601f80271032225c4108801028e395c0688413236e117479c40d1807e) (q (ReplayFast.packedGroup 6 0x29f41ffd25904760cf447343d987b218d41fb43d981d2142c08c87ff07f6392c0178401022e03c48598ed911ce29f208cc87701d2402408c90fd0a161afc1ec86350e7221b433086f1002206ec107901687b30fec86c83ff0eb104668048877103e0fec725802f01d2226c11d88e70e8a181486c86131156232a074c0e9023243f428e85191c8d046607483fb1c960464804908f217e2fe428f8f8b113608e41b8c23b0e8a181208cd00917f218b41fd8e4b0062207c46988211002206444b90f70d6a1b3c07484e90a3e145c7c58ce70cd643e2074d0f707f6392c07490fd0d6a4024018862d06e23e2c67380f309ea0f6440c8821103e225c40088d309a2046451885590306164c3b285c521f10f661b88f8b201203a487e83fb1c96423c44d90bf047208ec3a2860517f10dc69098bf881d310541fd900906e2043497680e886e30dc487b81571f1613cc97690d886e30fec1ec837104750f661ec84159f1614a41fb43d987b20fdc31a8401821a402469e8313217e3b6485943d9a1ee03cc1fd8e4b005e045c3fe87e907f64bb411383d91c950ffe11388ca87f7342c1fbd0d907c62fe21f8d0d907d71cb46148e4687bf40240868a51062642cc0d592aa879f18f415b403b807641b4859830901e208e480480010c7e0f3c86c862f294a13f46ca90fc87b3232c92690e2879f00ec83683550c7e0004804810d006b18cc99981bb21fa18b401a8ef680770d54106825721660cc40788239201200ec2ff90fd07e20cc418490d9052e206441280ed004659a48718d9f21ed0f0e01f8500875704dcac143a381460294509439f8e521c0451a438f8dea587c686438d8aaa479a1c4c63f056d0b060888c610582484c674438186fe21940658f01062a3b121bfce551c2d0dc631f81ba86df18fc0fd86f90ba50d860cc819f01350cde3078607056d065e0cb91b4862354c44e4421783ca213a044d2b107a5012631983ef293e21241f5800f0026012404480c900021ab43578945254a4ab41798307042e00f43b88d41217a595c5ee8a54842f1ab4357830700020abc155821706224c5c1e143118c96153c80d8996860f28ec146c3d3056d085e88a8a3b1965022631983eb0112153c71041ed8f96254a0bbc73f0e62009a044c307009318cc424800f0e8a0adcaec8639011220c403c84c503da012415591150bde1b62024c7450c660adc31c95d9011220c403c95d30c660fbc1f5884900921d1415b86110c72022430786612bb220c44a28079098a07b40078277051a2f742748177070e085a146caa30eea0f1210bc98d0146085a0f6c0890e8a18cc02482b70c725764418894500f213141f782af0b6e0ebcae990d1128e23f2044c7450092310c044416f855e00f43b840898002032431983eb1092527c1f78089055e1a2c01e8771128e143c52a90bc811318cc3a282b70d5e0f4c4248011051a000431982b70c760e22024c6331092004c00680490c7a3fbca56816f056d01264a280890c660fac424800f00260c4415b80792bb20cdc2a886331092003c15b860f086a000ca4f84c5097600043c78487188e09dc055803d17ba07b41b08a6b0e3a25d4533804914b90d869528af6866f083c12284c486231f2c0ec831112a61d4c21a40898c660fac03c95c101110c4648a854f06650c1e319949f266500d638f82391a8200d41b14177928a3bfc97682392426142428b8ea71df23bec0bb8ec0820b4bb4061c0c30aa2597a061c3370a2e147c284851d05e61a4c26e944d090a073c061836124de073c2bc87a9244251dc0e381a901920bcc685921100024dcc0088311020a1db4183836f1386127c20a89a921110dbe0368db086c30bcc19b8693090a4ee48a3860f0c0e19c41a9ca3b056d041652084a302090cde03c8df485e3145ca6380030b7901fe178807f15650c9604f83810ebd0c5e85b8ab90b422a92187c9fb098a4732186c325064e3432179c2f325d90c1e8a286e085e718cc31e9211056e00342a294ac85c70c8418342b78cbe000432c42b5a89a37ca14ad30714750a4e33182568507492447f875529f909ce21a88fe84e318c4294909c849b154c2a692e084833de4120824d048e33ea126cf5f1fd23fc44538fe48483090411e9003047a0934686905f1e0e1ae419883091099093611e82411ec208f412088a71ff9090e75a8fc108ba3f52116c24307e208b2121cc1500c250045878509048623a48168ec508be40ba121cf1322ca117c8b1422daebe45ac78c845f22d9018611680612ebe3e9a030c0611f5d08c6a79814b02b62e043c7422d9d563eb422f8fae844f18f40dd4203921240720ddcd95000234ca0c2c37d18c1040600083fe80c31174755403d80f2018401e920b2c7e03acb1681010c0a18ccb24919b0cbd040607585132c7e482c101803d18a60184b168185037604020c2c29907fe18fc3ab96488203080c01e8c532c7e089c101818500c200f462980032c7e04444839415265a383c3f195f929fa4b543c4800d0032435c1be812b158e0db408041858406482c030803d18a6000cb1f851301d60614302822d2c5a0a640dd8231120e090c3aa89531e56027a121c5bf0a8e44a2118d20b040600f403081850c0a03ac2898c532c7e58b411682990376089e3c28755097623fc235905a837712cc2f2824503750616030962d2416) (ReplayFast.packedGroup 6 0x44342f2875c8243020400887390e7e1cc451d8325070a29e454383bf0027020402080450026003c0068121034a29f488694af16e90c965348325081904665fc811907f1103692082e320464042148c2910555101e11c8a5e87b3243c58288fe86830d0415d809a8523485c47f426b80022ff20d0c61712a902060ab826b01020f640208045002200340d0829100e20d1c9b98965140a5d146f24291834209ac1ec801100d637920d0c0410342039c1358081008a48ec20382df161219f48ba866101760a440dd440781024cfc0d080812476011402080710cc609ac007962d075224820d0c26b01020f640068123024e04dc203840d24764c4c1a787a10f521ec40d0866108ea18743c28415ab96155a206c3d9268a101c135974527c1101e040933f080e1f4420686ad16f110369a283d8880f020403c826b07b219f48cc933f00d64f821c0c6751dc909ae02080010246020412b822107b2003c15782ab222a0e0413580d3066e311c3ea809f0dfa01e409392e9288e4684b7b94f10da6165c64f426b87b20aac157804104ae18fc0408013080e19bc13581d3077d101e020865501020f6412b8221001e004c4aa849287030f640408041001e01142aa8257044209bc15580010c7e00ec19b8c4712aa48ec331838125d2511c8d086d307d7456417185d4870338ac8be40818102048c03c83d9008200340ab82570c7e000411b83eb08e90dfe262890e84d30b8c70a80cb04d20b061858ec28103055c206800d01021f8c03c867d282a4b72040c407081a0f641558041008a004400695f90abe01e433e8b0904c60bec160852101010b06467837f070225ec4bc82e720260b048874407881a0f6415582af06b601e409185550cfa101c712440d8082011400681572bf201c2203c00d0082101c02283eb0b9657e4a0a44078cfa2fb412b43eb801a010412b863f046e0f6409383eb0caa0aac1fbc2670ad90fae006863f046e0f6402282ab05760fac19b82d507ee01142628ee5121e54c44f543f7848a40a21f5c4bf1ef90f6609383d883a71c4432a81d287b3055c02080eb008a004400783eb07b2039cac38e2b0bde179447f852724c10f661f58041007a095c31f800101d60114009800f2ba64bfc0dd83f70caa0f6451d932d086e35da1fbc03d0082000457d82572ba6088431f8111008a0034971854b191e3474206885487d7010401e82570c7e01e41fb81bb07d50fde01e8041000201e497f95d304ae0114009800f07ee4b8c36a8c8e87ef18fc01e800101d619541ec8a3b265a406c5c984c30b7a243a1f5c041007a095c00095d304420fdc01e80012ba603ac02080450026003c57d83eb07b24cb47c084c3032d0fae01e800107d64bfc08892e30e0a048c9888a1287c31ea491a8b79069d09062fc802780f21f440008d0b018e055439c854d0e62154c3a280270d5a28ec5ae824109fe00046858a05267e0f845a542418c96194412d901b0afe1f443568b5d0c96096c328909300022814685933f07c20904200cb9f16950f862b38c61023e28cc4b34241916a342c1208967150229cc53a83e114fd009e3988079000215340708d0b0ca2192c3e8825b004e1ac43478920804f1a4c013821e807f0b8c8434037880200fc01b8f2c880329bc82043ffa2860f121fdc63f0076190413743f18d2a1a4cb2143a580f24b8a150c079007a0a841b592e28543323c1f883a505410fde0888ad887e301e41f581111322079457784b1007a0d945ce8ad8874b01e401e836502220e941f583550006316425285e3118223bc46a8ad887d7044457643df97ae248a1ecc295286628ea1d2c7c515dd0a860888af2852f1efca90876e84bb1b4c39341e3962a2c1a09ec4db1c32121208cd2170cea2e02084d187206e0a8479141038912030a078c03d004903a6157803c80bb0624929403b8c620ada012c0e90b5a009490990d9007643f4ba3872c80770094909803507f6232c01d90bf1c96438c026947b201100ee0ab8024806b03a401285ad0a0e14d44728565295e01744f5402587f6392c07485ad0a0e3e2c01280f1217e00ec271853521c601348048d3d006a4364465917e806b0fec01280f104ae18fc00090091f1600d485f40f181d216b407884e5087903c67c59009004a08e407483fb21b2046414b882110f203c487e8c3f07d6232a078c025000216b412e821b0545009607492ad0206153407890d901d213a4012810921fa13dc87c97452eb61cb2084c7390376078c80b820f0cc1009607481030a7203c427481ff002203bc012801901fe042409e8f8b07be0cdc1f690d926aa13f487e83a51839040e07480f109d2138c1ec80ef003e006408180ff07be155c33083370fa64e4c976956910b50f7e1fd8e4b1f1600bc85987390e8a36dc87e90bf2bf240244738dfd20d90f6607884e901d2138c1fd92e10d8e5d140358a3b0e8a4ab427741ff8c7a14d4a57840700324b8430486c72e8a324c51d40f181e23e2c90983f68233402408683df19cd03c61f880e907f6392c01781190ffe402408683d919ce045c07890b30d9607fc07784150802402407483fb0a120ffa20ac63d0a6a477431084e72e6a10ac10f43f187f6392c01781190ffe402408683d919ce045c07890b301d2105429a84e30a120fc220ad00901d20fec31983ffa1b2232c1ff88348803))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c79090171e4d078e00d81e701264cbc0d68b510e3e16ec49883a125723c9a0d9c01b00f2273438f839b036606f60018be48367078c052868102221efc3b283c50036079c04992c116a206cc3b98901120a240c47787f71072035c1448067152e267469695c7171106ce3b283c500362d4496083bd012604443df857f149e0cb42a3947717a6131c38181b3107623d415287250a16047a0d9c8ad0fee14c40de81b301b1078e3b28ac715da1b4c00d83a3078a589c79341a599c253f2092c3e70249066e5aa901917d50666b8e8b528287511c01241259bd6454474f4123a8be4c2c2ef40df82864aac4a3409381be0aac049411d8cfa009206fc093023a048c0f380df1952066415741098482198206fc10901be0494091819b241a181c167827a8337037c9924109a29a024a06fd4eb0127024c08e81250246079c03c825b0292055c001810902e6022c5db86f51ace06445ee8c230c1a0bac2af8a9b1522037c4af41918dea00f40f1839d218904260848003077904a6a1292448213024c0a481e7023a048c084809b12661f7c0018157007a04a485c8bdd073904260cc819b0006055c0498125003604a4084839d081e4502084c1750332066c00181570292047409281230036215c0fe86172ea646742c2810882df587c5e64093834a01e412d816f03ce047404982eb0246359c650801b0002479c499821b000604941f6831882df06940b781e703aa064461182a6863301f40129447234253c413782a98dae065a0d2c09313d505be0d2816e843700040e6c01b1c410646000801b00f213140b781a5023a0494001812307da000400d85bd1e4a04a44ed87070116180c19b83ab03f905be092812307da00040a9c01b00f20dfa049c0030126006c0008079039e07346568199024a05d409183ed0336054c4f284c51bc1054e8f69176812705d40b9819903360004092801b00fa055403c8191012626e42c28b57123626b42a6961f2af9024e0c883ad02ae01f418c40298052088c5e240098e8a02d408c815300f246cc10d80030012024c2f285ef2285024e00184890986505462c8aef2ba6108c0494009843605bc5ee8745016a04640a9940f00f20cdc26285f10bde00241c287848437046403c94df0e8a02d408c815300f2492c1ff801b098905be08c8e6c82a71d6c4b7411982be01240008119007a0aa452b8e50823302d43a2833702322f7433c81530092000401e811917ba1ab41e09225038e049a0a9c2bb0fc104665ee80b50e8a0cdc33c8152816b057c05a8049000204640b7868b119e00f435182a91c2639447228e531c860c9c59e8769103a234434184430cd239248e38e3682df1d1405a80012e8a1ab410d833702ae30740b74119816a000401e804902324cb453084ba85530324571899100da296a08cc0b50d5a0f0405a8049000200f47bb815d023102d605a807929be07760ab8770816b0aa43a28603267a03ac05a87450c06198419b815f00f20a842f885ef00120edc1c58bc303ba152c4c343b782ae256464742a9876e0aa43c685e505410aa61db87450c0646cc10d83370c620a8c154842b80f2574a154c0eb05424f7c15443b784360edc0ab82a30ee10ede03c94df0f1902d68d98745016a0edc2158db905890ede1db91b301d60b14217c079286d0ede42b8aee816b215c57791b3016a01e47dd40b590ae1d14578885723661d141db95a1282a0b1426195ff0bca02d21dbc8570e8a122492583b70bca02d44a88ac2816b02d457943b786aa2b04579865b0da601e41db442b90ae0d543a2848900062bbc5788ac108561a2436780790f1a31642f280928857122439387c511e6236435584238d122b02082c4890209041e3d08106875300041d441d7801a075a1ddc491077507b637581ec828f04440a3441580622d7a1f8c0c907e10eee2c88422869718c448640df89d2037a192c66d18750c2e09b834a85c332d44d342dd83f620aa0c2c1850e410b6e18583231ec50b066868f070612318201ac04f006909c6a59866300e1085e92f82e305823b5a089c113278606e48fe88be83e7166c96541c9809a51ea0d3c5512801030e02492ed2ebe030c2d641a1877a000c1dd416386460c847b941018d5a0402022c4c30089049e08c8f76821b07cc6234045a3ce0092009c15700820aac009800104ae18fc09381a12632011416d82d4817f13140124045817e0204206801300820aac0d082670002095c0918475174219545aa82bb024e0abc1cd8045002204340a881c90292058c16e824516a22d2c4648a1e834302fc09380410026095c31f8081008a003411b923b270e4cfca5687a10f6200ec5c6840d25362d1c4658d43024102fe020801304ae0044007934505f6379411081a080270104009800d0abe57e415590e726e60044091812706de11d405f938724764cfc98284150cc102fe05f8de50f9a01aa090cb7505c1004e155808100820114008800d00261e8c3d590e700e2198403581a71bca103453c8121295a3fbc2a4802501ce12ba090c0710f561e8c0d3840d150a29e433086851196122403c8977042e15545414013855e0204008801309ae048439f8731064a29da090d7451bca103453b401385560abc0408041008a004400681210cc209c4ba280c900e237949b995f9081a098c91d8a79150e25dca5680131196) (q (ReplayFast.packedGroup 6 0x1e412d8d0b0402094c012821d0caa193c772890f04563df404a908b162219d497d94fd2106505420193452d9a0abc62381f90dca5c5a115c2ab1f7508767108d0b1dca023c10083371a1638845bd890f1dca0e5c012811104aa08e403c825b042a55a40aa82a304864a449ad82f711d25b148cf843b061d080685882008437153433042019c4201e46858ee519de0384219944d057e2fe20fec4c72e25044e2cf811283f31c2c36641e3801a005c115886683bb1a1c3e488928237000426d83a881bf185c17a827a816b0abc02cc001007a02d406f8733128a016206fc68b000200f40ab80df158d016602c86310f9a046c3bb83d306a61ab45fc411b82360abc0ee411b8f9a18c439d877905190166000861a80470c2ca484021a0ca008c0108043010608e40af921307da45b4686910909d2142408f81110b164762010d1b102aa057c0ad8d0d22da047c02c811b23b2078c7ae91b108a220d48e98469004213e20f1c1551a1a46c40af916d023e016408d91d91b3e46f40ad8f5d0822474c22d846923b600862b0802080b3057c8b682472211008e0aa8057212201648de815f03c645b408f823d1a1a233c8d89519023620648ec882500460cbc19892591e0d078e0069210837b1984035836905fd06de01281b3855600f201fd087007e562a0bcc0471199056663082c106420b6a03fc1590006056403f801b062d01fe0ac801b02b217d403f415982b2022c6388a090b4e2aaa0acc08b0aa2283a045c15901162a5a0acc1590b461544548415982b228242c48a0b0116283437684d7048905b64a2824482b3022c2a88a0c81171674503408581264702032c739037638bc31d863903f10016049801b03c60e6c0b68bc916a2021445c886b000a022c5cd806517b61bfc2d98be50dae05e2032d26328460b9499f8b88800b021445c886b00362d44002816d03c60e6c04981e700ca06a437f817317b62e6c931942305ca2e2491d855680cb006c5f18085116223ec5a8800502da2f240f1839b00f22734049857f043a01945f292d10e9a2e6c1d981b715d9019600d816d17922d4436a81e3077201940d9848926b5021600d81bd00362d440b68bc90dae02142bf815901162e6c1008bdb02f31ce400d808b16a200140b68bc90126079c12d8d0d03fa047c1848f0724d205e49b78c15067105e693482fb17de0bf4204801f0c22185c304817908660f349ad4201921615345e941fd8126343400d808b17362d44002816d179207f45c482e71e0e49642048b9e83fb022c04981e7026e4dbc6db8c1524d22cda0acc085003605b45e48b510dae1d9400281e3073601e44e6809303ce2f8c37a8d0d02b206dc57683b31736521c5c4936f182a07f459b8f1922a6158470f41fd8126343400d8b5102da2f2408f83091e0e49a419c41b78dae02943408f1913c2047c58d890282b3006c5f181e3010a15fc5a8800502da2f241cd8bdb0e964b4448088ef02b22e6c0fe8bd30e0606da0fec01b03c60ecc576816d0eca1bd45f18bc916a21b5c002848f171248ec1be828e82b31d2c96888fb10c6521c48592631712425c5e94085803605b45e48b510dae1d94002809303ce06a437f857702e62f6c1d68a971736242c5e9854d17c61bd41ae916a800b006c0b68bc903c60e6c04981e716a2000c5f286d703fa06a437f817317b60eb44948b9b02b23434002836917c6021448288fb1112218c2ae9263098e0c4c2764005800a2d420accbe506aa1bd41b48159171107f60b681e305d207f20acc15917b507f600d816d17922d440018be50dae078c03c89cd03fa0dac1b28be31712521c5cd83b315da044410041fd803605b45e48b5100062f9436b81e300f227340fe83b315da00f4100c0a51dfd07f60fe82010006006c1b48be303c615fc0b68bc916a22f9436b839b17361d34042890111de0d543934201803605b45e48b5100062f9436b81e303ce2e241b6808b17360b9c78382fb17de0bf455e801f0c2e05e4219847b03b107f600d800302da16f2002cb892cd600120b6c003003617d45ed816d06aa078c1cd8079139a024c0f38be50e962ebc5a8821b17120da41b28be3152e01b410083b303fa2e6a100ca9716a22f941cd8aed077a00f41008173049e06a4416857f2d25086e00d81e302da2d445f285f517b61d2c1aa839b0126079c10d8b9b011605cc5f1893103521c142bf82968437006ca43821a83fb293c0fe41598a9a05645e9416d82da14640b6809303ce06a42bb805d25f105b604981e700362d440b685770aa60a24001893085135d1448e82c082db006c2a38bd303c60e6c2bf85bb0b622f945ed874b05120ecc5cd816d0aa6006c5f28b5101262f8c49892d10e06343448088fb11de218c1bc83092bc50a2600d8be516a2078c1cd8079139a024c57683bd014a1a040458be312624b446868f1912060c7c58d41e380362d4400181e301264fcc0ba81ad0afe079ca2e932f00362f245f286d707422f6c5cd8093051215344458bd309c24cfc2648e8f23090a265f2874f17c61bd496888fb10c6498c172895883c7078c04981e7265e06b400d85bb0742154c28c8517126245ec22e918a83fb2f943a78be3126242a4968890111de50a42a38bd283c7006c0fe81e30437154c5f141fd81264fcc0f3801b179201945e4817528ba4cbc0018be50742) (ReplayFast.packedGroup 6 0x2de00082a10049025e5d8849d138501f650382d312d901be67c84b480b301e4032806f00b2154403e406f80de131402cc0b500b101be0dd86390c2a1ce419b8611183a25144874059837618fc0c4402b8056399a014c63f00520ada028c381055500a6303802904a201149b98017188d0116028804500520944157959b265a0d0c31987cd002a1a54928809f14c63dbc25d81570a9622cc27f8ba880a300a40228343055e18cc15e8a63050646cc0144045805209443d64029808a00a415582bd055e000402886331cbe298c73691071919011602897390c660b4415540298052194400a8051055e5ce4319860929f601143568e5f14c64a6c13795cb220e1e242ab8ba90e3614dc5cf92652bf101169f88cf903be4dca014c0510c66397c15786610f961dec0228079005101163f186430bad00a6658866100521314006944d05be0112028d73900a2003402c806f0ca200a403c85550a9a0b7c315804480df41bc02cc6090002094c32a8fc3044201e4137802500b24f8420689ae80b301e49028d4104390146304860700b201441108c47003e379491d866305565ce4a6c8655000218cc1fc80d31aee0cca028c05100b20aac15797390c6618fc328824100520af43e58711013e298c361933f0a9a154c1f092690cc613fc30c8d4102422d1a02cc2ab055e5ce4319860929f6170c02c95f900320d6c3988553049a298c932806e80b318cc00080790556537c7108245012d0146330805920dd00a630487cb0caa4dcc96d909900321264180400d8c7e00540fd800d0c66417415b825317060ed407382ab07ee53641f7802903a648e435d4029a97e1e74a7095d1092a050a006c00d016e088400a82b900a23e041338ba10c120bf4af58483012a1a7c331825104a607ec05d80470052050497c88ab021502ee0068051016e57ac241869f1f02025406281fb0026043401440b780a257ac331800d04a2094ca5f82af0a9a0ed491d92690e36005430193e1016e350401280bb0a96087205dce2b08c502de0698a6309fe14ac07394f080a30abc02880b7001a094c46582510c7e07ec1da80bb038e075409f964f03a504fe00a813e81770ed40068251016e094c4658197002a38740fd80bb027f180c09f83b081770b641d883210656018428d801302a206d2028c0b7001a094c4658197002a38741288239119e18fc13e8765046e006415783b505f602ec1029447103e014446981f108c62ab41a8871f079617ec1f2911a816f513405b81cb1efa0b1a0e5c2bb055502de00a944d016d04360a880f8801b00540fc8015001a086c331400d802a19843e58cef0c7e07ecacd87310396003400c820f0d4e27a4086922d0eae2c740f4420f802a566c03583b5027e01e400a8b091195072e00a806b2b364dcc08683b5027e232c0bec079161104fe0cb8e1d01760c8419593e100c1043600a959b29f61a9c6c5895b2dc2092c25088e6802b0164a9d820f000218fc02c801502fa4fc49ba84db021a4c5c319974525b64dcc09f8019091a032414c8301019e2034447410d8002083c02c863f002a05f49f89373002e4b6c388810c802b096c00a803b0d1e072a0bec001007a083c02c87cd02fa4c5c31982990d6105f6000803d041e18fc02c80c904b619447208d4b14761a545be8299004a0034906869302f90a660008cf50c86232a127c63f00021b0a0c4c189128a01c20e5c25b1c82072a108d531228e1f82107c20f0e8a000402c87cd244e1ac434882b70c66084461a803c842301645fc420f80b2096c3e686b10d1e1a4400a940f041e009cbaf8070841f1ac4347944f244e0004064828d0c6608440384015802a00ea02cc24f059e012416d83370d5a096c3e6800103120d2c26b829900e20164107809705590b3e12782cf00020124038815b0f9a052c16d833700060bac01e914307aa241a175c00105b60324024807101c20cdc623941505d3241c14842cf849e012416d833700020024246836d026e0574155908b059a50546bb84ba849f0ba4004863f0376012416d825b00021ab4167824f05d60bb418e90cb2db10bb61be82fe85d7000401e80030d5a1f340648bdd0c3e0d1c07a8b7905da35044b58a551bb9093e1748009000200f416d863f0376012419b80030d5a12243e680c9081a25ac77e8ef108b23bec2f2890705ea0bac5ee932d049d0bd6001878701c63bba175c03d14c619e4175846f08d6272490c42e985b6000431f81bb00921ab424682ab055e0bfc174836d06860bd217fc10705eb298c14142e985b6000415782ab0c7e06ec02483370d5a0ba4259828314c60bac237846b2a6253f484189c90b5e155c38d89eb06b64d3420042eb9c1e01dc38d866285d345f425d42db8d5a096c14d42cf8c22185c30488f12e890b0604986fe854f024c97542a58126544a071c0e30eae0eba151c765071d0a4e31983ce851f0d540ed811f0baa0c8c7b584131ed102e605c8fb108d2286c1948b47135a01b453b428985321cd401d413d8e8204f2003c007090108be0e793d0827b08bc02d813c849f00f45aa8a550609091e00081f8843b26e40a14201ae120a4a0fcc1f9196207e46858201011e35da100c1f90aaa0cdc0aa825302be342c03c821d282a091cae98955188e0802123cd0b153e07e210ec4bf12410806301933d02b2511a0fcc3971c42))) (q (ReplayFast.packedGroup 6 0x4c403281390a8e2ea483786f50312052e04b826f000200f404982a700c243747ed82af05560aec5934065812e00048378557012e000401e826f026206dc07090dd02960abc15582670576019459385f504e506de04b8001007a09bc0988a8d03120b7404981e725f222642034189968e5b1c5d94131a62e01640224097812e2ecc0e98b7f13862bec1378b471f8604c45d78fdf03ca2e74b228bb5118222fc00181c310b24a145158b91107e17845d58547175104c604b826f15f6074c7e18b4713862ecc00d8a2b0312070c95d8bb5176212a4098855117521bd42d296408313078400d8fc316fe2e441a282e702d206ec5d3854b015e07045d54131812e2ecc0e98b7f15f60b7c1378b47038e2ed4a438b9104c60aaa04bc2df06d6025c5c889c3176204c4001801b000a2ed47ef81e50e9a52340f9413185be19540c48097172228ac0b489c303c208340e98b7f07922bec1378b4705ce04c413383fb0ada0efc5504131a65a15345d38bab015e1c2409881cb0675025e16f826f0312088c1128afb04b6098ca038ba7012e094432a930706f628ac5a385531752043c0db80812a2605ec1cc41b780c2155402c84c310a506261378afb05be19544e18bb1168e062404082611722024c5158d6502d215545d787c92589062616f836b04de2bec1a4825b05be40e448481891722098c17c82c3042a31fa0c4c18914562d1c1378afb06920b7ca0a8ba703a62dfc4e18bb103ae06dc5da41d782d2078434380af0f821d3465783d7175e152c5d54189968e09bc57d9415174e025c0e981d7003606220ebc263139e0dea03dc01900f623dc98c81d683874b641da87570386073c10993c1188a1e1a0e9c2df04de08840e981f904ad074e1b282de838f270c000800314560d5457d826f05720dac5d983c9068a07845c8816916fe0b9c0dd8ba7038e02bcaaf81cb90b208a20e3c001000628ac57d826f05720dac5d98b91068a2dfc0b481311756152c5d887c5000628ac9628bae83775054996820d04b2598c19a41b786d6091c0008b4715f609bc12d825704422c6439083b5071a15540c4c4c30ff102ee14f87690175051e063824c822b3b3c82c845f20ad04361da89de806700cc1f440ff8cf62faa07ec2351bc903dea0a827681df09b41df40eda42600c206fc6330711037631982b6811b1054012406588ea0f12026c23900620134685803080bb009412481110472239c11d8e0500b24b6c74b832f067a22ec2148e58809b0dc4473404b853a457a018c065009a01747c0826522ea012c1138535233e03743a08405065e41048d2802500ba012c0278e79009a044401882490c5a081c40c80ed011a033c4748fc0819f004c4ae408da34a1ad488d8c5d01ee0bba025c0650562017431e804d004a08e400080cf1cf202348a5805904a241048d2929120fe505420a804b1032209444b8219065e037c296840b1f02006413187450a6a180c8cf8303223652ac27a814681bf0194046914b04a20174a0a9734811b01741aa820100ca0134086932d04ca099c241869f00ba033c73c802501be410404684151032225c31e825b0a5a0a248d2818924fe03bc08a80fd01fe446c8cf86b709a615640fa411581be0194026810d265a0174820863d04b61a7c1338289234a009408881148313017431e825b00ca043434f804d265a099c14491a501be41040128111010204567e088e91156467a086c05d00ca043406fc065282a0194026834912122482067cab72b5d01960329041019e0c840c440cf804a01e402e806506aa033c0009446819f013c26d839080cb0194000914b00b246948208079004a055ca23832b1f8101968a59041004a0164948805d009e39e420a88210fd6136c83f804b19960fcc03c8111047e345c20c8745110e2a6c46196452b36061c94a854b2e6901760128079022a019433e805d00b24694032811500f200940ab8fc1019e0cac820405d80ca0454012914b01be01740aa91a51f820c8c1e840df80e2019408a9373002e33e40f4804d01be181c4aa40df80e2019408a9373002e33e40f492db0c7e096c02680df00a2188206fc065022a037c0db40658002045403c804d004a3b941558051055e02544aa806518ba511a0daca3b066d062602c91a4828f055c7e04115a89a037661a804d809a0622046c629234501360468025007a094c73c80dd231a01341118251229641040758147058e02f463f808112ba016479682e30229051e046814700490376046802501d603740e382c7028f00f41108251229641040888d1d191e190419091a481bb31a401280dd011a00f4111825304a207ec04d8147282205ec0408160828f0234012803d021b088c96e40dd811a009401e8223018a4b72046c025007a08e4075811120fe41040c482b1282a0b1416481c703aa030404680dd00b209549488e79009600c466c863725ba463206ed4150562096c820907f047200948a582572b5e46340588829104a212c40c81471f82020408680dd223639d48cf4189804a050e01e80010855050624893f6827f024c2bb41219cbe04847858f0d1bbe105c7888ebd1e1d0486090845d1cbe3b8c8a48ebd22ad048685d91131cc2048400080c90f7a09244be41219cbe39b4771410d81fa2574611911c8217270c0518a2a81cf1ef476240d3835a31da05dc6291e39) (q (ReplayFast.packedGroup 6 0x1fcc9428b47011a15445d485a3021e0ddc1dd819517222eb418d8284811b2d1c00d8a2b176a453c2d38195021e0e5203fc07f06aa000401a807900ba270c5d78a2b073e41bc99f808d117a154c2a688b117522eac27182db176a58f49a58b912e262eb203fc07f039601fc02e8b4706d22ecc0f3809300f2270c02a8baf0da621745d5854717520ff41cd932f291901fe03c8baf14560e7c03f87f5118602347f08f8e811b154cb1d8ba880ff01045158079175e270c03280a3247e02ac0dc80ad164201fc7f092c500ca01e44e18a2b014601fc7f08693175e00041429415270a070c5c8407f86d23bb2035c0a31479017609b8023054d01560f281b700362eba016c07913f602fa011c00103ce024c0648023005a05cc02a880724b6013e01e929a805b008c049822d005a008c787929b211606ca016c0370082009c06480e10046079c02b90dd1e1e3b8c237802d02ea17d429785568047009c01181e70126012c02e4023819201ac02781330045013e035835b026e079c01b80c90096010486e839d018a31bc1558175024e53f402787a680d703241ad8137018e04a202ed25b0739012e587827d0002342c013868b009618fc36181c7002a0f140f38111024e2f72025c027066e032400080e104fa00dc02080f717b90106b2f84bb006900de6858037006a1f4c06480410002016407085550a9615449c983370d36087c771935b16f60ea421a81c711f216ac251823d1312271a020c0350fa635dc4ab808f08662b6c61786070e620a3201bc4b3034e15546bb808f066e10ca01ac041022a000401a804d00fe00d4026805901da0104a9b80370082000406480cd12ed01060259059006a0102025c03308ba0106baf8030806b0104019804b00d600d422e8d9d1fa900d60208037006a0172035c00107c600dc01a803300d6117485384db17a901ae02583e3008200dc019845b08ba3f5485391cf24fa360461491cc80970164ab98032808300cc02080592ae50106000815707c600dc01a803300e2046c020845d24fa243c771843100960c842b083c71069010601a83e3006e01c426d803308ba429a01bc0c900020624013833701c2342c01b803100b200cc743845d24fa0f94487935b086655a421a869324f647342ac804104860cac6054035800200d41f1804d00fe484c68580592b4e037cbaf95371d2500d648780f127e20abc1558c35191a0314315853d164e11d2019c03300b23d42019cecf00660c8478886cf02ae40d2019c0b11bce1b3c01a8f4f03ae3b3c31783e300d602ec0468821103e21e446980330826005493e890f1e6e30a4634863d1e96077cb5e8d910e3e2c9c340833711d254c475a809b0bd24492046c1d71d9e18bc04640bb8162379c36780351d9e075c1f184fd07b63ad40ab8f1100e207244558f3680d71b3c01a8f4f0d46075c1f180371d9e3c7c05d806b0cce19a427b83db1e823b9c8418f4c816300d406481d71d9e18bc1f1803702be3c441908001004e055406397451d6a074c05887ff103e21bc10540b19d9e075c1f184fd1a0e03cc7a585072eb63b92035d24f0176207c3008910806b00d4788806b0472016412a81e91bcd00d60fc8de71d9e01647a8832103ae18bc1f1803700d608e4104881f10c20d7c197803503923cdca5f8edd06623c0c1b1871f0c061bec75a84fd215a07cc0e9406b80f2047401ac1f10e8a07c438f80b100d600d46f381d71d9e18bc78880591ea20c84847881f11a63c540ef406b816207c438f8ecf03ae3cdc0128079022201643a28f511e2201ac19081c90786379c0a38f4a8393104c0e440b1856207d479b823903ae3b3c31783e3006e009408880b083eb07c42a6917483e307c401241f39e96141c1ac41f18562075c767862f07c600dc08881f11e6e198411c80b1840e206441280b11dba019479b81d708264ed20f8c6610222075c767862f07c600dc11c82071032225c8838f8122ea14b429e853503e256dc7a581d707c601643018f5107b6312ca558eb50df63c0a0f8c1d707c63b9404a8251203907a67a881d71d9e0f8c4878ee502ae3ad40f484131e6e36046148f4a83d33d4476781d71d6a21bc61641df9ea2075c1f18f4b07b61b720ebc1d71d9e3d440268f2d03be3d2c9098eb51eda40d46a4889a83bf4ab479641d7928a3cb20e9c3e3121d072e0018bb4838f000483741c38192270c90a963d15c604c45da41c18cc60ea20ddc0930db506de0f08a2a81e30004078418980ca00920a5c3872ba2019204bc55325d9019603c8097000209bc03281b7031205740ab814b0d2a00f412d874506da50ec0dd8605008e3d1c1a082aa837700f400d80b507661d1419b8909282a489462085f7039e155c96785f505e212ec49041b7807a4fc416d8131282a01241744189812e09bc00084750079052e0af806584de025c000803d00ca49cc1319225168e01640ea81f7018e055409482fb02b1019604b826f000201942a8803d25da572c94a829080cb025c137869504b6019414d8bb5012e00040328553175209bc34a81bb168e052c0e08a8c8297025c000826f00ca154c31f81b70d862ea40a5818883831f4412d835713862ebc5bf81e50b2e175c3a3941f0fe252320ddcba9176a1b5c5a3418989962ea45a381890dae2ed20dbc69506dd06262e3916a80cb09bc04b8001007a) (ReplayFast.packedGroup 6 0x1fc746847e81a7034c074c119000202e41d980c90e8a006c020819d03ce0db409b8c6f018a0cdc66440d3803601043a280c9000616f42a383370422087a067c6d1169502e606480930172000c9f9817510bd02e60af83370192006c02080cf01264fcc17995311db65ba423880010171033e00d80410d26024c9f98337045d032604981ad000203240d087ad0126079c0d481710582209c00180010192006c1b483372e8a1d8cb669225008210d41a185952dd103260498286818300f400080b3822202cc01e82a10036284c1b583a5191e15440e4810f0daa055c16a8d0c817b044456e40bba2ea03e2059c03d000203ac21580b30496089c164822300b2024405d8cc702b2323a05dc0b3007a0004125842b01d60b24111809100b2089c088826d191e34740c240918102024c4f5809101f6074c0bd8180816700f4000842b039e075406080bd016631fc1538059010225746478257221608841ef40b3807a000421580c502222bbc03284a101664a8c07a40b3822200f4000842b018a2bbc03284a101d6094c16295af017a085419b8279027602cc07a80590462031c09f85ef1a3a0ffc06940b3807a094c12f409d87ca00c204cc3b104321b4c0dc408b896254f203ec11f274a0c8c7b4407388ea014e074804587a20e6c01f803d0116011400183b300a60b4c11f817301921b4c3a6835d00e6151c00281fb0e4e23b448c40738116014c039808b00a600f4022803f05a603243818003047e0ecc0b9835d0e9a1b4c1cd801b052e15fc160822880a70114001808b073600fc00d8187096e04cc14581e5047e0d7436983fd164a151c10d81230bea5aaa022c2bf008a00540324045811601141698a1d01160114169803f165e022c1ae804505a60afc11f86d30f7e45540c392950a962c8c032821b00da125c1fa841d28bd0116099803d00a601141da80be808b00fc15f808b019201f41cd83bf02e605a402281fb2b56061c94a854b025201cc03282390d1a02cc245809c808b05cc1ae85470aa201cc0f88187008a0dd413085af0175014e01f80c900fa014c3df86d301160d7415f807328be23d4456889522aa061c94a812900ca1a3424595e080a7022c03e835d0a96014a03ec07d0281022e15f81a70116281c0018a9d007e2a6c369803f15360e6c0018a9d007a0ecc545874d0036061c16581fb03ca42a422a805d0a8e0d5454985f526be048a045c2bf011602640c3803f1536019406786d3002a2a72067c547152600fc54d87031082069a04cc55101170afc0c1803f153600f40fd86d5021e026494a80cf076a2a2c0b4808b03f608e42828c331146203c0c740cf83f600fc54e82a303de0204106409983f6043c01f8a9b0daa060c1cd803d030e1f1cad58599261205ac0b488c115162a5444f83b503fa140a029d155030d0116a9d8489114900fe02982bf0e8a0264029817d008a505401e890900b2154c2aa80c70b520bdc01f9265019d0266029817d008a5054001823b00b215342a9801b012e28dc03280c72e6a186407a82a8808b016401e82ab00a605f4074803d0c7e09941338263057a0aec08d814720ba011423a812b02b2041c93482fd16b6078c0d183d90a565a3c04c411b81d200f415d82bd04ce0994029817d0c7e18240f984750256046c0ac412b81020d840cf805f1121046e3648a3a81333fb430c405380a61d1408d405381321ab401386510c961f443a28731009207dc029807082371f4404c82db0e62194432586ad1476077c01e82ab004e012403882bb04ca0abc23a824f164e06ba07cce21289903d601a81f880df3b94a77890e800f00040aa921302ae0544038863f04ee01bc7ec86930752046c062800704e21f8cba280f90a8e1c6c91d830115460dcc07a868b032101be0378551008101be0ab815102aa484c038809300de02045fc406f8c7e0004932812b0ab60a9411980c507e20874037427782aa484c0ab80710aaa153433183a90081096e254812683ff006c01640f78946128407b407f89d207fc213407980f201fa085c079021501f603c807c842b096c10a40b980f202e2115c079045509ce12d8fe282f3096c0bc426f80f20e7a0bbc25b02ed09b612d8294846301e4118426184b63a5212cc0790501014e12d8052830f01e40c3424d80f21eba125c07918d5092612d82d8847f01e4598423d84b626ca0bdc25b02f508ee03c8e4e847301e4305423580f213c2114c07913ed089e03c9062844b01e4526421d80f2183210dc07905c1086603c91a0842701e44d7420f80f226e2106c0791709082e03c907a841301e46b8420780f244fa102c07917b1029e03c80a683f701e425c41f784b6424a0fac25b18c907ce12d88f080e701e403941f180f21c020f4c0792e99077e12d901a83a7096c7d141cb80f217420e4c07925fd070e03c96f6837301e4974413584b604d20dbc079135906ce03c89b4834f01e44be418980f226420b9c0791381051e12d8620828301e44b4413380f2268a094c0791389049e03c89d6823b01e44e1411580f2271a07bc079136d03ce03c899881e301e44ee40e380f225b2070c07913fd033603c89cc819301e44e840c780f2130205fc07913a502ee03c89ca81630ebc071878a811b4094195915280ff2f2c2508bd080ab01e401a807f0966270c5d3806500aa006c51580a30282)))) (q (q (ReplayFast.packedGroup 6 0x484c7bb40798bca02040df855a80db07ac04d406996722db421a402f8aa20e4c909855502aa152c017807900d201b45d8821309521b54078406d81ee128425186d501c101a603682d500d101b65d884a9023901a6a568196805f00cc00d810b006603b42a88393242605542a5926d08ba52b4850400d91ee3322002cb47005e2d2c0028a1f036e000c5a9800d093a11844df8096805f1544017400d80062d4c0db84a9001a000c5a38555017500be5a38003017500365a48b47000600345a6854b017500365a3802f0a5a18ac001800d1c4100be5aa800316a606dc58b83b1015a0b5c46e87f7000a287c0f080a301b10036002800d143d000e0018551005e000c000803f0036287c0428b57168e06dc94a8b49092e169c5a583e50dea587c9769728805f000c5a3801b143e02145ab81b7252a2d2424b80350146169c04540038006287c5a8808516ae1f0c5a38209278622fc94281b702262b1c49f893b0b3e089405182af07364d0c96280d502ce00bc0b2806900da1f6c53b87ff0cae045c274961f0b8e1bd47ad408b920e3bea042c015168d00362a88b47036e028c5a583e503ae01241ee4005800a1764001cb4716a2003402681e70126019c9b78b3b02c204e45a68709019a082411285e3118222a40968533082606dc0368a770376000c2fa8c8b25da02740184003809a2d44006806700062d5c042839b044a06dc0368a77169e51840008b52801b01345a880cd041208940db800d015602bc0568b49162e1a7c05d80230bc622f446188630fea029406b801501824e145ab808516820e6c04540a5804606dc0578b49015a2c5c34f8183014a0214563839b0766160c5a0808b8e9a4eb2006cb51036e031c5a9800d0115031e0268b51019a082404981e7044a06dc01a802300ba0104222816118fe2cec09681390bc62d3446088bd11861c2445488b10fea14cc06d83f30182121c0dd925b084215fc60f8c8b0cae00fa05dc02d001b2d4c5a880cd041208940db817d191e0ec42f180cf118222f406588ef111a031c1f98f812a66098c5a48b411bee505405d8b3b143e064c5ab800d16aa1c1439186cf0051031e0db83b1019e082406580f9018e00ca067c3b1019e038c5a440bb82fa0ec4a0a8223018a01340fa80ba81c72d4c1128b510f220fcc07c40cf96a2033410482250bc6230444281b708c2033c5a980c703ba108477283e3083d033e2308040819b06dc3e387c316aa00345ab40a1802a07e4710926c801b1554006409787ca028c0eb400d801a15345e98097007e00040e1959522ea2e24710944d0199027632b8e20812f027400685531792025c1f280a31de1003604e80d3095a038c00683b50b3a154c5ca80d307362142006c00d019e12b4071809d000609bc02c87cb228615fc2ee88c30fea154c5488ae700da28a2006c4ad013a000c137800d00b202842cc85dd117e4a14b4280e9021a0302050c03f013a003400080c10142154c5e540a181a60ed41cd87c901ea02840f6891f172903d6aad88bf250a22f443180d3076a0e6c2c380e926ee4dfa067c001019d038e04e800304de0034069839b01c5033e256809d000609bc00680d30736033c2a98bcb01c7166408785dd117e4a1407140cf80b20924aad88bf250a0274001800d01a60e6c02c857f26c2033c074810d0aa62b9c0878205032903a6069839b0aa62e5408780e381460652067c57f2ab622fc942809d01a60e6c06740a18aa62f1a04ec003014228ac07184ad01d2154c04b8a2f1c420272074c003002a28aa050c00314690036001800d143e1f2c5a380fb00b209f400191430afe09bc069839b16a204442ee88c3036e1fd40509277144d00360068ac7000601643e58b4701d2288c07d80f50afe1e143aa8b730b1a154c5b540fb802a083a07ac00301d2288c06983b5168a05a45418b47036601b401f839b101503a60698b47076a0e6c02c87650b0603a4ab7857f036e08244288b4081d31d545a7858702d606dc104872a801b2b1c5a3805904920034069877b1475003602c940f0002083c0168e2107620164baf800d0062080c93e40d381a601645c140d38aaa00fc02c8e39102e00b2067c16928f903365de8be120960332064c1e70036204205fc07100ba1f8a05cd25125b501fe3cf807e8043008475140b78fa209aa059c7e303a1007600e80f68153073c126407f8f560f82028c22304e90136001804d0e8a014400d80450faa079c049959b01ba38841cb80b70582496c0444051809a01140a9404d8e8a011400d804d2b360e5c054404d8192013405c8045003617d41cb80bf01663b940288210809b145c06480cf07c602e4054804d00fd033e00d8045072d0326064818d02de2faa064cb55019e2d5a05fc025017301140e640a986d601141aa80a90afe0e6c00291330bb6230445f88ef11c61c9c5f38beb01fe1dca054c36b2572011400d81e7012602e405480048173011415780b281530d54869913307364cbc0d694e7033615fc05c85db0332230425580a911de08943cd95e281732fa40e280be80ff01141aa801b153201fc54d8ab5000602e4032817d152e07a412e81a711ea2314a3440b995362a640028a8d095607940d3407f807e07fc022c01b00821a4c3a280c90172067404981e701a616cc2d886f500020db463780c5008a03a401a823525da) (q (ReplayFast.packedGroup 6 0x499c4a282f307da05b4020802118fe503c0078069090d00a6018805904921f3c20d8029228500c602c87cf0f0a1d4c122803b016600c201dc13700760d3c0d587cf0f0a01fc2aa81ef009a058201dc03b0c624c1201dd3050e221c549ce40318082006200ec785116613fa00cc5510f9e4e4c2d5802f0a9600749768059003100762aa87cf083601e400e84a100664e4c01785ab022a028c51092ed00b20cdc77282110079007603c825b083600cc03581268033243c77285e9003201bc3ca8617228d006658f84670062115c374400d82220052000c06504a618fc01d80df066e015c128800d0442050c01480192476198c00083ea803303f4155400d80ae003417e93450181003612880570c7e00ec0c580d1066e056410b8081003a08dc00c805f00b603040a889eb05560e0c006401d80ca094c06f825102420194129863f0076037c02b822104a2020c00e8cdf019649b400b81248107088466f80cb04d21bec0ed407b804a04145fc4053804a01646a080528003000404c407980022f2a03bc001045501ce0008aee80e300043a1406780024cca02ec001215d015e000860280ab000492540538002083a027c0011aa501360009732808f00048d940458002381a021c0010cc1010600089be807b4d6c12183231dc5007e1c38001007a0d346a08d75082e104c0128e650e8a566c0048603066e37949a282ab003e006417e827b1bee4b7201ec001070e350412a8983037900de000959a806b0004710402d800200b2015c001010225748858258804f055c040807b05760242011d213000d005e0008e6c802b030c0034013800207e2003c00117f23ddc2f2802c8007047c0b190648003001c00080130012010a000c001000e00f400183f8800f004c0018045000e4bb447f83f900ca00546bb85c6800f004c02282af0556000c0008007013a0fe2003c049000d004e009801700060004011807111fe1ab41fc8053007e00f4098890700ee031415780bf270a0efa011c049002f000c00080171fb201043e98013004202e200bc035002604140384003802600ac0018046800f040c01a4003806e000c235800109b6001c3f1866308f200ac009934727e24a54a27802729f9000e00080370d26004c015863f07520124244800300aa4b6cb12804d0ca2019400b929a800700dc1d480490c7e00ac00986930002000c96d9625009a1944090801780020d6a001c03707520124015801300460004001803d073a22ba001c02b002a000c02e8474800700dc1d480490c7e016401580130d2600040299373115e005c026860712aa24b41718002809b05dc84e402b809a00dc3a2833708de11ac00482ab29fa00ac02780a90fc1013e02680090556013c3d487450d5e00dc00081a50ed60db2027c04d016a1abc01b846f0d260c9404f804f0556025488a815d0f6d013e004804d806e1aa401a8105009a011402787cd00ae171c4874057806e00d4011804d0096013c1558095066e151c31581c112aa02da027d227006d013600080372e8a0cdc00986930fa607bc01793930aa205342a582112ebe54c4a77809b085a2e1c4c3833f02f1012e10582b3094e2be2023c0710092010e0828034806f000401b80130082010c01a8047020a01c431f9623000e07bc0b04047806e01040098020808700dc0208013242e000402486ad00e2008430f4037809a485c01b925720fa33541558001016a07641e281a112460db43e68bbe806f485c1558059016a0f141228040804f513445582dd25f2151c890402397ba00dc011827d242e10fc96a94fd08f2009a01bc013004609f4000800717ba025490b843f25aa471c179863d00e2011c138813d19fa48ea011cbdd0046485c13e92d529fa11bc587802782fe1f82011c023242e09f496a94fd0ec205fc23795b31476004c1aa89eb014e17d40644023822209f4a5c95b325aa53f43b08023002637747798a3b038e104c0248ef0804709f4a7e921725aa05fc23781110fc23bb2009c00100ce013c021815f0046004c771402382be00dc02080270096008c027804300022cfc0e3805717c62a5c1ae800480af019c24f805701822bc40c48207010d015e02b807300020fe4155867512aa0c2c1ad4073818a0fe47bb82ab0cea0c4202bc00100a6005423a404f82be009c19b8d0b0002020c02b89832222014c59f8135006e01040ad849a80470114011402b8ade1f82010c1ef00f1004e015809701160f8c009929b00560424011808b00ca00542e38f168027022c1f180e701160f8c027802b02121ab41208337055600840098145029e34d41668b030395008601582ab01160904ba28b0f0212260c59f83e300c2024c410887900e63c5c78790830806459408088e90041024e5878b3d11760c4c6f280591e0d01ce0158109011613a4011848907c611743ac8eed014201ca045c02b0116024c0fc8001004642ec15782ab013b014c1318065002a0efa04bc03703f1024e123803d2175022e0159213045902161958060805739ac91e8e611bbe02142258e6308be39a404584e50055022e91e90771cc102166ef923d1cc2588422f8e6880f304dc0b0802f82ae15542a88155005e499c038839303de35dc19b80010c7e4dcc3618a15025e001a036c5e50bde4fa46bb9305281e1ed4237806c805f154401785e5242626fc0f7801b00f2) (ReplayFast.packedGroup 4 0xfc061400da42618cc68583e3001a18fc02e80df009e00441f9866300c60164a57873f1b8e01242a48021003a4834172839b001e014c025806501d610640198e9104da0c1c44180cb017a077c431926301e5003e319801101be371c906800f00ba484c02c8021009e18fc155934500521aec51d4011809218cc02780df00ba003490980590e7e008400e802700560aac0399653004a03ac136884900221f5c110842e805718cc02e80df009e484c02c8021003a009c398873f0c7e0414012896306ce00ec23f40278c7e0df415a8029008a28ea011c0270182008a013c0310046097c0158027055500ae018800502ae0aac02c825f02aa05440a48023184600f4021802b00a2442a021c38306fa06c46db8000807b09ec9e696dd036900ee33681468063010c017c03f005a1554021402984e619cc0ef8e6e8007000c817808522d900860ac8004803b1c8400240198032179400e82af003a034c2a887cf08361e3403a823d0c6a02c478d401d8aaa0064020854b00b200740a681ef0032012400c855100d90076014801d262649140d59304803b00743e78019008200c42a585550aa2008447f846f011e2724034857317e60912010c47d0081007602c802f00621f3c2a58551003a00842aa855106b2397a018c7cf0a9615542a880192802))) (q (q (ReplayFast.packedGroup 3 0x24011800500060164186800c8007008c02c8002800f019400a40038006004403280068023001400f800f8e8a015c023803700ee0df417e833f01c9000e002811f00060184195941301190036212912f08b23fcc1d3832b089e005c8c1400b9f42003468683151d52001418a800a801b0cac63340099a1600243198067001a095c01740098012016490986331a1600dc3a282ab055e0a4c06e8057003a003c1468385011203bc008401d8e8a015c1498009055e00dc02c92131a1600641da8011806a00140a5836505f9003e002807100aa179c2f9814b123a00e2004c00f0012030403d400f801a18cc685806704ae) (ReplayFast.packedGroup 2 0x31347e64003800a000400482f71a82019400981db082e01f4001400180b2004c0028001002a01941578009001e002c9a64001800e095c0008d40800f00c4003836b000a004c00b854d0401005e004802300b20a3c090400380064092006c0032001002e020803508d635da001c023000a000c02c800a8007)) (q (ReplayFast.packedGroup 1 0x1c006400180020f12004c0010181001e000827e80070004060802c800300c4011805900020024002800304aa005403280070012004415740078ace) (ReplayFast.packedGroup 0 0x30032006c00280090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39681 : (runProg 6 (evenMask 217) (s39681,get4 s39681 0) p39681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R (R Z7204 u82 82) u88 88),(R u1 Z3 1)⟩,⟨Z875,Z4903,Z875,Z875⟩,⟨Z1788,Z5827,Z1788,Z1788⟩,⟨(R u49 Z2518 49),Z6739,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3651,Z7356,(R u76 Z184 76)⟩,⟨Z1078,(R Z5230 u90 90),Z1078,Z1078⟩,⟨Z2025,(R Z6066 u70 70),Z2025,Z2025⟩,⟨(R u38 Z2773 38),Z6847,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R (R Z7555 u88 88) u118 118),(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),Z5392,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2158 u44 44),Z6255,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6959 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z669,Z4776,(R Z7716 u118 118),Z669⟩,⟨Z1480,(R (R Z5600 u32 32) u96 96),Z1480,Z1480⟩,⟨Z2349,Z6548,Z2349,Z2349⟩,⟨Z3219,(R Z7083 u88 88),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7226 u82 82),(R u65 Z29 65)⟩,⟨Z948,(R Z5108 u90 90),Z948,Z948⟩,⟨Z1871,(R Z5955 u70 70),Z1871,Z1871⟩,⟨(R u113 Z2540 113),(R Z6757 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z261,Z3713,Z7446,Z261⟩,⟨Z1095,(R Z5274 u100 100),Z1095,Z1095⟩,⟨(R u38 Z2042 38),(R Z6098 u70 70),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2855,Z6880,Z2855,Z2855⟩⟩,⟨⟨Z492,(R (R Z4146 u32 32) u96 96),(R Z7595 u118 118),Z492⟩,⟨Z1303,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1303,Z1303⟩,⟨(R u108 Z2178 108),(R Z6344 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3084,(R Z6986 u70 70),Z3084,Z3084⟩⟩,⟨⟨Z710,Z4798,Z7750,Z710⟩,⟨Z1507,(R (R Z5662 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u38 Z2365 38),Z6599,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3249 127),(R Z7105 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z7250 u82 82),(R u65 Z63 65)⟩,⟨Z975,(R Z5156 u100 100),Z975,Z975⟩,⟨(R u38 Z1929 38),Z6000,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2632 113),(R Z6794 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R Z7508 u88 88),(R u79 Z343 79)⟩,⟨Z1174,(R (R Z5316 u32 32) u96 96),Z1174,Z1174⟩,⟨(R Z2080 u102 102),Z6155,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2947 113),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7639,(R u79 Z556 79)⟩,⟨Z1375,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1375,Z1375⟩,⟨Z2241,Z6404,Z2241,Z2241⟩,⟨(R u116 Z3115 116),(R Z7009 u70 70),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4838 u32 32) u96 96),(R Z7801 u118 118),(R u15 Z741 15)⟩,⟨(R Z1550 u96 96),(R (R Z5730 u32 32) u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2397,(R Z6667 u118 118),Z2397,Z2397⟩,⟨(R u63 Z3266 63),Z7130,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R (R Z7288 u82 82) u118 118),(R u65 Z129 65)⟩,⟨Z1048,Z5201,Z1048,Z1048⟩,⟨Z1977,(R Z6042 u70 70),Z1977,Z1977⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6819,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z397,Z3842,(R Z7530 u88 88),Z397⟩,⟨Z1205,Z5361,Z1205,Z1205⟩,⟨Z2131,(R Z6200 u82 82),Z2131,Z2131⟩,⟨Z2991,(R Z6931 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4548 u32 32) u96 96),Z7672,(R u76 Z612 76)⟩,⟨(R Z1418 u12 12),(R (R Z5548 u90 90) u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2326,Z6472,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4880,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5747 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,(R Z6720 u70 70),Z2478,Z2478⟩,⟨Z3335,(R Z7172 u118 118),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R (R Z7208 u82 82) u88 88),(R u1 Z12 1)⟩,⟨Z888,Z5066,Z888,Z888⟩,⟨(R Z1813 u100 100),Z5850,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2527 113),Z6744,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3658,Z7366,(R u1 Z201 1)⟩,⟨Z1082,(R (R Z5236 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2030,(R Z6071 u70 70),Z2030,Z2030⟩,⟨(R u63 Z2815 63),Z6855,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R (R Z7566 u88 88) u118 118),(R u65 Z452 65)⟩,⟨Z1291,Z5402,Z1291,Z1291⟩,⟨(R u108 Z2164 108),Z6280,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3037 63),(R Z6971 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,Z4782,Z7729,Z690⟩,⟨Z1490,(R (R Z5604 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u38 Z2353 38),(R Z6563 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3226,(R Z7087 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R Z7230 u82 82),(R u65 Z34 65)⟩,⟨Z953,(R (R Z5127 u32 32) u96 96),Z953,Z953⟩,⟨Z1897,Z5960,Z1897,Z1897⟩,⟨(R u49 Z2548 49),(R Z6763 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z268,Z3719,(R Z7472 u118 118),Z268⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5296,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u38 Z2046 38),Z6106,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2883,(R Z6888 u70 70),Z2883,Z2883⟩⟩,⟨⟨Z503,Z4254,Z7604,Z503⟩,⟨Z1307,(R (R Z5459 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2182,(R Z6363 u88 88),Z2182,Z2182⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6992 u70 70),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z719 u70 70),Z4809,(R Z7757 u118 118),(R Z719 u70 70)⟩,⟨Z1517,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1517,Z1517⟩,⟨Z2375,Z6615,Z2375,Z2375⟩,⟨(R u127 Z3253 127),Z7111,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3557,(R Z7256 u82 82),Z88⟩,⟨Z982,Z5180,Z982,Z982⟩,⟨(R u38 Z1933 38),(R Z6023 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2636 113),(R Z6798 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z353,Z3764,(R Z7513 u88 88),Z353⟩,⟨(R Z1180 u88 88),(R (R Z5330 u90 90) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,Z6166,Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4472 u32 32) u96 96),Z7644,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1387,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1387,Z1387⟩,⟨(R u108 Z2274 108),Z6414,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3125 63),(R Z7015 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4853 u32 32) u96 96),Z7814,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5734 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6694 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z7136,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z148,Z3595,(R Z7308 u88 88),Z148⟩,⟨Z1057,Z5205,Z1057,Z1057⟩,⟨Z2002,(R (R Z6048 u70 70) u88 88),Z2002,Z2002⟩,⟨(R u49 Z2707 49),Z6825,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3854,(R (R Z7537 u88 88) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨Z1248,(R (R Z5367 u32 32) u96 96),Z1248,Z1248⟩,⟨Z2136,(R Z6212 u82 82),Z2136,Z2136⟩,⟨Z3002,(R (R Z6944 u70 70) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z621 15),Z4753,(R Z7683 u118 118),(R u15 Z621 15)⟩,⟨(R u76 Z1430 76),(R Z5567 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2330,Z6492,Z2330,Z2330⟩,⟨Z3195,(R Z7043 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z786 79),Z4887,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1736,(R (R Z5751 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u108 Z2493 108),(R Z6725 u70 70),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3352,(R Z7178 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R (R Z7214 u82 82) u88 88),(R u65 Z21 65)⟩,⟨Z927,(R Z5074 u90 90),Z927,Z927⟩,⟨Z1819,Z5856,Z1819,Z1819⟩,⟨(R u113 Z2531 113),(R Z6749 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,(R Z7397 u118 118),(R u65 Z237 65)⟩,⟨Z1087,(R (R Z5261 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u38 Z2034 38),(R Z6079 u70 70),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2837 127),Z6863,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z479,Z3884,Z7571,Z479⟩,⟨Z1295,Z5412,Z1295,Z1295⟩,⟨Z2168,Z6292,Z2168,Z2168⟩,⟨(R u127 Z3051 127),(R Z6975 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z694,(R (R Z4788 u32 32) u96 96),Z7737,Z694⟩,⟨Z1494,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1494,Z1494⟩,⟨(R u38 Z2357 38),Z6568,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3232 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z7237 u82 82),(R u1 Z38 1)⟩,⟨Z965,(R (R Z5142 u32 32) u96 96),Z965,Z965⟩,⟨(R Z1919 u102 102),(R Z5974 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6775,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u15 Z317 15),Z3733,(R Z7491 u88 88),(R u15 Z317 15)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6892 u70 70),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4271 u32 32) u96 96),(R Z7616 u118 118),(R u15 Z531 15)⟩,⟨Z1343,(R (R Z5463 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2212 u44 44),(R Z6378 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6997 u70 70),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4818 u90 90),(R Z7768 u118 118),(R u15 Z726 15)⟩,⟨(R Z1526 u32 32),(R (R (R Z5714 u32 32) u96 96) u100 100),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2381,(R Z6624 u118 118),Z2381,Z2381⟩,⟨(R u127 Z3257 127),Z7117,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z113,Z3566,(R Z7264 u82 82),Z113⟩,⟨(R u116 Z1005 116),Z5189,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1937 38),Z6028,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 Z2684 116),(R (R Z6804 u88 88) u118 118),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z372,Z3813,(R (R Z7520 u88 88) u118 118),Z372⟩,⟨Z1186,(R Z5335 u90 90),Z1186,Z1186⟩,⟨Z2108,(R Z6184 u82 82),Z2108,Z2108⟩,⟨Z2977,(R (R Z6911 u70 70) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4524 u32 32) u96 96),(R Z7650 u118 118),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1392,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1392,Z1392⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6446,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3151 127),(R Z7021 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4857 u32 32) u96 96),Z7829,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5738 u32 32) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6700,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7150 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3620,(R (R Z7318 u88 88) u118 118),(R Z163 u12 12)⟩,⟨Z1069,(R (R Z5211 u32 32) u96 96),Z1069,Z1069⟩,⟨Z2009,(R Z6054 u70 70),Z2009,Z2009⟩,⟨(R u113 Z2743 113),Z6830,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z7542 u88 88),(R u1 Z414 1)⟩,⟨Z1260,(R (R Z5371 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2144,(R (R Z6226 u82 82) u118 118),Z2144,Z2144⟩,⟨Z3012,(R (R Z6949 u70 70) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z646 79),Z4764,Z7689,(R u79 Z646 79)⟩,⟨Z1452,(R Z5573 u90 90),Z1452,Z1452⟩,⟨Z2340,Z6532,Z2340,Z2340⟩,⟨Z3201,(R Z7049 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z793 79),Z4891,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1762 u100 100),(R Z5770 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u108 Z2498 108),(R Z6731 u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3392,(R Z7187 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z7218 u82 82),(R u65 Z25 65)⟩,⟨Z938,Z5084,Z938,Z938⟩,⟨(R (R Z1839 u44 44) u52 52),Z5863,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u113 Z2535 113),(R Z6753 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z250,Z3703,(R Z7410 u88 88),Z250⟩,⟨Z1091,(R (R Z5265 u32 32) u96 96),Z1091,Z1091⟩,⟨Z2038,(R Z6088 u70 70),Z2038,Z2038⟩,⟨(R u127 Z2847 127),Z6870,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z484,Z3986,Z7589,Z484⟩,⟨Z1299,(R Z5424 u90 90),Z1299,Z1299⟩,⟨(R u108 Z2174 108),Z6311,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3062 127),(R Z6981 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z703,Z4794,Z7744,Z703⟩,⟨Z1499,(R (R Z5658 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2361,(R Z6594 u118 118),Z2361,Z2361⟩,⟨(R u63 Z3238 63),Z7097,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R (R Z7246 u82 82) u118 118),(R u1 Z42 1)⟩,⟨Z970,(R (R Z5146 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z1925 38),Z5986,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6786,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3741,(R Z7501 u88 88),(R u79 Z334 79)⟩,⟨Z1155,Z5309,Z1155,Z1155⟩,⟨Z2076,Z6132,Z2076,Z2076⟩,⟨(R u49 Z2932 49),(R Z6897 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4328 u32 32) u96 96),(R Z7628 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1366,Z5486,Z1366,Z1366⟩,⟨(R u108 Z2219 108),(R Z6398 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u116 (R u108 Z3111 108) 116),(R Z7003 u70 70),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4825 u90 90),(R Z7792 u118 118),(R u15 Z732 15)⟩,⟨Z1546,(R (R Z5726 u32 32) u96 96),Z1546,Z1546⟩,⟨Z2390,(R Z6647 u118 118),Z2390,Z2390⟩,⟨(R u127 Z3261 127),(R Z7126 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R (R Z7276 u82 82) u118 118),(R u65 Z118 65)⟩,⟨Z1023,Z5196,Z1023,Z1023⟩,⟨(R u38 Z1941 38),(R (R Z6034 u70 70) u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6811,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z377,Z3829,(R Z7524 u88 88),Z377⟩,⟨Z1194,(R (R Z5341 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2121,(R Z6194 u82 82),Z2121,Z2121⟩,⟨Z2987,(R (R Z6918 u70 70) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4536 u32 32) u96 96),Z7659,(R u76 Z608 76)⟩,⟨Z1398,(R (R Z5543 u90 90) u100 100),Z1398,Z1398⟩,⟨Z2295,Z6455,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4864 u100 100),(R Z7842 u118 118),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5742 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R Z6713 u70 70),Z2454,Z2454⟩,⟨Z3318,Z7159,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3639,Z7334,(R u76 Z172 76)⟩,⟨Z1074,(R (R Z5225 u90 90) u100 100),Z1074,Z1074⟩,⟨Z2016,(R Z6059 u70 70),Z2016,Z2016⟩,⟨(R u38 Z2756 38),Z6841,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R Z7548 u88 88),(R u65 Z434 65)⟩,⟨Z1280,(R Z5378 u100 100),Z1280,Z1280⟩,⟨Z2154,(R Z6232 u82 82),Z2154,Z2154⟩,⟨(R Z3016 u90 90),(R (R Z6953 u70 70) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4771,(R Z7695 u118 118),(R u79 Z657 79)⟩,⟨Z1470,(R Z5583 u90 90),Z1470,Z1470⟩,⟨Z2344,Z6539,Z2344,Z2344⟩,⟨Z3210,Z7058,Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4897,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1772,(R Z5783 u100 100),Z1772,Z1772⟩,⟨(R u49 Z2510 49),Z6735,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R Z7195 u82 82),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R (R Z7205 u82 82) u88 88),(R u1 Z4 1)⟩,⟨Z885,Z5057,Z885,Z885⟩,⟨Z1791,Z5843,Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z6740,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3652,(R Z7360 u118 118),(R Z190 u100 100)⟩,⟨Z1079,(R Z5231 u90 90),Z1079,Z1079⟩,⟨Z2027,(R Z6067 u70 70),Z2027,Z2027⟩,⟨Z2775,Z6848,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R Z7556 u88 88),(R u65 Z447 65)⟩,⟨Z1287,Z5393,Z1287,Z1287⟩,⟨(R Z2159 u44 44),Z6256,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6964 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z671,Z4779,Z7717,Z671⟩,⟨Z1481,(R (R Z5601 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u38 Z2350 38),Z6555,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3222,(R Z7084 u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R Z7227 u82 82),(R u65 Z30 65)⟩,⟨Z949,(R Z5111 u90 90),Z949,Z949⟩,⟨(R u38 Z1873 38),(R Z5956 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2541,(R Z6758 u82 82),Z2541,Z2541⟩⟩,⟨⟨(R u38 Z262 38),Z3715,Z7449,(R u38 Z262 38)⟩,⟨Z1096,Z5289,Z1096,Z1096⟩,⟨(R u38 Z2043 38),(R Z6099 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2859,(R Z6883 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4148 u32 32) u96 96),Z7596,(R u76 Z496 76)⟩,⟨Z1304,(R (R Z5456 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2179,(R Z6350 u88 88),Z2179,Z2179⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6988 u70 70),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z713,(R (R Z4802 u32 32) u96 96),(R Z7752 u118 118),Z713⟩,⟨Z1508,Z5698,Z1508,Z1508⟩,⟨(R u38 Z2366 38),Z6600,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3250 127),Z7106,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R Z7251 u82 82),(R u65 Z65 65)⟩,⟨Z976,Z5174,Z976,Z976⟩,⟨(R u38 Z1930 38),Z6014,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2633 113),(R Z6795 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R (R Z7510 u88 88) u118 118),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),Z5320,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2081 u100 100),Z6156,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2952 113),(R (R Z6904 u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4426 u32 32) u96 96),(R Z7641 u118 118),(R u79 Z557 79)⟩,⟨Z1376,(R Z5525 u90 90),Z1376,Z1376⟩,⟨(R u108 Z2269 108),Z6410,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3116 108),(R Z7010 u70 70),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4849 u32 32) u96 96) u100 100),Z7804,(R u79 Z742 79)⟩,⟨(R Z1551 u90 90),(R (R Z5731 u32 32) u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2398 u102 102),(R Z6668 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),Z7131,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z7289 u82 82),(R u65 Z130 65)⟩,⟨Z1051,Z5202,Z1051,Z1051⟩,⟨Z1978,(R Z6043 u70 70),Z1978,Z1978⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6821,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3847,(R Z7532 u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1208 u32 32),(R (R (R Z5363 u32 32) u96 96) u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2133,(R Z6203 u82 82),Z2133,Z2133⟩,⟨Z2992,(R (R Z6932 u70 70) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z618,(R (R Z4550 u32 32) u96 96),Z7674,Z618⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R Z5550 u90 90) u100 100),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2327,(R Z6487 u118 118),Z2327,Z2327⟩,⟨Z3175,(R Z7040 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z762 15),Z4881,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,(R (R Z5748 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2479 u44 44),(R Z6721 u70 70),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3341,(R (R Z7174 u82 82) u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R (R Z7209 u82 82) u88 88),(R u1 Z18 1)⟩,⟨Z889,Z5068,Z889,Z889⟩,⟨(R Z1814 u100 100),Z5851,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2528 113),(R Z6746 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,Z7379,(R u1 Z213 1)⟩,⟨Z1083,(R (R Z5247 u32 32) u96 96),Z1083,Z1083⟩,⟨(R u38 Z2031 38),(R Z6072 u70 70),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z2824 63),Z6859,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z455,Z3881,Z7567,Z455⟩,⟨Z1292,Z5403,Z1292,Z1292⟩,⟨(R u108 Z2165 108),(R Z6286 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3045 127),(R Z6972 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z691,Z4783,(R Z7732 u118 118),Z691⟩,⟨Z1491,(R (R Z5605 u32 32) u96 96),Z1491,Z1491⟩,⟨Z2354,(R Z6564 u118 118),Z2354,Z2354⟩,⟨(R Z3227 u118 118),(R Z7088 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z7231 u82 82),Z35⟩,⟨Z960,(R (R (R Z5138 u32 32) u96 96) u100 100),Z960,Z960⟩,⟨Z1911,(R Z5962 u82 82),Z1911,Z1911⟩,⟨(R u49 Z2549 49),(R Z6765 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z300,Z3721,(R Z7488 u118 118),Z300⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z5297,(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2047,(R Z6114 u88 88),Z2047,Z2047⟩,⟨(R Z2884 u52 52),(R Z6889 u70 70),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z510 u90 90),Z4262,Z7608,(R Z510 u90 90)⟩,⟨Z1308,(R (R Z5460 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2187,(R Z6366 u88 88),Z2187,Z2187⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6993 u70 70),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R Z721 u70 70),Z4811,Z7758,(R Z721 u70 70)⟩,⟨Z1518,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1518,Z1518⟩,⟨Z2377,Z6616,Z2377,Z2377⟩,⟨(R u127 Z3254 127),Z7112,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R Z7258 u82 82),(R u1 Z91 1)⟩,⟨Z984,Z5182,Z984,Z984⟩,⟨(R u38 Z1934 38),(R Z6024 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u116 Z2678 116),(R Z6799 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z365,Z3765,(R Z7514 u88 88),Z365⟩,⟨Z1181,(R Z5332 u90 90),Z1181,Z1181⟩,⟨Z2104,Z6168,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R (R Z4514 u32 32) u96 96) u100 100),Z7645,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1388,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1388,Z1388⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6428,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3127 63),(R Z7016 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4854 u32 32) u96 96),(R Z7817 u118 118),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5735 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7143 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z151,Z3596,(R Z7310 u88 88),Z151⟩,⟨Z1058,Z5206,Z1058,Z1058⟩,⟨Z2004,(R Z6050 u70 70),Z2004,Z2004⟩,⟨(R u49 Z2719 49),(R Z6827 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3858,(R Z7538 u88 88),(R Z404 u88 88)⟩,⟨Z1256,(R (R Z5368 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2141,(R Z6218 u82 82),Z2141,Z2141⟩,⟨Z3003,(R Z6945 u70 70),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z622 15),(R Z4754 u90 90),Z7684,(R u15 Z622 15)⟩,⟨(R u76 Z1440 76),(R Z5568 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2331,Z6495,Z2331,Z2331⟩,⟨Z3196,(R Z7044 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z788 79),Z4888,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5752 u32 32) u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2494,(R Z6727 u70 70),Z2494,Z2494⟩,⟨Z3357,(R Z7181 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7215 u82 82),(R u65 Z22 65)⟩,⟨Z934,(R (R Z5077 u32 32) u96 96),Z934,Z934⟩,⟨Z1822,Z5857,Z1822,Z1822⟩,⟨(R u113 Z2532 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,(R Z7400 u88 88),(R u65 Z238 65)⟩,⟨Z1088,(R (R Z5262 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2035,(R Z6080 u70 70),Z2035,Z2035⟩,⟨(R u127 Z2840 127),Z6865,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z481 u12 12),Z3885,Z7577,(R Z481 u12 12)⟩,⟨Z1296,Z5414,Z1296,Z1296⟩,⟨Z2169,(R Z6294 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3056 127),(R Z6976 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z695,(R Z4789 u100 100),Z7740,Z695⟩,⟨Z1495,(R (R Z5655 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z7094 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R Z7238 u82 82),(R u1 Z39 1)⟩,⟨Z966,(R (R Z5143 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1920 u102 102),Z5978,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6777 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3735,(R Z7494 u88 88),(R u15 Z320 15)⟩,⟨Z1130,Z5306,Z1130,Z1130⟩,⟨Z2064,Z6124,Z2064,Z2064⟩,⟨Z2912,(R Z6893 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4272 u32 32) u96 96),Z7617,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1355,(R Z5465 u100 100),Z1355,Z1355⟩,⟨(R Z2214 u44 44),(R Z6388 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u116 Z3106 116),(R (R Z6999 u70 70) u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4819 u90 90),(R Z7780 u118 118),(R u15 Z727 15)⟩,⟨Z1534,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1534,Z1534⟩,⟨Z2384,Z6627,Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7118,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R Z7268 u82 82),(R u65 Z115 65)⟩,⟨(R u116 Z1006 116),Z5193,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z1938 38),(R Z6030 u70 70),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u116 Z2686 116),(R Z6805 u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z373,Z3823,(R Z7521 u88 88),Z373⟩,⟨Z1188,(R Z5336 u90 90),Z1188,Z1188⟩,⟨Z2109,(R Z6186 u82 82),Z2109,Z2109⟩,⟨Z2978,(R (R Z6913 u70 70) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4528 u32 32) u96 96),Z7651,(R u76 Z605 76)⟩,⟨Z1393,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1393,Z1393⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6448,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3152 127),(R Z7023 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4858 u32 32) u96 96),(R Z7832 u118 118),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5739 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6710 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z7154,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z164,Z3632,(R Z7319 u88 88),Z164⟩,⟨Z1070,(R Z5222 u90 90),Z1070,Z1070⟩,⟨Z2010,(R Z6055 u70 70),Z2010,Z2010⟩,⟨(R u113 Z2744 113),Z6832,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,(R (R Z7544 u88 88) u118 118),(R u1 Z415 1)⟩,⟨Z1273,(R (R Z5372 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2145,(R (R Z6227 u82 82) u118 118),Z2145,Z2145⟩,⟨(R Z3013 u90 90),(R (R Z6950 u70 70) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,Z7690,(R u79 Z647 79)⟩,⟨Z1466,(R Z5577 u90 90),Z1466,Z1466⟩,⟨Z2341,Z6535,Z2341,Z2341⟩,⟨Z3202,(R (R Z7051 u82 82) u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4892,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z5772 u100 100),Z1765,Z1765⟩,⟨(R u108 Z2499 108),Z6732,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3393,(R (R Z7188 u82 82) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7220 u82 82),(R u65 Z26 65)⟩,⟨Z939,Z5087,Z939,Z939⟩,⟨(R Z1840 u44 44),Z5865,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2536 113),(R Z6754 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z255,Z3704,Z7413,Z255⟩,⟨Z1092,(R (R Z5266 u32 32) u96 96),Z1092,Z1092⟩,⟨Z2039,(R (R Z6094 u70 70) u118 118),Z2039,Z2039⟩,⟨(R u127 Z2849 127),(R Z6872 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4006 u32 32) u96 96),Z7590,(R Z485 u12 12)⟩,⟨Z1300,(R Z5427 u90 90),Z1300,Z1300⟩,⟨(R u108 Z2175 108),Z6334,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3063 127),(R Z6982 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,Z4795,(R Z7746 u118 118),Z704⟩,⟨Z1500,(R (R Z5659 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u38 Z2362 38),(R Z6595 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3241 63),Z7098,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R Z7247 u82 82),(R u1 Z43 1)⟩,⟨Z971,(R (R Z5147 u32 32) u96 96),Z971,Z971⟩,⟨(R u38 Z1926 38),Z5990,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6789,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,(R Z7502 u88 88),(R u79 Z335 79)⟩,⟨Z1167,Z5310,Z1167,Z1167⟩,⟨(R (R Z2077 u100 100) u102 102),Z6136,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4377 u32 32) u90 90) u96 96),Z7629,(R u79 Z550 79)⟩,⟨Z1367,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1367,Z1367⟩,⟨(R u108 Z2223 108),(R Z6399 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u116 Z3112 116),(R Z7005 u70 70),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4827 u32 32) u96 96),Z7793,(R u15 Z734 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5727 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2393,Z6651,Z2393,Z2393⟩,⟨(R u127 Z3263 127),Z7127,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7277 u82 82),(R u65 Z126 65)⟩,⟨Z1025,(R (R Z5197 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u38 Z1942 38),(R (R Z6035 u70 70) u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u116 Z2695 116),Z6814,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z378,Z3830,(R Z7525 u88 88),Z378⟩,⟨Z1195,Z5345,Z1195,Z1195⟩,⟨Z2125,(R Z6195 u82 82),Z2125,Z2125⟩,⟨Z2988,(R Z6922 u70 70),Z2988,Z2988⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4538 u32 32) u96 96),(R Z7665 u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1403,(R (R Z5544 u90 90) u100 100),Z1403,Z1403⟩,⟨Z2300,Z6456,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7033 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4865 u100 100),(R Z7851 u118 118),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5743 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2475 u44 44),(R (R Z6714 u70 70) u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3323,Z7162,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3641,Z7336,(R u76 Z175 76)⟩,⟨Z1075,(R Z5227 u90 90),Z1075,Z1075⟩,⟨Z2019,(R Z6062 u70 70),Z2019,Z2019⟩,⟨(R u38 Z2767 38),Z6842,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R (R Z7550 u88 88) u118 118),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),(R Z5379 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,Z6242,Z2155,Z2155⟩,⟨(R Z3017 u90 90),(R (R Z6955 u70 70) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4772,Z7696,(R u79 Z658 79)⟩,⟨Z1471,(R Z5585 u90 90),Z1471,Z1471⟩,⟨Z2345,Z6540,Z2345,Z2345⟩,⟨Z3213,Z7062,Z3213,Z3213⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4898,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1773,(R Z5785 u100 100),Z1773,Z1773⟩,⟨(R u49 Z2511 49),Z6736,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R (R Z7200 u82 82) u118 118),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R (R Z7206 u82 82) u88 88),(R u1 Z5 1)⟩,⟨Z886,(R Z5059 u90 90),Z886,Z886⟩,⟨Z1809,Z5844,Z1809,Z1809⟩,⟨(R u113 Z2525 113),Z6741,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z194,Z3654,Z7361,Z194⟩,⟨Z1080,(R Z5232 u90 90),Z1080,Z1080⟩,⟨Z2028,(R Z6068 u70 70),Z2028,Z2028⟩,⟨Z2806,Z6852,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R (R Z7562 u88 88) u118 118),(R u65 Z449 65)⟩,⟨Z1289,Z5399,Z1289,Z1289⟩,⟨(R Z2162 u44 44),Z6270,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6967 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z688,Z4780,Z7722,Z688⟩,⟨Z1482,(R (R Z5602 u32 32) u96 96),Z1482,Z1482⟩,⟨Z2351,Z6556,Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R Z7085 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7228 u82 82),(R u65 Z31 65)⟩,⟨Z950,(R Z5114 u90 90),Z950,Z950⟩,⟨(R u38 Z1874 38),Z5957,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2546 49),(R Z6760 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3716,(R Z7451 u118 118),(R u38 Z263 38)⟩,⟨Z1102,Z5294,Z1102,Z1102⟩,⟨(R u38 Z2044 38),(R Z6100 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2875,(R (R Z6884 u70 70) u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4212 u32 32) u96 96),Z7601,(R u76 Z498 76)⟩,⟨Z1305,(R (R Z5457 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2180,(R Z6354 u88 88),Z2180,Z2180⟩,⟨(R Z3094 u44 44),(R (R Z6990 u70 70) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z716,(R Z4803 u100 100),Z7753,Z716⟩,⟨Z1509,Z5699,Z1509,Z1509⟩,⟨Z2367,Z6607,Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z7107,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R Z7253 u82 82),(R u65 Z70 65)⟩,⟨Z978,Z5178,Z978,Z978⟩,⟨(R u38 Z1931 38),Z6016,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2634 113),(R Z6796 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R Z7511 u88 88),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R Z5328 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6163 u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2953 113),(R (R Z6905 u70 70) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4428 u32 32) u96 96),Z7642,(R u76 Z593 76)⟩,⟨Z1381,(R Z5528 u90 90),Z1381,Z1381⟩,⟨(R u108 Z2271 108),Z6411,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7012 u70 70),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4851 u32 32) u96 96),(R Z7806 u118 118),(R u79 Z743 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5732 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2399 u102 102),Z6671,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3269 63),Z7133,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z139,Z3591,(R (R Z7292 u82 82) u118 118),Z139⟩,⟨Z1052,Z5203,Z1052,Z1052⟩,⟨Z1998,(R Z6044 u70 70),Z1998,Z1998⟩,⟨Z2700,Z6822,Z2700,Z2700⟩⟩,⟨⟨(R Z401 u70 70),Z3848,(R Z7533 u88 88),(R Z401 u70 70)⟩,⟨Z1235,(R (R Z5365 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2134,(R Z6204 u82 82),Z2134,Z2134⟩,⟨Z2994,(R Z6936 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4552 u32 32) u96 96),(R Z7676 u118 118),(R u15 Z619 15)⟩,⟨(R u76 Z1428 76),(R Z5562 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2328,(R Z6488 u118 118),Z2328,Z2328⟩,⟨Z3177,(R Z7041 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z767 15),Z4884,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1723 38),(R (R Z5749 u32 32) u96 96),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u108 Z2491 108),(R Z6723 u70 70),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3342,(R Z7175 u82 82),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R (R Z7211 u82 82) u88 88),(R u65 Z19 65)⟩,⟨Z917,Z5069,Z917,Z917⟩,⟨(R Z1815 u100 100),Z5853,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2529 113),Z6747,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R Z7381 u118 118),(R u65 Z232 65)⟩,⟨Z1085,(R (R (R Z5258 u32 32) u96 96) u100 100),Z1085,Z1085⟩,⟨(R u38 Z2032 38),(R Z6075 u70 70),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z2826 63),(R Z6861 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z3882,Z7568,Z459⟩,⟨Z1293,Z5408,Z1293,Z1293⟩,⟨(R u108 Z2166 108),(R Z6288 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3049 127),(R Z6973 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z692,(R Z4785 u90 90),Z7734,Z692⟩,⟨Z1492,(R (R Z5606 u32 32) u96 96),Z1492,Z1492⟩,⟨Z2355,Z6566,Z2355,Z2355⟩,⟨(R Z3228 u118 118),(R Z7089 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3509,(R Z7234 u82 82),(R u1 Z36 1)⟩,⟨Z961,(R (R Z5140 u32 32) u96 96),Z961,Z961⟩,⟨Z1912,(R Z5964 u82 82),Z1912,Z1912⟩,⟨(R u49 Z2550 49),Z6767,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3722,(R Z7489 u88 88),(R u15 Z308 15)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5300,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2048,(R Z6116 u88 88),Z2048,Z2048⟩,⟨(R u116 Z2891 116),(R Z6890 u70 70),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z512,(R (R Z4269 u32 32) u96 96),(R Z7610 u118 118),Z512⟩,⟨Z1311,(R (R Z5461 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2189,(R Z6368 u88 88),Z2189,Z2189⟩,⟨(R u116 Z3099 116),(R Z6994 u70 70),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z722 u70 70),(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z7764 u118 118),(R Z722 u70 70)⟩,⟨Z1519,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1519,Z1519⟩,⟨Z2378,(R Z6622 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3255 127),Z7114,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R Z7259 u82 82),(R u1 Z92 1)⟩,⟨Z987,Z5183,Z987,Z987⟩,⟨(R u38 Z1935 38),Z6026,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u116 Z2680 116),(R Z6800 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z366,Z3773,(R Z7515 u88 88),Z366⟩,⟨Z1183,(R Z5333 u90 90),Z1183,Z1183⟩,⟨Z2105,(R Z6170 u82 82),Z2105,Z2105⟩,⟨Z2961,(R (R Z6909 u70 70) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z4516 u32 32) u96 96) u100 100),Z7646,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1389,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6436,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3128 63),(R Z7018 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4855 u32 32) u96 96),(R Z7821 u118 118),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5736 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6696 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),Z7144,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z160,Z3602,(R Z7313 u88 88),Z160⟩,⟨Z1063,Z5207,Z1063,Z1063⟩,⟨Z2006,(R Z6051 u70 70),Z2006,Z2006⟩,⟨(R u113 Z2738 113),Z6828,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3859,(R Z7539 u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1257,(R (R Z5369 u32 32) u96 96),Z1257,Z1257⟩,⟨Z2142,(R Z6219 u82 82),Z2142,Z2142⟩,⟨Z3005,(R (R Z6947 u70 70) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4757 u32 32) u96 96),(R Z7687 u118 118),(R u15 Z634 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5569 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2338,Z6518,Z2338,Z2338⟩,⟨Z3197,(R Z7046 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4889,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5764 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2495,(R (R Z6729 u70 70) u118 118),Z2495,Z2495⟩,⟨Z3359,(R Z7184 u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R Z7216 u82 82),(R u65 Z23 65)⟩,⟨Z935,(R Z5078 u100 100),Z935,Z935⟩,⟨Z1825,Z5858,Z1825,Z1825⟩,⟨(R u113 Z2533 113),(R Z6751 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R Z7407 u88 88),(R u65 Z239 65)⟩,⟨Z1089,(R (R Z5263 u32 32) u96 96),Z1089,Z1089⟩,⟨Z2036,(R Z6086 u70 70),Z2036,Z2036⟩,⟨(R u127 Z2841 127),(R Z6867 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z482 u12 12),Z3886,Z7587,(R Z482 u12 12)⟩,⟨Z1297,Z5417,Z1297,Z1297⟩,⟨Z2172,Z6302,Z2172,Z2172⟩,⟨(R u127 Z3057 127),(R Z6978 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z696,Z4791,Z7741,Z696⟩,⟨Z1496,(R (R Z5656 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u38 Z2359 38),Z6586,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3234 63),Z7095,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R Z7241 u82 82),(R u1 Z40 1)⟩,⟨Z967,(R (R Z5144 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1922 u102 102),Z5982,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2575 113),Z6778,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3737,(R Z7497 u88 88),(R u79 Z328 79)⟩,⟨Z1133,Z5307,Z1133,Z1133⟩,⟨Z2065,Z6128,Z2065,Z2065⟩,⟨(R u49 Z2920 49),(R Z6894 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4302,Z7619,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1363,(R Z5469 u100 100),Z1363,Z1363⟩,⟨(R u108 Z2217 108),(R (R Z6394 u88 88) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u116 Z3108 116),(R Z7000 u70 70),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4822 u90 90),Z7781,(R u15 Z728 15)⟩,⟨Z1535,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1535,Z1535⟩,⟨Z2386,Z6639,Z2386,Z2386⟩,⟨(R u127 Z3259 127),Z7121,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R (R Z7270 u82 82) u118 118),(R u65 Z116 65)⟩,⟨(R u116 Z1016 116),(R Z5194 u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z1939 38),(R Z6031 u70 70),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u116 Z2688 116),Z6806,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z375,Z3827,(R Z7522 u88 88),Z375⟩,⟨Z1189,(R Z5337 u90 90),Z1189,Z1189⟩,⟨Z2110,(R Z6188 u82 82),Z2110,Z2110⟩,⟨Z2981,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4530 u32 32) u96 96),Z7653,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1394,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1394,Z1394⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6452,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3153 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4860 u100 100),(R Z7838 u118 118),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5740 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6711 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u96 96),(R Z7156 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3633,Z7322,(R Z165 u12 12)⟩,⟨Z1071,(R Z5223 u90 90),Z1071,Z1071⟩,⟨Z2013,(R Z6056 u70 70),Z2013,Z2013⟩,⟨(R u113 Z2745 113),Z6838,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3863,(R Z7545 u88 88),(R u1 Z424 1)⟩,⟨Z1274,(R Z5374 u100 100),Z1274,Z1274⟩,⟨Z2146,(R (R Z6228 u82 82) u118 118),Z2146,Z2146⟩,⟨(R Z3014 u90 90),(R (R Z6951 u70 70) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4768,Z7691,(R u79 Z648 79)⟩,⟨Z1468,(R Z5580 u90 90),Z1468,Z1468⟩,⟨Z2342,Z6536,Z2342,Z2342⟩,⟨Z3203,(R Z7052 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4893,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,(R Z5773 u100 100),Z1770,Z1770⟩,⟨Z2504,Z6733,Z2504,Z2504⟩,⟨Z3395,(R Z7191 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7223 u82 82),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5091 u32 32) u96 96),Z940,Z940⟩,⟨(R (R Z1843 u44 44) u52 52),Z5872,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u113 Z2537 113),(R Z6755 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3706,(R Z7442 u118 118),(R u38 Z256 38)⟩,⟨Z1093,(R (R Z5267 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2040,(R (R Z6095 u70 70) u118 118),Z2040,Z2040⟩,⟨(R u127 Z2850 127),Z6873,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4008 u32 32) u96 96),Z7591,(R u76 Z486 76)⟩,⟨Z1301,(R (R Z5432 u32 32) u96 96),Z1301,Z1301⟩,⟨(R u108 Z2176 108),Z6336,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3068,(R Z6984 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z707,Z4796,Z7747,Z707⟩,⟨Z1505,(R (R Z5660 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u38 Z2363 38),(R Z6596 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3247 63),Z7100,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R Z7248 u82 82),(R u1 Z44 1)⟩,⟨Z972,(R Z5150 u100 100),Z972,Z972⟩,⟨(R u38 Z1927 38),Z5991,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6791 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R Z7503 u88 88),(R u79 Z340 79)⟩,⟨Z1168,Z5312,Z1168,Z1168⟩,⟨(R (R Z2078 u100 100) u102 102),Z6139,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),(R Z6900 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7632 u118 118),(R u79 Z551 79)⟩,⟨Z1369,(R Z5514 u90 90),Z1369,Z1369⟩,⟨(R u108 Z2224 108),(R Z6400 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3113 108),(R (R Z7007 u70 70) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4834,(R Z7796 u118 118),(R u15 Z735 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5728 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2395 u102 102),Z6659,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3264,Z7128,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R Z7279 u82 82),(R u65 Z127 65)⟩,⟨Z1037,(R Z5198 u100 100),Z1037,Z1037⟩,⟨(R u38 Z1943 38),(R (R Z6036 u70 70) u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6816 u118 118),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z379,Z3831,(R Z7527 u88 88),Z379⟩,⟨Z1198,(R (R Z5352 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2128,(R Z6196 u82 82),Z2128,Z2128⟩,⟨Z2989,(R Z6925 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4540 u32 32) u96 96),Z7666,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1409,(R (R Z5546 u90 90) u100 100),Z1409,Z1409⟩,⟨Z2318,Z6458,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4866 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5745 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u44 44),(R (R Z6717 u70 70) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3324,(R Z7168 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3642,(R Z7341 u118 118),(R u76 Z178 76)⟩,⟨Z1076,(R Z5228 u90 90),Z1076,Z1076⟩,⟨Z2022,(R Z6063 u70 70),Z2022,Z2022⟩,⟨Z2768,Z6844,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7551 u88 88),(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),(R Z5380 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2156,Z6246,Z2156,Z2156⟩,⟨Z3018,(R (R (R Z6957 u70 70) u88 88) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4773 u32 32) u96 96),Z7698,(R u79 Z659 79)⟩,⟨Z1478,(R (R Z5587 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2347,Z6543,Z2347,Z2347⟩,⟨Z3215,Z7067,Z3215,Z3215⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4900,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1785,(R Z5788 u100 100),Z1785,Z1785⟩,⟨(R u49 Z2514 49),Z6737,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3413,(R (R Z7202 u82 82) u88 88),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R (R Z7207 u82 82) u88 88),(R u1 Z9 1)⟩,⟨Z887,(R (R Z5062 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1812 u100 100),Z5849,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2526 113),Z6742,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3656,Z7363,(R u1 Z200 1)⟩,⟨Z1081,(R Z5234 u90 90),Z1081,Z1081⟩,⟨Z2029,(R Z6070 u70 70),Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R Z6854 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R Z7563 u88 88),(R u65 Z450 65)⟩,⟨Z1290,Z5401,Z1290,Z1290⟩,⟨(R u108 Z2163 108),Z6272,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3035 63),(R Z6970 u70 70),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z689,Z4781,(R Z7728 u118 118),Z689⟩,⟨Z1483,(R (R Z5603 u32 32) u96 96),Z1483,Z1483⟩,⟨Z2352,(R Z6562 u118 118),Z2352,Z2352⟩,⟨(R Z3225 u118 118),(R Z7086 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R Z7229 u82 82),(R u65 Z32 65)⟩,⟨Z951,(R (R Z5116 u32 32) u96 96),Z951,Z951⟩,⟨(R u38 Z1875 38),Z5959,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2547 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3718,Z7454,(R u38 Z267 38)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5295,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u38 Z2045 38),(R Z6104 u82 82),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2880 u52 52),(R (R Z6887 u70 70) u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u76 Z500 76),Z4242,(R Z7603 u118 118),(R u76 Z500 76)⟩,⟨Z1306,(R (R Z5458 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2181,(R Z6362 u88 88),Z2181,Z2181⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6991 u70 70),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z718 u70 70),Z4807,Z7755,(R Z718 u70 70)⟩,⟨Z1510,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1510,Z1510⟩,⟨(R u38 Z2368 38),Z6614,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3252 127),Z7108,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3553,(R (R Z7255 u82 82) u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z981,Z5179,Z981,Z981⟩,⟨(R u38 Z1932 38),(R Z6022 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2635 113),(R Z6797 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z349,Z3763,(R Z7512 u88 88),Z349⟩,⟨(R Z1179 u88 88),(R (R (R Z5329 u32 32) u90 90) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,(R Z6164 u118 118),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R Z6906 u70 70) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4470 u32 32) u96 96),Z7643,(R u76 Z594 76)⟩,⟨Z1382,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1382,Z1382⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6412,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3124,(R (R Z7014 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4852 u32 32) u96 96),(R Z7813 u118 118),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5733 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2400 u102 102),Z6672,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3270 63),(R Z7135 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z141,Z3593,(R Z7307 u88 88),Z141⟩,⟨Z1053,Z5204,Z1053,Z1053⟩,⟨Z2001,(R (R Z6046 u70 70) u88 88),Z2001,Z2001⟩,⟨(R u49 Z2706 49),Z6823,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3849,(R Z7535 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1236,(R (R Z5366 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2135,(R Z6208 u82 82),Z2135,Z2135⟩,⟨Z2997,(R Z6939 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z620 15),Z4751,Z7677,(R u15 Z620 15)⟩,⟨Z1429,(R Z5563 u90 90),Z1429,Z1429⟩,⟨Z2329,Z6490,Z2329,Z2329⟩,⟨Z3194,(R Z7042 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4885,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1726,(R (R Z5750 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u108 Z2492 108),(R Z6724 u70 70),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3345,(R Z7176 u82 82),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u65 Z20 65)⟩,⟨Z922,Z5072,Z922,Z922⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R u113 Z2530 113),(R Z6748 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,Z7387,(R u65 Z233 65)⟩,⟨Z1086,(R (R Z5260 u32 32) u96 96),Z1086,Z1086⟩,⟨(R u38 Z2033 38),(R Z6078 u70 70),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2834 127),Z6862,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z478,Z3883,Z7569,Z478⟩,⟨Z1294,Z5411,Z1294,Z1294⟩,⟨Z2167,Z6290,Z2167,Z2167⟩,⟨(R u127 Z3050 127),(R Z6974 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z693,Z4787,Z7735,Z693⟩,⟨Z1493,(R (R Z5607 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u38 Z2356 38),Z6567,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3229 u118 118),(R Z7091 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R (R Z7236 u82 82) u118 118),(R u1 Z37 1)⟩,⟨Z964,(R (R Z5141 u32 32) u96 96),Z964,Z964⟩,⟨(R Z1918 u102 102),Z5966,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2551 49),Z6772,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3724,(R Z7490 u88 88),(R u15 Z309 15)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),Z5303,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2049,Z6118,Z2049,Z2049⟩,⟨(R u116 Z2902 116),(R Z6891 u70 70),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4270 u32 32) u96 96),Z7614,(R u15 Z530 15)⟩,⟨Z1341,(R (R Z5462 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2210 u44 44),(R Z6370 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3100 108),(R Z6995 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4816 u90 90) u100 100),Z7765,(R Z723 u70 70)⟩,⟨Z1520,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1520,Z1520⟩,⟨Z2380,(R Z6623 u118 118),Z2380,Z2380⟩,⟨(R u127 Z3256 127),(R Z7116 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R (R Z7263 u82 82) u118 118),(R u1 Z104 1)⟩,⟨(R Z996 u52 52),Z5186,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u38 Z1936 38),Z6027,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 Z2682 116),(R Z6802 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z369,Z3774,(R Z7518 u88 88),Z369⟩,⟨Z1185,(R Z5334 u90 90),Z1185,Z1185⟩,⟨Z2107,(R (R Z6178 u82 82) u88 88),Z2107,Z2107⟩,⟨Z2965,(R (R Z6910 u70 70) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4522 u32 32) u96 96),Z7648,(R u76 Z602 76)⟩,⟨Z1390,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1390,Z1390⟩,⟨(R u108 Z2280 108),(R Z6442 u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3140 63),(R (R Z7020 u70 70) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4856 u32 32) u96 96),(R Z7828 u118 118),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5737 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6699,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z7148,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3613,(R Z7316 u88 88),(R Z162 u12 12)⟩,⟨Z1064,(R Z5208 u90 90),Z1064,Z1064⟩,⟨Z2007,(R Z6052 u70 70),Z2007,Z2007⟩,⟨(R u113 Z2739 113),Z6829,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z406,Z3860,(R Z7540 u88 88),Z406⟩,⟨Z1259,(R (R Z5370 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2143,(R Z6220 u82 82),Z2143,Z2143⟩,⟨Z3008,(R (R Z6948 u70 70) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z645 79),(R Z4758 u100 100),Z7688,(R u79 Z645 79)⟩,⟨Z1447,(R Z5571 u90 90),Z1447,Z1447⟩,⟨Z2339,(R Z6526 u118 118),Z2339,Z2339⟩,⟨Z3200,(R Z7047 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4890,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5765 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u108 Z2497 108),(R Z6730 u70 70),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3372,(R (R Z7186 u82 82) u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R Z7217 u82 82),(R u65 Z24 65)⟩,⟨Z936,Z5083,Z936,Z936⟩,⟨Z1831,Z5859,Z1831,Z1831⟩,⟨(R u113 Z2534 113),(R Z6752 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3697,(R (R Z7409 u88 88) u118 118),(R Z244 u70 70)⟩,⟨Z1090,(R (R Z5264 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2037,(R Z6087 u70 70),Z2037,Z2037⟩,⟨(R u127 Z2846 127),Z6868,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z483 u12 12),Z3985,Z7588,(R Z483 u12 12)⟩,⟨Z1298,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1298,Z1298⟩,⟨(R u108 Z2173 108),Z6310,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3061 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z697,Z4793,Z7742,Z697⟩,⟨Z1497,(R (R Z5657 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2360,Z6588,Z2360,Z2360⟩,⟨(R u63 Z3237 63),Z7096,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R Z7244 u82 82),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5145 u32 32) u96 96),Z969,Z969⟩,⟨Z1923,Z5984,Z1923,Z1923⟩,⟨(R u49 Z2610 49),(R Z6779 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,(R Z7500 u88 88),(R u79 Z331 79)⟩,⟨Z1153,Z5308,Z1153,Z1153⟩,⟨Z2066,Z6131,Z2066,Z2066⟩,⟨(R u49 Z2921 49),(R Z6895 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4310,(R Z7621 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1364,Z5484,Z1364,Z1364⟩,⟨(R u108 Z2218 108),(R (R Z6395 u88 88) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),(R Z7002 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4823 u90 90),(R Z7785 u118 118),(R u15 Z731 15)⟩,⟨Z1536,(R (R Z5725 u32 32) u96 96),Z1536,Z1536⟩,⟨Z2387,Z6640,Z2387,Z2387⟩,⟨(R u127 Z3260 127),Z7124,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R Z7274 u82 82),(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5195,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1940 38),(R Z6032 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u116 Z2691 116),Z6808,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z376,Z3828,(R Z7523 u88 88),Z376⟩,⟨Z1192,(R Z5339 u90 90),Z1192,Z1192⟩,⟨Z2115,(R Z6192 u82 82),Z2115,Z2115⟩,⟨Z2984,(R (R Z6916 u70 70) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4532 u32 32) u96 96),(R Z7658 u118 118),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1396,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1396,Z1396⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6454,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7026 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4861 u100 100),Z7839,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5741 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6712 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7157,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3637,Z7333,(R Z167 u12 12)⟩,⟨Z1072,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1072,Z1072⟩,⟨Z2015,(R Z6058 u70 70),Z2015,Z2015⟩,⟨(R Z2750 u118 118),Z6840,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R Z7546 u88 88),(R u1 Z426 1)⟩,⟨Z1277,(R Z5375 u100 100),Z1277,Z1277⟩,⟨Z2153,(R Z6231 u82 82),Z2153,Z2153⟩,⟨(R Z3015 u90 90),(R (R Z6952 u70 70) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4770 u90 90),Z7693,(R u79 Z656 79)⟩,⟨Z1469,(R Z5581 u90 90),Z1469,Z1469⟩,⟨Z2343,Z6538,Z2343,Z2343⟩,⟨Z3209,(R Z7054 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4894,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1771,(R Z5779 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2509 49),(R Z6734 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z7192 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R (R Z7225 u82 82) u118 118),(R u65 Z28 65)⟩,⟨Z941,(R (R (R Z5104 u32 32) u90 90) u96 96),Z941,Z941⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5954 u70 70),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u113 Z2538 113),(R Z6756 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u38 Z257 38),Z3710,Z7443,(R u38 Z257 38)⟩,⟨Z1094,(R Z5273 u100 100),Z1094,Z1094⟩,⟨(R u38 Z2041 38),(R (R Z6096 u70 70) u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2852 127),(R Z6879 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4126,Z7593,(R u76 Z489 76)⟩,⟨Z1302,(R (R Z5443 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u108 Z2177 108),(R Z6342 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,(R Z6985 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z709,Z4797,Z7748,Z709⟩,⟨Z1506,(R (R Z5661 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2364,Z6598,Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z7103,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R Z7249 u82 82),(R u1 Z45 1)⟩,⟨Z973,(R Z5153 u100 100),Z973,Z973⟩,⟨(R u38 Z1928 38),Z5992,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6792,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,(R Z7505 u88 88),(R u79 Z341 79)⟩,⟨Z1171,(R Z5313 u90 90),Z1171,Z1171⟩,⟨(R (R Z2079 u100 100) u102 102),Z6148,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z6902 u70 70) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4379 u32 32) u90 90) u96 96),Z7636,(R u79 Z555 79)⟩,⟨Z1371,(R Z5517 u90 90),Z1371,Z1371⟩,⟨Z2235,Z6402,Z2235,Z2235⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7008 u70 70),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u15 Z737 15),Z4836,Z7799,(R u15 Z737 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5729 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z6660,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),Z7129,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R Z7282 u82 82),(R u65 Z128 65)⟩,⟨Z1046,Z5200,Z1046,Z1046⟩,⟨(R u38 Z1944 38),(R Z6040 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6817,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z386,Z3832,(R (R Z7529 u88 88) u118 118),Z386⟩,⟨Z1201,Z5359,Z1201,Z1201⟩,⟨Z2130,(R Z6198 u82 82),Z2130,Z2130⟩,⟨Z2990,(R (R Z6930 u70 70) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4544 u32 32) u96 96),(R Z7671 u118 118),(R u108 (R u76 Z611 76) 108)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5547 u90 90) u100 100),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2319,Z6460,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z7037 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4879,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5746 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2477 u44 44),(R Z6719 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,Z7169,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3649,Z7355,(R u76 Z181 76)⟩,⟨Z1077,(R Z5229 u90 90),Z1077,Z1077⟩,⟨Z2024,(R Z6064 u70 70),Z2024,Z2024⟩,⟨(R u38 Z2769 38),(R Z6846 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R Z7553 u88 88),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),Z5391,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2157 u44 44),Z6254,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3019 63),(R (R Z6958 u70 70) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4774 u100 100),(R Z7710 u118 118),(R u79 Z660 79)⟩,⟨Z1479,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1479,Z1479⟩,⟨Z2348,Z6547,Z2348,Z2348⟩,⟨Z3216,(R Z7082 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4901,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1787,Z5823,Z1787,Z1787⟩,⟨(R u49 Z2515 49),Z6738,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R (R Z7203 u82 82) u88 88),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39681 ok39681)
