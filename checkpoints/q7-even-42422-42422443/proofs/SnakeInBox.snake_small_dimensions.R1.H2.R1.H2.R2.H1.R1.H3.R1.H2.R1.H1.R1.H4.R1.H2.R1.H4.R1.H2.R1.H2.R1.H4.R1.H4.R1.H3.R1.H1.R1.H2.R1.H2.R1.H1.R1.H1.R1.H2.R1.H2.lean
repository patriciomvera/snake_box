import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s30330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248821441) (lf 57349) (lf 57349)) (node (lf 12953329821) (lf 139651063988268) (lf 12953329821) (lf 12953329821)) (node (lf 8657575969) (lf 900818886352863276) (lf 8657575969) (lf 8657575969)) (node (lf 134706081112293) (lf 108861181181966) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1269899) (lf 3211569) (lf 1269899) (lf 1269899)) (node (lf 101716705222821) (lf 1116999922857476160) (lf 101716705222821) (lf 101716705222821)) (node (lf 1053962173398139018) (lf 8855473093253559795784) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 136904835670185) (lf 108861986488346) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671546503) (lf 3424633) (lf 10671546503) (lf 10671546503)) (node (lf 7010555477762724118670) (lf 8855139800492854706200) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287348761) (lf 8559982879317617229832) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926083956785) (lf 1044928579018293290) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1946329101) (lf 783713205909569566) (lf 1946329101) (lf 1946329101)) (node (lf 4362543145) (lf 7822320292945868685340) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932668993566) (lf 11006148620) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 8523833403))) (node (node (node (lf 1204363) (lf 3326217) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 837768496066019380) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1144031961552699436) (lf 1728707) (lf 1728707)) (node (lf 128108608413863) (lf 6493974571253223391252) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10738581640) (lf 3350935) (lf 10738581640) (lf 10738581640)) (node (lf 1342104577880981547) (lf 963886877818667092) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5839167571) (lf 9150666050922397696102) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 7969759139746015428640) (lf 1941613) (lf 1941613))) (node (node (lf 88520954929289) (lf 83572212203544) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124835161333678124) (lf 9150593950447406153752) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311441764505) (lf 118756383326216) (lf 119311441764505) (lf 119311441764505)) (node (lf 958547) (lf 8560181059691454447664) (lf 958547) (lf 958547))) (node (node (lf 52229017165839) (lf 783718703467708456) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341803) (lf 9150620974244193681436) (lf 4228341803) (lf 4228341803)) (node (lf 9371954918370892693662) (lf 13288128524) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153058959936815324))) (node (node (node (lf 1006706695) (lf 3408153) (lf 1006706695) (lf 1006706695)) (node (lf 1026913085091496068) (lf 1144013270727770164) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 8855274923874838855732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 9932767252) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 29139004497941) (lf 3391829) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 1080981567642140758) (lf 3288703013) (lf 3288703013)) (node (lf 134705007206549) (lf 891811143516471332) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192058063) (lf 8191345248612301635616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969822190145161576584) (lf 1143997877564981272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 417827) (lf 8855193845887406506012) (lf 417827) (lf 417827)) (node (lf 136903761928345) (lf 78070694395916) (lf 136903761928345) (lf 136903761928345)) (node (lf 7852564565) (lf 15838576720) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218043535) (lf 1026927928699289640) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362510365) (lf 8264979101420431556638) (lf 4362510365) (lf 4362510365)) (node (lf 53332287299617) (lf 122052099571724) (lf 53332287299617) (lf 53332287299617)) (lf 141304358756543))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 1144021520219095098) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9371954901322555981888) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659657) (lf 8560289130689348747284) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117110136348821) (lf 3424613) (lf 117110136348821) (lf 117110136348821)) (node (lf 91276186993368266130636814) (lf 1117018065000661092) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122610110881943) (lf 9126903816) (lf 122610110881943) (lf 122610110881943)) (node (lf 1974385) (lf 999889283538616356) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236565) (lf 954848892238331932) (lf 18143888236565) (lf 18143888236565)) (node (lf 466983) (lf 8855220867485170778140) (lf 466983) (lf 466983)) (node (lf 1810525) (lf 990876586591076364) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 9445777909713082318918) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777241) (lf 107215269134380) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228243487) (lf 8412616109902717845544) (lf 4228243487) (lf 4228243487)) (node (lf 1859683) (lf 5903624714399380570126) (lf 1859683) (lf 1859683)) (lf 70926621089857)))) (node (node (node (node (lf 286727) (lf 3227907) (lf 286727) (lf 286727)) (node (lf 15100813465) (lf 900815592314437678) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744801) (lf 1008911876090232876) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008067021611234) (lf 8560181040999756775438) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 148436083138566) (lf 3375413) (lf 148436083138566) (lf 148436083138566)) (node (lf 128105521160357) (lf 954873085252239432) (lf 128105521160357) (lf 128105521160357)) (node (lf 761869) (lf 8265105231896812109908) (lf 761869) (lf 761869)) (node (lf 9150634525732254580904) (lf 891797393983979546) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715618958) (lf 8855247886883911794712) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769429) (lf 6272631650169745866760) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507192107185) (lf 8707908131370195288106) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506840682651) (lf 900806796221415454) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 8265096193911231774748) (lf 8120639513) (lf 8120639513)) (node (lf 123710025162911) (lf 11408850956) (lf 123710025162911) (lf 123710025162911)) (lf 2056379))) (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 954862086377865268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1468229559387750471) (lf 1117015860944044076) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1071984270166999238) (lf 8191075026037589147668) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1204243) (lf 3260743) (lf 1204243) (lf 1204243)) (node (lf 1053937981793255562) (lf 1026937272601968724) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 98415418146824) (lf 14430134419) (lf 14430134419)) (node (lf 16175177957) (lf 8781415878990712094752) (lf 16175177957) (lf 16175177957))) (node (node (lf 101715631349909) (lf 864774700667502616) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 6420178592157042720796) (lf 132503030849705) (lf 132503030849705)) (node (lf 136903762043081) (lf 140746616209416) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007267) (lf 13288210502) (lf 2007267) (lf 2007267))) (node (node (lf 88521357615255) (lf 837761898996252712) (lf 88521357615255) (lf 88521357615255)) (node (lf 855786745484361882) (lf 9372062967922403770396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 70925010329693) (lf 14898937868) (lf 70925010329693) (lf 70925010329693)) (lf 137455329968348))) (node (node (node (lf 4764852231) (lf 3195163) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 900827140340645946) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8855446060660679245876) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642341) (lf 130851816718356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83417800140907063963435012) (lf 3408215) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 59926672416781) (lf 1026943869671735392) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098999269653364884) (lf 98417699848234) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507191861423) (lf 9445732852826087604256) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1270031589472165906) (lf 756690508633669660) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1466531) (lf 837755296490553372) (lf 1466531) (lf 1466531)) (node (lf 9150562459341049888920) (lf 738671705165299724) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16712114389) (lf 127557845188696) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843104918) (lf 1080971124227833896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1423172670513905692) (lf 8265042151815214858270) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 141302345490653) (lf 999920069864292364) (lf 141302345490653) (lf 141302345490653)) (lf 1153061709118554302))) (node (node (node (lf 9740205152083657170950) (lf 3457321) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 57727649128485) (lf 954870336271843392) (lf 57727649128485) (lf 57727649128485)) (node (lf 127556839325832) (lf 9372062987713613070400) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789404841) (lf 87971265249306) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822230218758660702340) (lf 3162479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015240155307) (lf 1080990367493259366) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609976533143) (lf 639585919246123016) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084202601) (lf 7305703380186586021930) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 15944730714125) (lf 1008892087766876188) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515687) (lf 7084360458003596869660) (lf 1515687) (lf 1515687)) (node (lf 15101305045) (lf 1071941381091704844) (lf 15101305045) (lf 15101305045)) (node (lf 113643749955258445145505848) (lf 1044957166320730192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10625756967207516225564) (lf 117657073008684) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 8486466136592473571368) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 8117234003248553295886) (lf 15772475619) (lf 15772475619)) (lf 14167680482237615964224)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1026916381881040942) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 1144019866924613676) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 6272586620770541846548) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13892837519) (lf 3359031) (lf 13892837519) (lf 13892837519)) (node (lf 128105521160329) (lf 1026930679290298440) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893165199) (lf 9150593984532266614870) (lf 13893165199) (lf 13893165199)) (node (lf 15906726115) (lf 1044919782925271066) (lf 15906726115) (lf 15906726115))) (node (node (lf 48929945329673) (lf 3383707) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737416622121) (lf 9150485864056349065240) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865689) (lf 8707601867903835865096) (lf 66526426865689) (lf 66526426865689)) (node (lf 132507057856689) (lf 11811815472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990879889489084564) (lf 1026907585788018718) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711622837) (lf 8855401011470265925660) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099679) (lf 999892582073188364) (lf 122610245099679) (lf 122610245099679)) (lf 16846250171))) (node (node (node (lf 1409359877) (lf 3244303) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063587) (lf 1026919680415924276) (lf 99517145063587) (lf 99517145063587)) (node (lf 118211393167559) (lf 1117024657037197356) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071983720075411622) (lf 738671708118220820) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131685) (lf 1080980471888609364) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262711230546) (lf 108863664209932) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856897071) (lf 120957017227296) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349897) (lf 954846693215076376) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953460905) (lf 8486213928416270598172) (lf 12953460905) (lf 12953460905)) (node (lf 136904298930389) (lf 1044909887320621064) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056403) (lf 127556637229126) (lf 2056403) (lf 2056403))) (node (node (lf 88521357582479) (lf 900812293779554344) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227823600260169882) (lf 900806791724892190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010329681) (lf 17180917772) (lf 70925010329681) (lf 70925010329681)) (lf 70927023595583))) (node (node (node (lf 13355786375) (lf 3440927) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 1008908580441292858) (lf 11745435815) (lf 11745435815)) (node (lf 57730333810761) (lf 8265042167208377647162) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 990873288056635412) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980840616371454885892) (lf 3211615) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 1117015865977405536) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 1466448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773452463) (lf 96768029491236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 783712106397941788) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568007182266614972436) (lf 1008892084880769052) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 999880487445102604) (lf 14832853203) (lf 14832853203)) (node (lf 2007221) (lf 130857453863016) (lf 2007221) (lf 2007221))) (node (node (lf 1318945) (lf 1144021519011135528) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 864783491727196200) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 1062971565098647564) (lf 141302345490593) (lf 141302345490593)) (lf 2105473))) (node (node (node (lf 13490004103) (lf 3244331) (lf 13490004103) (lf 13490004103)) (node (lf 89462576903014139050622984) (lf 1008913531800387648) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1794255) (lf 8412724213885960978504) (lf 1794255) (lf 1794255)) (node (lf 136905372803301) (lf 8560009910810986151962) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2080579607) (lf 3309935) (lf 2080579607) (lf 2080579607)) (node (lf 131403519221927) (lf 1144040762276560998) (lf 131403519221927) (lf 131403519221927)) (node (lf 999917328870719638) (lf 6051198663690790535176) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926084202545) (lf 11409162282) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51129237069837) (lf 1080949681804935196) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 7379535384781250838556) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 10737680396) (lf 1826911) (lf 1826911)) (node (lf 141303956185305) (lf 8781650099156684619868) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805829785) (lf 125357412614188) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 8855473075661373751336) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418583777378) (lf 720654011073822734) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 17249067233)))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 1116988374428614702) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231053472) (lf 1035937872303685676) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407277777123) (lf 8191048004439824875540) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879440521) (lf 3522871) (lf 11879440521) (lf 11879440521)) (node (lf 8560118009301034107016) (lf 1117002668079775816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1071978770998018190) (lf 8855473108646722584676) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846282987) (lf 8781650062872800903194) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252200188107210760) (lf 702645114081869848) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695672361) (lf 9150539907251877609496) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426767385) (lf 8707628889501600137224) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153054011731837104) (lf 130853695766576) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 9150593952646429409308) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 891809487940616204) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17248985325))) (node (node (node (lf 2483200005) (lf 3195157) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130181) (lf 1080962875944468532) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489772093634) (lf 8265042160611307880494) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273498697) (lf 765693305882492948) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161207443) (lf 3260753) (lf 14161207443) (lf 14161207443)) (node (lf 24741897609229) (lf 1144030866671910996) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 765699901006102560) (lf 119311307530389) (lf 119311307530389)) (node (lf 1648379043718676526) (lf 8560181050895361425440) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 6789122479188201341064) (lf 1035911486507892760) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080969475564880040) (lf 756690502258327580) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 136903762026649) (lf 8560289124092278980616) (lf 136903762026649) (lf 136903762026649)) (node (lf 2007157) (lf 14496235600) (lf 2007157) (lf 2007157))) (node (node (lf 122608365609119) (lf 963862688562855976) (lf 122608365609119) (lf 122608365609119)) (node (lf 3959857197) (lf 1144001175226777630) (lf 3959857197) (lf 3959857197)) (node (lf 70925010313297) (lf 1044943972181000204) (lf 70925010313297) (lf 70925010313297)) (lf 115457101795695841518534718))) (node (node (node (lf 13355901063) (lf 3277089) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 1080971125435793466) (lf 15503581351) (lf 15503581351)) (node (lf 12101532535098123534344) (lf 8855337980866691924032) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129453998121) (lf 8191345242015231868948) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136283283) (lf 3342687) (lf 117110136283283) (lf 117110136283283)) (node (lf 25841409253391) (lf 1035953271707844708) (lf 25841409253391) (lf 25841409253391)) (node (lf 122610110882003) (lf 108863664291910) (lf 122610110882003) (lf 122610110882003)) (node (lf 8855513644349823500462) (lf 120957285662756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539944263818) (lf 878304192388087836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1098979476296319140) (lf 7379481341585722294300) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846151899) (lf 765696601867108364) (lf 16846151899) (lf 16846151899)) (node (lf 991351) (lf 8117540278809540624454) (lf 991351) (lf 991351))) (node (node (lf 35736342749209) (lf 107214463729708) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 7379508369780556333096) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942040) (lf 1071986461069115404) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 70927023743073))) (node (node (node (lf 13490266249) (lf 3359023) (lf 13490266249) (lf 13490266249)) (node (lf 97318121824421) (lf 1035935129564659776) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925315) (lf 9371954905720602493000) (lf 1925315) (lf 1925315)) (node (lf 128108474212521) (lf 765696604417376282) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671562903) (lf 3482023) (lf 10671562903) (lf 10671562903)) (node (lf 105015105904783) (lf 1144046259834699888) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526426882133) (lf 8191020976244990836744) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129722499121) (lf 891806190077001770) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 51129505521685) (lf 1144000076588236828) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515577) (lf 9371783744745506291740) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 1062937480237678604) (lf 69825364418591) (lf 69825364418591)) (lf 1153058410180837560)) (node (node (lf 123708011454623) (lf 131954482479148) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 1080959575597105196) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418583777316) (lf 765690007347609614) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 17249018097))))) (node (node (node (node (node (lf 155653) (lf 9482770504547611443392) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 810743599766863918) (lf 15100813469) (lf 15100813469)) (node (lf 70922862469153) (lf 864793387331960876) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307766132901) (lf 9530114062) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1400971) (lf 3260721) (lf 1400971) (lf 1400971)) (node (lf 97318121808009) (lf 1144019867797536832) (lf 97318121808009) (lf 97318121808009)) (node (lf 761937) (lf 9150620998433449492552) (lf 761937) (lf 761937)) (node (lf 9150666052579048063176) (lf 10335420442) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715651750) (lf 9371648634557661675544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882121) (lf 87970057289736) (lf 66526426882121) (lf 66526426882121)) (node (lf 111225898279995991730552880) (lf 8560280135584721895466) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129237020685) (lf 810734803673841694) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120705081) (lf 8855337961075482624028) (lf 8120705081) (lf 8120705081)) (node (lf 1576329145188270110) (lf 90165322481676) (lf 1576329145188270110) (lf 1576329145188270110)) (lf 2089211))) (node (node (node (lf 1335435) (lf 3178765) (lf 1335435) (lf 1335435)) (node (lf 55528357437477) (lf 864790093830291508) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 1026943867054456876) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 87970862596116) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11812323464) (lf 3547567) (lf 11812323464) (lf 11812323464)) (node (lf 1342104577746755618) (lf 963886881576763476) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14430150867) (lf 9372026979807314968678) (lf 14430150867) (lf 14430150867)) (node (lf 62129722662957) (lf 8117333092335960277024) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 119307817394327) (lf 783709907374686232) (lf 119307817394327) (lf 119307817394327)) (node (lf 11216124835161333661736) (lf 9371954879332323426328) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709622509769) (lf 122054918258696) (lf 123709622509769) (lf 123709622509769)) (node (lf 958515) (lf 999895880608383024) (lf 958515) (lf 958515))) (node (node (lf 52228882915343) (lf 878297596123529256) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959775259) (lf 9371981903129110954012) (lf 3959775259) (lf 3959775259)) (node (lf 9371950412022486253726) (lf 655372) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140754267570412))) (node (node (node (lf 4764803079) (lf 3473689) (lf 4764803079) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 1144021519816441908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8855301945472603127860) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 120956211920916) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055082509) (lf 1117010364661170262) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269854716114) (lf 98417297195044) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 132507192058031) (lf 8781641058972081029152) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7969822190145161560200) (lf 1144021517937393688) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 417811) (lf 9150341751067296202780) (lf 417811) (lf 417811)) (node (lf 9150593986187843240136) (lf 1044913185854963724) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 7852433461) (lf 15972810832) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592719) (lf 1035920282600914984) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362444829) (lf 8855274911780210950174) (lf 4362444829) (lf 4362444829)) (node (lf 70925010280481) (lf 127550328799244) (lf 70925010280481) (lf 70925010280481)) (lf 140204578824415))) (node (node (node (lf 9740061028098481635332) (lf 3309861) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 900825487919087680) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 8855464081656258527296) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608659625) (lf 8781650059574266019860) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122169894) (lf 1144039659006836836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 1044909887320064008) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926084202605) (lf 1062939679261327396) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 18143888236557) (lf 954870333855924252) (lf 18143888236557) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 9150368772665060474908) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 999883785980035084) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926621024345) (lf 999917870841004112) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 53330676293657) (lf 109960491499564) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 8486403086197690269736) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 6272559595874242691086) (lf 6913040483) (lf 6913040483)) (lf 70926620958785)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 954858787842981934) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 1035933474257109036) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099005867797004452) (lf 999877188910710798) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 148437156880390) (lf 3391797) (lf 148437156880390) (lf 148437156880390)) (node (lf 128104447385737) (lf 963880280748900424) (lf 128104447385737) (lf 128104447385737)) (node (lf 892941) (lf 9150548947436481200212) (lf 892941) (lf 892941)) (node (lf 9150666052579047833768) (lf 8560181047596826542106) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 18143619768329) (lf 3219847) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959233624260750) (lf 8855301930079440338968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287332377) (lf 90169080578056) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507192074417) (lf 9445777894319919530026) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506572230805) (lf 954849991749959710) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 8855392004271011168284) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 891806189405683724) (lf 140202833862863) (lf 140202833862863)) (lf 17114816747))) (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 963869285632622644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468220762355195910) (lf 1144037459110920236) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1071984270166999206) (lf 8560009907512451268628) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1543675923) (lf 3293511) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422538) (lf 1035944471856726100) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8043744303020015894674) (lf 417804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131957302051044) (lf 96767761055776) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 119307817394325) (lf 878307490654584856) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953460911) (lf 7379409283991684235292) (lf 12953460911) (lf 12953460911)) (node (lf 119311441666201) (lf 891787498379329544) (lf 119311441666201) (lf 119311441666201)) (node (lf 2007251) (lf 118760544075846) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615247) (lf 878304193193394216) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372998078634) (lf 6420223629252828135454) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018385) (lf 15570108428) (lf 53332690018385) (lf 53332690018385)) (lf 140753864851676))) (node (node (node (lf 9597689991) (lf 3277083) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 954865384912748602) (lf 3154452519) (lf 3154452519)) (node (lf 57730333745223) (lf 9150666023434607001652) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227529) (lf 140747421515796) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83418980732527781374738436) (lf 3490135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3020201997) (lf 1035951068926492768) (lf 3020201997) (lf 3020201997)) (node (lf 1098999269854716052) (lf 12013928496) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 131407411994799) (lf 9445804910420125663264) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1270046982769180699) (lf 878294296783290396) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1466515) (lf 864776894657429532) (lf 1466515) (lf 1466515)) (node (lf 9150593986187843141784) (lf 9932275724) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114357) (lf 122060555403356) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843104910) (lf 1116985075893731368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1423172670513840156) (lf 8855337962174994251806) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 123710025212065) (lf 1044956066809085964) (lf 123710025212065) (lf 123710025212065)) (lf 1153061709118423230))) (node (node (node (lf 9740205152083657170948) (lf 3506473) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31338833158153) (lf 963875882702389312) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044953874296258696) (lf 8855392028460266979400) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835915977) (lf 720660608143589402) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230220957683957892) (lf 3211631) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524510351) (lf 1117019160754192486) (lf 97318524510351) (lf 97318524510351)) (node (lf 999917878962176150) (lf 8559928836122088685576) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 62129856913489) (lf 792726998274670634) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946378261) (lf 1008913529384468508) (lf 1946378261) (lf 1946378261)) (node (lf 1515671) (lf 7379508363183486566428) (lf 1515671) (lf 1515671)) (node (lf 15101304989) (lf 738678302235164684) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238745) (lf 1071978764487606352) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10625756967207516225560) (lf 123154631229484) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 8486529186987256873000) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 8559955861018387841038) (lf 15504007331) (lf 15504007331)) (lf 116061638510494949099438144)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1035923581135798318) (lf 2885984291) (lf 2885984291)) (node (lf 869299194036617376) (lf 963880277192015916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108203214782563847118798886) (lf 84672327663636) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13892968591) (lf 3424567) (lf 13892968591) (lf 13892968591)) (node (lf 8560118009301034123428) (lf 1035937874786959432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845519) (lf 9150666047623862812768) (lf 16040845519) (lf 16040845519)) (node (lf 16846266603) (lf 1153006175592775706) (lf 16846266603) (lf 16846266603))) (node (node (lf 48930482233353) (lf 3473791) (lf 48930482233353) (lf 48930482233353)) (node (lf 62125695688745) (lf 7896161310237346398232) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769417) (lf 6494019600652427411464) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303419314353) (lf 118759067680816) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120957017759898) (lf 1035914785042776094) (lf 120957017759898) (lf 120957017759898)) (node (lf 12953526441) (lf 9150548916650155622428) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579599) (lf 1044928579017981964) (lf 140202699579599) (lf 140202699579599)) (lf 16846119099))) (node (node (node (lf 2483101701) (lf 3260687) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130211) (lf 1026927929504596020) (lf 125905424130211) (lf 125905424130211)) (node (lf 113812943986823) (lf 1144046255204073516) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 8117306064141126238228) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 1117009265149542484) (lf 3288703019) (lf 3288703019)) (node (lf 102762974726248130400632852) (lf 12013142028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574767) (lf 122056528871456) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119307817394313) (lf 963853892469833752) (lf 119307817394313) (lf 119307817394313)) (node (lf 132504104607913) (lf 8855148809891132719132) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709622493337) (lf 1071931485487497224) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056371) (lf 129755660517446) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326807) (lf 900827139132686376) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362559541) (lf 963857187447603230) (lf 4362559541) (lf 4362559541)) (node (lf 53332689952801) (lf 108857020432396) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711704186634747966))) (node (node (node (lf 10134610055) (lf 3522847) (lf 10134610055) (lf 10134610055)) (node (lf 15503532199) (lf 1035930178205564986) (lf 15503532199) (lf 15503532199)) (node (lf 48933703852041) (lf 8486403096093294919738) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 999880487445594132) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83418980840616371656237060) (lf 3277151) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941189349391) (lf 1144037459983581280) (lf 26941189349391) (lf 26941189349391)) (node (lf 103367511432038939215151126) (lf 974928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773255855) (lf 792723699739787300) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073901723) (lf 878297595318222876) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 1080949679992438812) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846135515) (lf 1044916484389896204) (lf 16846135515) (lf 16846135515)) (node (lf 16443547861) (lf 140753058660456) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022470681) (lf 95666840125484) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592315) (lf 900812289283031080) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474265) (lf 1071978764487606284) (lf 141302345474265) (lf 141302345474265)) (lf 70927023808625))) (node (node (node (lf 92919001325703) (lf 3260715) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347826477860678582308) (lf 1026926277485690944) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925327) (lf 8486511190180933402696) (lf 1925327) (lf 1925327)) (node (lf 132506789388457) (lf 8707583863400931000346) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5838675991) (lf 3342703) (lf 5838675991) (lf 5838675991)) (node (lf 131404458762415) (lf 1117024658312331376) (lf 131404458762415) (lf 131404458762415)) (node (lf 1777753) (lf 81372987424776) (lf 1777753) (lf 1777753)) (node (lf 62129856716849) (lf 127554758180906) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6241361947) (lf 1080971123422527516) (lf 6241361947) (lf 6241361947)) (node (lf 1564823) (lf 8264979100320919928860) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 87966299193356) (lf 69825498701911) (lf 69825498701911)) (node (lf 136904835801273) (lf 9445732885811436437596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 106113677910169) (lf 126453166161964) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 9150620980841263448104) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 8117288046444081840142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17249067201)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 1116999921649516590) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 1117002666804314156) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608643271) (lf 8559982885914686996500) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879587983) (lf 3178813) (lf 11879587983) (lf 11879587983)) (node (lf 1400875) (lf 1117002671837872200) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 9150621013826612281444) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943787) (lf 9445777885523826507802) (lf 16040943787) (lf 16040943787))) (node (node (lf 84628054252200188107194376) (lf 711652313336627224) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446953) (lf 8265105198911463276568) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709622509781) (lf 96766150443016) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153054011731804336) (lf 140749300564016) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 18144022454295) (lf 1144001176099864606) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622825) (lf 9371954881531346681884) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 972874282441244684) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 17248985309))) (node (node (node (lf 10000343173) (lf 3227925) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 1080971125033140276) (lf 125906229436549) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 8855446057362144362542) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 8117333085738890510356) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161240211) (lf 3293521) (lf 14161240211) (lf 14161240211)) (node (lf 3020251149) (lf 1008923973604081750) (lf 3020251149) (lf 3020251149)) (node (lf 121510330785941) (lf 792721498770374688) (lf 121510330785941) (lf 121510330785941)) (node (lf 1648386740367253550) (lf 999887084515360800) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7969714099905612644488) (lf 1080947482781679640) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466419) (lf 7379454319987958022172) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 666610811518697484) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131109) (lf 14764703824) (lf 8121131109) (lf 8121131109))) (node (node (lf 87421577519247) (lf 1008898684836642856) (lf 87421577519247) (lf 87421577519247)) (node (lf 3959857181) (lf 7084333437505344225310) (lf 3959857181) (lf 3959857181)) (node (lf 53332555735073) (lf 1153030364848504844) (lf 53332555735073) (lf 53332555735073)) (lf 141304358985951))) (node (node (node (lf 13356032135) (lf 3326241) (lf 13356032135) (lf 13356032135)) (node (lf 15503515783) (lf 1116994971498381370) (lf 15503515783) (lf 15503515783)) (node (lf 12101532535098593320968) (lf 8855392024062220468288) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 8560280123490093989908) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 61027123585067) (lf 1080989264223535204) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311441748167) (lf 666607512983797768) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762365821102) (lf 127554355527716) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618171440365453450) (lf 864776899690758172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1098979476296319124) (lf 7822203199355556839452) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967070875) (lf 792718200033984524) (lf 14967070875) (lf 14967070875)) (node (lf 1040503) (lf 8560280150977884684358) (lf 1040503) (lf 1040503))) (node (node (lf 53328528793625) (lf 102263909990444) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 7379562412976084877352) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564941984) (lf 1153051255569743884) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023743041))) (node (node (node (lf 110512261243017) (lf 3440943) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 1080969473014235200) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 8486529204579442917448) (lf 1925339) (lf 1925339)) (node (lf 136905372803273) (lf 7969759136447480545306) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 131404458746027) (lf 1144050654123114616) (lf 131404458746027) (lf 131404458746027)) (node (lf 48934106603545) (lf 8559955857719852957704) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926084153425) (lf 8560181056392919564330) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 2214830093) (lf 1144021518205829148) (lf 2214830093) (lf 2214830093)) (node (lf 3825639465) (lf 7896071240443822080028) (lf 3825639465) (lf 3825639465)) (node (lf 1576329145255452758) (lf 1071944679626637324) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 1121530463204868280)) (node (node (lf 10805813401) (lf 136348770959404) (lf 10805813401) (lf 10805813401)) (node (lf 1581121) (lf 1116988373152940076) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 7969759129850410778638) (lf 130307766132963) (lf 130307766132963)) (lf 17249018081))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 837765197531136046) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 900822184887795756) (lf 106115691323553) (lf 106115691323553)) (node (lf 134705812644005) (lf 127552879132686) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1206988891270258692) (lf 3309873) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 128104984289445) (lf 1144021520621748288) (lf 128104984289445) (lf 128104984289445)) (node (lf 893009) (lf 9150666034429723279432) (lf 893009) (lf 893009)) (node (lf 9150666052579048063144) (lf 122056126218266) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429642887) (lf 3473785) (lf 14429642887) (lf 14429642887)) (node (lf 8781442908838841073806) (lf 810731499300421656) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106505241) (lf 8781370829800298774536) (lf 48934106505241) (lf 48934106505241)) (node (lf 132507192107241) (lf 8560289142783976652842) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6241361933) (lf 837756401438113822) (lf 6241361933) (lf 6241361933)) (node (lf 3825541145) (lf 9150485866255372320796) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862875) (lf 1044925280483049484) (lf 140202833862875) (lf 140202833862875)) (lf 2056427))) (node (node (node (lf 1597579) (lf 3195149) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 878307492533633076) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1035951066443415596) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 720657309608706068) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11812470926) (lf 3162439) (lf 11812470926) (lf 11812470926)) (node (lf 1342104577880973346) (lf 1008922874092453972) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14295916691) (lf 9372063014101892137072) (lf 14295916691) (lf 14295916691)) (node (lf 16175177963) (lf 8191120068630932701216) (lf 16175177963) (lf 16175177963))) (node (node (lf 119307280507017) (lf 810731505138958360) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783081) (lf 9372026936926361485336) (lf 106114751783081) (lf 106114751783081)) (node (lf 136904298930391) (lf 127552476479496) (lf 136904298930391) (lf 136904298930391)) (node (lf 811091) (lf 1044931877553176624) (lf 811091) (lf 811091))) (node (node (lf 86441664369572614550798358) (lf 810740301231980584) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015911211163) (lf 9150666010240467468316) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 14496235532) (lf 1843297) (lf 1843297)) (lf 140754267570396))) (node (node (node (lf 1543626759) (lf 3490073) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682161262724) (lf 864793392365174842) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 8486403092794760036404) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500754985) (lf 122055723565076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926672416805) (lf 1117010368419266646) (lf 59926672416805) (lf 59926672416805)) (node (lf 990910679573217428) (lf 1062947929356861476) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140203907735759) (lf 9445723845626832846880) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269787) (lf 711654512359882780) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 783712100156801052) (lf 1482931) (lf 1482931)) (node (lf 8265118743802991411352) (lf 693635708220506124) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2040053) (lf 17180917840) (lf 2040053) (lf 2040053))) (node (node (lf 7010483411371519295630) (lf 1035935127954047016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 3557138461) (lf 8265006123018195828766) (lf 3557138461) (lf 3557138461)) (node (lf 70925010214945) (lf 130849266335756) (lf 70925010214945) (lf 70925010214945)) (lf 140203773386943))) (node (node (node (lf 9740205143286557491204) (lf 3375401) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339370061861) (lf 900827140743299136) (lf 31339370061861) (lf 31339370061861)) (node (lf 127557845983430) (lf 9150666030031676768320) (lf 127557845983430) (lf 127557845983430)) (node (lf 136905372803303) (lf 6272613645666841002010) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7822122132367603810436) (lf 3359079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91277957943850287122137102) (lf 1144039662764933220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976631495) (lf 5460875831733246869512) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856946257) (lf 1153011673150914596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2214830107) (lf 963856091493089308) (lf 2214830107) (lf 2214830107)) (node (lf 1515699) (lf 9371729701549977747484) (lf 1515699) (lf 1515699)) (node (lf 15101305051) (lf 1044919782924828684) (lf 15101305051) (lf 15101305051)) (node (lf 113643749955258445950943288) (lf 1044953867785797712) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10625612834976808796184) (lf 109964249595948) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 8855337967672552390696) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 81373390077966) (lf 15504023779) (lf 15504023779)) (lf 70926084087873)))) (node (node (node (node (lf 1161947396767268868) (lf 3416479) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 15101075617) (lf 963865987097739310) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695665) (lf 1080969471201902636) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455))) (node (node (lf 148437157003279) (lf 3473717) (lf 148437157003279) (lf 148437157003279)) (node (lf 128105521225897) (lf 1008916277022687304) (lf 128105521225897) (lf 128105521225897)) (node (lf 14966972615) (lf 9150593983432754987092) (lf 14966972615) (lf 14966972615)) (node (lf 9150666052578913616040) (lf 990876586591518746) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 18143619751945) (lf 3416479) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 7896107267041817853976) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 738665111048454152) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303419363505) (lf 9445804915917683802154) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121506840682645) (lf 963857191004717086) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416622761) (lf 9150539909450900865052) (lf 12416622761) (lf 12416622761)) (node (lf 123710025097375) (lf 93463857414156) (lf 123710025097375) (lf 123710025097375)) (lf 17114816731))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1008905281906409524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1468229558448218118) (lf 1035953265466703916) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1044962122311188646) (lf 8781370836397368541204) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578863022218) (lf 1035944475614822484) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1744981) (lf 1466380) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 10738073632) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 900803497686532120) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607919) (lf 7895918118056491204636) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762043033) (lf 8560181037701221892104) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007219) (lf 120959567364166) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282395) (lf 864783496760524840) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004372998078618) (lf 7084306415907579953182) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329689) (lf 15838576652) (lf 70925010329689) (lf 70925010329689)) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3293467) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 963872584167505978) (lf 6912548903) (lf 6912548903)) (node (lf 48933166964745) (lf 9372026952319524274228) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227497) (lf 891794095449096212) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83418980840616371656237074) (lf 3539287) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 59926403915789) (lf 1080987065200279648) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 98418102501424) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 93469494558756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1270046982634954770) (lf 85771235459100) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1482805) (lf 900805692213264412) (lf 1482805) (lf 1482805)) (node (lf 9150593986187708924056) (lf 81369229328396) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2007269) (lf 127558113624156) (lf 2007269) (lf 2007269))) (node (node (lf 8191210140627843072142) (lf 1116999921246863400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1423169371576303644) (lf 9371954882630858309662) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 141302345490649) (lf 1062970465587003404) (lf 141302345490649) (lf 141302345490649)) (lf 1153061708313116862))) (node (node (node (lf 10268778631) (lf 3162411) (lf 10268778631) (lf 10268778631)) (node (lf 57727112224777) (lf 963877535526600768) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557845983368) (lf 8265105225299742343240) (lf 127557845983368) (lf 127557845983368)) (node (lf 136904835915945) (lf 8117288053041151606810) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822230220957885309060) (lf 3260783) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403519221931) (lf 1117019164512288870) (lf 131403519221931) (lf 131403519221931)) (node (lf 972895731106496662) (lf 5682263782215928414216) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 62129856913457) (lf 7969786166841337839658) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 51129237069845) (lf 1035913685531148316) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564851) (lf 9371756723147742019612) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 765699900402040844) (lf 14832803997) (lf 14832803997)) (node (lf 136905641238713) (lf 1153043558988234832) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10625756967207516209176) (lf 123158389325868) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 8855464068462118993960) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 8781316789903305113614) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 17249067257)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1080959577409585198) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119024) (lf 1008916274136809516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 108203214755541699262988326) (lf 693635711844433940) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7600842271574514024582) (lf 3473719) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8560081976655523119240) (lf 1035937878545055816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14966972559) (lf 9372026976508780085344) (lf 14966972559) (lf 14966972559)) (node (lf 15906726059) (lf 8191345245313766752282) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252200188107210772) (lf 3506559) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446959) (lf 8265096191712208519192) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287234073) (lf 93467615510536) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153054011731837160) (lf 120958090969136) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 120956816408724) (lf 1080950781316562974) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953526425) (lf 9371909845535072895004) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579551) (lf 1153014971685486604) (lf 140202699579551) (lf 140202699579551)) (lf 17249034477))) (node (node (node (lf 1409392645) (lf 3293455) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 1035926879670681652) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 1144050653250650156) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 8191093040436098662420) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 3211601) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131661) (lf 1117009268907638868) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623764) (lf 720654009127665678) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438291503) (lf 130852622024736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 119309428072601) (lf 1008889888743620632) (lf 119309428072601) (lf 119309428072601)) (node (lf 16174686377) (lf 9150296715071022415900) (lf 16174686377) (lf 16174686377)) (node (lf 136903762026697) (lf 8191345235418162102280) (lf 136903762026697) (lf 136903762026697)) (node (lf 1859795) (lf 130855172161606) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 954855489308098600) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362559533) (lf 1008893184392396830) (lf 4362559533) (lf 4362559533)) (node (lf 70925010329633) (lf 972886377069330444) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711704186634616894))) (node (node (node (lf 11208351879) (lf 3178785) (lf 11208351879) (lf 11208351879)) (node (lf 15503515811) (lf 1035935129162006586) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874249) (lf 8855337977568157040698) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 1044916484390387732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516071190675) (lf 3293535) (lf 99516071190675) (lf 99516071190675)) (node (lf 61026184060971) (lf 1144037463741677664) (lf 61026184060971) (lf 61026184060971)) (node (lf 103367511405016791359471638) (lf 14765416540) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9372026984762366017742) (lf 8560081973902582349860) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6862900449933387776138) (lf 810733704162213916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 134702322458773) (lf 1116978477548273692) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853147) (lf 1071938082556772364) (lf 14832853147) (lf 14832853147)) (node (lf 16443547829) (lf 990900775847329862) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749213) (lf 107214061027372) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 1008898681950535720) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961569) (lf 1153043558988234764) (lf 123709890961569) (lf 123709890961569)) (lf 70927023808609))) (node (node (node (lf 11342651529) (lf 3309867) (lf 11342651529) (lf 11342651529)) (node (lf 89464347790445215167578120) (lf 1026927930309902400) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1695883) (lf 8855446071655795523656) (lf 1695883) (lf 1695883)) (node (lf 136904835899593) (lf 8781370839695903424538) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838725143) (lf 3441009) (lf 5838725143) (lf 5838725143)) (node (lf 131403519221903) (lf 1117024662070427760) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287348821) (lf 666607517010395144) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926084186193) (lf 129753781469226) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 18143888187405) (lf 1116978478823964700) (lf 18143888187405) (lf 18143888187405)) (node (lf 1368215) (lf 8855274910680699322396) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 990879885126008844) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410180968664) (lf 9445777921807710224476) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12953329823) (lf 126456924258348) (lf 12953329823) (lf 12953329823)) (node (lf 12819226783) (lf 9150666016837537234984) (lf 12819226783) (lf 12819226783)) (node (lf 13134568226422340206628) (lf 738668409583337486) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304358904001)))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 1144009972192886830) (lf 15235113123) (lf 15235113123)) (node (lf 1153027619828400288) (lf 1144024264971190316) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407277777095) (lf 8781343814799604269076) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587977) (lf 3195197) (lf 11879587977) (lf 11879587977)) (node (lf 32438747504683) (lf 1144024265844047944) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890756680) (lf 9150666049822886068324) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 15772442795) (lf 6272631663363885400096) (lf 15772442795) (lf 15772442795))) (node (node (lf 84122774184073) (lf 756688309610414104) (lf 84122774184073) (lf 84122774184073)) (node (lf 11215908654132681343016) (lf 9150548914451132366872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441764553) (lf 108860778528776) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153054011597586608) (lf 891809488611885104) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 18144022454287) (lf 92368305225768) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 9150611967044938924060) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 1044931877552914444) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17248919773))) (node (node (node (lf 11074084997) (lf 3277077) (lf 11074084997) (lf 11074084997)) (node (lf 810740302977712260) (lf 1116991672963498036) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486430125394151096454) (lf 9372026949020989390894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 96766955749396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 3342673) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234859) (lf 1026938372113596502) (lf 7315234859) (lf 7315234859)) (node (lf 134705007239381) (lf 1071944679626792992) (lf 134705007239381) (lf 134705007239381)) (node (lf 13503584177088541540398) (lf 1044923081460154400) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7969822190145161576596) (lf 1116976279800709144) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 434227) (lf 8264898035527627112476) (lf 434227) (lf 434227)) (node (lf 123709622395033) (lf 792711602964119564) (lf 123709622395033) (lf 123709622395033)) (node (lf 8121131093) (lf 14898937936) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 1008913530189774888) (lf 105014032031887) (lf 105014032031887)) (node (lf 3959791645) (lf 8855220868584682405918) (lf 3959791645) (lf 3959791645)) (node (lf 70925010313249) (lf 118753162035212) (lf 70925010313249) (lf 70925010313249)) (lf 141304358887647))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 1116999922454822970) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906183) (lf 8855446067257749012544) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404901) (lf 8707854076080038838292) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 99516071190661) (lf 3375461) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049810447) (lf 1080989267981631588) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311441748119) (lf 738665108095467528) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372026984762097385646) (lf 972867685371740196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 8043618172539877081226) (lf 900805696709787676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 10334978060) (lf 14698569883) (lf 14698569883)) (node (lf 974951) (lf 8560289158177139441734) (lf 974951) (lf 974951))) (node (node (lf 53330676293663) (lf 107214866432044) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 8855301938875533361192) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564909216) (lf 1153052355081388044) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 70927023611969))) (node (node (node (lf 7379454317793297612932) (lf 3457327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 1080971125838446656) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794187) (lf 8855464086054305038408) (lf 1794187) (lf 1794187)) (node (lf 136905372803241) (lf 8191120065332397817882) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (node (lf 131403384971407) (lf 1144050657881211000) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348809) (lf 6272586614173472079880) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926084153393) (lf 990885382684540970) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 51129505521677) (lf 756691608145297438) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825639449) (lf 8265006121918684200988) (lf 3825639449) (lf 3825639449)) (node (lf 1576312652513853470) (lf 1153009474127265804) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 1153058409375531192)) (node (node (lf 106113677893785) (lf 136352529055788) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362477601) (lf 837768490630152236) (lf 4362477601) (lf 4362477601)) (node (lf 128108474425509) (lf 96766553096206) (lf 128108474425509) (lf 128108474425509)) (lf 17249018049))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 12953329817) (lf 864786795295408174) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744817) (lf 900825483422728236) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081079461) (lf 130851414065166) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1171471) (lf 3326257) (lf 1171471) (lf 1171471)) (node (lf 101716168319113) (lf 954873081494143048) (lf 101716168319113) (lf 101716168319113)) (node (lf 663565) (lf 9372026963314640552008) (lf 663565) (lf 663565)) (node (lf 8855486620552901755048) (lf 127553684439066) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7895918115861830975622) (lf 3506553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651726) (lf 7379508360984463310872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426882073) (lf 9445453616455050592264) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303419363565) (lf 8707863095373921501226) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88521223397525) (lf 864777999202385950) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639529) (lf 9371846795140289593372) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 792726996127137804) (lf 140202833862871) (lf 140202833862871)) (lf 2056411))) (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 900818890849321012) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 1080987063388209196) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 8117288049742616723476) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11812470920) (lf 3227975) (lf 11812470920) (lf 11812470920)) (node (lf 837765199679471754) (lf 1008922877850550356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698602707) (lf 12013600776) (lf 14698602707) (lf 14698602707)) (node (lf 15906726117) (lf 8560054950105794822176) (lf 15906726117) (lf 15906726117))) (node (node (lf 88520954912905) (lf 837753102903230488) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879702697) (lf 6198817663272125448220) (lf 11879702697) (lf 11879702697)) (node (lf 123709622509721) (lf 130851011411976) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056437) (lf 8781695110963702595632) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572614550765582) (lf 878300894658461736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138001260044443) (lf 9372026939125384740892) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332690051153) (lf 14764703756) (lf 53332690051153) (lf 53332690051153)) (lf 140754267504860))) (node (node (node (lf 2617368583) (lf 3162395) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682362613892) (lf 900822189384204346) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729796874311) (lf 8855337974269622157364) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273269289) (lf 127553281785876) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288702989) (lf 1144031962425442390) (lf 3288702989) (lf 3288702989)) (node (lf 1098997070630109332) (lf 891811143919124522) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140203907735727) (lf 8781650066171335786528) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 32437673631771) (lf 878288799225069596) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532083) (lf 810733698323677212) (lf 1532083) (lf 1532083)) (node (lf 9150593986187843240088) (lf 720657306387382284) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16712114405) (lf 122060286967896) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191075032088930599054) (lf 1080956278874701864) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658630516849915559964) (lf 8855301933377975222302) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 123710025212121) (lf 140746078945292) (lf 123710025212121) (lf 123710025212121)) (lf 1153061709118554334))) (node (node (node (lf 9740205152082650513412) (lf 3408169) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786647049) (lf 954868683447631936) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760746303624) (lf 9372026958916594040896) (lf 118760746303624) (lf 118760746303624)) (node (lf 132506789404873) (lf 6493974574551758274586) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7822230220957885309074) (lf 3457383) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318524510375) (lf 1080990363735162982) (lf 97318524510375) (lf 97318524510375)) (node (lf 118211661586583) (lf 78074452492296) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946225) (lf 96768432144426) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129505521691) (lf 963877533110681628) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564857) (lf 6862999529118679597084) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1062934181702746124) (lf 14832853149) (lf 14832853149)) (node (lf 113643491687329514818043960) (lf 1153040260453302352) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756950164884652056) (lf 116557561364524) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 9150485872852442087464) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 666610815545278478) (lf 15772459235) (lf 15772459235)) (lf 14167680482238152966240)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773784) (lf 1008901983371526190) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 1116998268757737516) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 6051225691885624573972) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11745353871) (lf 3506485) (lf 11745353871) (lf 11745353871)) (node (lf 128104984289417) (lf 1026930675532202056) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714439) (lf 9150666041026793046100) (lf 16040714439) (lf 16040714439)) (node (lf 16040960235) (lf 999883785980477466) (lf 16040960235) (lf 16040960235))) (node (node (lf 48930482233365) (lf 3359103) (lf 48930482233365) (lf 48930482233365)) (node (lf 26941189365801) (lf 8265042148516679974936) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972287513) (lf 8560027915313891016712) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303419347177) (lf 108863462883376) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87971467575444) (lf 1008893187278503966) (lf 87971467575444) (lf 87971467575444)) (node (lf 12416622745) (lf 8265105201110486532124) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 990885382684229644) (lf 140202833862815) (lf 140202833862815)) (lf 17114816699))) (node (node (node (lf 872488965) (lf 3211535) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1008913530995081268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1468229559387742214) (lf 1117018059967332396) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1071984270166769830) (lf 90169885884436) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 5570207763) (lf 3457353) (lf 5570207763) (lf 5570207763)) (node (lf 8633913991695749628042) (lf 1080980468130512980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076821) (lf 974860) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826572574823) (lf 118757993938976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 119307280490633) (lf 900827138058944536) (lf 119307280490633) (lf 119307280490633)) (node (lf 16174686383) (lf 8264852999531353325596) (lf 16174686383) (lf 16174686383)) (node (lf 123709622493385) (lf 999873890375827464) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056419) (lf 122059079008326) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326811) (lf 878307491728326696) (lf 122606352326811) (lf 122606352326811)) (node (lf 1126002723126591642) (lf 8855193846986918133790) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018337) (lf 15972810764) (lf 53332690018337) (lf 53332690018337)) (lf 70927023726687))) (node (node (node (lf 11208302727) (lf 3359007) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 963877535123947578) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 8855301948771138011194) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 972858889278717972) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980840614172431630340) (lf 3162463) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7315234829) (lf 1117015862219309152) (lf 7315234829) (lf 7315234829)) (node (lf 52232775721031) (lf 655411) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773452495) (lf 765702101975515172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1270046982769172498) (lf 107212853051420) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3557072917) (lf 954848888547016732) (lf 3557072917) (lf 3557072917)) (node (lf 14967087323) (lf 990873288056143884) (lf 14967087323) (lf 14967087323)) (node (lf 2007253) (lf 127558247841886) (lf 2007253) (lf 2007253))) (node (node (lf 8191210140077751713934) (lf 1144006673658003496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1423172670111186972) (lf 9372026940224896368670) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 123710025179297) (lf 1044957166320730124) (lf 123710025179297) (lf 123710025179297)) (lf 1148555359906676926))) (node (node (node (lf 11342520455) (lf 3195179) (lf 11342520455) (lf 11342520455)) (node (lf 57727649128457) (lf 1008911878976176192) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695939) (lf 9150548940839411433544) (lf 1695939) (lf 1695939)) (node (lf 128108608430249) (lf 8191075029336124031002) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 97318524477583) (lf 1144040758518464614) (lf 97318524477583) (lf 97318524477583)) (node (lf 999917878962077846) (lf 5903624711100845686792) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 70926084202577) (lf 108863060230186) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1946378253) (lf 1035935127148740636) (lf 1946378253) (lf 1946378253)) (node (lf 1466519) (lf 7084387479601361141788) (lf 1466519) (lf 1466519)) (node (lf 1008927827197329564) (lf 792721498568917004) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 136905641107641) (lf 8191345279398627213400) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805829789) (lf 125353654517804) (lf 10805829789) (lf 10805829789)) (node (lf 12819325103) (lf 9150611973642008690728) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 87970459942926) (lf 1876069) (lf 1876069)) (lf 17249067249)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 1080971124630487086) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231119008) (lf 1026930672914726956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118569510) (lf 8117261028144852451348) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10805698697) (lf 3506487) (lf 10805698697) (lf 10805698697)) (node (lf 8560118009301034123400) (lf 1080973871060746312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16040714383) (lf 9372063005305799114848) (lf 16040714383) (lf 16040714383)) (node (lf 16040943843) (lf 8560280126788628873242) (lf 16040943843) (lf 16040943843))) (node (node (lf 84628054252196339615170568) (lf 3309953) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737416605737) (lf 8855392002071987912728) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769369) (lf 765686708812726280) (lf 66526963769369) (lf 66526963769369)) (node (lf 1085498367919587504) (lf 127555160834096) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120957017759892) (lf 1116979578335592478) (lf 120957017759892) (lf 120957017759892)) (node (lf 16711688377) (lf 8855446047466539712540) (lf 16711688377) (lf 16711688377)) (node (lf 140202699514015) (lf 11811553292) (lf 140202699514015) (lf 140202699514015)) (lf 16846266589))) (node (node (node (lf 2483134469) (lf 3326223) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 1035935128759353396) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 8855301942174068244526) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 8560027921910960783380) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 3244369) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 1144030862913814612) (lf 3020251173) (lf 3020251173)) (node (lf 121510599237843) (lf 98416223453204) (lf 121510599237843) (lf 121510599237843)) (node (lf 1648386740367253606) (lf 8191246169420499304480) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 119309428007049) (lf 1026904287253135384) (lf 119309428007049) (lf 119309428007049)) (node (lf 16174817457) (lf 9371657643955939688476) (lf 16174817457) (lf 16174817457)) (node (lf 119311307448473) (lf 8560280116893024223240) (lf 119311307448473) (lf 119311307448473)) (node (lf 1126034062429536434) (lf 140750776959046) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 122606352326799) (lf 954870334661230632) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362559517) (lf 1080950779504066590) (lf 4362559517) (lf 4362559517)) (node (lf 53332555800657) (lf 999907975236206604) (lf 53332555800657) (lf 53332555800657)) (lf 115457138711701987074490430))) (node (node (node (lf 13355835527) (lf 3211553) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 1080966174479351866) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745161) (lf 8855446063959214129210) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642281) (lf 1153002877057892372) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (node (lf 61026184060943) (lf 1035953267949748324) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215052822) (lf 15570722920) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372026984762366017710) (lf 11006509092) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043492070650799079562) (lf 837755301926486044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 828761849185206420) (lf 1144000075715149852) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967070931) (lf 720660604922314764) (lf 14967070931) (lf 14967070931)) (node (lf 16443416757) (lf 1044943972181082182) (lf 16443416757) (lf 16443416757))) (node (node (lf 53328528793629) (lf 98965375057964) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 1026913080728453160) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441441) (lf 1153049056546455564) (lf 141302345441441) (lf 141302345441441)) (lf 70927023808577))) (node (node (node (lf 13490135177) (lf 3326251) (lf 13490135177) (lf 13490135177)) (node (lf 89464347826477860678582280) (lf 1035933476740448320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794243) (lf 9150593976835685220424) (lf 1794243) (lf 1794243)) (node (lf 136904835899561) (lf 738675006653104154) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893331) (lf 3457393) (lf 10268893331) (lf 10268893331)) (node (lf 96218744414351) (lf 1144046256076603504) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603593) (lf 8117233999950018412552) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926084186161) (lf 130853293113386) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2214830101) (lf 1116999920441557020) (lf 2214830101) (lf 2214830101)) (node (lf 855785096216887446) (lf 9150422815860589019164) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825498701855) (lf 1044923081459761164) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410180968632) (lf 8781695136252470034526) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15100813471) (lf 131950724382764) (lf 15100813471) (lf 15100813471)) (node (lf 17114325167) (lf 9372026945722454507560) (lf 17114325167) (lf 17114325167)) (node (lf 13134604255219359170596) (lf 93468018163726) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304358772929)))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1144021519413788718) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1008923970718318636) (lf 1630403) (lf 1630403)) (node (lf 131407277777063) (lf 6272613642368306118676) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 96767761825928) (lf 3309885) (lf 96767761825928) (lf 96767761825928)) (node (lf 1342097980676988962) (lf 1144024269602144328) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1728595) (lf 9372026978707803340900) (lf 1728595) (lf 1728595)) (node (lf 16846250155) (lf 738678305187987488) (lf 16846250155) (lf 16846250155))) (node (node (lf 119307280507029) (lf 878294296514854936) (lf 119307280507029) (lf 119307280507029)) (node (lf 11216124826914795126824) (lf 8855446045267516456984) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136903762043093) (lf 9127460872) (lf 136903762043093) (lf 136903762043093)) (node (lf 958563) (lf 8191246178216592326704) (lf 958563) (lf 958563))) (node (node (lf 52229017165851) (lf 107213658357800) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 8855473069064303984668) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 1071953475719790604) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16443613405))) (node (node (node (lf 11074183301) (lf 3375385) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682362613922) (lf 1116999922052169780) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466154191170060422) (lf 7084387492795500675124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 8117360107336654782484) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 59926403964941) (lf 1035945571368353878) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510599237781) (lf 12013830180) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735783) (lf 8191327234213792120864) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7969822186296669536392) (lf 1116999920173121560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 483379) (lf 8486258964412544385052) (lf 483379) (lf 483379)) (node (lf 136904298930329) (lf 9529573388) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131061) (lf 15570108496) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 1026913083346157608) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362510381) (lf 7379535385880762466334) (lf 4362510381) (lf 4362510381)) (node (lf 70925010280529) (lf 120952453726220) (lf 70925010280529) (lf 70925010280529)) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1144016569262653498) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 9150593972437638709312) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835916005) (lf 8781641052375011262484) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117110136316053) (lf 3391845) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026049777679) (lf 1117018061242564708) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 792708304429219848) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372022478413690945710) (lf 990882084149657636) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 1098977826827436180) (lf 8264925057125391384604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16846119067) (lf 84667764260876) (lf 16846119067) (lf 16846119067)) (node (lf 974935) (lf 8707863110767084290118) (lf 974935) (lf 974935))) (node (node (lf 35736342732825) (lf 105562444922924) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 8265042157312772997160) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214430691488) (lf 5682263785514463297550) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 70926621089889))) (node (node (node (lf 1171595) (lf 3178801) (lf 1171595) (lf 1171595)) (node (lf 128104984289447) (lf 1116998270033264704) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925259) (lf 9150611991234194735176) (lf 1925259) (lf 1925259)) (node (lf 132506789159081) (lf 8707628899397204787226) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429642899) (lf 3408249) (lf 14429642899) (lf 14429642899)) (node (lf 131404458745999) (lf 7379400274593406222360) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769431) (lf 84671522357256) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129454063665) (lf 999892582073499690) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6241394717) (lf 86870747086878) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 8855301932278463594524) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145255452702) (lf 792723697592205324) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 2056315)) (node (node (lf 123705863938201) (lf 139647305891884) (lf 123705863938201) (lf 123705863938201)) (node (lf 8657575985) (lf 864790088797028396) (lf 8657575985) (lf 8657575985)) (node (lf 130307497681061) (lf 792711605111881742) (lf 130307497681061) (lf 130307497681061)) (lf 17248952513))))))
set_option maxRecDepth 524288 in
private def p30330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c4388876b061a18cc23e802109e614b429c853f095637cc19b8ea3070209dc432886710d620544068813118e239446088b108b63d2c56b8aa9157a2b243ae84a1084e16c42684f4b9e962aac55f8acb0e8212842dc84b09e971d742f18f790c2a1ad42138ac71d871e0c3d14ea3810601fc53b8e0114d537ce012847f0046199433885ed0cf63b0a6dfc24b0cf6199433887110ed61dcc3198dbf1be614e429f8ea29d872a34761833714c53b0e3ee8a9d0f061f241b687369d47017c7514e01884e3cd470082dd1ddd3a8e23e807f014207ec2b787a693df27bc1118221146127be4f7822513ad3a36539822313bd37ce008830d004624b449b89390bc61d7419b8241124224a4111838104e6219440a88e50c2a112476b4dbf8046004403083370482278c53183bf144e345e1a2835899d30c344e3824b19d2345c29a8539152e018449d4d1780fe017c05081d108fa11d45578d17152e018449d852d0a7e07c40fd8ac1159a26542cd89710ade15d42b18f4a9a2f1dac3b9863309e614ec33585410a522b34573893b15821d740798d17102a231c7ca85710aea15cc4ca8af71a670fe43e64d17870a20fc432811504e602fc062821f14720d761a2835c99d3271c125830d0c66006400884f3200a33a429f8531127601f4557838504ee21a44088843200d33a61868081159a345c2968539155e33a404e90011a6a06444b885631a6617147468e5102d236fa69ac47d0102063c2b74d33810601fc6f98ea305ba3b0a674cacd08fa11d403f8ce90b7216c405081f103f6166c2b78d349a2f271c1258019002213cc49d807d070a09dc4348811108633a42e28119200e03cc557851f158133a6041807f1a6633a416e8d16a00f01fc05081d10232046c07880c3132a07bc4b850058c6613cc29d866b0a8214d42948acd15ce24ec5578ac10eba0e1425080f304ee219443488151022231c42184d30b6a0462801c02300220902800c01900223ffe097807c8c2f185c6884ffd80be028a7fdc46300f93fe603e80a29feb01fc7fa80a29a2301fc00c80111a22348c7fbc07d1feb04cc0524d2380fe028a688c07f08c6028a685c8e5122220fa30bcd0b0d5a11f423a807f05e61c2c4e38af30c2e017c6888a9700c224ec296853f06562b3453d80a10fba07c457b859b1a331e0c3e54d11861a18cc33586750a822b9c56d893b0eba09341c28f7911ca20544fb8865044609ca30bc70b138e0c3435686330c2e2a5c33586750a822b9c56d893b0eba09341c28f7904ee239448888648c2f1c2c4e382f3061a1ab4319847f08ea13cc688865f0daa2b9c3ae824d065629ec1c0827710ca21a440a881111ca210c30b8427158214942968acd1276078c08c878301e21f2c2ca89949a23110c3b5870b0032004434386d10c322bdc688807d0a7e3462688caf71a22346656687dd1a313446012847d004214c429284ab194e1cdc0418d15010233fc3c483a314ad342e23e8475010601fc00c8011060a3fd42218d1104b20c2c1f483f707ea0cbc4e38af314f62bdc4ca8d0b159a14fc292807d12762b042d180610af2348a7fac08300fe0c14197808300fe0c145798a970a762b346858d19865629ea688c08300fe0c14186863309e60cbc4e38af315ce09343ae832b14f60e046858acd0a7e14c4292893b155e2b0403080f3084e128413b84d510ca24444634d0b8fba2bdc1fb8d098f061f22166cce10106337416682b91a3133760418cdd1a120afc688430780c2342a182c30506e20c1a7f9c6951fe3020c10b82a89fdf085412e483d91de20f27f6c55502ad1eae1a3837686af0d141ab47a78f561c9c3d34feb868e1e241d74fe981f62c2625184ea96032c2c58483c116012c663a38b18883b0d1c1d4414384aa17ac315413b82860dac09d4419883a0d9c20c4fe798c232543f08c968fef1fdc7f2c3ed0f953f8e1cc82969fc30e540f98140881b103420383769fbf137c21d4fdd87260a5c1b884149fb70d8c43d8fd99206224a21ec41f087921f61cd877c89972bec56787dd14fd1316262872b09950b963ad83e30f6e0b9448988f910f90a66129862e852b0a541b4829896330e6c3bd40f781f203dc2cd847d005913e627c8b19163a13d45904b1581be131a27ccb13163613e458a4b1389fe14245894fd784b23f562f2862a9fa71d1c3ba4fd19362191454949f393e619144ce4fcf904a242c4404fcd889e3ec2437c90910d9201e403886f053d3f2e1c584169f9306747e3c049011121d6019826d00cd202e40588749f8b1a3c240486391ae218a7e1c5570e6d3f063cf87369f7f1a3c3554fbd921621ba7ddc04101153ee60248fb785ae022a7dac08b1f333e644374fb38ab612027d8c04300cd3ebe16a829e9f5b1d143bc48a5921222927d5c85d12162062444c36311123ea648888909f4f21b448488229f4b01240454f9387f21e0c7c94fa390463e86484882c9f3f04841bb4f9d9212211a7cdc8491f33242c4174f97904e217e47d885e9f2b12842694f938b1e1fc43e54f9184a60dda7c7c3f307621f2414d86ad05c53e361f9878f07593e2e24b80949f1308cc11c802c9f0f0e5410381409f0b1b447c1c2590c613e067c08ca10c9a2fca7c0c6350c762fd27bfc6350c7232127bec2530c553dee295828d81f613aa13fc28d04fe0dda7bcc5e30c25) (ReplayFast.packedGroup 6 0x26a40f1833d1342270c1e9875d049e135c4dc851f0b2a26d44be80c501e204541b18fa9107d135e3ae84f301e60d8c44b881311963e5426b89b5084e14d44d8476b8032004429f853b00fa1daa508c2590d8618ba3b5c07f0142083410189ad12920f0c4ce46a3803200443b589bb0a7e14ec03e88f70d461f6c4e787450f061ddc1b387ca91ef01fc2e780a08ed71f94351c9ad0c3f0e5c22dc7450eed09d622d82751396187c3b586a2908723e447b476b8a7e14b44dd87e5135a03de1f6878301ee1f2a351c6e10c3e1dac3b9847f00fe3d2c05080a30d4626ec3f289ad07da0cac3c188430f46197c35546a38dc2008400c8525041a173c6f9461f80fe273c3ec87db137626b429f8f4b1a2509d622d86e104ea187c57d87d90fb62b3c53f847500fe009400c820d014202942318f4b0d161a341ca85270876284230fc07f004200443518abb19861f6c537853f0a6214ec4948f4b14ce298c05080610b9e07dc10189870c3e256a661c07f00420044569853f0a6214ec7a58941156e2a7405080610b9e07dc101899b01ca33744bc4abb8fca1f6454146a38d4614fc2a0852d0a7211f423a8599010201fc7fa82071d460cac80081251a6a071c0c88abb0fb225e44cd8a9d158e075c24d85751d752aee370847f08ea1b6c23e8599010225a44c78a0f15a62aec35985791ee2374c0b88e988d47020c040807f1e96348c0508201080a083420e866b0fb225a44f583bd14a119ae4bc89ff077a297a30fc0e519b909d603f8eef1e96028c30f8eef1e9609d435183ed08b6020c040866b1b7e107452d8201195325d437ac3bd13f519ae7a5866b0a521bd2421c47f08ea008c00c86d904ba1f343e481b30e671ccc1bb46f587da1b8423f847d08ea36fc0fa832b0b361b643e64277870a09dc08c886911f2210a30fceef1e9609d435183ed08b632a430f8a8d126a01846918dbf0106020420e8a51040207d41958969131e283c4f58147053a33f230fc7831e960fb43e4861f08fe11d437086d90656348a0d9c021003213840d9461f87da1f2c3e4876b0ee63d2c01180110cbe186430f8dbf1ff60d1412186f513de330a37ac3450dc211fc37a849b151e289c11286ab19893fee01080190e6e0ddc26c81b38366041a654cf4b0dc22b3c2a5893d0a9a1a2c3468a990ea6128c2f2849b00c232a47c2c7830e6d3d2e00c80111ff53bbe35183ed072a3bbc09984169ddf1a8c751c07f040e0282695cabb1596109c54640f788fa11d4040807f004a008c00c80110b3603dc0f981c484eb1a8c1f6845b0dc211d403f8025003234ac29e820b072a14fc29985270d161a3421d841b15862acc2f2830d1f0a286412580a10ebe18cc040807f09e6017c8008125038a265c07a827510ca20544638f950ae21f2c3e687330c3e0dda13ac27704ea0dec10f8a3d0eaa0d72695c01900223fec351807f1a2708340504cdd818633e2351c45b0dc211fc23e8475004a008466e8d2b0d46173c689853b0a4614bc53f84ab0f061f2c3e3836d07ee0fcc36c861914b61cdc700c751076628f2689c45b19ba34ac35182090b9e1b8468987730a4a348c01080191be707dc0838df3067133e6040807f19ca33e40d18cec9be70fdc3e587cd0e660bc41bb4d138dc2020c53f893d15320c6c03087830f960fdc1f98a1914b60ce44fd829d1a2534ae00c80111a23118c653c13300f91a8e22d8cdb19ba1b8469186a306710c1e49a8ac9145a2a3411283068d471e0c1fb87c90f961b44178877308fa11d468886a30fca24d4695859b0a521384546837700c2329a695c9eb03de0f0c4b446a38ed61dcc370847f08fa00940118021002229bc4ef89291a5619d429a852904821aac2f68a731d1a12ac3518cc50e6d34ae53b8475003210f4531849b00c232a46958377084e13845354d1188fa11d40f8852d0b35337622d8cdd07ee344466d87830f9636fc23e8475010201fc00c801108c601f4092852d038a166a6dfc07f0141344666e807f00320044688853f0a76349e03e80a09a230fdc22d86e100fe1e0c3e486d10d16118c0504cef80fe029266ec45b0dc201fc19c80a499b729fc3f28ace9423179423f847506561b6c3188371082d2836083837693a709741bb467181020084008819301c91996706817d1a89059e3328d4702ce353a332c17102c6389a30bc08119da33bc0b18cda88b7344430b847f08ea199422d870b15e61b6436d87730cd6197c30f86708cf7204c422467195b6004454b89c708fe008c00c89f706721aac120822307da19c449d807d19b919c603f82070142049465f83768ccb0c343198a191342285438886710cca19ec509833713a60e0450349d39422178c4d0824d0eba28240088023003209044e9822304e6219440a88e50c2a109c506852d00fa248c03082cc88b73444041808108b62bcc19b89fb14fe0ed468acfeb14b533a62ca81ce99cf14ac29e88b188fa11d445884ca99bb018466e48b18f061f1c3e483f90b35219e1a3878f0e6d116e6888475010601fc00c8ce90e22199433d843d08b6270c4d888670a5a38044dc486793620064008807d10ce2674435c86b0106368c7a082bf1de121ae04184491b423ccc15f8eee88b700646888ce90cf600446df845b00fa219e041807f1a2a339c16e8d2688b736fc125801908ea19ec332843d004a)) (q (ReplayFast.packedGroup 6 0x1a8c44487dd02322adc41f8783102a0ec44488a4b07a60d8a2d4c0f30ebe020c04084a10e86031408b883f1082205440688c711823e5425983b30b52107452849918ebe299c537892909421d0c06280f3022e20fc4208815101a231c4608f950b5212ca3b5c3d70a6a14ec1ce876f072e0dac1b4836706ca135c1bd834d067a0c1c13a80830102008c00884f315ce090c4c8845f0c5a1cbc1d8876b14ce24a45398743018a03cc112811706a2331667288408ed70084008834d01d2133423e8475010201fc3b580f3198a34b42cc81cf1a2611f426684750b322a945648ad3131e031411285791c6933166628aa5159a2b24062864d044a38da662c37b067a078c3f28119155e2b6c4208743018a0894406888b06a12b9e0118011198926462668025004211f42558011069a03a41b5836706ca008c121899108d21dac5738ced0c463e12676c36906ce1f24397862a95cf11f423a808100fe16640e78ced0fba2a94573898e99db2adc4cd8ae7818a33e24c8c02100220d340748a67125229cc062822519e10f5e1ce839706d20d9c1b2834d060e1d7c26684d704ea11d4012802300320044279807d08760f5c2988ced01e633ec0308cfd132229dc67582431be629ca4c8c06108ea0064012843b06d60da41b3847d010201fc5738deb0b32073c4c88ceb15961f745774ceb8bca18b24c8c34d0046004412189910ca62b8c3ee8ac89323020403f8ceb1a0234e468781a3044a2642573cae70cb23492573c34d00460044573862d0bca090c56d8df3844a272a6f5c36906ce0d941bd833d010602046968acb03c6046441f8783102a0ec43e4889114a61b1c1e98a1304960d8a696c6bf0c5d33f632384271a5933ee041808114c62a343ee8a9d0f060ec41d98a4699db133423a8019004a10ec0418081125224d449687e50fba24ec4a0878307621f2449386bf0d8e24e44918647084e3bec14e892087af0c1c266801900220e7403e839709ae0d3413a807f004203a42a283d71252028410183c112313396486888a8c3f0dac1b3808100fe07142e781ce87af00942668475003210ec1b4836706f60cf43af84f301e6187c5438a6700c21a8c4448119107e2054448836307b20f4c1eb8ab71496262c2c78cc38f1e1f2a444c36b06ce020403f81d103b207144c546a3849a092c5558a0b0c5e28443688aaf0fb62ada30fc0f306d60d9c1bd875f010201fc2798743018a330c531861f11ee073c4c483d704c639846f581a31c35098e1bd833d04da098c44483508c3f03cc1b583670ebe020403f811719ca33b441f8815118e3e542b881a3039e2622183c4d704ea008400c80110e8a1ddc1ce8391060e14c4292853b01d22a845158933151601f467d430784ea1d143bb8391072e0c1c29486a2860f09d43a28777060e0e441ce839709ae0064008807d0c3e147c351c6a31455187e3bb8391073a008400880e90c3e28b4552893519f62a3230fc777073a15141c8839706d60d9c040807f0c3e288c49287dd01e2290467489828c3f0044010877707220e7407483970c3e299c4948a6319f70314661461f802200843bb8391073a03a41b58367010201fc3f287dd19f603c430f898b19d22ada67dc7dd073a0d9c1b28083010225043c183b10766249a679c91111c9187e07880c50c3e330c54e461f8f061f243e585951312265430f86bf1325272e3298d0e86f3008c00c87c90f961b1c35f84e113a50c1e26b839706f20c1c28f86a2860f135c1bc839706ce0d940418081060e2a845338525154a1f7455b878307620ecc525437987220e741cb837906ce0d94041808109e624945118a2b0a5214945138a2d00c21f943ee81e31472290408c8783107e0ec43e4881514421b1c35f8891067e0f4c5018a3504961d741b14307872e0c1c351ca6b076633ca183c27509ae272c3518cfd018a00840088391073a03a43b7839700460064294807d060e298c0308cfb0ca629cc662c5e5047a182a183c01100320e74294807d0a4a09d426b89cb0d4633f40628021072203a41b5836906ce11d4040807f004a0c1c397862d1fbe073c662878319b933165468cc5131d33763c48d1293971a8c010801107220e74074836b06ce020403f89cb039e3372183c36706ca020c04083b10a4a0c1c6898d3587662942689c7dd0766297a183c36706ca020c04083b1002200641ce852900fa14941c8876f09ae008c3e487cb0d7e136439b85e504860c1c3f283b314ad33f61ce839706ce24a449c89330a4a1dae49a87e50fba24ec4a087830d7e1f22351c02100220e441ce80e906ce0d9404180810d460ecc3b58cf386ce0d9404180811576293266ec019002224e455f8993018a14a403e8a93198b018467c49cb804200441c8839d01d200644e58939157e0314294807d1526330e0308cf2939700840088391073a03a41b383650106020435183b313961dae3b5892715771e241d8476b818a1daa4e5c36b06ce0d9423e84750106020403f8a4d07621e3c2cc85a30b9e07123b5c39d06ce0d94041808100320044294852500fa187c5468a470fba0ec43c78a9c8d470e741cb8019002229ac4948529018a01f4531861f80c2191c67d44d784ea020c04084f313961a8c4e3876b1376187c4d687dd0e8a273c3bb878306ca0d9c1bc839d07221f2c3e483b1123a26942b886c70d7e) (ReplayFast.packedGroup 6 0x441eb85d50ea20d6c1af838b19b6132c579878307aa1e8a13ac26303c225d406d893d04ea06342b589d29433017c05049d3810602047f58a5b0cca29fc1da89fa8ccb2b3c23e8475010602041c5841707da0fac57d859f132e15dc0ed85639cde0e8c752427584c607844ba82710406080413a435d8ea21e9213ac4cb0ea23372138c08103250786131835d153209c4559847d01020084008815f03c20394095853d159e15bc2b182751cda05ec6b0427582de05946ba41e182be098c1ae8a9904e22acc13a847d00fe07842b785d50a7a24f4061866502de35346a38d530df6077c5798a7f13970cdc0524665810238340bd8d4483c3098c1ae8a9904e22acc04081e1057e2aec26b817502c2358226bc08115cd0afe040866483c3098c1ae8a9904e22acc26b84f303a207842b18acf0a7a148c49e8ac3070a030c0798115107e20544638ce283c30784131835d153209c4559834509ae09d4011801913960afc49e853d071e14ac0918a1903e6339c66d84cb15e60fe435f86c713a528665618acf08fa11d404089970b3615d472c8e9502d2372215fc08300fe030c67b8e3b1bd2353c1378e3f1ca227ec37d82bf15e63974197870914320b7472f41e184c60d7454c82711566135c04184f300be07840e88133127a0e14061809d023620fc40a88c719c638ec71f8d4f056a27ea671c4f30ac62b3c29181f70ea22b0c4cb875f01e63e542bc8afb19bb1e0c3d241e181020784332c563159e14f449e80c302cf059c33241e181022aec0f08acf0a7a24f40618ae782ce385a0f0c1e100ee24f255dc0811aea389c0b48e6c87af02040c7435d84c609d426b83d7127a0d74221900114630e3c4c8c34511631d441ad435d84c609d426b827107ae24f403f835d025602821aec38f00222acc23e807f004626444ba875106ba09044588a310ade08240504a319396158c56788f70412176a4e5c0811cb63a5c0b48dca932301fc0fd80a091cf179430443d78022110c00c810900c201f4692806107ae2b7c3aa88b18cb2191c5798aeb0bca0c1e354860884ef17540504271868a098c26b827508ea020c0408025003200442798757060e14cc297851b127a2a6421d807d158603cc030875f19fa2bac138838b06b612fc0708975070209dc52d83a987ce0ea21c0c0811a02338c0b88d3684ef19643298af315be28446758a1906e20e02138c26304ea135c183851b158614bc54c84750032009421d80110a6601f449e806119fa2bac3af80f30eae008c2798a7f04ee2bec3ed83d915e628442b48a1904960c4413887a10d5227ec56f82410446272a138c3850e5e1e243168a5b06d20cfc1b18891102a20fc432811704e221e605f821f06b909de279827509ae098c299893d0a5e2a6428d84750032009421d8ac301e6004403e806119fa2bac53f82770f0623dc3e5427780c20dc41fb83f91a5a28644cb8af30626092c0ec865904ed0c1e3ab834504c6135c2798acf10f22bcc1838ac30a3a14842518a99127a01844588a7f0996078c3c1873711ce0fdc1fc8a19132e092c18880f104ee191c3298aeb0bca2b7a473c06111121f244cb86bf0d8e03c45758a19049a191c18882769163098c43c86a315e52226040807f020633a2351c38b0eae0d1401180110d450c1e1318879060e2bca43ccacf0eae0d143ec8cdb15f60e2c3c1835b097e1e92183c2630eae0d1426b827500460044183838b0d470d641ad84bf0a731e9c1eac6a904810e0619f838507160d1412583db06c6224440a883f082e0d6c0e880bf02290c1e2668757068a29fc26588b10f060c1c1c0893d01be0d6a1c0c6c714320f5418886bf15d609343c184cd08ea009400c844107021d7c567808109e6042407981e30a9614e408c883f102a21e44488f8f06c60cfc52d453980be11a2183c4cd068a11f423a8083010201fc1b3836b07621f2c52d859b038a0edc0f7897484c7135c13a8475004a00640088307099a098c1bd86a30a6a14e43a485310876289c492807d0eee28b40308369072e33f45118a350fca1f743178a390d7e2902351c27506f6098c18384d70d4628b444487470eee0e5c51187e50fba28e452086a91d8522261bd8a2d099a0094010847d095611fc01187450eee0d941b3839714461f943ee8a3914821e0c39b87c90d7e17b23b5c8f911cd1a8e1bd84cd08ea009400c80110a7e14ec03e843b124a289c0308cfd146a16a41eb8a308b531d1c67583690eed0f5e3298d2486f71d2c1c8877684c709d422d84d706f60d34183875f099a09d423e8475010201fc010801109e60d941b3836b072e1dbc1ce83d70a7614d407485a90d46299c53789290e860314079876b148a098c54187830f9615c42cd8f95038a231c0e88815107e0452131c75f099a11f423a87ad0ae60f7c2cc82631cc11dae041808115751a8e1b383650d461dac1d9878914a11dae0418081076234d2351c36b06ce0d942668025004211f425586a30e5e1dac4338cdc8ed71e0c68946a388ea11f4041808107621a8c2cd87cb1a251a8e040807f038a11f43d281ef0add16a618384cd004a008423e83d70a6a12ac29d839d0ede0e5c1b284d706f609d423f847500460064279876b088226442d489350fca1f7449d89410f061cdc2f686a90f4516a61b4836706ca0dec19e875f0106020407985a9154a))) (q (q (ReplayFast.packedGroup 6 0x292a392c0f10106020419f83db028e030c7328a0b053a279a1edc3870eb225444b6824b0c8a38da1e9c08100fe378471481a31c190b8e010801101ca020448e89ad135225f44a489b503b2051c0618e0c85b309741bc87830eb2020c03f84f307a60f441f983f710f61f1c2b8858705c624744d689a9134225f41c4851d067e07641ed884f1122069c1b182d905be3aa2171c78307a621ec3e3858707ee0fcc1e8825d06f21d6427983870e4a203c3b388fd102a2244171891b124624cc12580f506c50b8e3c187c70b0e0de428e82e290f71f142ed42e3870e0fdc1e883790eb201fc279880f0ece23f448388151026224442283630496281c4c081d905c5203e1b8807f0c66196c32286510e2a1aa45478ad70142117c6964725810601fc19e833f148a249c502898514420c440ec8751197632e465a87a105ba1c2465e43d384ba0de43c1875909e627cc3e487cb0d5a1afc36385710b0e38cc1c4851d07a61c9419e833f1406291450289850ea20c440ec87a10e1232ea1e9c07f135a26a44d0897d13860cfc1e981d9049e0d8c44883db902a20fc171ca19023109761bc87830eb201fc27983ed0fee343c4f987c90ae2171c2c386ad0d7e38cc1c4851d1c6a09744ce89a91342270c14e833f07b6093c1b18893101e21ec171833b861a029212ec7f70b0e13cc68783ed13e615c43e486bf1c6614741c486ad0e4a0cec19e825d0716280a392c75909e61c945098a53157e092c1ed83631122225c40a881311fa232c3b38f950cb62aac2978fd08e4b1d64322824d0ece23f440a8891118e23941b186130e4a134c52683dd1319280e3ac8a03146a288412583db0c8a0cfc71bc3630ece2244488c91111f938d639c87a49c671d6448e891b124624e44938933070e092c1ed8645067e03d41b18891112e205440988fd11961d9c39084d29c4f01fc50c4e1b8d7e0fdc1854e1780fe13cc02f806114c614bc29180a114ce29ac0e8820301e60454061895a99db08344e54a0d8186059a1bcc08100fe163c0e3425d804200643e487cb06f209742c78a0c93e7020c04083470f1e0ec2444c0c102cd147607980f11319076e44489eb111207843ea899d13fe07843ef888913ee1e0c0ed81e10ec214742a389d78e9e1e9228ecced07da1e0c3e486bf1112076c0f0807f003200444f989d70e9e1474707c7a100fa1c2405149f387da0d141c5837893af02040118021002203a43d381950d521c144f3894d13e608f44eb89ef018e38da676c1e10fc6277c444c1e119da34d44448df395061f8c569488999da076c3c185f314de0efc4444901920624022f9c1e1010602043ef87e314f626b42f98a2307723fac5224deb8c6619143288a7714e6361635f85e50c560dc43e445f3870e1e0c3ac847d08ea13cc1a287510f421a843548e8d14e6194439d876711fe203446f85f30bc2178c39b8a770d7e1f243e383f909b2166a676c1db19da0782687c08300fe0cb4687425d8046006435f86c704b935ae4b487d512f135260408e331c1e05c46a44ced81020ea467687d51ad626a44e78d53032a0ef44a44d6b99da1f7c3ea8d37075235ac6c28a5e9ad733b43ef87d51a6e35ac6e58d8587da008c00887a70f061aa43d287c904821d4435f87090e0a27bc6c286450ca22b5a6c2ced5058e36126e5c3bd12f135ae04082010325354e01080110f061e943a7875101d134de23f8af70f4e1e0c3558cf18e9a1e92676ccf1040233b2680cacd0fa62b4a676c3a919da2942678c3a914a202040c98ced877a25a2444c35d1459076e0f0876108fa00840088d010ade151c69b818d01d21d4467681db08320e2c20b83ed11122b4c3e98337159922263ef87d5066e2bda0edc023002234d46a987df0fc629ec4d6892915061e0c44487a3130e1aa40ed82411d1a33c26a9cd35004600444dd893514de2b4c3f0878311122b343d1898f0d5207641208ac9044633c2676cced0716105c1f689eb1a8f1f544ff4d3783c2340423e856f010234dc0c7820119d934de0f08d0108fa15bc0408d37031d34e60ed89869a6f11f42b78d37040234d269bc08108fa020c7f5856f1a6e294469c83b514dd34e623e82010add19ee33d89069a6f1f7c3f18d370f0608045414d378102020c7f58023002234e43cf820114f61aa41208d3706bf0d141af4d398102020c7f587a30ea2080469bca450772288a680c1e1097e12f46804d358faa1f5c5374d0f8d8e0c12680cd011a6a343c69b43a9810602041a383a89a6f020c040856d1fd633dc4aa83bd144134d604180810ada3fac69a808101063fac3f18a45077a256a69aca6f076a2942680cd0113d5344e43488f91209340667c8d0f1a26340268ac33713ed344e04080831fd6276c1dd89d69a1f0d141c5835a9a0315b44a64cfd945a25a467dc3bb14a133e63f189de99ef0f141dc895699e3020c6b582bb1d3933b64ef87e313d5098e14e8e6483c3098c0f08ce799ce28f2674c12f0141339e04180811fd6296c672c3b913f5072e1f581c4838f071c1b981ca957739a426bc1691ae105b655d818302da355a0b3c08102ce135a671c3ed082d0afe040819112ea031c15f84d695cf008c008823c93a71d3435486090e5e1e82444c3f9111109d64ba8a3d010602041dd8d1483c3098c04081e112ea09d40ca827504c607844ba83450046) (ReplayFast.packedGroup 6 0x251230bc08100fe006400881670c2e171c03e81c70a4614720e9c1db00c213cc0f0838905b2184c392825d03a6187c420c3eb082d203e0ba816102f235820e9c38908fa11d427981d312aa03144b085690a36168c2ed41d38182260c07881d30231184e0e8820503f2046c08c80bf01e20e044a280c113050b660f0838900c209740ed875909e62104422880d1026222c460890705b21cf43b3884f041a1cf425683890042004439280e50702203c309484f8fa6195c4e746138e7a0e2427989c70c2628e41ed8561018a148c25984a11581203e256802100220394040807f0c26171c0e3880f12aa0b8c4c1480f8dc20ea420c8cf71a29184e256870b067a2224062894906a208844a642d980c209740f0880f05b22adc3e98613155d1c962b582708c2701fc4e54381868a0e2c45842d9901e1c944228813120e07841c4806104ba076c3b0875900320044279874f0ad214bc03e827105b21b843e9865712f21d9c1c0873f0d1a29041a2838b06b2180c3d342d98ad209c41c482d912f22bdc30986a31112290216cc56904e2146c29784f3109e1a8c29788451026241c1c4875909e60b644aa895d0e7e196c3b3484f908a204c483883f102a231c1c48759010201fc1ed8ac10ece03cc39084d30ae215e40e3899485b3146c2978569108a204c483883f102a231c1c48759010201fc010801109e61a8c07188891456289c079865b0ece1c8416c84d30ae2071a392c06104ba076c0f08081004200444e789b50fa615a44e386a303261c92407c061041a076a1edc6570cb62a5a16cc4f30a361a8c28e8983145615e4269406184ba076c0f082d900c21f5c1ed472393a62b8a1edc20312f20f0c4ff4061901e076c16c85d503a209740f0875909e62a0c49489ad0fa60e2453d872314ce1ec41ed80611c2e298c41f81f70a4620544c38a6b0a3a231c2bc8f9487b71cf41c4875907b6046c53988450ca2204c48387668f630204061819512b51c8e3e98a7b07121d6423a8025003213cc297851b0876298c535865b00c203cc08c883f108a20544098891118e241c3b387210e461cec26984d514e61ec4213836314ee092432e8cea901f076c16c85d504ba07843ac84f3017e213c5418929135a1f4c1c48a7b101e14bc28d8a6314d6196c03080f3022e20fc42288151026231c48387670e421cec26a8a73084e274c32e8a76901f0084008880e909f076c2ea825d03c2008400887e10fae0e0c57b89cf1282184c407c20301c9184e05f875909e614bc28d884e85b309740ed81e10eb213cc16c8613017e19c4297851b101e1f843eb838315ee273c4a0884f953a2b1c32d806101e6045c41f8845102a204c46389070ece1c8439d84d515c6109c4e9865d15dd203e5418929135a0e243ac808100fe13cc297851b14c629ac32d806101e6045c41f8845102a204c46389070ece1c8426985710af2071c4c3461385b2020403f8019002206440ef895b1252059c061880f14cd077e04081910fae25044bc81df109d0b66040807f004200442e3856b0ad2071c07282630fae25044bc8ab70c26266a131c02100220394040807f038e256c533892905c6261a12ec1db03c20084008878304ba0b642ea85c70ad615a41bc87f701ca098c48e895b14ce24a4171c1d305c52476010801101ca1f8449d8971155e184e0ec82e381860f4a16cc1e103b6097404084f305b215c42e785870b1e0b8c309891d135a0fb46a9841703260e2c4a4888913491c964a489a501c62222309c1e103b613cc12e82d90b9e163c2b8858705c6184c39282631252354c44bc0810322256c0e9884f82da059a392c6570f06213c28e89d70e49213e3c183ed0102354c20b81930f4a0e2c48c874f124a059c0638930901f14bc6934725870e13cc1f687830eb202046a9841703261e941c587390ece23f440a88c70e1622244b08f9512c91c2e5148a0d12a9184e12e87ad1a6d0b8e3ac807f0032004427983fb0fc20e0c131893b1582389c07881d90232028441f807d102a14bc4638f95155d0b663c187f70f960f441f983f907ee098c17182d912521f8449d42e3935a1f844e342d981e20e24678875905c61f8432b8a45140e29cc19f824b05b10b8e3ac8a57142a2b6c19f824b0ca20b6639d8e3684c7261c3f0899484bb1e0c279825d0baa173c3fb87cb0f8e0db41e883f307f20fdc35686bf04c6184c16c82e30ea2261c4c183bf12fd184e3ac891d124624c449c838704961cf4322876711fa20544728f79126e0f6e35487a685c7175413186ad03a21d64010801109e60e2407882d90ea21d3407482e3134226d44e189bf134a031412785e30c6e0454685861285c7008c3a880110e9a090c39c838914060cf43a687510e7202044f7819507b603046a442d984c611fc23e807f004a008c010801900221e8435487090bda1cdc25585231ff1098e03f801900221d3c2978e0e84bb1e0c12e82d90e721cf43d283790f06020c04085c70ad615a43e58a671262262c4b083f307ee07645258a0b028e098c4f342d984ba0de43c180810042004427982d90b8e15ac2b487cb0f8e03941e883f307ee1afc17187251252246c4918927123224e4188814703aa1914733870b1ce11c9639289871302264c4c58945062219140ef80c31c421c2c71547258e4a07640e9895a8e4b0f4c39289570186)) (q (ReplayFast.packedGroup 6 0xe343a8835b0102020c7f5847d08ea0f5c1998419082a04ac1b983eb0b3e1994070818d0be61cc43d246658cd619946548d6b0faa0ef44f5466594b61f5452845f3866615342a3867f09e2117c7ee44cb80c203dc1a2838d0ea20d6411b835b0102020c7f5847f08fa1aac3d387a3097e1e0c2b7873f01b6063426581f114b6199449e44cb8be60dea07bc08101063fac03080f707361d143bb867d0cee132c392480f8f96185c29bc3f70db1132e04080831fd611fc35587a30a6e1e0c3ec89ff14be0ee452041f183e22b3457987e314f507c666d84cb0fbe29ba07bc0f70102020c7f581f10a6e1f7c392ca3914ae0ee44fb453794a214dc51644cb8fc21f8c56640f78102020c7f5806101ee072c26587250fc629441d98a2c8e4b291451183b913bd132e52d8a3d076629fa0f0c4df08d1072e1c983ed0666105207bc0f700c2008c00883d707260ccc20c841506e2072c0fe854d0cfe0a4c38e86a90489072e04080831fd607840e543d787ae132a07bc0810e9e03dc2b687a50f4e064c3c1872519ce08041eb473f9a021f7c3ea8af68e4b018423f82d88be701fc1458285014507c652d8ce5147903de3a7808101063fac030847f01ee07c43c187a303960b661cd8777049319f433b86aa83e3018416c84cb07361ddc33e824903e229bc3ed8acc85b301841c981cb0eee19f412481f119f9092652f8a41077625e20f8c7d9147225c41dd8a568397296c51e83bb12e903de07b81cb03c335ac0f08a2d0faa29020f0c08101063fac0f087d50776297a0f0c08101063fac67d41cb80c20e4c1f68331082903de07b8a2d0fc6288a07bc08101063fac07b8a51076629ba07bc08101063fac67b8cf880c3020c04084f303c21d6403081cb03e209243f180f705b20f5c4d68783070e3fac522853914461cfc3b388ff101a222c2f983bb12b517ce39f87e30102020c7f58a45067e26b41c3818f017e33e411083508a7311f41a28751071e0d6c3d280db01be15ba16cc1e104921f540f880610106020416c85390702036c7f58a5f1b96351a183c7590e7a3e543b38911118d03de0f082490fc61f543ef81f10396018431985f301ee0b644e786450ca22bbc57185e50e9a0c1a07bc9c715ee0f6c29580f68d471c243d04539810602047f585388be70f5c53d89ad0f0637aa29cc7d5072a105c1f68a4114be0ee46a34249839609242f981cb03c201840f8824905b22b4c3e98acd072a11f40118011068a1d441c086a301b60d642b785388be728b41d48a510a6f0ee44f542d9872a338a124c1e1039626ec1c380610eb213cc1eb8a6f0f061f8456682490be61c9416c8767120a204443482730a6e28b41df89ea8a6f087c1a28751071e0d6216cc3870eb21c7c39c873b0e7a1cfc5648aa5145a1aa42908537068a0e3c06f83570f42087c25b82730e6e21942f28815159634ac472861483e3072c03082d903e2203c537484f84e60d8c7d48864901f020c04081fb12d20edc7f58a508e4b0c5c4f545f38c6619143288acb1b0a2b22124c08300fe0924126824b1596386c50741f183c21f8c16c806103960f5c0f8852108fa07ec2b785f313bd07c64d683870f0607443ac847d08ea29ac0fd81f112b6261c2cd857501ea1f2c1e883f307ee2914503833f028e092c0d283631fb2214233dc0f51f290f5e69a8df285b3081c030416d9482031c55b416782da059a0e5c06103c2072c0ff82d907ad187e1f989f285b302040ff807f0cf6071c293853d0a6613cc05f80db025e0b6439e873f14510b6616c87590102187c4da89b1137225f425080f50e4a203446488ff1f2a13543b3844f19fe067c68147258102230425985610325187e16c87590e4a28a45138a2b0cb6128430f47258e4a0cf43ac80810326158440783511116223c406881311fe230c3b384b30cb61284545480f8eb208844f484a10966230440688ff0ece196c4f14725867a1d64543865b0ece23fc406888b06a208844f3467b83fe02042e38191025e23da16cc38706fe26920e5c4f30396018429982d912c2149c4b284a103c21cf44a483870eb214f44ae865b0c3f1d9c47f880d118212d216cc06104120b62268c42709a90b660e580610a4e14f429981e109a20b6230bc7830f8d09763ac808100fe1cf425084b3117e20544638def04ba39a2309cab70fae299a16cc759010201fc27981670ac2171c0e384d712fa262c4c4898d070e1cf416c44d781020f4c26b8d5102c6386226bc08100fe06840cf8dde89a304bc6df42d98cb612843b384b311fe076e48688c0839701840ed81cb1291076e03085270a7a14cc0f0875909e60e1c0e5896112ba259439e865b0ece23f440a88c7041212843ac81db084e25b416c894501ea3e542b8857912f21e0c3e387f70d7e256c3f0897085b3020403f81c701f2163c0e2897907d61f5c4ad425d81ea068c7ca41db810201fc26a84d101ea15c40e38944839708240e5816109ad072e0408d5d041202040ba8e6882db02fc040816d0102203a08bc67b022d018612e81db03c201840e589410fa624ec03f8cec8397076c030820d1c4e072a0e9c56b040a09c20e5c1e1071201840ed8021002213cc16c86130e4a072c05f80e301ca045c1c5851b082e0fac28e41cb83b6018427981e107120b643098725010201fc1c081d3022e03bc07886170396) (ReplayFast.packedGroup 6 0xdfc0b382750416074c13141f9813e03cc0e98061004200440fc867705b203ac183827504c71f4c131437f92ea1f4c4bc430780c203cc04f833104160e4c20d83730a710b8e16689fe85b31d341c98345046e0d620fcc06101e60e4c04f81d3004200440fc87d312f2098c10582d901d60d143a88359050a106216cc081070205b415fce231a96058c709426392f2020c0408021002203941c08a4107763fac52f41f983a611fc23e8475010601fc010801103f2066415f86d5060e098c072838105c61a0429285a30a760dfc55b8a8705b22a8229dc47508fe1b540e9895d12f20b644b2437f810214ec26b81d10cde0dfc70a86ef1c390dfe0d1837e8cdf398c3778e528a77030c063892486ff01fc6f08d3b0baa05c46f442e380420044072808100fe2bec5598975127a21ac1bf80c31c3a37b40d18e62857f00440e9808100fe00843368ab312ea0afc072893d10d6030c7228e130346379215fcafb033211f423a80810a4e082c56185a30af23a146d481631d6507e6040807f057e19b44cb81f907d6071c0e280f910d50afe00881d308fe11d4041807f00421b54131830701ca0e041718a1d1282290455b8aef0d620afa171c1d3060e0dfc17184430d06149416c80210022039449989651542030c724437f8d661abc50943078a7e14f434142e383a6020403f8021002203941c082e30a76265c43581f9038d0b8e010801101ca02045138a8712ba262449680c503f238b46aa81631c390b6623a802500321334220801103a6008422186830a7e03941c082d9142628d455589390d660afe0628e4884c70c9418240f381e6027c030847f08ea009400c8263057e261c7c98a830fa629fc340866d0a4a298c21d8a770daa29ac16cc4270d5e3cd215fc26301e6027c030847f08fa11d40128023004200640cc82bf14fe1a0433685250cee298c21d8a7714d60b642138a830b4615e479742bf84c603cc04f806108fe1f4c5418783057e1d3c2b487a105c6173c40786630d550b8e28d8a6b08ea0064012852f0876298c29989290ad21d3c3d0847f112e12e435586630c0617ec53b89df0e6e109c43442bf8f0618cc23f847d004a00842798a67057e29ac25580f505c615c42e3830706fe288c3a887a10d560d1426ac5fb0e6d0b8e53382bf14d61284012802108fa12ac39e87610eb218cc04084f3101e1b8c33787510a92288c1bf876711fe203446084b1096a158405f80c712b607fc0c842bf8e7a1e0c3ac863309e6149c2c389290f96185c407838906e618743b384f111fe127c40688c1096212d42b080bf0f61098e079809f00c2008400884f3111229fc3ac87d315061e0c7c9898704c61ca439c874f0ea21d345338a2314e60dfc324876711fa205446382bf0f96203c1b8862d084a0b8c535852712520de607480c51c8d0b8e07a84a109a90afe2b885870cf629aa131cf93130e187c5228783111229fc23f808104c6298c32a82bf0f96203c1b68371112221942b5895b028e3a1a15fc5c70f49098e297853d1252098c2e385cf0ce2225a131c52f004a008423e8523095614f43c1847f0f96203c1b687370bca21942ea856b04c503ce04f806108fa009401087e101e61e0c30f82bf1112296c1bc852f0a7a148c255886b0f960fe44cb8e0105c521ae04085c70b9e19c443542e3911224f4559878308fe008400887cb101e0db439b85e510ca17542b5897501ca0b8a432c78310c90de615f88890f0611fc445825306f217542e787cb06da0fe44cb888f0f421aac448c475004a00642f28ceb0e6e136c21d488f9532020403f874d15be192c1e9ce871c0a068c7a7437991162a6430f8a5b0f0611d40128021003200441bc8997111e3f7c21d87cb0c2e146c29384db06da188c559893d0e6e07643a88a3d01d203141e9488f810218b4675872915be192c447897503aa051c738488f88fe15ac432488b901e173c2c3858f0cf122261cd845a8cf3006423a843d010201fc54c8aeb1586265c31f84271d723a2c0ce8e08857f1e0c23e8475010200940108019057e1d3433b86630cf22a64575843d101e171c2e785870f422b0c30185fb084e27ec4348737095612e4435c167111121a60418cc119620ae466342bf8f060204435853b0a5e14f43378ab3127a203c2e385cf10d219c40c88751057e1c2a407c78308fe11d4407486b88fe11f4012802300420b64336861f14b638044354889832225d2435c78308fe21ac2b4886490d71e0c23e808100fe009401088690f961b8c1fc84ab132e149c49e81d910d617546f78e6903463aca435c47f10c921a623f85c710cb1aac3d046e38f061f2c30b836d0c321cda16cc7830bda1a0c3a285310a4a12ac16c87370f420db42e387ca81e71f6c3f0809f00c211fc23a801909e62bec1cd87450eee1a04336853f0a6214943328633153a10f436a8aef12822adc5638ae30eba178c3a084a1084e03cc26a8f35118e1b8c40a88dd0be10b3643582cc8e4b094419283008ccb19dc3bb45f395e62bec3ec8ace8a7301d409c44cb896e1cda0f0c251060103de1fb86c704a20c2a070c39b0e8a19f43bb409f80c203dc265809f0cfa0dea04fc4cb00c203dc1a2838d0ea20d641ad847d01c21e0c29c87a50f4612fc2b7854d0a8e063404f867f05061c240f08616813f01fc03c809e81c3132c07b8061068a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3436d45339ae217046d2440f842e0902204c409081e0dda297c34b069200b228ec51d0b6e1704760451d9ede16ec75f44d791ae2212268c1b70b350a46148812d00f9132634a8480896b06c40da8376893f1684238859c87a711cc23d859a86b303fc27542e387e6330a166c34501b60e3c1ad427580ca098e4168909102d073e1b58367039d09761f6841483ff23ec40d41f99222243a0f1c7db0fc22bea07bc39d1f5903ce07b8a6f01e624d207bc1e301ee24a20f1c1e31a7107863a4867d03a5077e1f687f5083507761b583670389074e1cd87768323068c0a4417186e6106a0b6cf9d1045059e024842d0112046e45388fb106104660e880a481ef077448d40f383b2078c4c7409f80c2020c03f84f3013e03cc070811b04ba07442ea85cf041a0cd410480a300be01e454c816714c624b40ef87590fae0e0c0788a8f153a046407b86170d7e20fc50486ad15262054127863711ca3de20b3ca63153226243eb8f931539046e079809f00c201fc08d85d504e1046e166801100c203cc070809f0042046c0b6817112ea059c26880e482e302040c884d10ce105b61018ab312ea0c1c0b68209018624f20b6c0811c86352c0b88e128237018407982cd013e046c1c4838302da074c199841883bf19cc4e9416d82da074e268892882db082c131411b859a03cc04f80610042004426b85270992046c0e983930666039410683810106020403f841b02ce1c2c1f583e907ce2584062894512a2255c4a6829d1c3e38440ce8de28237027c26b8527059a020408d867102ce06444ad81df0f06161c3e5887b0c2d046e166844301e6027c030847501020064279811b14ce05b421e866913a629cc3278f4d1d0e36ac0b8820312b505b639e875908fe11d40b68a730c9e1d9c47f880d11be0f4c22c8a770bc617c435087a68237027c2e784c909ae0b34079806108fe11d427987d70236184c1ac88ff120a203440888c111be22bc13a82e303c22b8c0b6c74d02d9078639e844301c211fc23a808300fe193c1e9845915de178c2f886a103f207fc38c81e10dbd116633481d487a71784394872f0be21a843d042e3888611d4040807f003210f42718669039e274c4cd8ae30c9e0f4a13ac7d7088611d400c836706e209d4212843d0cd2274c571864f08b2017c19a829684eb0dcc1b3873d08fe11d4278849f0e561cc43d0816d0d422b8c4ff864f077e12d42fc88791481046e2e781d1088611d400c84f30f063e4c3e5861706ce0dc41b986bf087a13c4171872b120e1e8413a88130e0a211414b805f0236046410180f1128a030c4c544c9813e135c29382cd08860184079847f08ea006427989310e7a098c49487d712821e0c2c387cb0c2e0dcc35f843d1272132427882e30e5623fc3d0816d101a1a8449b88df0bc617c2131c0210022074c07282631231135e22182cd00c203cc070854909a30cd47fa42e38eb20d643c182e309921d9c39c873b0e7a1e843548aa8899318cc4e984c886b31d6455b873d0ece18cc327872285c719a435f8298859b018407980e1013e14cc12e820d059a24a449e87d71282187c49383b512410b3604f825d00c203cc070852f041a0b345318a990fae2a7430f8a47076a278a166c25d013e018407980e10e9e15a4297851b08ea11fc00c8025087605b416681f70a3a01fc051805f040608341718a7f12ea03841e189fa85c707443a784f30712046441f8845102a204c463890706b20b8c129862d0e5e1e92171c75905c61326321864f15ad0d663ac86330cd20b8e3b387210e762b5c2688abc859b018419a80f284eb1e0c351861684e30cd4052425d80c203cc19a8cee83ff0ccc142828f03fe09741668a630fae2a6212ec9df0fae27ea0ffc2e3153907e638e871506521b7c0eac2530c5905b635486730f421c7438a8783065207e436f40f3813e0184079816d14f60754298874f0ad22bcc3eb8cdd15ed07560798061013e05b453d808100fe008400884f3155e07fc2b085d50b8e15ac0e38971132a075413880bf01ca14fc2938af304ba2b02138c08100fe071c4ca8abb09ad07fe0408275032a09d4030809f08fe0084008827103fe03a43d38345071a1d441ac82370d5509d60798061013e05b453d8081004200444b8827502ce039429f8af30fae2bdc30f8f9314ae26540a381d51cd109d607989710106020418382751fd6295a13ac09f01e62abc13a84c9028e07dc4ca44c981020dfe70a84871a890c1e01080110256039213ac0c3041224ea0b6c0830102008400881d312e205b47f58a57060e09d410580e507020eec51c42758f4e11fc010801102ce09d407543078baa0cc420c4263841a059a0b6c5330ad21d3c0e9847f004200443d287a70e6209d407184c881e7027c030847f0042004407981d302da1d3c29985690f4a1e9c398827501c6098a16cc3e90e4909d616c86aa84c715a43a784c883f3094c675416d80c203cc1c9809f02da1e0c1f687f70b9e0cc420d416d80c203cc1c9809f03a611fc23a8083010200940108019002207e4444816d068a1d441c082d91fd60d64072853d0a4e082c355843b0832105c3d1827907d61cbc316866b0fa619e20b6c1d306fe020403f8021002203ac13185d50b8e071c13a87d302da135c4cd4275810201fc0e38ab3147a265c06384d684c7008400881d301d6) (ReplayFast.packedGroup 6 0xb2259c19f029106f6029805506ed06ee0de81ba894302cc47c815b037a1c820edc4a109a612cc0ed88c8950f0fcc3c783aa924b24940a44a8384360dda53fc01d0485294636d865d0dbd12be2578a5094ef0b744f98a739f320232513c41f144d29be351883294d700ec7ff48e38316238a533c03d00fa0a0c0524a5f80b60dda52bc0ad0195294e0d0808894a3043c0654a4d8166291601d84bf025e0392520c4d9095528f6347891d8102247251cc21d0bd9270e4e18736946b09b47e64a2d822601040324a2b821a019246fc48f11bd28a6169808a944f1a3c44e4a23907a20a2510c621087d28763a583910ef1284e17382a8941f068c04640e381c61d5c0724a0d8d261a4439b4a0b81c603943ab8d16940f1d541af4a05815a05a40c84a03843a182a4ffc23d0482181c1ad49fb885a0b4430686d893e70ae448449ef899e10aa484c213121127ae24086931f8127a644387370d2612024e9c07f092e26ee34789ba939f1aac3ce871a9397136c25548f78d1e123c38288f6938f243c1318062938702d425549bf804e0902309c61306b503b6216811b1f49039e076801301cd26ee474886c9373154c2aa8858936b1a5415449978c0e17fc4cb49ad8f2e1cda4d4c6a7090126962ae873693430bf47f9486d8f3e1e5c443886d0e6d266e30085fb132f221c2b787970995248e0b48922932b068c0444993806e084c0428fa71f5d24b61698983105e20947de892d0109263e4118084931b00bc4bf898b9f4602124c4c803130f1e0c3e7498587e61e3c3e744d58c0213524c1c2d31f4926061688fba92ff0b747dd497d88e61aaa4bcc68f12db1c2435549578d1e1c143554955892a167a4a0c2eb1fe504c60988f9e927b0ba41bb493b8e22180c3554939842e0ab249bc3ef10b124d62be88af115124ce10e87369263229440b492d800a0a7a494c7bd0b3105fe3c9817e820303f4080802c924f3e8404449258a7620cc0444923815a0522490c213053d24762498fb2923701440164917873e0aba488c817114a10aa487c0411f6d23a610c88e8921b175c2a5490b830e23e2484c2dd053d10be30684cd085d241e10a802c920b061c4714129807e04a2481c0ad029923f6307842c91f710b435c8891115523e6059815691ef187436c48f180820222477c48f087523a62fe86190bd9239624880570129238e05980e48d371a6c15548e183460644003808891bf187421e48db8082208c7d0808a870b00bc1c244c981061322148c03b05211c96249872491af12347ef48d38eae2c52451c517162518563ae861489a71d7c26947b58ebe3e523b4c7590ed11d963ac87648ecf1d643b3475b8eb61ed23dbc75b0f6d1ee63ad87b88f671d6c3d943518c6e3dfa19ec33d06a1187e0c3861e8e430d1c390481181062042339c4930ce5214e45188529013240c40448a19206238243bc8a110ed20de450883690bb242c42e48cb91b6232a467c8f911c5231e48688de9187235c48b489f91ae227a006c8fb0019229e47d88a6900b24244024895921223a2449c909119d0d8e44a83629013224c1b1400d90120032402c80500191fd6040807f038d0d6625483588ccb0e6c33241b3824606ca2d4c65f0b51072e3fa81ca918302047f64159810205620aac08102a9056e040815a82bb02040ae42ad81060ab2153c083054d110620f84408873107c21c47f980fe3e2a04ac07f01290ec61a383b0875f0d1c1d743ab868e0eaa155c08305550abe04182ae8553020c15441578102055a255c421095502f61a580bc86b70d141ad443f883e10fa21dc41f087517b621185ec8e73020c39c40e18ff2038204fc7d1013d01863e880608a4314847f448bf8cee2c62458c8ed115f23bc469412986ee04a41a980e2913b123c24048878aa6221a30fc07f0c3d2266238856e912f0bbc7f7489191ae23c2427c7af0d75134624a854f0b961342309c03f04810136026804f06ed161e0418612870b161c0328385109d223e249854f0b96166a445c03102220192410c8a1104121ae041869b05da0aa2123c04310d508fe1238015047d06ee0dd8376910f154439b4885910a206e0bd881a910b35cc0b78e6a909b202c426487b86c6228c44c48499216212239cc69d0e7121e6346868b0bca18c2412c90b104921b6210848090d7044c2268064907700bc41d45e181021782434c3471f19187e0d5861e90cb1e343e543ad9f9e0c8a17cc2f906ed05fe1a383f1075905ce0b9817b02ca05fc6b0417390ca06140b98d5690cb35d40b78e6c90b71cbc34c862d0dbd21661a383ac90970ff419048478d3e1cda422c8a1110d20fe2518736907709bc7e64839803a0902416c01d0479206e0b28d5e902b16bc08981e680d7242c41c406980d6000403440f981f23f82409c8fb10752046211869d0901203e34f869d0e6d2036423890910a91fde450885a8f631a6434b87368f430ff40f4476d831a15ba39cc21d055d1c963e2859e8e471ef436d47218f120eaa38cc4230e6d1c56485889c8e1b0e4c20a470b842e08f2371c12701c91a8e47788588d0721b4484887e8cf7153c2cf46798096029a339c54f0f7a17242cf46718d363fc2337c0810c3f02cc7f646138d360aba2f0c0b30ab6055a2dbc4d7117516863b687368b3b0d341214587805e019a2a4c1fb0a9914ee477884a8a73)) (q (ReplayFast.packedGroup 6 0x3eb273fc0db031d39be14182409cdb0fdc3e64e6b87de1b6a731c0230022287443e82429cc321bc1504a7394e624223adc7f51b491cfe3c0875a8be71cfc2f9480985760b1c77647f5890e3ce23bdc74b0ef5011e0228047101103ce0e887f501e5397e1c8835a8ef70e443bd4e5d87221d2c68b4e5b9f2e08a272cc2090add24b615a892c9ca3107c2108d1c9c930c847e780849c7f3ee4024811b11f938ee35e88b10af538de41b88d89c6b00ac1544adf95be0c82425c2c1109538ce1098fae9c5b099c16183229c57084c1514de38582378a714c90f05ae3882713c2d31452388656f831e9c3f11e436f4e1d871e0d5a403c213063e201c4404def80ae37ba70bce170115386e26f8d849c330e8c15144c3809223f2071c0b31216157446080e30986039241cc00f1071385e41a88910d75385600e8143087922ae227860f1bbe22ac44886b6946b00cc51a4e11807a103a707c6b910ef21dc4794e0d80a210f2704c5e50c5106a6021844f1f9a24c447e40b7816e06a40ab4e0184f6085411e4df38c0e17fc39b4def892222ec4598891112615fc2bd8199099a025422082d10c1a1af243dc2dd04e90f7619f83dd10f537b612686158bc618526f5c6ff093937a63478cbd10ca12026f2c60312ad27ee0248fa1114a27ec0454de387fa0c8a561ccfb00922b0c456442b889a010c2678935085537860bd80849bbf010c21642a7842e0a9a587c589161d297e2a784c8822b0df408a47b581ea1ed2510c05b144124363b8890c80b3016452f4dcb91c2208a6dfc5bf093936162a7848d0b311c36198870c9aeb05bc4704d6b84e6355e68987669aab085c1224d538f3e354669b8f409a93208424e4d478e02127244ec41f113934ce02b84910875349e1ca84169a3b03ec2764c8d808627ba61fc15b02ae0fc41d54c03834623c25ffc18117cf0b2c04240f78a7e03da2c7c58f1a652b5e2768ad709d50f1627984eb09f10f0e10a847708fa00f4027802c87830f0c1e283bd187d0eee1e083b7168e0ecc5a543b787820edc1dd8bfe97c732345f3863d17c5249e020892700cd2ff615d82cf1e112efe0d183a3177d2fa65f48d59057a359a5f4c2bb059e39fa1e0cb4917fa0f04601479b88923ce2285c79b0a15093e125824f17d13246026802c84eb010413a808a98ef34746938d1e963b2c746d64c6f83461412470cf9d1f42238245cc53b11712c8603c829490b317ec4434505806a1412285c85908f6142c1564b1d890a368a58dc0ff0059142e1a4850a8a2b14546e04b11890e3cf2586c48b1247121c7a0485988f615542a9834710b20bec4438517843a0aa228ac4851ba1141649181690a0314ec414808489ff121c79f44fd89fa14142808b0f09fe2c42280c5070a0231da282c4fd18da2c3428b8c6e89fb13f42828b1b0a262c72282c5190a2a324227ec4fd0a0614145904d45890e368269dcd351a73121469bc4871b5934d67a08d2d8916368a695c4871b31349e2278f289a3b111c22a8d1c98e331c45ef864d18e934562288d2697c33cf40d18e02920334545f048f5920223d25cfc645173d323632b86411905322e31f86550cb22fca644cf3f090e36aa451c04100cd142e10e888689f7016421e41919f36064227cc4f91146142c28084fb1919142e645850b1921228e28888a30a0e3222330c66119d5349e2238f2a9a2b345469386590c962fba693cd1517ea194c64e4d158caa196c3278bec9a1f013403e4be197c2343c63e86511909343e326865718fd2f865f28be70c922f82685c21d055914e63de85389a0701242164d0182b62c640ab4cff8f5e15fa67ec189118133ee2678cf9809210aa67bc695055933be021842a8a5b117c03e852d087533b612c862a99cf0dd431647878ab605623c2c7850f0e1202672c39d0a5a0502671c00f003a091266ec2d50541237e230805111bd336e1f38858840b081420b46c78fde0fdc3638d08998f1d443c488591fd60d9c1f78ff31a2d330e3a882cc822b031408a4cc199822f9c5f1863717c1330666086510c8a31ea660cc830c7631fa65ec54f1977124c24049258092249265cc789055932d610b847b0aaa154c7f882ad05d221623e7c3f90f9d32c6255859c995311cc1e9c3d30b320fe43e44ab7956e23e258cc3f10e412bae2a78aea962b11ec3554b1383122bee2aa856e925311ec2b745c98b9224a2515c031145504d609a812306ed24a62498928924f249c40b4af7830e06bc47c459d941a1aaa067c59d019d2bce41b88bc9043208445e422b9056208c43188a5085a190431a822a95df229c45b4aeb892a166a4aac1b712a92b8e18f808d15bf3e8443f4adb8342023256bc48d08792b4e00d807c959f156c0e647918f221202565c68f0db517860df85e095933eac1154911889a2442563c5590d3e1202561c83714a52b0616b808c957f014420f845f11ad2af616e8fa4829320bc42481488e9f15bc3a787850e6d2aee20f845d11ad1e3e05684b287e71e3c1f987c8956f0fc40ad4ab385ba2abe7da89089557010c018844f11fa24c4515413784be08a2092c137024a0dda554c4ab0e6d2a961c7835a954312ec5064a9d8a9e171c2b742f985ee0be20e0c1c103860dda547c4a909d92a2e0c580b302b524461238043099e24423c8c15b0f220eaa464c0b509a713942554235846a) (ReplayFast.packedGroup 6 0x9ca85cc79b1a3d42de2438daea16b122c7a050b3890e3d0a858c4871e5142be2438d809eab12247aa50ad9242202c4158084a15736042438ed69c1f383c49050a9890a34b2853c9d9044a27c2852c03902ee0d3c06450a381f613ba850c2cb05763b3284fc34f045d42767178d4b00723602717c037006a38ba84dc2eb1369280e2118479140541be01e906e985f1ba44274c2d82ca35da5ebcc2d17ae191461750998756057284bc6eb1ffd3dce2dd8f72a12b12ec05a80e4a1272f8c6428c810c8a2f92848c1430c253cbe0288f2ea11f10042e181e89ce705bc0bd8e72825306340944acf959e056a846c4b70955422e2a7905aa1130a0413c8376a10f0ce4185c36906154216028845f00fa074c2a64cb9997206b2185c3670615420e1068338a1031d143d249c38f3e1e5c4e14e198426386279ac54f031a3cd21f8ca8b0cde0fc47608720a0ff1fec10b839f047a0d341e44cb1962a32c283ec461087541ee3ca8736a0f31c444be507789721cda648c1a319fd1cbe0d08fc68bcf0a0c01e906f0106384410b823d1fa21d5430484230e5e179c0d682a901660ba464850258c1a409283ac3ed0db541ce7cc82a0a0e33974074506d85e241b2824c34b20910f8623183e0a0df0d141a4823ca0db0bcc1bb4d039f4a1ac4681506b81761cda58cc66f16322a2a820c3452081406e17685868e271c4c80d5069914a33ba6b5c3871ad52a963aa8aa4a0cf014421f50658c361d1a708c2831c2113a602c84e90881418e2888766a0c304ac0c69029897e40a216fcd190db504a62aa80b7031a00fc0408555121602cc09440898082208c4138fa103fe022404582df00c9417e5c5849b1711417649b815c99f720c44538cfaa0b7137c246859a8c0b18143a8823e87c31dc434642df81e20f8416f8384899712f42654fdf80ae10ea423c163033e3f7a250c18b0aaa128239cc2af0e72211a82cc60d0d1140062d79000819f002c10880ce8f4316bc3d0505789561ec282ac3a31cc1414e0c585e0a0a306240ac504f825617540c6820f1d1a039a683c1890aaa341a058c0b109e140c609584bf2061413613781a8a097108c10c802ca0930d1407442fd85fa1fe2823c55502b941160fc87b2a08704bc25f854c8d3f1a7c154504187160dda81fc215043218c281ec5c5093940ee3b9854aa073062410747258b96153c39250378746337281ac495036e0252819c3a318a940c60c680e4a01f1244807502f842e0aba816c1ab19f90a4e1288292a0570fa420a50299d16039a7c6c1990cdd20360b28f8d101a3fb27ecc10f1fb1220e3518882a03b0fb43e644b989724072813c4cd19dd409616886d6a047189c220502182ca3e361d18f8ca03f1dc42e98546a03b02d451c501b8ee21a12809d01308d9406610c85eca02f0e8c0a5501187fa404280ac4030f5e1fa2809c4df0881404616a82b30641403e22e843ca01b0dcc1ba8302a017183c7e050098076047405880e4a00f0a1c13d8376a00b118c5355001899e3f327ffc60f19013ece01680b105f103f607e8fb29fdb067c7f64ffb8b8212727e8c03d050e3f427fcc02704793fb60b287a09fd30d640164fe185aa1aea0e1c2ff03861fe27efc4030b6a07a27ecc17703d93f461a9823c9c771ebc71d4fcd833e15f20acc55502b138062ad8e009f830b5435c4fb387e205440e44fab88060c8a545c55515153ea620081e89f4705ec0c08e249f3f01fc025803d0a5d08d611d8234937f004c4df4f9782ba0d2c05d8a0c9d970aec1658ece9d93065c70081929a0f06ac0ac4d059a0a1bbc6834ec79d9616c476345a78b4e16e47644f95833216027c7c335047d3e360cf814a9f171a5417582aa9f0b0d2c1a3815a9ee716cc2e28f72934b085c0d6416d82da053249bc55f134906b61568937055104a60d6890702513dfe26d87369ef3005c015823c9d67173c2764e63892a0252700c0b302b929ce3aa8d1694071aac3a6860a830f1a5415687fb1405038e0c380e287830b7453943b787820eda296c0510a59264e15a89929bdb3f4c7314c8b805e37823cdc44d0f352f8e6458be2840b0e2c102475787d63aca27ac4f50ead1cfe01e8e0087bf0f7c39f4ce58c7637b2520c0fb19c928e62ab8a4091d312540e183f701291fee34a893881ef1fec07b47478d3a28e234bc69711d119963a386648c27184c11f498193023fca7b8c2bb13b53dbe1478711007a24ec301823f12f2090410a821908e61e747b8801d1edd3dc623084630c6228743424f6f80fa1a1c346839d0c6214b47d6433f867e0d0415d82a2949b062c52648d7883e235a1a1c343067e053229bc5370da939be01e8e6e958f020c5634f358b9615ba797c45f14d519be0c5866e9e1311246ef4efb807a0a2c10b8eef8c060902776c48d09013b5606a802c9d8715942404ec18d2a1aaa583c04114a52aee02b8aba9023204439b4af789021c6621087188f1f05843c740c7818e2c1a52bc10d02c2295a3a4c7490ee905fe2ad8af682a7054c0bf4ebf889e23f275cc2c301093ace0f98d269d53123424986288dbb0fbc39046d78dba11cc36b4ea581660552483c41f00b6241a366c6cd0da61202338c2ed0ce13a7604081728eaf15d43da40df8eae037c5524e99870e1d923b4c3870cae1da274ac2c71e353a361c58e8b8ea2345a742c7fd072e))) (q (q (ReplayFast.packedGroup 6 0x15742404a218e8a1dd209aca2100b204d481d47b783422b023b2c2e30dad1a6e176869a87c71e2466387a283f31acc3e983e30eca07e43db4e9b8f161f1a1f0c70f07c13a1e128830885c33f6c1704bed80fe125c7e242ab8d2a0aaa514c03300c51e4e3c981ac92273bcc1d18e86908719045f747b38f66210c5f6863717e1210e328864519311ece32b863d0c922faa381c6b30f661c0c42189128f233a6c1d18f0a8abf10741d580b30abe1e42490c2d314520ac44904b6b8346249a57fc2dd18752bde3cb86a50f3e2bda577c37b0a9928165028f9b18052696577849c818f269406180c6934b2bfc0628b6a91eb1a544d242ff85fe1fe2289c51309361da447a870298430e347454c1f8cbe3f525dcc345071a0dda4c3c3f7130d2ece5d98c1f176a15e46154bb398422ecc2b98bb8984315d42bb8c20a01f015c81a80a69f6300cc1338fb0925f099c1378eda90b32164497406583a2019244bc279112d3eae25f904e8b4f16ec2d34e33856238ca55bc5ff1f551d0e0598ab6867b1d0c19e49118aa224421c2c55d070923262ab88c8815f121c057472583721c92547c057201d03fe07f8a8e8f2302043c8474f88f61d3a646c44d1919432e2258e3e86fb068c2d5837c81db01243de84930db61b54168860d01d914e6249853880cf00cc1338066955717ec5554fab8432323e31185ec834b21440d24ac980662b2445146838dda1a0a635c6fd1f552c5e6358b170a32323a864c11b19f1431e1678d50a18b0c941c9902a9c4336840248d3e86533884045429386520a4a445c44d00863234498888a916322c435b50c38aaa062c2b746cb8d9609641d050c1888a2b0a6c2ce1709be1eb46c24fb3873e3372776c09b0541398e2ad8081083e3bb2044c8231f42243c0444c69835e33f2630c1bf0b3d2dbe017808496d3012c73145eb84aa17ac316493580fe085c7d9437d899e24d467c433d86fa031419e4b67858e0b2c76843bb86da16721dbc3bb076e2dbc5b383b516d12dbe1df83b916dd317e6308c6918be1f6c64b4c698fb21f946344c618fc21f7c3e98c608bdb1a442f650bb8de63edc53fcaf30939162e01e8a7f00f916162c5858509012f2e63a8bcb0aee321a85ac16f058e021284fc4a901fe02f2846cf4119a141be02b8491087941a60c6812b097e039a490cf99124140fe1428603047d407e0c48d20a0371a3c65e4fe988aa21d2341cfaf05aa1a0c18f46798cf21fe22dbc5b709393f7e1098fa78072427a1a4c349068e406a67bc349068e33da7c2c28320dd3d2617a84970d1e1c2436c4f41890e32b248dc3490696107c48d4d538a7a0502690c5551f092c76072838f01d52c3e3cf859c955718044f44a2b850a180c11f868d0f3e397a497cd2108a2349242cc45508a63d22308c0570922107c03f8fdf1c2a3fa22f4c3a31de113660cc832f11c912862488b0f1fbd0fc608184ea874317a4315438589b6244219fc19907660792150c2a100ca42f2150cead00cb0a84243809900ca338216dc60110b10a8603280991a3d0a6614c8e0902860902055c2b7124101960558d3900ca121c2248dab1d7e229c7d340658156136469c848700ca04ee2418da680cb32b4350844900ca362484d8027043a354c3ce8797110e1cdc6d884bb095624bc266906911650196224813b1b0200cc15b80651b4a17041238819102e07fc7de88a5116e248478486b10939019615b80330536112402184bf094235741d18e2b10e2202c0ff88a711760194677892f0212133480f8db082771c4414286030f3a08fc1f88db1069a3574200892f0746059409d88b4821712146d640ab821634d405589411de1042e26c8d3501561ab4186821f007e368c08584250886113c79f82850e22180c120903f0d0d042e021802f0576322c4158823104e202c45281ff067e3afc6ef80650eba1844085838505b60e84150426b842609aa055c0ab1dad244605d908c89b32c746d18b1d0132347c4888b1d1d5a39045558f3e87a711cc2e384d907a5244658e80991a3e28ac58e89111e8242d422182850c061c4411f868d0f3e0d6c3b9879a9e832c740574a2b963a390485d804312222c74212848b1456122440b88a51bbe33bc30684cd1e763d0414280990c061c4411f89bf0d0e1a143cf8345196214d423350bb9d5a2c76243809919c242f42438b1d0892010c6a590bb145542fe6968da6a17b121c6b84ebf80863afa84ec49514bd2446855909d1a76244402180ab0892121c6a58d71021a019485dc1ff1f4f22dc2418da71c3324bc696c79d1b6124be2e286ef0939244604c88c59a3e12c62438ce087bb133c64687af11520f26457857a84d702b41d1800d10e238aa117c2b71c3104ee38a83c881573ab46968f411b4602ac05780991a3e08bc165817b1f16322c1cf882b0f3a227c1e584011e8902ae6968f410132347c7568da30086390409d80ab015d04ee7568e4102ea347c0868033084a04ec2338f390f3624bc123891110323cf42448825092a3cec0428a5f05723bc2130c033217508be77882b9045e3e9c645422f9de22c6471583a31d0502be2448f3a815715842798175021a00cc66982cb19160d3c41588271052218c44f81ff10261a8c03190a501a60984135800b015e02ac117879d0e823d142588401118a07941ee83c6a17709b40d44273870e) (ReplayFast.packedGroup 6 0x14e429f824f164e2ccc5988b29165e092c35882e48a7f2e245ad8b8b20be1f643814539974e2d5c5b28b7917362e8c5ca829d0936109c77c424f810e0c3412780f50a721ed2127cb9116ba093c5c786b305cb1f641724539810e23344658853122a069c3dc806521523d7a289c53f0a4e174c346868b1a66349c2fe837107da18c4443849720ae2942177c2cd01fa0e3c1dd814109e60d6c07c8a8b1a2e087c12b830d0a2614fc29385d31a4e0fb41f48331082202841778d330ff1144e06f82cd01fa0e3c1dd819b06b603e406a80dd1a2e095c44c89291272144c3fc890717ea107c19586db0142385402b88d68a272a2c195841116e22d345ac8bfd0a710eee12b838f06b603e407e8a8b059a345c06f80d5013207141dd84110336179c30443bb825e3a1414180d5068a1a342fe888700da08d423787191ca215bc40087830b4617720cdc38f06b603e407e8a8b01aa0b3468b825701be0d140cd81411ede0eec208c411185a3592208c16f02f639c21ddc38f1a2e3dbc16687fb06b62a2c304419b83362c543ce856f1a4e149c25583ba833717fc44389970a4e270a07ec38f06b6345c12b80fd0662066c0978a1d0f4e3224203c6030d190d0e15d82cf1de9066e07e8d27071e0fa4198819b0eae345c3d3860312fa20e404a80a085c3121c6e4419b871e1ddc1988d2707d20fb41e880f906b60b343ab8ea51a2e095c0848b37080e144c18683fb054e066c74b83a31e05066e27b8513082207b442b8849033612246b2419b8686066c5b185cd16a9066e3ac876916822d4c5b08b3304960e1c14e819d03360b823b4c7d316ae2d942e6c4890a730a746c9451396ea2ddc3e98b7889ef39c47538d77074614e2208c5a50b7a1ecc73883a31d4d101e7ba84891bad0bbe5c18b3b16b22e145c3824b0fa61da20e4cb8316e22e145c387d30f2103f61c78d17068a101c84484070fa20e3c1ad80d501ba0b3468b8257061a03e41a2840d042a241c20884f701320bbc02a8141112e235c23784770e3225cc4af8953129602540ad87f9039203f42e687bb12ee25ac4bd86b30a2513de208838f1a2e0d142068215080e0d6c06a82cd01f2037c0e287ab014204bc036832b11ae0a9c728895f129e25644a9894712c6259c14e84f71d4239ec0ce8dfa8ed32e145c18b3b0ed2344c13947f99a4a3cc42248f3e8c133bcc6d589130a730aec5a44411871e345c1a2840d042a101c1ad80d501ba0b3407c82410532026429c4299814205cc02a815b08ee3b5212bc63305321dec1c7874b06b604bc7518e8d071e0a643a5835b01ba0d14319837b081a0854203908904821dec208812f04ae17943fc860884af0cac84482571fdd0a661c78331040e0cdc14c835b02721d5403b89008a731eac0b9429981ba0cc419b86331d1a0a641aa853901aa0d1463e45398c6624044738ba085330cdc1988e8d0c660d141c080dd01aa0a6463e8ba085333a3419883370702037429c8b9f0bfe03e4545835501aa0cac103863301be0d143ce8d2706e20a641e1862a973f18cc393824112f2050a29cc337040e0cc4746834501ba035406d8b9f120214e43fc8ba197d6424c5f186430cb62fc229cce9d0a711fe674685ff01b603741aa80d5066e0cac31980f901be0d143fc8ceb05321a7423b815a8ff30f0c483862a8a7325d41ed89488787189c347848f17ea1b6a14cc5ff0656081c14c8ceb0d1e0dc412d8d270a7207243fc8ce91f0e428c1e184ab20f52e7e3198c7c967f2e845cf8b3f0c7a2d025cfc657173d2e865a18ba50c822e820e2c3eb038931f603b832b040e3a8c23480a1120e239463dc40d0ead2fd61f6904097e7035482588d7083e18b25f7c3e904b241025f5d09317c632843238bf4838b1eac0e24b3787d6101475281728e67082c6a9464b83fa036c09c4649891e1b6c23d89cb0f610d461a8864b19061924640464d8bde1ccc3264b2d832e411c0c74acf9ace05946bc4843910e15ba329c65319811cae1ad872b0179194e42186390ca6193c5f948439086190c3238bee90872fac32d8c9a8c7f210c31f8c990caa326a31fc6430c7e3272421cc7f18f618f463e464b8c96193c65047b396e62ddc3ea8b788f572b3c0aa469d84aa1a72399c6510c922722326c9cd15ea193457047278f663e0464e884319351a7e1c78413840e104a34ec25b11ad03e607c8e8c8abf369c1d4c4871e75095e02a80a081f30f9c07c872083f30e1c0fc40fd8826422432f861281f30e3c1f3820708261eac07c873305ce1a7a07cc38f07ce081c20987ab1e160d542af825707520d14820871905ce03f446b8ff1009a1a7483b80f88abf0e3c16680db0e4e1d5409c8e110755095e2af838f07ce1eac1d48b2d07561074393825706b52cb62af838f07ce081c20987ab07520b9c785869f04ae336a2afc3e72081095e47c847108ee11ec46b855f04ae3fc22bbcb2d0aee2e3c2bc8b9a8aef15dc2ba8b94965b2cbc5968573166d1ea639087891fe61ea27e2c78919b53e6e37c8f190dca3c4237cc6f90dce3d0a785c38f06b604e43aa8e6e81fb0f9c3d581f3039a03f42098055013200b401f81388f5708543d54ed5846a29ca46bc0dd1da91a6634c8480837313343069066826b137c46b905b037204d2663c4bf1e692b0604186950ff6085c35586070bfe32e43c487190e6e)) (q (ReplayFast.packedGroup 6 0x3a2c1c0805503f203e40e280f501ba18cc1188fe300e601ec09781f301b62fca07ac0df0376076c1258155051a01b43a8838f1d160e0407c81c501ba18cc5fa8345167e400c07a81d71072412a0ebc62b0c9218b207ac1bb03b6092c146806d0ea20e3c74580f9038a03d448041c58c6608dc59f8ceb0bca18ac1e188e681f301543ff824e80db01541c78751070201b43fe82a680db01540fc838104960a340ed81c507d60f440dd8bf501f20d1416687d108121ffc03680a7025e075c15e406d814e037c097807700da01d412b80a516d219e4472809510f2226428e8f6884af2dcc12b8b9a859b015412742bd8ae2428c2bb42a7883204ac3bc428d83fa39fa12bc78117362d7c5c48b99172e2cf439e86b3208a195c74c424b9986092a127c2070831092e07c81c507d63a941c041db80aa076c0fcc20b100210620f9c3510c7d076e0af81c507d606ec5fa805501f2037c1c78207083228c47528173125222643ce8e8b0ffe40bc36d82cd03b607cc0b2816f1ad907ce6ac817b1cc9076e15e81f303f2076c6ad817b1ccd07e66b4817b1ce907ce15e816502de35bc6bd81db8dce0b545fc41d791ca02920e2c0550d3d06ee02a838f07d2104a0aac38f01aa1caa06dc97501b61d6a07ec05b091e408a02ac0551d1903d603b8f8680ab03f403b805509e63e1a06dc9610a1225a202ac21f03e605540dd80fd04ae0c3406f80f50eb604bc02a841f03b60a14234405581b61d5c0f9875b025603e406a8155038a01fc02a8345051a235a06dc05503e61d6c07e852b0a7a03d43b08355043e03540aa80db0376095c18680f901be0e3c1a2833103b6093c125832b03f2235c76a821503ae2fd42bb849f054e0aec1678f070e2232c2153cd631b220e8c20687b31ba9092e195824a849f020c10b88d68497037c18682570376055410f80f501f203f40f9875b00aa0cc40ed852b0a7a1d8415381f911ae08540eb8bf50aee127c6e782bb1e0901561988839065607cc3ad812f025603f4295853d01ea087c0aa80db0376095c18680f901be075c02a837107d60fb42bb849f054e0cdc05088e50cc21b5c12584f71eba01947bb424b8c060d0c28a405583e61d6c097812b0142015482041db9296258c0ed873d17de35ac126896e83af2ce45a781d71689076e4a9894b03ae258a07ac0f501fa081c1c78077028103d60f98155037603f412b80f901be14f42958541171a092c5fa80f50e822d548208b9d17322e4c5d4857316ee0fac1f4849f054e2d8c14e8f051b22180c1a140f582aa06ec07e85410a7a2e642958b9304962fd45d4857301f22ddc06f8b8d025602fc06d824f07d60fa459a849f054e03d427a856303b6232c2de891507bd093e820824b837603e40aa80fd0a822ddc4bb897501be2e342958b930a7a2e6409580d506e2085469388d70fa201540e28b3509ea15d4465891507be1fcc5d441f3871e07cc103813883f325844ba894903ae25420f9c07701f9055607e8077071e192a06dc08101fa03e41c7834502aa035406d8ea502b61d5c0f983eb038a11c423b855b0aba02647bd814103f211a4206827f00aa1a7476a871283f30d1402b824f088105561c7815501fa01dc09c4155871e0d6c3aa8e1d01f20d1420281f303fa05520ddc1bb14610556844815483770b940fc824b02be03f407c838f068a0354752815b03e6071423884770ab6157404c81bb1ef61a7402a844108d10b960fc8257040e104214cc17b0b9905567528155137e38720fcc33703f109ce10a824083f30d141c7833104e629cc2fe87550532221c07e815f01be01dc0fc42cd9ce62b3a14cc38f066209cc3aa835b02be03e459b80fd06620e3c139875506b601dc10380f901aa057c1258299208109ce07e838f068a09cc342874b1cba15043098a1d051b08542064273849603f407c838f17de081c03b813904e603540af838f068a05cc0508ea502b606ec23b869c84e7081c1c780fd00ee1ccc0af80df068a22643a88e8b0142184c41c821518f60252127c69d0819092e1c780df01fa11f40af820700ee3a740fcc7330add03f612b80f901be0e3c07e84750032008c040847d08fe330c103833106560cdc1258e9d082215bc3a88e8b01ee200430984071a4e1e8c1b883ed0e62294433588790876149c146875b0ae2093c139873d0a1a2a5c50481f9136109ce52583bd13cd093e37a8a5a8497081c07e8cc300fe037c4ae896101420e04097875b1d0a14344ba40fd866e03f20ebc24b04e60e1c39e8d5681fb1d4407e419b90b23cfa07ec207071e345c177828501be0b3407e83bb028213cc0cd835b01f22a2c06a8257068a0cac15380a10a262264494849b14821dc469982e50eae349c3d1809515d60dc41e883ed0efe20e436d8c1f03ae15dc5958b81049e2e1a0ebcd330a7e22140eb8ec70af20a845e58eb683af075c0b28be9176115e676382a10dca3cca29fcc1518722f246288c6d18f20a740a385791cf9126e06f82cd071e345c1a2868d0bfa210a172c92911320a9c14284f30a8634cc3b887571a4e1e8c04a8aeb06e20f441f6877f10721b6c60f82e50936174c29f85e702f618260b28d5c8bcf22146b88d0502de112474045d383ae35c42e6c16f1cd114fe6138539877a315a24dc8850a72126c5db83bd178514e65da83bd17810b96043830d0aee) (ReplayFast.packedGroup 6 0xa9e2d886fb18e909de2658a38832f065c1538c2b0fa630a20f7c0c704ee061c3cb879d007a08e400b80150022004c2ff86030d4e1d34354845b14420d941ce8997110e37cc2658545090228e426d8c890f3a116c1b383690f2e07ba166cf190477164470341ef81be12642f380a3014207bc4358b13075608ec7018ef11e7a2efc741423b81ba16c40adcb111b5103762438db0818f1e5c3ce80130c0615942b480c708b628842928365095637ca063c6a90c0617fc11c879d030e005c00886a71d86031c06e85690ad6159413b8797007e004c5d0817d039217540ad81608393004c2ff8603039212ac105d08d1be5072621b8ce709dd03762e38ea91fa62e82063c56b002e00443538ec3030e1e7406e803d002a004c30186a9018e171c2c685cb1fa6066c46081c8818f15a42b58277030e08ec01f803d002a180c35382cd19723fac05083b70baa066c0fb820b018e350c6e78d65177e364a063ce470a82031c5c042cd8ad6159413b801302ae07dc0adc6a70aca15ac6808ff102b60fbc0ab8569059a073408184aa839332e47f5841103910b362b587971a4237ca13bc79d0c0609dc7e9818704721aa427a84970922382416644f5802e00442ff86a70e9a1204262d08d110d09de00b80110d4e09dc240908d0bfe1d3444342778f2e17fc84684cb04ed0b365d08c8884ef125c30184911c121aa40c3803d01be125423887970f3a08e4009874d032a2e8422d8df306d212ac29285e704ee0b346e38dbb212e3772166c2cd1b8236dc6e986fb1ffd0b3616685b11b8909de3a68b1104ee0d1e2438f4484ef0b342d88f42832b180c6444187807a005c00885ff0c061a9c3a6908d030e06544438480830f004c3a686a70c06004400b803d211a061c2ff888704ee1e5c240846d08d2028421884cb0ade0bfe0fd854684ef09dc23642a78fb21f7c61a4197986230cc3ea8c26832b124423441878f2e1e742ff86030e9a0cdc5108df3110e14a425540f587fe303206ec23b007a004430186a7030e03741b680f5054e1e742aa81951a1103d61a3803f01ea1e743f9865481eb0db43c1801700221f2c684901b054d03760c38783047600fc01e80170022003c2ff86030d4e1d346f980dd01ea06542ae819710ca0d0c1fc83f705fe08e43548339007a028a0cbc79d0fe6192a0cac89d08d103d63c1803f0026192206ec0f501ba12020c3d08d030e1e0c11d82390bfe1a9c3a686a90c8e37ca0c3c7830bfe1a9c3a681870f8a1ef48468626830f00f411c800f0d52061c68483ed07ee23a431f41878f821fb43f9879d0d4e005c00885850f0600fc00985ff0e9a1aa40c3834710d21c843d4886701ea13d456081970b2612ac26281fb0a95061e11d803f0026180c3a68187076e06540cb855b035e4262323c783007e004c32386498c2e1f3c4c2879d0fe6417432a4647807e00f400b80110c8e1e743df87f30c921b4436787a90902157432ac195076d192632486cd0aba192e0ca8869076d192619c86d9092e028a323c783001e189c7f283f907ee0bfc31fc3390145189e68c801700221f2407a8cba8487050c7ea82428bcf18cc6388ceb0bcd17f60ad8027055d17e60ee8840866715b44eb41df87260ccc0ef432d8ffe0e2c196902a8beb1fbc68441178712045c2fa45f78ab6125463045f58e7a418a15fc437090106f60de809482c30afc2a08d7102c2357212cc6d504b21b6a2f3cc7517be190463945e5958e20422e9c5eb0c5a108c01645cd8d1e1c1436a45bd85860ac46c445978bea1c7c2fc459185a60b5c77b41e18a8a07842a545798e32221c5f6457784d2158e16182d3100d150624381691d0504d62ea854f026914fe1b58367039914f68249095135914ae2a8847d08e22aaa28ec38b0726090a28cc7950f321c6217bc21b05ee26d21e8c2b107a11456133803304c5144e1b88367052d14262da8c9087e316441f844f58f121aa46f988031582157405d86d302ae165c4c244a587fe0b04190449b83161554337874303990f0e028846100f90b1616282670785052660181a3015a0522226c4871d59104e417840d9092052a1efc79f15410f7616b87af0d79016e02d862708790f4616a8e0e84c7010445182631f6d0f0e3738e288777114424e439189261c1c3914387807e24d21a8c3970eed0d0e1f68864867b0e443a586131cb90cde29a8748822b0cf4662811486531d2c72f42ef8e7614643b34105820a2c6a175c2270e820cf42fb88cf11190b962518ad6859f0adc71542cd8c661ab43e886e90f5e185c6438ca30c86191c65281d317ed0a362d6828c857b0bac47242a7995a122466a428d889a0f72139c63d1525095e67b8f41199a0ac4664424f9e823362125c4950b9606dc33d42318922015c6998667088107e64f98f9912fd076e017904c83af0b5c19441c58c862b820ddcfa507fe2b7a0c1c5b90b7a3ab20bec17d16862e1432c8ba482fb05f459d8655168105f632d8657170505561f4832b083503e61f4832d083503d63c68fc281b700f406d40df98ee1fe206ec48d08d1036e13d8272817b427c05e84a50a8501ce0398d4b1b4e05e46b8407380e605f40ba8e4280e7388c0c18eb080db337c6ce826d1afd01561c7805500da0dc4209406d80da18cc03987fd06f501ee2378e1e80e7037c0dd81db04960a340368751071e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c142fa89d10faa08ea0efc32d03be082c0e280e11e2e335c06e84790846005c012846f005221b41ff855d0de23d4436a878306ba275c2f389af144a29a41cc83791255179e00b802907260e544d389b706f2247a2aec9c9072629f2196c1c501c23c5c06e832d0d5215741ff89e0865b077c1c986a90aba267a0efc20b038a038478b80dd07fe0cb4354855d133e27844fa81df218a072c7a889d50d6a28022aec1c519ae11bc2118479004a21b40708f170056005c16082b31db63bcc12287fb077b1e241ae432d81ba07140708f1707fe0cb453e87011e7d0cb60e280e11e2e037423c8477005611bc014902b082a1b641f583e71ea20abc0ae86f11226296214ec0e107790a4e23c8e34847708344de407b938a11e4015801f08de0fa41f683eb07ce268c4e8807b012a0abc35a823a841718340e280e11e2e037431683ff0bcd07160708423083e18cc0e2820b053a1aa4196855d052619443278a9503aa26ca196c4230056005c20f8aed15c227f431481d50d8627341208a1b04460c3c768429384161aa484681c50c66038423c84230056005c012846f083e157432882930f0621b41ae8245065a1afc314432d96422712149c6a901ba182c3eb85e70c5a2714149807b0e350a4e1c9802b002e0cb412282928c5b108c20f83350c59182e211841f15e207544e845e78846107c53c81d5135d157635480dd0846107c56c86290c5a1afc1b4837115ca10543eb8a74877b083420d433586e20da420a429d8c66108c20f829d0c5a0da422d429d8c660dec0e28a370e8a27d40e483bf14f1082e07080dd0aba18cc0e280e10846107c57481d50c5a0da41b8845b0c9a082c20a8a7c838b07141de85e7066a0374070829d0abb1bf437d8f10853b18cc0e283bd0bce157456e8a7d211a27e4501874d08f211bc20f87190cc243145608789032a2be450b829d14b115762ae868b15e9179e319845b11120e5c53e8641135d0ef60e286330c16071410583358c6e18d457a420b87f6038406e820b0c66108457a8ae10dfa189c66585e6841718cc06e84210fc21f5c56e8af90f06082c50143178f061c620e2c6a9062e18cc44483350389077e86281cb00f503e60ef839301f21b7a0e2c3bd038a2a421dec63907790c5e354863301c200ac00b82410cb20c5c4e08637139a0dec22d89a7072e0efc4d743178c6618ec3228ae106f6116c5198397044229d418b8ed08cb327c431d899e8c970e2c20a4335883e01e4234420596ce365c1608d8081c30814354864b083e108c3358629040a19640708ad90056005c1978335136a271412089f5044642846c046598056005c20f8f511e620cd41978eed136a19ec1208ef313aa0adc76d40e18c96081433584790056196432d80e08cb300ac00b841f1cde090423480df11122a441dec6371535038607089f121421962070c6e1083e18e431b863b0cbe02642348a9b01c226ca102d08d08f21aac3258a03084211bc6f986611582192c50182050056005c1bd86650479081606e864b0cd61e2420f84230c5211dc014863f0d1a189c34e869915fa29843ef863d15aa3d441de83b912261ac44bd8a4302ba287c1fa82048d331f4c34c8a5d064a0a7450d469d95da1f4c57846998fa61abc4e686411ea11a3606e864b0cd618fc3c4841f084618a457a8ae915f229643eb8a7d053a0cac50b429d853a1ad477b468b8c8a272233dcf511de60b74702460b86f6288433d845b07361dbc21184211ef2182c2ce467b86ca1cb43bb466b883e192c846846f08f21c243358661032919ae23c896c8cc311e4211802508de21b43c18cf08cbf107c32f90b30c1e42c232fc41f1a7e36846c48daf1c420b7430788fa8cb70cbc154464b8c96368c32580dd211a1c4423c893b08421aac26a87890cb627e452c83b5077229f47468a3a8cb711e438884210d5613543c1846f0dde36bc36d85cd0cbe0cac31346599b020adc6c4465588f21084355863f0f0613520c1c1831e761714758464b88de42342118479004a21b405746498c4e2be43eb8af48c8f28bc3ee8a428c7f28044fc87d313f9189e31387db0fc22bf2313ca850fa62a022f3ca030f0637ca2c9c39302a916367d088a51a0509d601782748abb18f432089cc81bb03747a245438a8627841dc8a248a870ed41d989d88a7b00ac00b8eee89eb002c1144437892a01fc2ac869882e30dac0b8441180a241f21cec0810aaa289a1a8c2bf187d0d2e3018daa866704ac25f818d0a790afe1a580bb1be50a9e1b4835b0e7d08e637d8f1a832b096467586d4818f08e42418239018e065211cc0c703df02bc6d141c98ffa0d420cac4871b4d04e62ac8df2818f00f430181950272031c0c3c8591a3e115c79c40c78c061aa40c380c7047207bc0ca8ba1007a04e406f803f0d4e07244cb817d1e8232cc65b8d210a81072600b80110ada159c15f854282731aa43018187018e08e40f7819517421e5c01f803d002e00442ff86a70e9a423444384810392132c4cb854d0a8603ec21b862d06d207ec09c41c98bfe1aa411c818703de06545d0860300221a9c00b874d018e423444384811d521e5c3ce803f03920ccc0be839d082213d415381811c8913d60c08e4088230604725439d8f3a1aa411c818703de06545d085ff0e9a180c063908d110e0044353801709023aa46d18da91b62) (ReplayFast.packedGroup 6 0x12c10b8ff31fa20e1a23cc2b7121111de00b870517da14ac58a446f8bd61b7a0c8c1911329108e22285ab134a27ba210c3ff181103b6347870701d9107e1ff87e887e30b4c15983a320e6260a156c79305590f6634a8cb887073d2430c838287ab0adc55943d38aea33ba1d5c2b71fbd0e6e0218fa1114a022c8128f08837b07040de43998a9e17221cbc3ff06450e26481884d04ad0e0e347849700fe21b202ac11d00a90de63688986835b0edc0d683ae8637094c3318cea862b1bec81e414f8346160c46888d9109220dc0a7800713290c4e18a8bad17760c4c5e3431586362eac18a8bae86370c4418d8bbc81a71d4c41f40cd81a6000c066436f95e61eda1b5c01707e6406c1714361871a08dc5394255802e095412d802c867b2e847eb8900865b11247d8431988aa37aa18bc90119d62e82187cc25184618ec5ea42cd890e369200bcd3b059a005a181c30d014d0bbe12886d885d701e41988296859b423428c429d8f120f9c1d5429985320b5c16a8df8853337fc16e8eea84fb0dac1ba829682830dd41b4814084171544105426b88f632a20e2c36f0389095e15990368477171c84541c98e8a0722113c4a707e1016e247805a811300bc0444223856e09aa110c7111455082e39883d2838b0dac274417982f212ba094d01f0251069e23d8f9682ab068c734411587ce192a070c0e10a8205ac6ae40e19c2605bc6a5407b853218246b84017802e34ea015c3e920e900a6103807c804b03c408a4017838a005c644401f87d20c0a00bc01f211a005c014825f08ee009423786a90a7a3a340d38ed715ee120c76c401f8052097c07080dd0a7a00ac00f8365040a195200fc017003e00a4070807b01ba0c6418989fd13aa1f7c0aa820d13d900ae0158017072e007c01480e100f727e4187902b142d00ae00b8397003e00a40708319062640ac4ea401781c201ec4f0802904be005c29e8204802f01ec014801f13c20c6453e825f038a00ac00b82c107aa3b6a0efc5e91d05007e00f80e100f600a40ef8a7504be00ac00b824113c2088c76841df803e00a412f80e10056005c1208ed11d1a069e8538221044628ca00fc0e11996071478b807b0052097c06e84790056108430184d51da21aa43c482ad1dce0adc4f08655083219d44f28f11083e3c3c22484451a36007c78940ef84760372062c4871e2101ee07080dd059a01ea00fc017003e344203dc0e101ba11e4211802508de0ffc4368f150912365a014c0e101ba077c105825700f61d140778227005214c428f8535211a1c6413e87830c8e03140d389bc818b19b40624029844e0a7401489b70cfa1a043368ab115122ab43f28427154e14945514227805639743018227067900a61138028859b0ffc66540c587660a745248a55084e293a014c0170052269c0d389bd01ee247c07480c507fe38f20d3c7e50fba272436389d081df01ec12b8fad143a0d941cd89a704fa0ecc4d5407b841611e403d80ef0d8e1aaa077c07b04ae082c0ef81c501c21a8406e847708460094237841f059a42343828f8305de273457089fd15da2bf433f85e30fba2a6c5688af7053a109c56280ef0a4e146c49f8ab505d628fc1ae8789076a2972077c0dd0d4207140ef825700f60b34211820b083e1c147c182ef139a19fc54d8aed01c20a742138ac513fa2b8421080ef10a222842cb83bf09da087c51f836b1d1503be06e86a1038a077c12b807b059a108c105841f0e0a3e0c1778afd0fba2b444e6867f15360f641288aed211a038423b8421004a11bc57b85df0bb20a740e88571084e2b14276858901de0dcc4cc8309010e069a177c42107061f5c4e88ae514022bc433f873b0bc62a7c2f888c711fe0efc17787671486250c279850d11a62ae2166c4790d5501ee12b807b01ba1aa432481df08421e0c84684d484af082c03d81df038a038406e8479084226bc11389e1059a1b1c3c186ab0c06135412b8cbe859b2a0435084230842107c3138a8514fa1f54354867f08b229c453a8a6514f21cec2f185f111ba231c67988ff059a0bbc4958d1d14da109c2818f2a85df0e2417742cd8e7613cc3b383610712185449584270a4e29b2157c4871b2d0a7620f829387fe3c3a105c0dd01c2077c03d820b135e0a4c14e89a30e8a0abc4e487db062a27446658316855f037407081df00f6082c4d78293053a00ac354899f067a0efc4d3429d934626bc00f846f139a1f8c3eb87e1137a27444e48f930e0a0254124427d88f2108c012846f0f1221b4840420b8526082a12ec3f91a11092616682490b220b7477342499bee0b546fe420b81ba03840ef807b0416081411389e113fa30843eb8a01150e150c4ee420b83be0384105423b87fe1004755420b851209f4145908d0146007c2378095096a029a03dc07b0726077c070820b0829089e23c82488417037407083ed07d20f9c00f83eb08de025410584790d56180c33b82050c7d082e23c802b055e108c20f870508b2082c4fa8a0113aa1ad4166420b840a0a2c051407b83be0384211802b002e107c105823b0e0a1aa44cf89c104823a344d382271da210541b8863100f508ee11d89d10416038406e84790056007c23789c90fb226f414e83e907d60f9c56589a3012a0abc35982cc8477082c070825c8417077c07080dd06ce0e5c4e68419041627243ef823a8417)) (q (ReplayFast.packedGroup 6 0x34fa07fc18901fd0876347870905da3b044da879d0e9a17ac10e81488ceb12fc861863e85fb012c17e414981060bb434d85e90ec9019e6448067215d02ae056816b01a1019e0a48699084a121c05580670d3e19d469c813b0892017c21285cb0d1a1acc6d284671b5e36c429e85bf15191ace0768dae8d1b42343ce8daf1b621c9429e81b304fe018233ac1490d32019c2128487015619d469c813b0e22112402f84250b961a346d246af916e36fa346c4670f3a1a346d84675890e04ec2128487015605242e7869f0d32010c2248067211a34e4388879f0f3a331c1af8db11a960f541a786ef1b1231246238ec1133619d41008c4b08571f8c621437d813634fa0a4c66d090e36a4357869f0d32019c2128487015634e40a484491b4a222c2d5837d0856352c7c68d5c8293021c6d786631aba18fc6a580e10291198e388908d0baa06242aa8b13133612dc25e8ec10cc50e6e0218fa107363f1c4ca82e3033241446ae46b19f8e26540cc90391ab90f4e7d088a507a63f1a357c69f0d32109424380ab00ce34e46d48087084a1ab424c80430d5e36946468423099e16ac45488ad115e20dc2bd86b31f491abe38886ad0baa1e746d885b10f5e1bbc5668c950f8e3a6c2a984808d3f121c69f8425090e02ac04d80668d3b24cc65c4699890e33840338425090e0274055468d8b7e1bbc63a468b869e0604066467b810614f2033c2af090e019a28aca4d012e18fa033c67b084a02ac6c0806702750cb604b8ce080cf36bc2428dad00ce338404b8daf0de634fc7dc82d7106a135c3ce84a51b61019e224804300ce0cb428a84cd1a7e1344340cda90b6234b233fd02709a10cb6196893119dd19ee2438dab0cf604ec69f8cad08ee042a33dc4871b56121c33d866d1b4a365c2428dad0cfa36a429e8575010635741f88d888cfb012421187011a5919ee243866d0cee10940558d97026612146d6879d0e0a36c438083ff0cf616c46d4853d0e4a3d2c3868a7a8cf7175458f8c5d0baa07d41008fab172e352c0608381189110be24980491f4222940458fc705a2066436c842f111d19e605d8cfc8cef021c05143918d1e0e42336c4870275186630c87468cd71bbc78c466594a616cc53f46638f2e340439b80270bc519862d8849c81ff31a42e581af0f0e03fc543849e8cbf16cc3c788b9093919662d986590f1d196e3808dbe8cb322e46f5465580720124111464d842e0f620c8c049032102c684a80b08c8f06741d18165029518fe66385e79f56073c83045a7896a22ea2c9c559090116363798d968853125431f42a99176135c80840cf800a033a0f4c70f143902ae85e813b055202ac2428dab1e8210a40f4857f9b52430469f41e9888a36b469f868f0e0a03b42ba85e71b62357442a819d02ca423a055d0bd02760aa42428f411b0216346d58dad1a7e169c6d287050f3a36c46d485c503421cbc41986a30156338420081e902ca05dc6ae8a4d1a9502ae3978833115e20c4453882f1f7a06842e280490892164c7848d970c1a15fc3d686d705a20bb40558d888b4f369429e879d013e36c22c6cdab085311dc6d642a9890a04ec85e8429055236b46d78d811b5616342e08049088a42ec6cb8ce10e220a3c70c88b3117a3e843fb8fc91f8e3e946ae819905a219bc6a5833907f63f622c6c0330b190aa66d6813b1b5e10a485e8f411b0236ac02485a71b2e3694323879d055219262e28db08c8f1c44024808709320f546c486399d820b6c26442a98e22171c3ce820b1b621bbc1ea84011b123174760832b0bf60aa43cb802704ee1352214c13b217a360432386491b5e10a46cb82a11a7d10a622286f31ff622f43fb88b31126229445d84d70b8236a42679001085235742aa86391096352c35a818b1f2a23e2324d0bd0276191c6c08dad1a7e04ec6d790bd0542365c3248da51b5611246d48ce1009634b420187af0b66112467086f3040a19346a58177069e109c44d83ce884f224c44a857b084e1ada326c5b3149a40146ae825f1fda220c6f146499b5e0a846cb86f3217a36a42d9849d1176230c09d879d202a36c2323cd810c8e34fc6d6855d0c92192e6d782a11b2d19262228daf0de63fec45a8fbd1c663622323cda50c8b34fc7a0807f092a36b431fc54f0902082e3cf879d041516362248a2d104216322d3c6f30b4d18e61fe8fd88c5b16cc40646298a9e125424046278072088a033c0670de635222c9c59300cd082e1058a0c8b0f3f1c7d2819905a20574013858686af0e2c1ab461583322da2305c049124117d60058fa68be31d743af84288b1b11242c645ed80262b4a2c6c5c1048e163424e45e98926147c2ef458d8b1a205a2f3cac313f617962498da88bc718642f645939042351a20dc59308360fac33c45df892617267e184808b4f3ee416b8597906a135c42544b589ae378a21bc0490969005e00b84368b23005c4d44589802e17922c2c0171d85040600b8100820b005c0824583802e2fb22bac0171479157600b909c8a87005c2c2453d802e406a1c3c017070d14d600b8aaa846b005c11a4531802e3e7a297c01713d114ae00b8a5e8a4f005c6f44525802e14ba28fc0170f09146e00b8cbc8a33005c4f5450d802e2472264c0170991140e00b8f888903005c240402d802e00b2276c0491c4d13a62d38ec4896b0b7447d44af802e) (ReplayFast.packedGroup 6 0x78409d857101da158403081d11b5a36bc2998da50c961ad422286f3055212720f0c0ed0c8a04ea076c10b00c20744076808700ce07841a589790149078609d81e10df634b20f0c4470c6603b4024813b00c23d0403384250cca078438489790f2e36a42ff853d00422a5c6f9827708c9078603081d101da06ce04380a481db019c076834b12f201840e880a500ce04ec7a089d31b5503b609d8f4100ce03b44bc86070bfe1e5c0f040ed80ce04ec0d9806103a203b40808d3f1b52365c6ae89a10c5a3622080c03f010215540c5866f0166160c3a181cd0202085c68041b38d3e018409d844701da36a469f85830aaa352c32f8d5c81ff148c23240ed83a2153c2c180a480d312bc6c44061890a01a403090bd01da04ec0d98dad00be018484680ff084a42f4033868f0e121e7449d89791b6236ac23486070bfe1e5c37d8a970bbe36a41cd88b30c9106ce85e83d300c103b622483d280d342f41be80619b2e12146d68061088a01a409d80ff0cfa0fc421b80ec80c33d040308069010e3ff2030c069027603fc85e80671b4a33846f283191b561bfc1968fa1116612742118db10b6236a429e87250366401c03044238f3a04ea196c32d00cd01a6242813b01fe36b42b980431b2e16340348d3f00fe14f46d484230dfe3222034cdad027603fc2c68d3f00d2164e03f853d1b5116367a080670d2e1e5c3cf81e18af234fa034c573027636b407f90bd1b4a34fc2ea85830aa236ac02f842508d215c422486ff04de1e746d885b10c9231d45ef88b704fa07fc2788069021207822c5c4bb031a1b8a2b9cce10ce642f224fc5d520d212fc3ce879f06a61ddc2a344379166196a1f8c0ff217a019c7d088a51f4a3f1c4c18cf905a206642668ff3111e3642196c9830b1a3e9207fc10b1b5e03fc85e8067065a180c09d849f00be112402183f1050a1c4449d8ec10f3a34fc03386031e8210946c48db105ba1bbc21b8e170c1a1ebc3438da90416119a1f8d0bd01fe0cb409d849f0892019c3018d3f07e2085c7f987fb07de1e7c1848e8706d2184a24fc067093e3dbc670449f80ce180c69f804919c200f41458efb07e2110c2228d971b1236943798fb7026620d42c585ed112240c47e0832920b10fc60248d971b1209243798fb7217620c42d28e17114e1eb467c84cd0ae636a424f81af07e23572196c0ff217a0cb464480430892019c30786eb1a7e23ec21b858d85a215fe7f98d88865b0cb41e9c09d19c10cb66d58d97088e38fc69f4319888e36aa07fcdaf0276109485e83d301360c64224805f0afe0cb42338da50b2616342b08425093a36a435a85bf0aba092c07f8db110d2357438790328b27112445988a50cfe36a2196c4490b2616341964593916622946468da48aff04ec85e809b063201fc7a084291b521e742248d971b621bcc2d88d471176107e4618d971b621ebc2d8841e89db1a4c2c943fb8d2240621e9c319217a322409d83991b5e1bac6d488ab0f5a092a1cccdaf0dd622ac3d78d2c865b12742d58da486330cb485e4067890e019c6c0422d84aa174a033c48700ce111c1fd848504c228d440b81ff1f42229445b8cef099a19847e38199045a120c18c8dd91ba237341cc888f0afd0c66116831900ce0fec51a88171f4219847d282d1088e22946ef860d090e13b434787090bca1b62116c06707f628d440b8fa10cc23e941688fc70332206422388a51bbe18340ff88b710ba1214019826d04c2121c2418c030e5e19241e990bd093a1b8431a8daf1b5a1a3c36c84711b621e746b0890b1a9e0d3c1168211042626d46c7468d8df636fa330c31909da019c1fd8a35088e205c4528ddf0c1a12142438dad1e9234fa324c6fb0cc10c662428487063236b22bfd0bd062a376a18cc48307f6017c0338633052a13b4223826d090e109418c84691b4e36a44d8853c86330fec02f80670c660a542768a3503fe22dc1368487088e10942348d970dfe0c645f285b10e0e36c2276c06707f6098485b43fb89060fea076cda901da36c21fdc48719c234e4243868d07f6369c276864900ce1abc37d8087090e019c2238db101da15fc04e90bc8d5f13b43248709084a019c31984f30092121c223842308ca36a454b853c8c93121c03386490dd636ba324c48700ce111c6d784c3114e1abc69644ed890e019c34f8049090e019c21186491b2e19ec13484ec8c93121c0338d97219636ba1fdc4871b4e34e41fd80670df6121c69643fb8d1a34e424386b307f61c2435890bd1b4e012403384470cca121c6d28da90b8e14f4076864915991ac604e83fb80ce012424384471b2e09a427683fb217a199433d8da687f7121c6cb8da700ce09a4276848707f619ee6d4867b1b1113b615884ec87f7121c6d281330baa019c1348049090e111c3ce8db10b62127445d88b309ae3e8435883fb040a0c8a359c0670d1a34e424384471b5e130c71f88a71b2e22dc04e90bd062a42fa34cc3a313b51a36243868d1a72121c03386b30d321a7e37f8d968d33121c03384470d3242f469f8d9704d201fc3478da70a361a7c6d446bd9b1216f440346b3890e019c35986eb0dfe367a359cd39090e019c34c90bd1b5e34fc6cb860f07a21acc35acda71b1215746d446b380ce09a4223869f8b66169c24e4699890e19ce04b8d3e873319cc1cc8199099a43247e3468d8132))) (q (q (ReplayFast.packedGroup 6 0x13240718061032236346a083a3044622146b9819d08263f22111c425013a331c39284672172107452341918d1e146c03f854f09261324071806102de3b2c0c8822b1046088c701422b810a00dc76b422380c23e847e48eac8323109404e8cc7031a119c85c895c82db1a3c001851b00fe153c24984c900c2038c384819102de3b2c0b6818f129906466c18d4d1b1a19546a0416d8a3601fc030816f1d9605b40428823085e0afa0b6c037006a38c2001c061000622140b68069084a038c846821d00c21c24765819104560bd424b80990b062b2c4348567044508ae6f88df51c1637e401b8501204105b60308003110a038c846842502da0e0c1158dc11a8236346b98447204108ae0308ecb1c0606460308190844711a406f81df16e105b6384868f1d820d24267400380c2038c3848425211a143410e809b1d0605b40c6863f057e01840018dc11b8614146de400380920184212816f1d96000c7708f691dfe3d8c01b8213089602141158b83013a11aa0b6c061044635046fa8de71bf205bc7658037015a0e8c0b6808484470184024849f009201840b78ecb00060e9c7708e53006e088a286c0e3211a01841c18e031d06038c0308709084a1a3c034850d1d9625e4267c79d0c0217ec267450d80c205bc0c8cf3d000706444708003131d133e34d814905da3f1418d8338893f360c6a686271b190d7e3cf835e81c7038c0344449a0423bc20aac1a102a9038e212858d0bda112432f850d01c6127c2ef8555203e062405b84ef0bca0b1c030842508ca3ce479e8f3f099e112c60945e58aaa3bec34b879f0f2e41ac68045df8cca0afc2c684490cca1434071849f0bbe174a282c44b0a09177e0308efb0cf9127e33280611c0610942c685ed0cbe1434071803d0266379405885d50892018434785df0102155480f81890902265c24f86351c81127e3478ff30d921aaa058c18d206202c424f45df81c6143422480610bbe0b1c32683a68bbf24b428ace8302d239021d3ceff1cf231bc71c40e38cca0184701858d0bda112432f86650a1a14541d3806101c60b0c76b40e380c210942e98555031202dc3ce84ef0bbe00ec093890501c63ce4232874903ee13f22efc0610f3a177c30c85e5099e3cf230cc82310fe186401a8181010918667188e551cae09a41be45e580c222943308cf88bbf3b747b28e4f1ece00dc13481810bc9174e0308f391d06198479e85058092174a1d3c061084a3cf476b8f391c06133c02485df211a3ce479e82c70a0a390401d8127031a42543ce8f450b5a19147418a8b0f3e0e9c39b84d50c3119167018f3d17c2265471b857c8a0b3ce479e85051d0615540c480b70f3a13bc7a2818107fe16b45bd820d171d14165f085048b0f20ac26b837d0c8914562c6865f0bda1434332844900c21454717867f058e3cf476b8e031c821e747a283ff03020d3c042882b1046227c7d088e1078e3a0c1cf85550b0d19fe332844900c23b5c2ef8e028a1b199422485ed00c21a3c249850d0a5619f67018e831de205bc49646658cbe025c2c6444580c23ce479f84451e79197e05284490bda0184347807f0b06146c2aa865f13421e747568f3d1d063bc47a285b51019197e22480610cbe17b2330c44b1e7d197e2c18555211a3ab476b8e8308ee196601b82c302c63cfc04282691056135c63586458f3a3d122c6c449014e01842c68d1e8bcb02147e7837c8b1b179410f84890b1a018434782670c8a196414a842508d63cfc06f8f39107626c440b851b114a323479e4659891216348468477014519162f284890b1a018421286590cb6179416184890b1a018479f8e411076028c40c8583104a1554322465b88d218b232cc5d50586087c84684770f3a19d47a283ff1c820d3c0c08b6f0c9720ac44f83ce8bcb01842f28d1e8c5b1754834812b097e1e7457745e5814e1794244858d00c21a3c79c862d1e7e20ec40b88a5191a3cf4691851a8c5b3b5c84689d301451796244858d00c2109431685e5091216340308f3f1dae390441d8819104a028c4d085831de2155415a86458a822dba2f2c5e512ad18d60c0892d1de118b62ea84bf20d20634095879d068a0c1c44c862d06f611a42a6462d93763b5a305cead14a63cf22f6c4890b1917963018ed68bbf182c77845d399f626522dec03502ea262c529458d80c23cea2b9c04900c2294c7e48e8e8893018478844478a7620cc7e4444588962b0a21bc2c3056a3b3a213c0af00d1107e0308f3e87e33bc43058ed687a71e0c3f887a487370204059802c87331b6429b8300872f03b4432437d8dfa0e5a196cd1f125e3c941368ed286330acc780406d925e01b2158c2b11b2d0afe0308e02856316f46c041e19dae0ac477840ed86e233ac29b406980c2368a033c00302990186243806103a201a404380a1090a019c09d81e101da3dbc6d640ed9b5a0c6464480ed00d2012409d806111fa229c69688b706290786034808702320182076c0ed1b5d01a669f848503c203b403081d11b5a36bc6d482a100d2019c0768daf1b2e1bcc03085b302761e746d8841f0f5e22ec24e844919c2109c77d887f055340446c4406981da36bc03081d10542365c37985b300fe04ec7a08067063236ac24e839911763384448803d0096402c6c48069042e1fec34a8d4b005a273c32c8d5d074e0afa0f0c4851a7e) (ReplayFast.packedGroup 6 0x347c79e8a051d0513de1df8c588767301c60083b318090df61be8f4489eb01e411e410789ce041a06bc0d709d3004c7fc42ef8a260e4c1774223844608fa20eca871cd61072215cc4b08563122206c40d1ea5133e15982c71b1112d678d8e9509690b862d885b905c105b624786bf02d912d61598d94893f311c1dc8c5486330c6479244778772313a1dfc3bf076a31021fcc91912ea141c4b242ef84fa0bbc14b43f587f20fd436d42ef9f220bba0f7c66d03dd055e49b8156843b08746d1446b98be3f9c64987d718b911165b98b51076a2df20ecc91912ea25c44a2894912b6195c0ec84f6885b01b41c882830141103622a8d2887231c241798acb07da0ce21becf7309d10cb65e98bdb077e2f620a7c05720de148c22040e380ae404c837406d80da3b5c03680031e5201b46d180e3015e42341be40e380da368c01b8391073a01b407182cb081a10b41968295029e10be7418e031e223cf40b78dcb216910b684683910e12103403682cb073a038c68f8e831c0605bc115882311b62384168842d1e790eb684683ac881b01b4165803707220e740718d1f1e7e3344741826d075a3c442c390b4872307bc036c06d215d0df630e848f0b9a1c143478537085e0064220879d12ae1e5c1c88d1886d706840bd8148838b0ffc2d885b70645053e4ce853c80db01b407184b080db0dac243866d1e82038c347848f073a01b438284770c3a173429b87ad085e020c00c80230882133405181c51b5234fc6ae8d890746053a036c487088a01b4206866d090e0e740198dab04da34fc5b58d5c80db01b43368f41075a0812036c0e30cda121c2068f41075a01b46d5837d09ae22ec3248d2c86fb365c1be8d2c881b121c206844588aa36aa206c445090e19b40718f411a7e36ac6d4867b04da103410982b70bde2b22222c4870b2619b2217c79d0a4d10b629e80190042123c3478acb0db21f0c311879f04fd103629e8023003200843cf8797191e09fe39b827709ca11b447741c5891e1c2447b861d05e617340e284410f8609fc83684e509aa1a142f185a0875b123c347807f1e92188c436439189ca13520b6c5950881038e217840d075a05b4071842d11be0e4404c8e831e22196476b442f8722368a216c16d0722025c756440d872207ba1d6c445072342bc243816d00fe0e4429e813a87230dac46f8dab075a05b41c8836b1b5216cc6ae80991b2e012c37f8269081a117c47784cd1f9a12d446a440d84d21bfc2178da4875b05b404b8d70872305b424380e302750e0e6dc84891eb505b60b683ad070610341ce8391103505b60b683911c0505b61c1848f081a05b429583ad073a0e447418da31de24284216822a82db0e4476b83911c060e0c206839d07223a0c6d18f3d059623840b6440d872207ba1d6c391075a3ab21c8c4871a7e121c1c1866d093e2afc235839d0ae235746d2867b033a05941d1840d105e215c046908f05a20e446d8449f870619b4235839d0c120e746ae8da9033a238442a81491a5911ae24383ad1ae111462438d3e889300ec1cd44478a7e2102222c0031e5110be22885a71ff510b64118f9d0c8d104e68a8f30875b0e0c216839d0826237c04e879d1dae368c79f8e831e8a3c44102803702de1bf41ff8269075a0212216c1ef0827121c69f83830cda0e7446f809d0f3a104c55f863f090e36ac1028db11b5203846c08d5d1b2e2384134887f06f9104e1c1848f0cda02741ce88df090e08146c08dab1aba36946cb8269085a36a433d853d0e4a14ac209442d8dfe11440d185ab15c637ac16988bb1b12135c264837d0a1636c2213c4510d1908e637f82388827107434c4069869e060403443a79a8a3ca21c1c0031e520dae0018d448693000c176c66d1e510afe67586d681733d546d9404d809a02e401642238a3e0d720aac7d7174d038e2aa858280d313d4068400380c2368c034806101c6000c846842712f217fc30387970af2380a034c06101c6000c338868f00d2109c28d85751fd63bc40ef8f7080d3018407180030d1e01a40aa893b088a3ab20aac0e30ce2088c21389790f2e174c080c55503120d42034c04900c2038c001867102aa109c03481011d5a3cf47788e41057616f2034c06100d220bc4248ead1d06112479e422381c61a3c49d421d85763bc20aac0e30d1e24ec071908d00c2109421385d512f2027432d8155032306244cb41559d06347c79e8a051c8101a67e3815500c215cc75d400380d202bc03080031b4505262da8fa88007000c0a485550b060afa0a4c14900c206440bd8eac832301840c882cb1dad0646024814900061a3c040851b00c208ac4118fa10c15052600185550b060184071908d084a052410e8ecb057e1094071908d043a06440c08222832301840b680490f3a020407187091f4222947e38fa503320b44828836b0dae18342168425013a037a0a4c0030aaa160c03080e3211a10940a48ecb0322208c11581811c060184765822380c239047788ed70cde2a2c1098199073e3f1c7cc82a2832315542c180611c0601243ce808101c61c240308fa1114a3f1c7d2819905a241441b586d70c1a10b4331809d217105262aa81890f3a02dc384868f05da3b044da85fd0c0217ec10d83a502920c6c1bb840b0671000e0308e830006109a0b6c8230455000e0b6868f0006146c03f854f0926)) (q (ReplayFast.packedGroup 6 0x37cc010833905e21e9413b84650739017603680030032093c063868f0d5217fc303804d0bd2008c11e837b092606543e187a50b9607c479b404d80321aa402e8077014a0064038831b00da08dc001824f111202d4354805d0bfe03b43cb80b1009a03a403c80d281d30b8c1f786d681a71fec0ec83b28163110c08e85d502661534069827e809b1aa43478d19009a11d40ca404d809a37ca038c0190d5201740388077014901c603680190006093c06386a900ba02d40388465026603b405880f506ce2644385813103b203a479b40f58d5201dc68c81330d52031c303868f0baa02c41538ceb0dae0c0410b8191197103b635486070f4a3cdc3c487fb03b204c4074c25901e901c6347806d0032000c06386a900ba01c40748371062e3d84790825907fe30341638daa81d31a3c03680190006093c06386a900ba01c405a860701d203b47b08f2104b20ffc62c40ed862e0da41a482a681d303a41b4839081d30bec08e40b580321aa402e80a300ef1a3c24b8583072e0652038c37b08b616a4385836906ce34640b6405d8006006412786a900da031c2ff868f0ce2017404e809905060ce417982f11a3233ac0ca847108ea02d4232807100ee322439080ed027e1e5c2658df301d203fc2b589c31222058459f40e98bfe132c6f989970a8e137425481cd046a03a4596413f8bb60df409f40ed88ca031c303824f06f6116c076853f0f2e3b241db413f88d63cda076c37b066e14a42748364816b1aa41418099013a031c127839d19120c5c092837b105a299a02ec01900ba0cb418d8f490141017603686710d1e0cb41198237077201742ec87970ad615941a881ac80bb0ee4036832d04f2006418d82810006093c444809b08d21aa434783b506e603b4179805d09de11d436b85030f0637cc05a813f09fa3caa1dac01906361aa468c83b487730064196831b00da1aa430383b90baa0f4c1da43b980060064127832d111201b423486070bfe0ee43c18cf1110e132c2a4856e8773006418d86a9076b0c9c36b432d8006006403680df1e6211a433886a906720bcc1788ceb062e0dec39083b3065a13dc3208c53077231121d7c097083100a601e883900510eb601e88391fed04e6249868f027212021cecfd307230c5c798438d836e255475985a286cb412c5544349824e343a15fc37107da0fa415f42fb8266343a026c03d050e08cc026900685c302d44ff42d99e3a16c478f427f8266152a12cc6fd0e023d5a122c1d90d1e1fec7f982fb0d9226e424041dd8d1e355412282d908dd07660ec82b3058e362a0eccd9905763ba20e3c019069105b60ca86d7092e0c02098cd2b1e3904762098f2880b312a402c4107890e145205cc2e1017103f60958aa480b30414278401980da379484681ef00b214f4036879d091e14ac1ce8feb0f2e1e7c010807f0a9e2adc39b84e509a615b42b484bb0b3600640ee85f913220eda00cc68f091e016400c81ef0f2e1e7c0368ab70e6e13942a7853d0042134c2b4816d07ea12ec2b680fd157e1e746f6839d02621d6c07083f880b3423402c848f003201b40f78ab70d1e041c3cf879d0f2e21b444387370832008c028803d0402081c106856f212a128c1c084f50875041e02c810700fe029400c81ef0f3e01b455b87970e6e041c0118021007a0474354824504820e342c58990823b00640f7879f00da2adc3cb8737020e1e7402c803d0d1e071c35581ef00da006401e80590f3a37b4041839d1fd61e7c23e802100fe0144247868f023a15ac2b48209076e03942558237054e01f421a8398823b020c0f88f1b096a27dc08e89da838f17547fa84cb2109047648986ff03bd041e247806d03de2adc347886c81e70abc788405b8b5a16fc7914059891e0064028806d007a07bc1ce8ab70d1e1c24338809905063e1404e897900b610b428d841d0f3a0ce40e386070f2e21b468c85dd14421cdc010802307ae016483689ff023a041a02cc03d004608f47e8838f031e03cc0ec8e6902de35f200cc1ef00b214f403f80190145078e28e84190e4a105200cc1ef00b214f400c802100da2adc4bc908d0c0e1e5c13f40f982e2144c1c98f9101f1016e247868f0e1225e4015879d0c0e105c14081e280b30164053805903de0eb4050405980b201b40f7868f12f22adc247908d1a4621b202cc1ef0f3a016c036860700b23f740f1841520560fac47280a283c72adc1b2838b110e2b9c513405980b601b40f7848f0d1e1c24202840b0a36423402c87971a3211b46f9825911de139c1bb405b80da181c0f7839d156e123c02d837306da221c51384c90b06006428f846d11de13ac39884a3075e028c0368391046e078c2b583b683c711b42c1876d0a0a291c4f183b514c5016e036860703de2adc02d84c50a0d016e03681ef073a147c236805b0f3a3f4c55b848f0d1e1c24338809b211a10743cb886d018e34646f98019004623bc2738377211208f41a98505152e291c54c8a631362078c32b87908a3f07bc28dc06d0c0e2adc247868f211a1e5c43688871be6132c01089ca8a1b0dec43e823e8a17014422f8ca687eb0fd43e285a282db123c27285570b3622742cc801902d904e62ab813886fb060c1be429787260a5a283c5830145074e1bd81d3047d10362068f44852f144c13e82971f22094436f450590b214067208e031b46) (ReplayFast.packedGroup 6 0x274001844310b202e42ea834b032e11ac15d85b11e09041611f87270ea2424207fc33919da1c9a07cc889210e116a07acf3f0dd23d0a076cced01b103a631580d99efe110206bcba502aa2dfa06ac6fb0dde3d4205cc32700e102d638082390dde3c9a03bc41f1e6101c6319833c80db14c425740598a22045a009c01300b101767e9850c809b11ec156402b8922053a014c75107c5008e2ff83fa8033117409a40178de20f72001c06d1bca000a008ca1d1f5a0a2411f400380060064008879d05d900460018019049e01340e4806d002e004403f89a1005614f420c81d900ee025c06f84691fba3cc460d8c170ca22f4a008c017009a072403680290a7a0044011805d12f2078a02ec53d0042000c00c824f0f2e01b42ff86a91be609dc232811d01723cc2014c0030032005c3cb804d00da3f9402e897908320cd40388f37014600a41c982eb00da0064001824f12f203b40518029007a1e5c0e4868f016a1b0480c80d3023a058479840d38baa04cc265854c816b000c00c81c900da1a3c0ee83810c5a04744f18c1b183a16143ea8c14805308fc4df8029070211941008a4480e33efc02ec019002e1e5c0268fe500da031c35482bf00ba0cd420a8ceb07160e4c36b870b060101760018019002e1e5c0268fe50d1e1aa40ca847500da031c0e4807100ba027405a405d849e11a47988317174237cc1b4821505c2095200bc04d00060064127806d00ba00ac1d7806d00060064127805d00fe035409c804d0056268424b81c90d1e037c2348c8901a6088c2c1801704fa144c07c816d0aae04fa06ac06d00060064127804d00ba00ac24b807f00ee035411180970726106a06ac0190006093c02e807700da0134015849700fe1a3c2c18343052e088a069c2ef120101de35480768057125c03f868f0e12026c17a802b1f961b6c1988d19027208fa02ec04d00060064127806d00ba124c06980d5007a0364074827b01ae43140e5885b06ba0772074c0d9007a04c206cc4930d1e1aa40ca87c319e1035605180d380ba124c026801900da1a3c384802b01a600f4141809d06563f2c36c85eb0479034e384805d00060064127804d039201b406f84691e6202e4198890081731a3c2ff86070bd22a6454b83db0c7a26c418d8a9280bb000c00c806d009a0174051803d01a6035406b81c904e201e41068f3701d2076405c8f311852308c3278c1481af0e4c347897d0056105206ac0d300da000c00c804d00ba028c01e840f1e6e09042f5841903b202e4798820d061d034e00180190d52013415f8d1900ba01b43548607039202941068f370f4a065c3c487fb03b10176026806d0d1e1c2402e8283013a02d44be823f00563f2a05ac06d050600f4384804d00320afc68c8fcb047a17ac19586d680bb01b4384804d0006006434784691e6201744be80d300560c9416f405d8e12013400c82bf1a320174038c31b064a1b5a02ec0190d1e1c24001804d057e34640ca847500da031c3038f3108d2072405083171742102c1ba821504b60bc411687a513fe08f484180d50e62035c06c83c50a9a05f47ac81851b69013605a8493009a000c00c805d0a7a14ac4bc81d91e6e027c232811d13c5017605a8493009a000c00c824f00da1a3c07f805d00fe268402581c3070601c407a8575002e160c2ab83b104f60a1c04b824f020a1d440c983b6820b06f439b8a11203103d613d82870096070c07a807f007a124c80381c1037a01e40f985eb0da2041458a85a280e3124c111405d81fe01b40018019049e013405a803d026201e403880030032093c036804d016a017407f803d0262222479b806d007a0064001868f01d2076460d8c0713c61f8c3eb8c150a863072038c0030032093c036804d016a03fc01e8071026222242218f37023a027c24984ed04e201d42e789d70a9904c6249868f047e09043a88023043213b42e440ff80ba02d4249804d00060064127806d0d1e037c23480a300fe268407a8c8901fe13b42408557026209f4289816d027e029a0b6c72908b207640b0cc17183618dc60c413f8e6e40643128a111772338c81a413188d2194c41c80a7142240d207fc06d0032013405a80f5120207cc13e851304a607545dc8735162a338c0538493206a1b441c640f58e8a005c3d240d3847e0dec48040b58006006405a8889009a071c07a8f370006006403689791342076403f868f092e161406940f580060064026806d038e25e405a88890d1e1aac05180ed1e6e034c09883ff00f209c460385d5023903b6122808303b1034e34786ab00da25e40018019049e03b416c80d307fe1b1435f89df203221b2076c421026103a63fd83bd1aa9034e1ff8c0f0faa304205ac06d009a000c00c824f107226fc02e868f016a01fc24b80d3014e00f4825886d0445034e03680b51342125c03f804d0006006411f837b00ba1a3c0ec82231e6e161404b80df08d2305460d87e3180d02d6036804d0006006411f837b00ba028c01e840f048217ac058c1d91e6e3cc45eb8293181618ec5e84071809a3efa02ec979009b000c00c824f00da1a3c2ff86070d52013424985e900fe020c02e888906361b6412883990506037c2348a991e6209cc54b405d8d1e000c00c824f00da17fc303804d0bd201fc02e80a500da000c00c824f0d1e1aa42ff8607009a17a424981950f86)))) (q (q (q (ReplayFast.packedGroup 6 0x319c19a830d05360b5400f8c3c81a711a406f8617190d031e0da88e4818702dc014809b1e2102f637785b10f5e37ba05bc0290fa2000c05b87cd1cda06d447280bb80c2351205bc0b7013e1bbc2d887af192a08341ff8c668173018478740b7890e365c04d8028816b185c619409f80f2016600190b6805301640148f3c80df30f480e8c368047008c7194029813e00a437887af00b21f448468e03001e0b5c76b806f0d7500a602c80291e2102c61a78b6c813f016403cc0031e85016602c805b890e36a202cc003216e016402d848700e234fa03bcc95203a3172038c2d70dde213c037c8f3108a129202dc029055d01663e88f41001e42ba014c0291b4600a400181ef0fa2423400780591b5236bc2d886ef00b602746d48daf0f5e1bbc2d88d3f211a1f44670801b008235741ea8d891d82185c3cb8c9509aa07dc33c405b9b5236bc3d787d11b56185c64a85d51b4a1d8c6528e5d10fa3f4c6268bf7044a327a02cc0290fa242340078d80809f288c3454029813a1f44846800f03de121c70180031dae0b2c0148f3d1e861ebc68f81f91de23b0431c86170bf6180424c87970e6e013c79c85ad003630ac741856b03ee02ec0ab404f8baa19d41c2850080533cf40018f430f5e1f4430b80f51865009616e89f3004721dc35d401b9806004671b8c90801f000c007801b007a004404187fb1fe60fbc74383090e16103c1b4804f0eaa08d401480b306b5004606e81ef0022063400d803d024e42543cf87971be61672008c1ef0f2e006c00780030c2e0044011828b050e01e403a806f1322027c012829d041a08040fa870d02b217cc1b9805b007a034c05e904a804b000c04f821f03a201dc09985d50ad215ac0fb8b0100b23c4c1ff8bc71886009462d40598a1e2c5a011c1ef00221e7c00d80030046180c203868508c20a9c35586910c61008e0f780110f3e1e5c00d803d001e000c30b8059053a083410083350702090c01188870ade132c04f805b832e01c4267805b1012366a038c539172d01660f780110006185c03b82090006185c0f7801100ee15ac0078569013e035c0fb83050036017c03880b106260ffc6328bdd1616318c62d865101e2030c02c40b1801e03ca03bcc5f08d601dc3f187dd194901de2358c5f18ce1f54632407180e207bc008800f0006185c09c80770ad607dc0ac809f01c2035a04fc0b501e901de0f781390bfe1a9c0088797003600f400780030c2e17cc62f8197023a2644080886d039e126410780510ada01f421884f910123692038c1ef0022006c01e800f0006185c2ea850b093201c411f899106d218bc39381970162018418c4071813e1a9c2ff886c8023006c194801105162222008c01b001e01c4301801080e31e7c01e800308b61dd41b4809f0a16090c24c8023110e16440e940118516004423183ac8037028c007c003001e180c81f81ef161e006c1c0818d007e081c84a401b8c063b041428605162a40fc19c830b0c26264400a818d212a12ec72c400f800607bc3cf800f00e2074c00d840b080a3d4c386810480371aac348897d1d821e7c0e98797000602747a980771efa2c3c0f9846d08d2132c26d80d9003632c2038c1ef001e000c35380c701aa020c3fd8ff305ce0ba465a864d017212040c480b7093201c4205837680e3062465a80b705d202747a9908901061c2c07e807081ab031c0f7800f0f3e1e5c00180d5080a072404e8f5301da1c3407440ed9be617fc23684690baa132c4cb84db03fa151a074c40b0bfe01c45d09083028608044438df313fe12ec2b740d583de04e400787970006027407c840d1e8a3d4c06a8361076e03b4236846901d2136c6f940ed8766127c3758ddd05763c3206ac09d027217fc063879f0f2e000c19c830b00e211b423485d501aa03b421880e9076e226425f899081d317542b682fe81ab006c00e903113fd003e0f780030c2e003c04186951fe632d47608481018e126405c832b0c9a062465a8695010612047608ff30ff6000c04e83270e1603f40388f3f013a0354074813281fb062423684330baa03f411a8151041d03a642c85d5132d02e6444837b0e15003e0f780030c2e003c20280b901d21c340e4840b020a3cfa074c09d080a102c00180d50e1a1aac348847f12fa07243cf8003047e26fc3098381002a050c818811708da03fa05cc00f039207bc0018617013a02e4106821d032d02e60e4800301aa03a407f80b908d903fe6428c87041a1f5463a40e990b202e62ea8201132d003e0f7879f0f2e000c30b809d01f202e44be86ab0d2203a407f827905023df479f800f03e503fe07f8f3e81d31aac348847f12fa02743cf87970006035403b827905023df408b8133001f11b423480e90036003c67190311321045e22180df10b210e426d852e80ef027419c823f137e03fc18589910c2600fc818846d1c2a01da05cc00301f2027430b80c70bfe04e408b80b906720d841db856b032e317c08e40b9800603e430b830b026a04c405c413598be175405cc46d01723cfa08bc1390bfe031c00180f9013a185c06a811706720a0409f813482731e5c09c413f8bfe031c3cb8859026204e60808fea822f000c04e80d50bfe031c07c8617022e1b741858135826211b4099cc59190a1f5c64341318f3e000c30b85d5032e04741998990823b10ac1df8476822f) (ReplayFast.packedGroup 6 0x1fc2768003201e0fdc3ce87c8820300fc7f98d5506a60e1a011c023055d013610b87fb099201341d289b88047008c25840fd8b6633fa03cc80b045d008e24380230006042a011c4830046121c03c40e38922036615e8f8b02a6132206ac7110c7101e66d38daf013635c415090a91b4236b403c8dab08aa1bac06a8da90b66127405e8d2c81ab124403f854f01c613b424086cb0742239406a85c709be1e7413540d59b5611546b88da50a6611b40a08113094101e604d8daf215236b438880791ae242a46d682a11b422aec6d28453022603543778d2c81ab0a846d08abb0a6635c48548dad093a22f43fb8abb1b4a153c3ce8db1080207b40f58fd902be05940cc8d4b11f23572011c483211a121c01140b98b8e386a038c1990475008e6d380a100c2368469f80411b5e042c0388da50baa008c6d584550dd602e46a5803101aa3604012879d011636c47d088b30c9236146d440d59b5e1bac22a80611b4201041368875124e07fc0cc88b704761a0424e40b98baa12fc316818d20d20c1c095892911321e741bd86750a8e21b44cb84352031008e388879d0032008a038c0611b4201c46d5804101723fa46c0802501161e747d08db11166109a05cc1ff116e109c696407188a61c440388d4b022202e4018887b1b1102e638880f900f300a469640718f3a36c401485bf0dde153c2e5848d1e6a2b3405b404f821a013a022c1af20a1009e4da802719f9009616882dd0afd008e0148db0803f007c6cb80c5003f025c01181ef00f201140308d45004a007a022c01f00f207bc6d18e0300e23d0c01180451de234ec3878f45056a0b5c3708025020901c60018d34808b3bec69d402588c20a2c01e850b0182082409081fb004a197405c8a31047d00960288e0d20ce0b9444c4023803e01c406a80250562360404b8cab195e362421286e11a7e0b4c06c8dab11be36bc71983d100460f0455986bd10e209341f2804504be099442f836301721dac6a58ce5075503661098da304d212143418d51008f000c6d74025812e121c06a8071003e1b840e884371de23b5c6678cd301fa380c46f856305a63d0c12f826513e634ec0128a77132602e47de80d90e1e0f9472088eb008a011c7a28169109e069206ac0d500e2025c2438e0307e23ca207ece031e7e3bc42bb8ed680e3025c03840d5816a368a038c1ef003e03a406a80bb00f203f46c08d3f1b5e34ec07c870f1b5201c46d840c9869e06040644079803e07bc07480790f3a1c5a07ec48701ab07bc00f8ed71b46380c0748f431a761b8416181010e1e3d1408a80f905ae00dc846842f07fe035407f80fd1c8104567018f4305ae04160dd8f2882031e7403c40fd88c2014401d8127031a0a4405c8a0b0cd20d6483340d58baa062457d8385133612f43cb80d481d3000c69d40118022283a05cc03b024e0f0a03cc71d00061c6a00fc079017234ec00180e9003e025c55f848d03de172c2958f110cd60c142438d9f1a7a366c6c385bf15fd01e605c8d3b000603a400f8097157e123403c870103de172c2958305049230ec2df82cc80f302e469d80e9003e123404b80030fa201e437881ef0b96153c29583050532285427684810d2209ac27280fd007a246c28c40fd83c22fe203cc0791a7502e607e80b901fa3c4207fc2c7006a060472440fd8176025c70180e91a760ffc03c86f11e520b5c7dc883509ae0c841638da281f3123429540f59cc2208c85a40f18ac207ba076c6f30dfe3d42074c0dd01c334ec06fc79d03dd036614c8aae81af07ec5a340d5a0ca1cda069c5af1fd9030614583c2816b01846d040a586f2200a009c0270025016e22e812309c62432015c5f5214900a60148f3d00b600a601580d90052007c3e880031e863c443d786f10806029203bc4cd0c1a10fa015c0d900521f4400f81ef00063d0c3d7840100ee177406a80f501820264069802b0286426c10e80b48183380c0d080c081ab000c7a1908d01be01fc15080d71e5101de01480d90fa2007c2da81ef00063d0c3d78401211a01dc07a80df05423ca424880d50c72087206fcda302f6380c1b580df10ae347c4128f6f1dae0b2c11540df83422c1c537814881b300a400f8eac81af015c248845d0876136c29a8b0e81ab185c61540a58832185c633406f9d361f1c3c684808053007c014830d0e02000c85e80a500c21f4485b87af00de177424380d4818722c42bd40b787be1202037c5b10fa201ba014c4871b2e000c00f84871b5e02dc3e880c300520a842ee80d58f5e16c46d080bd0056127430684430d6e34cc47684cd0791030e001801f090e36bc05b87af0b621f4469f8d710342100403b80c1818240742c78bc681832f3c2238c66816f121c00186ef1b5d00a62d887d1005236bc3d7806f880201da014c7d11d6a1ebc30b8c94803f007c79e805b003f1f4400186170052035400187d1013e1ebc06186f1016e07bc01483ff003e3a0c778816f0c9a185c76b8ba718ce06340378e40805307bc04f80c30de20c3405b87af00521f4400181890c3e341c1f98ba707fe319c08a83e7082a31341ca80d7164a03046a640d780060b1c05a40d583de1f4404f87af016e030c37883ff0006007c6c6864d18ce03545d38d5f02d6353410681f5192a3eac2d68dbc81ab06346c18d4d00df0d3c1ab8c4c803f0c3416a806f1cda)) (q (ReplayFast.packedGroup 6 0x504011844d21562c3438888c5022207e40238ec1140e0b2c0c0834f01ae2c12060c0a9015a33f409540b5816a2634766402782e242ac69d80fb02aa008c01b813b027201040fc845704da098443a813f124e030440b819901f23e8409e8fbb03460b44013837e81f705c4855802302f203ec07e811102e6208c4138fa1102623c40648199026105e60b890ab00462314020845710ea20644128173806e2ffa064c037019104c605480ad19fa04c20b8c171003e01620b0c8a502c105c6011809d089905b6019804104ce271a0b5c187033505a61ba862b09f505963bd88bf0e15033e08780ce82c3112c261411b8986046c55e40018002077a0acc0011f45055e0008be082ab000472a415380023b8a0a8c0011ed9053e0008d2e8287000470141418002390209fc0011c7104f60008e528277000467a41398002389209ac0011e8504ce0008f6a82630004748412b80023a0a093c0011ced048e0008e8e82330004749410580023a2207ec0011a6103ee0008ebc81ef000477e40db80023be2061c0011dfd03060008e4c8177000477240b580023432045c0011d3d01de0008ede80e70004718406b8002360a030c93b07be1db2008c5ad0021016e246854f090101660008eac808f000477840239b4600062438047090e07bc01180b5061a007c379805900b6118c0008d391e82000c69f8d7100fe10a40308da91b4216cc248841120de1334306879d1b621ebc061405b8276048c03580230116026402c8d970de601846d08461092241bc30680bb00b2008c6cb80611b4210446d4805b003e34e426485510aaa089c1fe84eb1aba1e740b8819f027101ae0918d390046022c04c80590aba365c6c486f305aa01846d0846120de183403b4059890e011c243866d00b202d4039808b1ae20184379830d004636ac6d08abf08be36a4837860d00d602ee6c482d500ef3f0407e88f3108a01da035c5b300c23684248830d1a7201ac2648d810aaa08141348d5d07fa0c8c4418fec816b008c04580991b2d022e0008d3e80e70004339802280d7013469c4059890e19b40398059061a01ac011801f0de636ac09a88bb09ae01de0008d3f00c2368424886f31a720134154407380b20c340358023003e1bcc6c08dab020a04d2035c023003e35c202cc2af004602642288001890e34e400180011b5d009634381e90d1100060008077026100062438d3900b2008c141813103a200f47a080b500023dbc77d8603207e1c4423080c120f2369c06d8cc3080e2c541c784110b7614b407b8e8501f60ce41bb813d0dba02ec2224001804634e40438131016a014402c8025050607440958001157e117c7978da914ce16cc0d08109011a20d441988910d46079c4278d2d00e500060118d391b5604ac09880b500a2016401281d11b4a04d445a88b300d63ef47d0808b011a00240008007033206740d08d5d1b5204646d381791a9611247008217073e0a946c441198ab6008c69c828301f2398c6c482a5073e069c0ae8607137d028e00f81b280b3121c02381ef090e016437781331b6101662438059008d01de0438118808f011c69c4059890e01dc02c8131004602d455f845f014501de336848700b204c40118d81016a01dc2308127014504e62ee8bc480b707442e0805a8147365c0518da8824f008c02884611a720164043800301f21234124843d0c1a03f6158812680ef01dc07e8f171e9e0b5c2cb87b681fb01dc0e88d97026a0dbc6d4407783a204fc09a8daa80b301dc02c8d3880ef121c69c81310046360403b8711016a1184028866d026636c4014848d01f210f46c4860d05ba0adc093407780ee050409d4077804604e46d885c51b5602d40288abf08be36a40d087af00ee0c5407e88d51122230c35b86430fcd01de45d88b31122224c03b4141827236c42e28dab03a2369409a87631176230c09f8da90f5e10043f5413f916a3ef405a8d3901f211e46c44139826604ea09ac53307763692099c79d1a7104c62438122825734e40018daf0dd636aa091c1231ae1049e69c80031b0236247078dae8247008c090c09d003d04761a780aa820b09a42d340778d6e01dc2c0402b821e00aa05ec283007a3844552870a8177057c3a18172814716cc01187b703420b5c41a8833112222bc35c81b90af9020e0a18a131fa9008e24280bb004612c202dcf470b663aba011c023061a028c0418f411a6e000c85b805b023a041409080bd08aa322205ec02305aa121c6d5826f017a22ec26b82b3063d02f606f812280b7000c85b811d00460c340828121014e0b5400180bd151e1174306805b1a6613342438da91b6216c471d4123890e12746d485b11b6102f605e8453059902f62438da51b5216ac24e80bd084636c202dc5d700b50476001811d00450416011830d014e04140f74121890e3622041cd370106008c076c30d0ced020e2438d3f010619b424881211b52008c6d5826f08aa000c076830d009a08140e28d2c8107008c18686770105048607c81ee810734dc3368f4108a21a54041849109920b6c832886c814b0ffc716405b80b6029208ec6f3216d031e1ff80fe814b188438787710812262405280c6822f1fec7f9840f1aaa0bdc1f78bb8801f1c443ce800e822b1a5479a879f09761e5c34e4105820a092a085c4410cce10ea05cc0b904761e7412e4105892a) (ReplayFast.packedGroup 6 0x28c04e844d009203540108a4d01463224012828f08c629ac854801d07b23542024c0d500422934051809d089a0e9c0958b0d0c1e3f240ce81630f3a20cc0b380dd124a22bc2218509015204a40ad4019806e3ae2006cb11118a014460188330d4602bc024801901aa0034043808d00e6179c245808b02a61e741b580ba811b2c444628051180620bc41282cb02de2dba028c019025501260248b11003223145868ff30ff60b441cf8fbb105e212409581a302de052a024c01902562c444628c03034620bc424804182ae011a00cc0d5010e02bc00c8021097e19bc24d818b025e14fc08f803f2051008600681408033035400681410baa155425f876c802f1e7c506400d801a021c19d80e9026a005c006844c802f2c34846800d006a02fc079809f215600841d380490032011c00b81751056208c44f8fa11f4a0b44155839f05960d3c1e64021813e42ac02088c502ea0354006803500a2117c55f815b034229dc0238695004202b4417808d14a60b4400489b505560054058882b1046218c470812b074a0494165834f026e01f2058c00d006a02fc00b40ad806a02fc4128016813f01044628283007a04540ba8035013e0e9c7d2882f104a1c5424480850abe0aec3ce804701ba100483f409f808223140ba80d5001a00d405f808700a2117c55f809f02b6011c56d82bb1315027e05e8a668113020c48780f2808300340438a1880330b747da89f2801f428405a400d801e1fd45868489001a020c04f80e901fa02fc846855f074e00640ad8a05025601040c484730f3a185c06e8181018e1ebc855835f0161003607480fd010e10940068571140a1264020d08d0abe04ac2ea81891626018425b86910e9d003607e800d104e20c47dd8083022a05cc855400d902600340748035211a157c0ad812b0baa1e7410581af1626037406084ad0302031c068834f215500364098083013e03a407e8041006a02b400682110112110c846855f02b617543ce820b01ba031c85581f9069e03240b980470156042441184ad0a8a15347d084e10ee6243c06b80f2818f020c04f81151276031c0794089806a03f402080ad001a0d041088145114e020c04f80e90be2157c0ad80f9211a082c04440f983f20f6402340898c66022485590b5127603ca04fc09f05a203f401a8b0d01060b746448047022a26d4855821104da05cc165834f1cb5027e2458923013e122427f855f01fa3eec41888a71d7e20d4448882f104a06045b782bb074e011c07c879d02b630bc06e40c78de2031a05bc24b0f3a34241b6807f092a153c05b8f34822f0b1c645410190163eca052c6f10149014e01f810100a6045a09cc48b0263000c6a8412f91c6047c24d4129825e00ec2e384bf20e2410a07dc2711e5d03563ad800f801e020e07481348103007c0a74075859635d44c7406181021554240405d8aaa132458c402b96962d1403a83111671009e19f815c802308441cd400f8022003c0d94011810e004400780a08023004407880230752008c0138f6f1619009e01184ff004e008c1d48047004642a4491811509e60aec3ce805d01ba1ba43b18c31065e2fea013c023004e3bec586402780460ea401184ff09e6384401e81650506085c01186ad2152248c34a879d136a020c1a3832f174200a407c8464802307bc0088026803741e406a40118036008c0088c89215600dc8548d510d2a1e7438880d50d5603742f78029091a05ec1658401074e02144158823104e218c44f8fa110260f2c7e4802b073e04ac5458140803707bc00d802780460044012d0ab008e00dc53b89f3057206640ce880b025620ac337808502ea050200dcd3b003603e43ce800f09e617743198011010e1ab40ad80dd0b5e06843b187af02aa0cbc1558985192e2f3429f877c8037008c008817b215600dc16580fb0109005e0ac8be680230164007c0f1024207440438023004e34ec030855f02b6231408a8fbb1062229c64683a7001e03cc00b814102521e74095801101b9005e0e88087004e34ec01781391912180c030815b022a3eec41881ff106a224402084f3022204c4031844304be1e7406e80170c1a009411f400f83a2021c462806102b634ec01381151f7620c44538c8d074e4234279800f02d604c40a0879d01ba16b400d81290255045616882dd01db3fcc0234061824203b484681d1010e008c01381210d5a13cc08a80f31a7607bc3018711162a172c03082210f2e1e7458786ab04d613942334069859601a206bccf701ad035667b80d482af05bc80b41558ae200a2010c21b1425004e010801280d300d40344115891213cc236816b118a157c0aa814102fe063409581150916354407c80011fd605bc5b84115807e00bc64486ad074e183c0d4811b04be011c20781151c12431c60c415582620b4416e8047027f3fcc586413984de115c1314131822209d207dc82302c20e9a06bc695136a284c49e402783de008c2268023004e03ec02090ab018a0b1416182671aa2075c3ce86f101b9009e09880270046423406b90ab03f22c34388879d027204ee01480dc8263009c0118131211a1134279805f02d642ac0fc8b0d027213fc017826d124e06640ab866f025504e6023811582fe0452098c023089a03f606b80fb803e231206bc09d1189009e013817121560504462811102da03ca013c171004e))) (q (q (ReplayFast.packedGroup 6 0x33c3ad4015801a12fc33790530eb6066440a815a800f008c057800d000e03cc04c88c5006600b4256805900460b2c0bd8c8b1056209c414880b03fe1a8c00a8141097e1d6c12383a7006e0af40cc908f0092037201bc047059e00061cf8a8b00010056165804f1915001e0038141005a01640f782c1004605ec01b808510521a8c4118f9d1056135c1fe830d043e003425f84bb09821d6c004812b01a6056c00a803903da044c4628b6905a2212c032855d05fa3e6c6a840398a9e003424a802302f642342d285c30b3e037443487bb0f7a1cdc0208047101e342a00ac02301a6056c2a7800d092a42340cc81570b12011a004c00d0cde414c0cc87a102b5001e160805907fa087c01684ad211a003401c8177069e001c462804b00120424087875b00460214415882710c6227c40983c700d202ac068839f04be09a409580a91912118c03e801501e2157c2aa84b7097a0574048808f00c21ce43d88041008d00261a781770072033441e8829058202140114007869e05dc01c82c104ce043400380cd045220f4004881d00c5001e086886110c620f440f90a5000e28a2016c005004500ae37b86f1026204d2002c0050076029c02d802b02b600ec0798005118a00bc006813900a21f4401680af04960fcc022806480a3037402d802b02b600ec00288c500a200b4023405181e61744006802f053601942fb8a87008a07ba015d0a900561b842b88d510052122406e879d0abd00ae02d802d007603cc00288c5005e0034032848b026204d4015848900a201642af81ab00a6341c0c486dd1651019602382b50256000407a405b805a011c01d80f305aa020a028c02d008e00ec0798005118a12242af82d5056a00bc00690a91aa200ac02c879d01ba213c47588251f7a021466e839f028e341c095402d9a76014409580af007603cc0158059058e0014462802f00a600b40424053801a06140c0855f0c3e0502012d08d001a099c13790ab004a3222028c1ef007603cc00288c5005e42d4016c82b09ae00ec0798003026a0014462800d0f3a00b406e80a5215500ae01d802b01e500ee00288c5005e003404180510256014c02c82a102c642a41d38d51007642ac02d80e3008d016e0b182b9010a01e4415405381360032028c00d00a2026c02c4051810642a46a8800d00ca0e9c248805101b2011a028c005118a020c8548d5102f600ec855800d00ca0e9c02b849100a2056c01782b904260214411882910de1a8c14f82d1012a0664057879d02920372028c083001a06fc04d805905420e9c15e88e5008e0b44028815f02ea17840a04051800a2314017805121560ae48564051961a00ee01d804d81be037201dc005118a00340158031008e0aec5b788290d4603cc0e88003026a0a841d3803b02b600a426c814880770014462800d005600c402382bb16de20a435180f303a2000c09a82a1074e423401d8141119207bc248807f00b613b45068df306aa3e3c587403b88020744086805103da07943ad8071030500ae0e880050605007e00c83fd0639006609881351aa20b4416a80ec800b03a40f78023003e00ac0af805302e20b1c00c8035010a20ac26b83fd000a0b1c09a8c890dda0c8c190826905a204fc855401f961a001477d90ab0056057c02982c7003200d4042882b113e0d3c01d4019801a026400f8059005600640a0818b025500660068099003e00ac0a2818f00a6013469d800502be008c0ad806d2156006441486a3108e1e7406e404d800a00342ae8d3a800b0014023402b8056008a01dc00d0132007c3ce80ef079d00b67f98093009900ae029802b001a026400f800500b204d4023814107fa00b4855803b0df21bb46a88efb191100ee07f82d11fe634ea016c02b02820d3c029800d0132007c02c83fd058e00ac0ac8141006a192c042402b8046003404c801f00b201cc095816300a60014023802b0152012c03f803b0a4a40241fe802d01ce042409682f900ea42ac00c882310523e7435184b303ca18540ad407580460154006402d801a008c1a6802d215601560368b0c805b003404c801f00b20ff401182c702c6192c00c402b807603940758055163a0034025807f005a01cc292900900a6001404c801f00b2008c023812b05f2085c0b190ab058600aa039c00d009601fc01d85252012001422480b3163a07bc2aa87431506011a029c00d013203ca002c00d0132001407940518b863f62002c13501c2008c1a382d500460ad4378817108060c8444088251f7a3ebc0028de080931e7469d4041a156264c09a401d803a1f22006c00d028500c64a080f2804b180c029402180620434065401d8ab21e2c240401b901e145c39b400d801a008a007c0db04ae0412006c01d118a003c010848901aa007400680f30112157c4178825198e045c02c400f81aa2c3404186ad003a003400780b9015d003e04380d500420074006800f0036331c050401b89122c340418f2d1e9a3afc130844f115a01dc08d8837130203da007c48907522c3401080d5211a007400684b9010612fc54e815f0f2e005c26a893b0036003c0fc8046803b03a409a80af0042007406a80a305063cbc04e8a4d074e04ac02c8fc9033a20bc4248b0d0c9a010200ec0a301aa008404e8087003a2afc07d90ab161a00dc05180d5013a2934014879d00f6046403a8150803b) (ReplayFast.packedGroup 5 0xbc0c08011010a048c41581010089007e09a801d003e0e9a01fc79d0002003c09d403b80be11b201cc065006900de06080008033006401a402b804a05a2014c005020d007e0ed80348017003c005401d81fa0002006c0050281001e09e8005800a0e9c00080e903de34ec0c68025000e003401d85d520d212fc30d8929068a013a006c007001e007c012800d211a042c014802b09ce00e4024801d20ca132444384c1005900a627586a5094e00ca006c00f00520132003c1ef006a001c006403180be00da006c17100620034462826f191100c600283a6801b00c4279800c8063008c01f8059024211b40b582c9058600c46a8403f80a605c40b5846d1a7600c6012800300ba00dc007818d00a200fc0358127006205bc59d4053843e05c4018816b08da2f4a002c00500010036006802c800b07bc8548d51001e056c09088c500061e7409a802301ba0014146800d897e1d6a004c00900190146308800c802f005c037404f802e21b2025c2310019012600b8534808b341c00640419a66003201ed02d001900ee547800c803b0074806403991ca003201bc01d014d00d600e80f28067005c2404031803a0a52015c1b10019009e048800c804b124400640218126003200fc05700190076006809b0001005e03f800c802b1cd439484c6801f00340118017002a03a424a807f001e015c474801c801f003c04d80c4801f025c46280af161a1344266801501d2005c1f98d07211a02dc163810716de20ac411880b114a04d42ae800f00fe33bc214879a802f092c0f740159a76005401684a303de00248468016802b06dc2e88aeb03dd00461d181810711002e040814f01320032004c07f0c51001e0e880018046002400082bb008d00060008007002a42aa004c1ef000223140178059001205d45b78827021a00b425688130042033452b812b001602a441486a31056202c00390ab0aaa00441518047002b0c0c00680311a7500461cf80268013050400390ab007e016400088c501d204d4016800d02f6005407982a121520e9c6a8849100ae250402382bb191620ac411882910163e74351801105a202540cc8157001204aa008d055053e0044095401580b205ec00088c5005e001c855802d058e045c415882909ae1a8c58686a10032007c012806500130054057400181d2001c01680590056050400690ab00aa05ec006809901e60b1c09a804703de12fc000875b19ba21cc405853b0d4620ac004808500ce04aa015c059001a02640798007215600f40748135005a12b40ba8035161a1a8400c83fd058e03fc042802b0dda20ac41380dd1912202c4098efb0c060a2c02383e1053e)) (q (ReplayFast.packedGroup 3 0x1e5c30b8005007e42343528033001600b425e84b700060084013803100362ecc003400b805a1e7400e8009000a00fc3528033004a12dc27880030042040c009803500461b840178031007a2c440058043001a037409a8037025615043d790b5006a20ac41188911f3a20147f0814d0422245c023400b806600941d34009807e1a940044005800200343ad801d001e00141d3888b02b5001600e803f000600143ad81110e1e003c01180250096005c1ac802d01ba04d40ad803d0a421ebc2d685411646080c5814005801e007401180031912001401d802d003e010458480150055001e01a800f001636a400381330186) (ReplayFast.packedGroup 2 0x78855f1a76001400185d50001000e00185550aa6008c350801d005e001c47a80190071001e0118035003a000c2aa8029058e2dbc4138813005e0034016812b215612b408e4003803a00d401182c7007e1a940118033004a000c003870f003e3222003c0090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30330 : (runProg 6 (evenMask 217) (s30330,get4 s30330 0) p30330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h86 h94 h98 h104 h123 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3306 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u72 Z817 72),(R Z4368 u86 86),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u30 Z1622 30),(R Z5433 u86 86),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2578,(R (R Z7128 u34 34) u98 98),Z2578,Z2578⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3546,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1026,Z4544,Z1026,Z1026⟩,⟨(R (R u101 Z1904 101) u102 102),Z5779,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2693,(R (R Z7353 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z555 91),Z3860,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1195,Z4917,Z1195,Z1195⟩,⟨Z2230,Z6775,Z2230,Z2230⟩,⟨Z2879,(R Z7608 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u30 Z688 30),Z4198,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1399 27),Z5148,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2407 u39 39),(R (R (R Z6949 u34 34) u70 70) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,Z4422,Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5487 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2630,Z7190,Z2630,Z2630⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),Z3613,(R (R u72 (R Z401 u70 70) 72) u104 104),(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4590,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u57 Z2067 57),Z5863,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2753,Z7416,Z2753,Z2753⟩⟩,⟨⟨Z596,(R Z4062 u86 86),Z596,Z596⟩,⟨(R Z1225 u8 8),Z5039,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2253,(R (R Z6841 u34 34) u98 98),Z2253,Z2253⟩,⟨(R u57 Z2917 57),Z7656,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z733,Z4258,Z733,Z733⟩,⟨(R u30 Z1449 30),Z5184,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2433,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2433,Z2433⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z932 u86 86),Z4466,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1817,Z5594,Z1817,Z1817⟩,⟨Z2654,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2654,Z2654⟩⟩,⟨⟨Z471,Z3708,Z471,Z471⟩,⟨(R u30 Z1106 30),Z4634,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2162,Z6366,Z2162,Z2162⟩,⟨Z2838,Z7474,Z2838,Z2838⟩⟩,⟨⟨Z616,Z4118,Z616,Z616⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5084,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2269,(R (R Z6893 u70 70) u104 104),Z2269,Z2269⟩,⟨(R u57 Z2954 57),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z768,Z4292,Z768,Z768⟩,⟨(R u30 Z1512 30),Z5251,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2453,(R (R Z7011 u70 70) u104 104),Z2453,Z2453⟩,Z3247⟩⟩,⟨⟨⟨Z161,Z3493,Z161,Z161⟩,⟨Z992,Z4512,Z992,Z992⟩,⟨Z1854,Z5737,Z1854,Z1854⟩,⟨Z2676,Z7283,Z2676,Z2676⟩⟩,⟨⟨Z504,Z3778,Z504,Z504⟩,⟨Z1169,Z4684,Z1169,Z1169⟩,⟨Z2203,(R (R (R Z6721 u34 34) u70 70) u98 98),Z2203,Z2203⟩,⟨Z2859,(R Z7541 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z672,Z4154,Z672,Z672⟩,⟨(R u27 Z1364 27),Z5111,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2329,(R Z6926 u70 70),Z2329,Z2329⟩,⟨Z3052,Z7793,Z3052,Z3052⟩⟩,⟨⟨Z790,(R Z4328 u86 86),Z790,Z790⟩,⟨(R u27 Z1570 27),Z5376,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2488,Z7038,Z2488,Z2488⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u72 Z821 72),Z4382,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1642,(R Z5457 u86 86),Z1642,Z1642⟩,⟨(R Z2588 u98 98),Z7141,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3563,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1030,Z4556,Z1030,Z1030⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5789,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2697,(R Z7362 u104 104),Z2697,Z2697⟩⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,⟨Z1199,Z4987,Z1199,Z1199⟩,⟨Z2235,Z6793,Z2235,Z2235⟩,⟨Z2889,Z7627,Z2889,Z2889⟩⟩,⟨⟨Z701,Z4214,Z701,Z701⟩,⟨(R u27 Z1404 27),Z5158,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2415,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2415,Z2415⟩,(R u126 (R u121 Z3138 121) 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,Z4434,Z904,Z904⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5491 u86 86),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2641 u123 123),Z7197,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z406,Z3647,Z406,Z406⟩,⟨(R Z1091 u86 86),Z4598,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u121 Z2106 121),(R Z5998 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u126 Z2790 126),Z7421,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z603,Z4078,Z603,Z603⟩,⟨Z1234,Z5059,Z1234,Z1234⟩,⟨Z2257,(R (R Z6847 u34 34) u98 98),Z2257,Z2257⟩,⟨(R u121 Z2932 121),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z751,Z4266,Z751,Z751⟩,⟨(R Z1494 u94 94),Z5191,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2438,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2438,Z2438⟩,(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3443,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z4476,Z936,Z936⟩,⟨Z1825,Z5634,Z1825,Z1825⟩,⟨Z2658,(R (R Z7255 u34 34) u98 98),Z2658,Z2658⟩⟩,⟨⟨Z480,Z3718,Z480,Z480⟩,⟨Z1111,Z4650,Z1111,Z1111⟩,⟨(R Z2168 u98 98),(R Z6418 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2842,Z7482,Z2842,Z2842⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4126,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5090 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2273,(R Z6903 u70 70),Z2273,Z2273⟩,⟨(R u121 Z2975 121),(R (R Z7750 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z773,Z4300,Z773,Z773⟩,⟨(R (R u30 Z1523 30) u62 62),Z5270,(R (R u30 Z1523 30) u62 62),(R (R u30 Z1523 30) u62 62)⟩,⟨Z2464,(R Z7022 u70 70),Z2464,Z2464⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3512,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1002,Z4520,Z1002,Z1002⟩,⟨(R (R Z1867 u98 98) u104 104),Z5751,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2680,(R (R Z7297 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z509,Z3818,Z509,Z509⟩,⟨Z1176,Z4696,Z1176,Z1176⟩,⟨Z2214,(R Z6740 u104 104),Z2214,Z2214⟩,⟨Z2864,Z7569,Z2864,Z2864⟩⟩,⟨⟨Z676,Z4162,Z676,Z676⟩,⟨(R u91 Z1380 91),Z5116,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u126 Z2367 126),(R Z6930 u70 70),(R u126 Z2367 126),(R u126 Z2367 126)⟩,⟨Z3077,(R Z7808 u104 104),Z3077,Z3077⟩⟩,⟨⟨(R Z801 u8 8),(R Z4338 u86 86),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),Z5392,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z7047,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3288 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z830,Z4398,Z830,Z830⟩,⟨Z1652,(R Z5463 u86 86),Z1652,Z1652⟩,⟨Z2613,Z7175,Z2613,Z2613⟩⟩,⟨⟨(R u72 Z335 72),Z3572,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1035,Z4568,Z1035,Z1035⟩,⟨(R u101 Z1997 101),Z5820,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2732 101),(R Z7373 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,⟨Z1206,Z5018,Z1206,Z1206⟩,⟨Z2239,Z6803,Z2239,Z2239⟩,⟨Z2898,(R (R (R Z7644 u34 34) u98 98) u104 104),Z2898,Z2898⟩⟩,⟨⟨(R Z719 u70 70),Z4230,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1424 91),Z5168,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2421,(R Z6966 u70 70),Z2421,Z2421⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z911,Z4446,Z911,Z911⟩,⟨Z1796,(R Z5503 u86 86),Z1796,Z1796⟩,⟨(R Z2646 u123 123),(R Z7207 u104 104),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u65 Z434 65),Z3658,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1096,Z4608,Z1096,Z1096⟩,⟨(R Z2138 u34 34),(R Z6066 u70 70),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2813,(R (R Z7447 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z608,Z4086,Z608,Z608⟩,⟨(R u72 Z1244 72),Z5068,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2261,(R Z6859 u104 104),Z2261,Z2261⟩,⟨(R u121 Z2940 121),(R (R Z7737 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z755,Z4274,Z755,Z755⟩,⟨Z1499,(R Z5212 u86 86),Z1499,Z1499⟩,⟨Z2443,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2443,Z2443⟩,Z3221⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),Z4486,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1835,Z5665,Z1835,Z1835⟩,⟨Z2662,(R Z7266 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z484,Z3752,Z484,Z484⟩,⟨Z1148,Z4664,Z1148,Z1148⟩,⟨Z2191,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2191,Z2191⟩,⟨Z2850,(R (R Z7502 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z656,Z4134,Z656,Z656⟩,⟨Z1331,(R Z5095 u86 86),Z1331,Z1331⟩,⟨(R u101 Z2307 101),(R Z6912 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u126 (R u121 Z2979 121) 126),(R (R Z7764 u34 34) u98 98),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨Z777,Z4312,Z777,Z777⟩,⟨Z1553,(R Z5316 u86 86),Z1553,Z1553⟩,⟨Z2471,(R Z7028 u70 70),Z2471,Z2471⟩,Z3264⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3521,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1010,Z4528,Z1010,Z1010⟩,⟨(R u101 Z1895 101),Z5768,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2684,Z7303,Z2684,Z2684⟩⟩,⟨⟨(R u27 Z518 27),Z3824,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1181,Z4708,Z1181,Z1181⟩,⟨(R Z2222 u123 123),Z6750,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2868,(R (R (R Z7589 u34 34) u98 98) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z680,Z4174,Z680,Z680⟩,⟨(R u91 Z1387 91),Z5128,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2382,Z2382⟩,⟨Z3095,Z7835,Z3095,Z3095⟩⟩,⟨⟨(R u72 Z808 72),(R Z4348 u86 86),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1591 91),Z5408,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2562 u34 34),(R Z7074 u104 104),(R Z2562 u34 34),(R Z2562 u34 34)⟩,(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z866 65),Z4410,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1656 u94 94),(R Z5468 u86 86),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2621,Z7183,Z2621,Z2621⟩⟩,⟨⟨(R u72 Z385 72),Z3579,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1041,Z4578,Z1041,Z1041⟩,⟨(R Z2009 u104 104),Z5853,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u101 Z2740 101),Z7390,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z590,Z4050,Z590,Z590⟩,⟨Z1214,Z5026,Z1214,Z1214⟩,⟨Z2243,Z6815,Z2243,Z2243⟩,⟨(R Z2909 u104 104),(R (R Z7650 u34 34) u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨(R u91 Z1428 91),Z5175,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,(R Z6973 u70 70),Z2429,Z2429⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z925,Z4454,Z925,Z925⟩,⟨Z1812,Z5544,Z1812,Z1812⟩,⟨Z2650,(R Z7219 u104 104),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z447 65),Z3692,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1101,Z4620,Z1101,Z1101⟩,⟨Z2147,Z6297,Z2147,Z2147⟩,⟨(R (R Z2829 u39 39) u53 53),Z7457,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z612,Z4102,Z612,Z612⟩,⟨(R Z1249 u86 86),(R Z5073 u86 86),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2265,Z6874,Z2265,Z2265⟩,⟨Z2946,(R (R (R Z7741 u34 34) u98 98) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z760,Z4282,Z760,Z760⟩,⟨(R u30 Z1505 30),(R Z5221 u86 86),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2449,(R Z7005 u70 70),Z2449,Z2449⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3472,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),Z4500,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1842 u34 34),Z5713,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2666,Z7278,Z2666,Z2666⟩⟩,⟨⟨Z495,Z3757,Z495,Z495⟩,⟨Z1160,Z4676,Z1160,Z1160⟩,⟨Z2197,(R Z6570 u104 104),Z2197,Z2197⟩,⟨Z2855,(R (R Z7525 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨Z668,Z4144,Z668,Z668⟩,⟨(R Z1355 u94 94),Z5105,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2316 101),(R Z6919 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7776,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z783,(R Z4320 u86 86),Z783,Z783⟩,⟨(R u27 Z1560 27),Z5342,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2482 u104 104),(R Z7034 u70 70),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3272⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3536,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1016,Z4536,Z1016,Z1016⟩,⟨(R u101 Z1899 101),Z5773,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2689,(R Z7324 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z544 91),Z3830,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1188,Z4720,Z1188,Z1188⟩,⟨Z2226,Z6759,Z2226,Z2226⟩,⟨Z2875,(R Z7597 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z684,Z4186,Z684,Z684⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2401,(R Z6943 u70 70),Z2401,Z2401⟩,(R Z3101 u123 123)⟩,⟨⟨Z813,(R Z4356 u86 86),Z813,Z813⟩,⟨(R u91 Z1598 91),(R Z5427 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2567 u34 34),(R Z7099 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩,(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3315,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z818 72),Z4370,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1626,(R Z5443 u86 86),Z1626,Z1626⟩,⟨Z2580,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2580,Z2580⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3548,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1027,Z4550,Z1027,Z1027⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5780,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2694,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u91 Z557 91),Z3861,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1196,Z4920,Z1196,Z1196⟩,⟨Z2231,(R (R Z6783 u34 34) u98 98),Z2231,Z2231⟩,⟨Z2884,Z7619,Z2884,Z2884⟩⟩,⟨⟨Z689,Z4202,Z689,Z689⟩,⟨(R u27 Z1401 27),Z5153,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2408 u39 39) u45 45),(R (R Z6951 u70 70) u104 104),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,(R u126 (R u121 Z3132 121) 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z896,Z4426,Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5488 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,(R (R Z7192 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u104 104),Z3620,(R (R u72 (R Z402 u70 70) 72) u104 104),(R (R u72 (R Z402 u70 70) 72) u104 104)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4592,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u121 Z2093 121),Z5865,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2766,Z7417,Z2766,Z2766⟩⟩,⟨⟨Z598,Z4066,Z598,Z598⟩,⟨(R Z1227 u8 8),Z5041,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2254,(R (R Z6843 u34 34) u98 98),Z2254,Z2254⟩,⟨(R u57 Z2918 57),(R Z7662 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z739,Z4260,Z739,Z739⟩,⟨(R u30 Z1455 30),Z5186,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2434,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z2434,Z2434⟩,(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z933,Z4468,Z933,Z933⟩,⟨Z1818,Z5604,Z1818,Z1818⟩,⟨Z2655,(R (R Z7251 u34 34) u98 98),Z2655,Z2655⟩⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,⟨Z1107,Z4638,Z1107,Z1107⟩,⟨(R Z2164 u98 98),(R Z6370 u104 104),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2839,Z7477,Z2839,Z2839⟩⟩,⟨⟨Z617,Z4120,Z617,Z617⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5085,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2270,(R Z6897 u70 70),Z2270,Z2270⟩,⟨(R u57 Z2956 57),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z770,Z4294,Z770,Z770⟩,⟨(R u30 Z1514 30),Z5254,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2454,(R (R Z7012 u70 70) u104 104),Z2454,Z2454⟩,Z3251⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3495,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z999,Z4514,Z999,Z999⟩,⟨Z1864,Z5739,Z1864,Z1864⟩,⟨Z2677,Z7285,Z2677,Z2677⟩⟩,⟨⟨Z506,Z3780,Z506,Z506⟩,⟨Z1170,Z4690,Z1170,Z1170⟩,⟨Z2205,(R Z6727 u70 70),Z2205,Z2205⟩,⟨Z2861,(R Z7543 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z673,Z4156,Z673,Z673⟩,⟨(R u27 Z1377 27),Z5112,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,(R Z6927 u70 70),Z2342,Z2342⟩,⟨Z3069,(R Z7798 u104 104),Z3069,Z3069⟩⟩,⟨⟨Z796,(R Z4330 u86 86),Z796,Z796⟩,⟨(R u27 Z1571 27),Z5377,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z7040,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z822,Z4386,Z822,Z822⟩,⟨Z1649,(R Z5459 u86 86),Z1649,Z1649⟩,⟨(R Z2591 u98 98),(R Z7147 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3564,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1031,Z4558,Z1031,Z1031⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5793,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2698,Z7366,Z2698,Z2698⟩⟩,⟨⟨Z570,Z3868,Z570,Z570⟩,⟨Z1200,Z5008,Z1200,Z1200⟩,⟨Z2236,(R (R Z6796 u34 34) u98 98),Z2236,Z2236⟩,⟨Z2892,Z7629,Z2892,Z2892⟩⟩,⟨⟨Z704,Z4218,Z704,Z704⟩,⟨(R u91 Z1421 91),Z5161,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2416,(R Z6962 u70 70),Z2416,Z2416⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z906,Z4438,Z906,Z906⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5493 u86 86),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2642 u123 123),Z7198,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u1 Z408 1),Z3649,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1092 u86 86),Z4602,(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨Z2112,(R (R (R Z6061 u34 34) u70 70) u98 98),Z2112,Z2112⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7424 u34 34) u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z604,Z4080,Z604,Z604⟩,⟨(R u72 Z1235 72),Z5063,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2258,(R Z6848 u104 104),Z2258,Z2258⟩,⟨(R u121 Z2933 121),(R (R Z7734 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z752,Z4268,Z752,Z752⟩,⟨(R Z1495 u94 94),Z5194,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2440,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2440,Z2440⟩,(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),Z4478,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1826,Z5647,Z1826,Z1826⟩,⟨Z2659,(R (R Z7256 u34 34) u98 98),Z2659,Z2659⟩⟩,⟨⟨Z481,Z3722,Z481,Z481⟩,⟨(R u30 Z1112 30),Z4654,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2169 u98 98),(R (R Z6454 u34 34) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2845,Z7488,Z2845,Z2845⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4128,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5091 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2274,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2274,Z2274⟩,⟨(R u121 Z2976 121),(R (R Z7754 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z774,Z4302,Z774,Z774⟩,⟨(R (R u30 Z1524 30) u62 62),Z5273,(R (R u30 Z1524 30) u62 62),(R (R u30 Z1524 30) u62 62)⟩,⟨Z2465,(R Z7023 u70 70),Z2465,Z2465⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3514,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1003,Z4522,Z1003,Z1003⟩,⟨(R Z1869 u104 104),Z5757,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2681,(R Z7299 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z510,Z3820,Z510,Z510⟩,⟨Z1177,Z4698,Z1177,Z1177⟩,⟨(R Z2219 u123 123),Z6744,(R Z2219 u123 123),(R Z2219 u123 123)⟩,⟨Z2865,(R Z7570 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u30 Z677 30),Z4164,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1381 91),Z5117,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2371 126),(R Z6932 u70 70),(R u126 Z2371 126),(R u126 Z2371 126)⟩,⟨Z3092,(R Z7810 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z802 u8 8),(R Z4342 u86 86),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),Z5403,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z7049,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z836 1),Z4402,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1653 u94 94),(R Z5465 u86 86),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2616,(R (R Z7178 u34 34) u98 98),Z2616,Z2616⟩⟩,⟨⟨(R u72 Z336 72),Z3575,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1037,Z4570,Z1037,Z1037⟩,⟨(R u101 Z1998 101),Z5847,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2734 101),(R Z7376 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z583,Z3884,Z583,Z583⟩,⟨Z1208,Z5021,Z1208,Z1208⟩,⟨Z2240,Z6806,Z2240,Z2240⟩,⟨Z2903,(R (R Z7645 u34 34) u98 98),Z2903,Z2903⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4234,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u91 Z1425 91),Z5169,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2425,(R Z6967 u70 70),Z2425,Z2425⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3386,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z913,Z4448,Z913,Z913⟩,⟨Z1798,(R Z5505 u86 86),Z1798,Z1798⟩,⟨Z2647,Z7209,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z437 65),Z3689,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1097 30),Z4610,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2140,(R (R Z6070 u70 70) u104 104),Z2140,Z2140⟩,⟨Z2815,(R (R Z7448 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z609,Z4090,Z609,Z609⟩,⟨Z1245,Z5069,Z1245,Z1245⟩,⟨Z2262,(R Z6861 u104 104),Z2262,Z2262⟩,⟨(R u121 Z2941 121),(R (R Z7738 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z757,Z4276,Z757,Z757⟩,⟨(R u30 Z1501 30),(R Z5214 u86 86),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2444,(R (R Z7001 u70 70) u104 104),Z2444,Z2444⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z971 91),Z4494,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1836,Z5667,Z1836,Z1836⟩,⟨Z2663,(R Z7267 u104 104),Z2663,Z2663⟩⟩,⟨⟨Z485,Z3754,Z485,Z485⟩,⟨Z1151,Z4670,Z1151,Z1151⟩,⟨Z2193,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2193,Z2193⟩,⟨Z2852,(R Z7504 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z660,Z4136,Z660,Z660⟩,⟨Z1347,(R Z5098 u86 86),Z1347,Z1347⟩,⟨(R u101 Z2310 101),(R Z6913 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2980 121),(R (R Z7765 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z778,(R Z4314 u86 86),Z778,Z778⟩,⟨(R u27 Z1554 27),(R Z5317 u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2473,(R Z7029 u70 70),Z2473,Z2473⟩,Z3269⟩⟩,⟨⟨⟨Z175,Z3522,Z175,Z175⟩,⟨Z1011,Z4530,Z1011,Z1011⟩,⟨(R u101 Z1896 101),Z5769,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2686,Z7304,Z2686,Z2686⟩⟩,⟨⟨(R u27 Z522 27),Z3825,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1183,Z4710,Z1183,Z1183⟩,⟨Z2223,(R (R Z6754 u34 34) u98 98),Z2223,Z2223⟩,⟨Z2869,(R (R Z7593 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨(R u30 Z681 30),Z4176,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1388 91),Z5131,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,(R (R Z6938 u70 70) u104 104),Z2388,Z2388⟩,⟨Z3098,Z7836,Z3098,Z3098⟩⟩,⟨⟨Z809,(R Z4350 u86 86),Z809,Z809⟩,⟨(R u91 Z1592 91),Z5409,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2563,Z7076,Z2563,Z2563⟩,(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z868 65),Z4412,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1657,(R Z5470 u86 86),Z1657,Z1657⟩,⟨Z2623,Z7184,Z2623,Z2623⟩⟩,⟨⟨(R u72 Z387 72),Z3598,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1042,Z4580,Z1042,Z1042⟩,⟨Z2028,Z5854,Z2028,Z2028⟩,⟨(R u101 Z2742 101),Z7394,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z591,Z4054,Z591,Z591⟩,⟨Z1219,Z5029,Z1219,Z1219⟩,⟨Z2250,(R (R Z6819 u34 34) u98 98),Z2250,Z2250⟩,⟨(R Z2910 u104 104),(R (R Z7651 u34 34) u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z725,Z4250,Z725,Z725⟩,⟨(R u91 Z1429 91),Z5177,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,(R Z6975 u70 70),Z2430,Z2430⟩,(R u126 Z3196 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3415,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,Z4456,Z929,Z929⟩,⟨Z1813,Z5568,Z1813,Z1813⟩,⟨Z2651,Z7221,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z450 65),Z3694,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1103 30),Z4622,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2150,Z6301,Z2150,Z2150⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7463 u104 104),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z613,Z4106,Z613,Z613⟩,⟨Z1254,Z5078,Z1254,Z1254⟩,⟨Z2266,(R Z6884 u70 70),Z2266,Z2266⟩,⟨(R u57 Z2948 57),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z761,Z4286,Z761,Z761⟩,⟨(R u30 Z1506 30),Z5224,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2450,(R Z7008 u70 70),Z2450,Z2450⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3475,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z982 91),Z4502,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1844 u34 34),Z5721,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2667,Z7279,Z2667,Z2667⟩⟩,⟨⟨Z497,Z3763,Z497,Z497⟩,⟨Z1163,Z4678,Z1163,Z1163⟩,⟨Z2198,(R Z6714 u70 70),Z2198,Z2198⟩,⟨Z2856,(R (R Z7527 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z669,Z4146,Z669,Z669⟩,⟨(R Z1356 u94 94),Z5106,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2317 101),(R Z6920 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7783,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z784,(R Z4322 u86 86),Z784,Z784⟩,⟨(R u27 Z1564 27),Z5363,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2485 u104 104),(R Z7035 u70 70),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3273⟩⟩,⟨⟨⟨Z187,Z3539,Z187,Z187⟩,⟨Z1018,Z4538,Z1018,Z1018⟩,⟨(R u101 Z1901 101),Z5774,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2690,Z7325,Z2690,Z2690⟩⟩,⟨⟨(R u91 Z548 91),Z3854,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1189,Z4726,Z1189,Z1189⟩,⟨Z2227,Z6760,Z2227,Z2227⟩,⟨Z2876,Z7601,Z2876,Z2876⟩⟩,⟨⟨(R u30 Z685 30),Z4188,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1396 27),Z5140,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6944 u70 70),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,(R Z3102 u123 123)⟩,⟨⟨(R u72 Z814 72),(R Z4358 u86 86),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1606,(R Z5428 u86 86),Z1606,Z1606⟩,⟨Z2568,Z7100,Z2568,Z2568⟩,(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z819,Z4374,Z819,Z819⟩,⟨Z1640,(R Z5444 u86 86),Z1640,Z1640⟩,⟨Z2582,(R (R Z7133 u34 34) u98 98),Z2582,Z2582⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3550,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1028,Z4552,Z1028,Z1028⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5783,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2695,(R (R Z7357 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z558 91),Z3862,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1197,(R Z4953 u86 86),Z1197,Z1197⟩,⟨Z2232,Z6791,Z2232,Z2232⟩,⟨Z2886,Z7623,Z2886,Z2886⟩⟩,⟨⟨(R u30 Z691 30),Z4206,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1402 27),Z5154,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2411,(R Z6955 u70 70),Z2411,Z2411⟩,(R u126 (R u121 Z3136 121) 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z898,Z4428,Z898,Z898⟩,⟨Z1765,(R Z5489 u86 86),Z1765,Z1765⟩,⟨Z2633,(R Z7194 u104 104),Z2633,Z2633⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u104 104),Z3642,(R (R u72 (R Z403 u70 70) 72) u104 104),(R (R u72 (R Z403 u70 70) 72) u104 104)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4594,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u121 Z2100 121),Z5870,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u126 Z2781 126),Z7418,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z600,Z4070,Z600,Z600⟩,⟨Z1232,Z5053,Z1232,Z1232⟩,⟨Z2255,(R (R Z6844 u34 34) u98 98),Z2255,Z2255⟩,⟨(R u57 Z2926 57),(R Z7663 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z747,Z4262,Z747,Z747⟩,⟨Z1487,Z5187,Z1487,Z1487⟩,⟨Z2435,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2435,Z2435⟩,(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z934 u86 86),Z4470,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1823,Z5612,Z1823,Z1823⟩,⟨Z2656,(R (R Z7252 u34 34) u98 98),Z2656,Z2656⟩⟩,⟨⟨Z475,Z3715,Z475,Z475⟩,⟨Z1108,Z4640,Z1108,Z1108⟩,⟨(R Z2165 u98 98),Z6390,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2840,Z7478,Z2840,Z2840⟩⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5088 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2271,(R Z6901 u70 70),Z2271,Z2271⟩,⟨(R u126 (R u121 Z2973 121) 126),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩⟩,⟨⟨Z771,Z4296,Z771,Z771⟩,⟨(R u30 Z1517 30),Z5261,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2455,(R (R Z7014 u70 70) u104 104),Z2455,Z2455⟩,Z3257⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3508,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1000,Z4516,Z1000,Z1000⟩,⟨(R (R Z1865 u98 98) u104 104),Z5747,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2678,Z7294,Z2678,Z2678⟩⟩,⟨⟨Z507,Z3784,Z507,Z507⟩,⟨Z1173,Z4692,Z1173,Z1173⟩,⟨Z2207,Z6731,Z2207,Z2207⟩,⟨Z2862,(R Z7545 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u30 Z674 30),Z4158,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1378 91),Z5114,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2358 126),(R Z6928 u70 70),(R u126 Z2358 126),(R u126 Z2358 126)⟩,⟨Z3074,(R Z7799 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z798 u8 8),(R Z4332 u86 86),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),Z5378,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),(R (R Z7043 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3331,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u72 Z823 72),Z4390,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1650,(R Z5460 u86 86),Z1650,Z1650⟩,⟨Z2594,Z7173,Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3568,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1033,Z4562,Z1033,Z1033⟩,⟨(R u101 Z1995 101),Z5799,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2699,(R Z7371 u104 104),Z2699,Z2699⟩⟩,⟨⟨Z576,Z3875,Z576,Z576⟩,⟨Z1201,Z5013,Z1201,Z1201⟩,⟨Z2237,(R Z6798 u104 104),Z2237,Z2237⟩,⟨Z2894,Z7632,Z2894,Z2894⟩⟩,⟨⟨Z710,Z4222,Z710,Z710⟩,⟨(R u91 Z1422 91),Z5162,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2417,(R (R Z6963 u70 70) u104 104),Z2417,Z2417⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z4442,Z907,Z907⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5494 u86 86),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2644 u123 123),Z7200,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u1 Z411 1),Z3651,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1093 u86 86),Z4604,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2117,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2117,Z2117⟩,⟨Z2806,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z605,Z4082,Z605,Z605⟩,⟨Z1236,Z5065,Z1236,Z1236⟩,⟨Z2259,Z6852,Z2259,Z2259⟩,⟨(R u121 Z2934 121),(R (R Z7735 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z753,Z4270,Z753,Z753⟩,⟨(R Z1496 u94 94),Z5197,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2441,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2441,Z2441⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z4482,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1827,Z5649,Z1827,Z1827⟩,⟨Z2660,(R Z7257 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z482,Z3724,Z482,Z482⟩,⟨Z1114,Z4658,Z1114,Z1114⟩,⟨Z2170,(R Z6462 u104 104),Z2170,Z2170⟩,⟨Z2847,(R (R Z7491 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4130 u86 86),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1307,(R Z5092 u86 86),Z1307,Z1307⟩,⟨Z2275,(R (R Z6909 u70 70) u104 104),Z2275,Z2275⟩,⟨(R u126 (R u121 Z2977 121) 126),(R (R Z7755 u34 34) u98 98),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨Z775,Z4304,Z775,Z775⟩,⟨(R (R u30 Z1525 30) u62 62),Z5297,(R (R u30 Z1525 30) u62 62),(R (R u30 Z1525 30) u62 62)⟩,⟨Z2467,(R Z7024 u70 70),Z2467,Z2467⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3517,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1005,Z4524,Z1005,Z1005⟩,⟨(R (R Z1870 u98 98) u104 104),Z5761,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2682,Z7301,Z2682,Z2682⟩⟩,⟨⟨Z511,Z3822,Z511,Z511⟩,⟨Z1178,Z4700,Z1178,Z1178⟩,⟨(R Z2220 u123 123),Z6748,(R Z2220 u123 123),(R Z2220 u123 123)⟩,⟨Z2866,Z7571,Z2866,Z2866⟩⟩,⟨⟨Z678,Z4170,Z678,Z678⟩,⟨(R u91 Z1383 91),Z5126,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u126 Z2374 126),(R Z6933 u70 70),(R u126 Z2374 126),(R u126 Z2374 126)⟩,⟨Z3093,(R Z7811 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R Z803 u8 8),(R Z4344 u86 86),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z5404,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,Z7051,Z2537,Z2537⟩,(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z859 65),Z4406,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1654 u94 94),(R Z5466 u86 86),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2618,(R Z7180 u104 104),Z2618,Z2618⟩⟩,⟨⟨Z352,Z3577,Z352,Z352⟩,⟨Z1038,Z4572,Z1038,Z1038⟩,⟨(R u101 Z1999 101),Z5849,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2736 101),Z7383,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z588,Z3885,Z588,Z588⟩,⟨Z1210,Z5022,Z1210,Z1210⟩,⟨Z2241,(R (R Z6808 u34 34) u98 98),Z2241,Z2241⟩,⟨(R Z2906 u104 104),(R (R Z7646 u34 34) u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4238,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u91 Z1426 91),Z5171,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2427,(R Z6970 u70 70),Z2427,Z2427⟩,(R u126 Z3186 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3388,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z918,Z4450,Z918,Z918⟩,⟨Z1799,(R Z5507 u86 86),Z1799,Z1799⟩,⟨Z2648,Z7210,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z441 65),Z3690,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1098,Z4612,Z1098,Z1098⟩,⟨(R Z2141 u34 34),Z6109,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2824,(R (R Z7451 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z610,Z4094,Z610,Z610⟩,⟨(R u72 Z1246 72),Z5070,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2263,Z6869,Z2263,Z2263⟩,⟨(R u121 Z2942 121),(R (R Z7739 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z758,Z4278,Z758,Z758⟩,⟨(R u30 Z1502 30),(R Z5215 u86 86),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2445,(R Z7002 u70 70),Z2445,Z2445⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3469,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),Z4496,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1837,Z5668,Z1837,Z1837⟩,⟨Z2664,(R Z7268 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z488,Z3755,Z488,Z488⟩,⟨Z1152,Z4672,Z1152,Z1152⟩,⟨Z2194,(R (R Z6546 u34 34) u98 98),Z2194,Z2194⟩,⟨Z2853,Z7508,Z2853,Z2853⟩⟩,⟨⟨Z665,Z4138,Z665,Z665⟩,⟨Z1353,(R Z5099 u86 86),Z1353,Z1353⟩,⟨(R u101 Z2311 101),(R Z6915 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2981 121),(R Z7770 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z780,(R Z4316 u86 86),Z780,Z780⟩,⟨(R u27 Z1558 27),(R Z5320 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2474,(R Z7030 u70 70),Z2474,Z2474⟩,Z3270⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3524,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1012,Z4532,Z1012,Z1012⟩,⟨(R u101 Z1897 101),Z5770,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2687,Z7305,Z2687,Z2687⟩⟩,⟨⟨(R u27 Z531 27),Z3828,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1184,Z4712,Z1184,Z1184⟩,⟨Z2224,(R Z6756 u104 104),Z2224,Z2224⟩,⟨Z2873,(R (R Z7594 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨Z682,Z4178,Z682,Z682⟩,⟨(R u91 Z1390 91),Z5134,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,(R Z6940 u70 70),Z2389,Z2389⟩,⟨(R Z3099 u123 123),Z7839,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R u72 Z811 72),(R Z4352 u86 86),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1596 91),Z5412,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2564 u34 34),(R Z7087 u104 104),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z875 65),Z4418,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z1658 u94 94),(R Z5472 u86 86),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2626,Z7186,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z396 72),Z3599,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1044,Z4586,Z1044,Z1044⟩,⟨(R (R Z2036 u8 8) u39 39),Z5857,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u101 Z2745 101),Z7398,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z593,Z4058,Z593,Z593⟩,⟨(R Z1222 u8 8),Z5033,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2251,(R (R Z6839 u34 34) u98 98),Z2251,Z2251⟩,⟨(R Z2911 u104 104),(R Z7652 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z726,(R Z4254 u86 86),Z726,Z726⟩,⟨(R u91 Z1430 91),Z5180,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,(R Z6978 u70 70),Z2431,Z2431⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u86 86),Z4458,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1814,Z5583,Z1814,Z1814⟩,⟨Z2652,(R (R Z7228 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨Z455,Z3696,Z455,Z455⟩,⟨(R u30 Z1104 30),Z4626,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2155,Z6341,Z2155,Z2155⟩,⟨(R Z2831 u39 39),(R Z7464 u104 104),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z614,Z4110,Z614,Z614⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5081,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2267,(R Z6889 u70 70),Z2267,Z2267⟩,⟨(R u57 Z2949 57),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨(R u30 Z1508 30),Z5231,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2451,(R (R Z7009 u70 70) u104 104),Z2451,Z2451⟩,Z3245⟩⟩,⟨⟨⟨Z139,Z3489,Z139,Z139⟩,⟨Z985,Z4504,Z985,Z985⟩,⟨Z1852,Z5734,Z1852,Z1852⟩,⟨Z2674,Z7280,Z2674,Z2674⟩⟩,⟨⟨Z499,Z3775,Z499,Z499⟩,⟨Z1164,Z4680,Z1164,Z1164⟩,⟨Z2200,(R Z6717 u70 70),Z2200,Z2200⟩,⟨Z2857,(R Z7539 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z670,Z4150,Z670,Z670⟩,⟨Z1357,Z5107,Z1357,Z1357⟩,⟨(R u101 Z2320 101),(R (R (R Z6922 u34 34) u70 70) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7787,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z787,(R Z4324 u86 86),Z787,Z787⟩,⟨(R u27 Z1565 27),Z5369,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2486 u104 104),(R Z7036 u70 70),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3274⟩⟩,⟨⟨⟨Z191,Z3540,Z191,Z191⟩,⟨Z1019,Z4540,Z1019,Z1019⟩,⟨(R u101 Z1902 101),Z5775,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2691,Z7327,Z2691,Z2691⟩⟩,⟨⟨(R u91 Z550 91),Z3858,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1190,Z4728,Z1190,Z1190⟩,⟨Z2228,Z6766,Z2228,Z2228⟩,⟨Z2877,(R Z7606 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z686,Z4190,Z686,Z686⟩,⟨(R u27 Z1397 27),Z5141,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6945 u70 70),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,(R Z3103 u123 123)⟩,⟨⟨Z815,(R Z4360 u86 86),Z815,Z815⟩,⟨(R u30 Z1620 30),(R Z5431 u86 86),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2571,(R (R Z7108 u34 34) u98 98),Z2571,Z2571⟩,(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u72 Z820 72),Z4378,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1641,(R Z5454 u86 86),Z1641,Z1641⟩,⟨Z2585,(R (R Z7135 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨Z300,Z3551,Z300,Z300⟩,⟨Z1029,Z4554,Z1029,Z1029⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5785,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2696,(R (R Z7358 u34 34) u98 98),Z2696,Z2696⟩⟩,⟨⟨Z560,Z3863,Z560,Z560⟩,⟨Z1198,Z4981,Z1198,Z1198⟩,⟨Z2233,Z6792,Z2233,Z2233⟩,⟨Z2887,Z7624,Z2887,Z2887⟩⟩,⟨⟨Z698,Z4210,Z698,Z698⟩,⟨(R u27 Z1403 27),Z5156,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,(R Z6959 u70 70),Z2414,Z2414⟩,(R u126 (R u121 Z3137 121) 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z901,Z4430,Z901,Z901⟩,⟨Z1773,(R Z5490 u86 86),Z1773,Z1773⟩,⟨Z2639,Z7196,Z2639,Z2639⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u104 104),Z3645,(R (R u72 (R Z405 u70 70) 72) u104 104),(R (R u72 (R Z405 u70 70) 72) u104 104)⟩,⟨(R Z1089 u86 86),Z4596,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u121 Z2102 121),(R (R Z5990 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u126 Z2784 126),Z7419,(R u126 Z2784 126),(R u126 Z2784 126)⟩⟩,⟨⟨Z602,Z4074,Z602,Z602⟩,⟨(R u72 Z1233 72),Z5057,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2256,(R (R Z6846 u34 34) u98 98),Z2256,Z2256⟩,⟨(R u121 Z2931 121),Z7683,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z749,Z4264,Z749,Z749⟩,⟨Z1493,Z5189,Z1493,Z1493⟩,⟨Z2437,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2437,Z2437⟩,(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3441,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z935 u86 86),Z4474,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1824,Z5613,Z1824,Z1824⟩,⟨Z2657,(R (R Z7253 u34 34) u98 98),Z2657,Z2657⟩⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨(R u30 Z1109 30),Z4646,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R Z2167 u98 98),Z6414,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2841,Z7481,Z2841,Z2841⟩⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5089 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2272,(R Z6902 u70 70),Z2272,Z2272⟩,⟨(R u121 Z2974 121),(R (R Z7749 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z772,Z4298,Z772,Z772⟩,⟨(R u30 Z1521 30),Z5264,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2462,(R (R Z7015 u70 70) u104 104),Z2462,Z2462⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3509,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1001,Z4518,Z1001,Z1001⟩,⟨(R (R Z1866 u98 98) u104 104),Z5749,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2679,Z7295,Z2679,Z2679⟩⟩,⟨⟨Z508,Z3789,Z508,Z508⟩,⟨Z1175,Z4694,Z1175,Z1175⟩,⟨Z2211,(R (R Z6738 u34 34) u98 98),Z2211,Z2211⟩,⟨Z2863,(R (R Z7568 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z675,Z4160,Z675,Z675⟩,⟨(R u91 Z1379 91),Z5115,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2365 126),(R Z6929 u70 70),(R u126 Z2365 126),(R u126 Z2365 126)⟩,⟨Z3076,(R Z7802 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R Z799 u8 8),(R Z4334 u86 86),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),Z5379,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),(R Z7045 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3285 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z826,Z4394,Z826,Z826⟩,⟨Z1651,(R Z5461 u86 86),Z1651,Z1651⟩,⟨Z2600,Z7174,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z334 72),Z3569,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1034,Z4566,Z1034,Z1034⟩,⟨(R u101 Z1996 101),Z5811,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2729 101),(R Z7372 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z578,Z3880,Z578,Z578⟩,⟨Z1202,Z5014,Z1202,Z1202⟩,⟨Z2238,Z6802,Z2238,Z2238⟩,⟨Z2896,(R (R Z7643 u34 34) u98 98),Z2896,Z2896⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4226,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u91 Z1423 91),Z5165,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,(R Z6965 u70 70),Z2418,Z2418⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z4444,Z908,Z908⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z5496 u86 86),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2645 u123 123),(R (R Z7205 u34 34) u98 98),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u1 Z415 1),Z3656,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1094,Z4606,Z1094,Z1094⟩,⟨Z2130,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2130,Z2130⟩,⟨Z2811,(R (R Z7446 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z606,Z4084,Z606,Z606⟩,⟨(R u72 Z1237 72),Z5066,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2260,(R Z6858 u104 104),Z2260,Z2260⟩,⟨(R u121 Z2939 121),(R (R Z7736 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z754,Z4272,Z754,Z754⟩,⟨(R Z1498 u94 94),Z5204,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2442,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2442,Z2442⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),Z4484,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1828,Z5659,Z1828,Z1828⟩,⟨Z2661,(R Z7265 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z483,Z3750,Z483,Z483⟩,⟨(R u30 Z1115 30),Z4662,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2175,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2175,Z2175⟩,⟨Z2849,(R Z7493 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4132 u86 86),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u30 Z1324 30),(R Z5093 u86 86),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2304 101),(R Z6911 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u126 (R u121 Z2978 121) 126),(R (R Z7759 u34 34) u98 98),(R u126 (R u121 Z2978 121) 126),(R u126 (R u121 Z2978 121) 126)⟩⟩,⟨⟨Z776,Z4310,Z776,Z776⟩,⟨(R (R u30 Z1526 30) u62 62),Z5309,(R (R u30 Z1526 30) u62 62),(R (R u30 Z1526 30) u62 62)⟩,⟨Z2468,(R Z7027 u70 70),Z2468,Z2468⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3519,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1008,Z4526,Z1008,Z1008⟩,⟨(R u101 Z1894 101),Z5765,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2683,Z7302,Z2683,Z2683⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨Z1180,Z4706,Z1180,Z1180⟩,⟨(R Z2221 u123 123),Z6749,(R Z2221 u123 123),(R Z2221 u123 123)⟩,⟨Z2867,(R (R Z7588 u34 34) u98 98),Z2867,Z2867⟩⟩,⟨⟨(R u30 Z679 30),Z4172,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1385 91),Z5127,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2377 u102 102),(R Z6934 u70 70),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3094,Z7818,Z3094,Z3094⟩⟩,⟨⟨(R u72 Z805 72),(R Z4346 u86 86),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1590 91),Z5405,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R (R Z7072 u34 34) u98 98),Z2541,Z2541⟩,(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z862 65),Z4408,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R Z1655 u94 94),(R Z5467 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2619,Z7182,Z2619,Z2619⟩⟩,⟨⟨(R u72 Z384 72),Z3578,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1040,Z4574,Z1040,Z1040⟩,⟨(R u101 Z2000 101),Z5851,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2738 101),Z7384,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z589,Z3891,Z589,Z589⟩,⟨Z1212,Z5025,Z1212,Z1212⟩,⟨Z2242,(R Z6810 u104 104),Z2242,Z2242⟩,⟨(R Z2908 u104 104),(R (R Z7648 u34 34) u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4242,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u91 Z1427 91),Z5174,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2428,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2428,Z2428⟩,(R u126 Z3192 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3390,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z4452,Z924,Z924⟩,⟨Z1808,Z5538,Z1808,Z1808⟩,⟨Z2649,Z7211,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z443 65),Z3691,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1100 30),Z4618,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2144,(R Z6202 u104 104),Z2144,Z2144⟩,⟨(R (R Z2827 u39 39) u53 53),Z7456,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z611,Z4098,Z611,Z611⟩,⟨(R u72 Z1247 72),Z5072,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2264,Z6870,Z2264,Z2264⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7740 u34 34) u98 98),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z759,Z4280,Z759,Z759⟩,⟨(R u30 Z1503 30),(R Z5218 u86 86),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2446,(R Z7004 u70 70),Z2446,Z2446⟩,Z3236⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3470,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),Z4498,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1838,Z5689,Z1838,Z1838⟩,⟨Z2665,(R Z7271 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z491,Z3756,Z491,Z491⟩,⟨Z1158,Z4674,Z1158,Z1158⟩,⟨Z2195,(R (R Z6554 u34 34) u98 98),Z2195,Z2195⟩,⟨Z2854,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z666,Z4142,Z666,Z666⟩,⟨(R Z1354 u94 94),(R Z5101 u86 86),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2313 101),(R Z6917 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2982 121),(R Z7772 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z781,(R Z4318 u86 86),Z781,Z781⟩,⟨(R u27 Z1559 27),(R Z5321 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2480,(R Z7033 u70 70),Z2480,Z2480⟩,Z3271⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3525,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1014,Z4534,Z1014,Z1014⟩,⟨(R u101 Z1898 101),Z5771,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2688,(R Z7312 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z541 91),Z3829,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1186,Z4718,Z1186,Z1186⟩,⟨Z2225,Z6758,Z2225,Z2225⟩,⟨Z2874,(R (R Z7595 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u30 Z683 30),Z4180,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5135,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2392,(R Z6942 u70 70),Z2392,Z2392⟩,⟨(R Z3100 u123 123),Z7844,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u72 Z812 72),(R Z4354 u86 86),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1597 91),Z5414,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2565 u34 34),(R (R Z7097 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4420,Z883,Z883⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5481 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2627,Z7189,Z2627,Z2627⟩⟩,⟨⟨(R u72 (R Z400 u70 70) 72),Z3603,(R u72 (R Z400 u70 70) 72),(R u72 (R Z400 u70 70) 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4588,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2064,Z5859,Z2064,Z2064⟩,⟨(R u101 Z2746 101),(R Z7403 u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z595,Z4060,Z595,Z595⟩,⟨(R Z1224 u8 8),Z5038,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2252,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2252,Z2252⟩,⟨(R u57 Z2916 57),Z7655,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z728,(R Z4256 u86 86),Z728,Z728⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2432,(R Z6980 u70 70),Z2432,Z2432⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u86 86),Z4460,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨Z2653,Z7232,Z2653,Z2653⟩⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨Z1105,Z4630,Z1105,Z1105⟩,⟨Z2156,(R (R Z6362 u34 34) u98 98),Z2156,Z2156⟩,⟨Z2837,Z7469,Z2837,Z2837⟩⟩,⟨⟨Z615,Z4112,Z615,Z615⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5083,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2268,(R (R (R Z6891 u34 34) u70 70) u98 98),Z2268,Z2268⟩,⟨(R u57 Z2950 57),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,Z4290,Z765,Z765⟩,⟨(R u30 Z1511 30),Z5248,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2452,(R (R Z7010 u70 70) u104 104),Z2452,Z2452⟩,Z3246⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z989,Z4510,Z989,Z989⟩,⟨Z1853,Z5735,Z1853,Z1853⟩,⟨Z2675,Z7281,Z2675,Z2675⟩⟩,⟨⟨Z501,Z3776,Z501,Z501⟩,⟨Z1167,Z4682,Z1167,Z1167⟩,⟨Z2201,(R Z6719 u70 70),Z2201,Z2201⟩,⟨Z2858,(R Z7540 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨(R Z1358 u94 94),Z5108,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2322 101),(R (R Z6924 u70 70) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7788,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z789,(R Z4326 u86 86),Z789,Z789⟩,⟨(R u27 Z1566 27),Z5375,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2487 u104 104),Z7037,(R Z2487 u104 104),(R Z2487 u104 104)⟩,Z3281⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3545,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1022,Z4542,Z1022,Z1022⟩,⟨(R u101 Z1903 101),Z5776,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2692,Z7329,Z2692,Z2692⟩⟩,⟨⟨(R u91 Z554 91),Z3859,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1194,Z4911,Z1194,Z1194⟩,⟨Z2229,(R (R Z6769 u34 34) u98 98),Z2229,Z2229⟩,⟨Z2878,(R Z7607 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u30 Z687 30),(R Z4194 u86 86),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1398 27),Z5144,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6947 u70 70),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3105⟩,⟨⟨Z816,(R Z4366 u86 86),Z816,Z816⟩,⟨(R u30 Z1621 30),(R Z5432 u86 86),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2574,(R Z7110 u104 104),Z2574,Z2574⟩,(R u126 Z3305 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30330 ok30330)
