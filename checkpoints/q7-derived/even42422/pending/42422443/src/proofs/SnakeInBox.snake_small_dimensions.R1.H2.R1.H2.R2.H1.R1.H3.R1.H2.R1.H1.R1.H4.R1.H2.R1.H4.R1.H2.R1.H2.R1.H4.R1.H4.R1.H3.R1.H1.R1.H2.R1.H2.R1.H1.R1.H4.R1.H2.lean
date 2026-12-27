import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s40321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527037) (lf 7305757417884556427296) (lf 57349)) (node (lf 12953329823) (lf 1008889888743620632) (lf 12953329823) (lf 12953329823)) (node (lf 11658900736126696767532) (lf 837753097467297816) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 140202699514015) (lf 9372063005305799114848) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 11342651529) (lf 3260675) (lf 122057602613296) (lf 11342651529)) (node (lf 57727112224777) (lf 1116999921246863400) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933327044768) (lf 9150593953745941037086) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608643271) (lf 9396355080) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14295670933) (lf 3408175) (lf 14295670933) (lf 14295670933)) (node (lf 131404458745999) (lf 1026919680415924276) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 900818886352863276) (lf 14698586323) (lf 14698586323)) (node (lf 16040911023) (lf 120959567757382) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805797005) (lf 3490145) (lf 10805797005) (lf 10805797005)) (node (lf 1515671) (lf 1008922874092453972) (lf 1515671) (lf 1515671)) (node (lf 103972048137830297449857048) (lf 7084387492795500675124) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549845) (lf 8560027921910960783380) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 1062977066146529312) (lf 1335435)) (node (lf 11476967587) (lf 878297595452440606) (lf 11476967587) (lf 11476967587)) (node (lf 8523358271) (lf 7896161310237346398232) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212121) (lf 720654009127665678) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 11745222791) (lf 3211535) (lf 130854501072956) (lf 11745222791)) (node (lf 128104984289417) (lf 116561319460908) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023060679) (lf 9150368779262130241576) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 7305649318299359805448) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7895918115861830975622) (lf 3473719) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1369129474381430824) (lf 963872584167505978) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134705007206549) (lf 954873077803057196) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248919729) (lf 130857722544238) (lf 17248919729) (lf 17248919729))) (node (node (lf 14832607381) (lf 3342703) (lf 14832607381) (lf 14832607381)) (node (lf 8120639541) (lf 1035945571368353878) (lf 8120639541) (lf 8120639541)) (node (lf 136903762026649) (lf 9150449853951027707962) (lf 136903762026649) (lf 136903762026649)) (node (lf 113643749955258445950943320) (lf 130851816718356) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 11074117765) (lf 70927023841377) (lf 127554355527716) (lf 11074117765)) (node (lf 88255274414894044227608580) (lf 1026927928028200990) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 837756396002181150) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 135804451323940) (lf 6913040483) (lf 6913040483))) (node (node (lf 87970460827784) (lf 3522841) (lf 9445732873716808532038) (lf 87970460827784)) (node (lf 837765199679471754) (lf 837765197531136046) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973286921) (lf 8412616109902717845544) (lf 5973286921) (lf 5973286921)) (node (lf 136904835915945) (lf 15838806024) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88520954929289) (lf 3506497) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532083) (lf 963875882702389312) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 1035953265466703916) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 8191147080333092323342) (lf 2023669) (lf 2023669))) (node (node (lf 86441664369572614550765582) (lf 3391869) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711622809) (lf 1144037463741677664) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 9298167925027583557696) (lf 16846151899) (lf 16846151899)) (node (lf 2056315) (lf 7305757414586021543962) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 17249067201) (lf 118758665027626) (lf 13355835527)) (node (lf 6912548903) (lf 878304193193394216) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228420168508112928) (lf 7084360459103108497438) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 134705812644005) (lf 1802291) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 46732801155093) (lf 3260709) (lf 15839592552) (lf 46732801155093)) (node (lf 61026049810447) (lf 1116999921649516590) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695883) (lf 9371981909726180720680) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 120957286055972) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822190145161560200) (lf 3408215) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9002857885867424759972) (lf 963880280748900424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 7822320302841473335342) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 1071977667123593230) (lf 2007157) (lf 2007157))) (node (node (lf 35736342749209) (lf 83572212203544) (lf 35736342749209) (lf 35736342749209)) (node (lf 9224227824150620029098) (lf 1135043458626453624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001951) (lf 9150611991234194735176) (lf 53332690001951) (lf 53332690001951)) (node (lf 14020102025499227619388) (lf 6936714450018637217824) (lf 14020102025499227619388) (lf 14020102025499227619388))))) (node (node (node (node (lf 286727) (lf 9445872513900345131196) (lf 118757993938976) (lf 286727)) (node (lf 12953329817) (lf 1035911486507892760) (lf 12953329817) (lf 12953329817)) (node (lf 12685107381) (lf 1008889885857513496) (lf 12685107381) (lf 12685107381)) (node (lf 9371954918371161129118) (lf 9372063007504822370404) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 140749300564016) (lf 7379454317793297612932)) (node (lf 89462576903014139050622984) (lf 1144021519011135528) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1859779) (lf 9371981904228622581790) (lf 1859779) (lf 1859779)) (node (lf 127008828350631) (lf 8559928836122088685576) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2080579607) (lf 3211569) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651726) (lf 1116991672963498036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 1144013269854748716) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485287) (lf 14496661592) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14832328853) (lf 3457381) (lf 14832328853) (lf 14832328853)) (node (lf 1466519) (lf 1035944471856726100) (lf 1466519) (lf 1466519)) (node (lf 119311441764505) (lf 8412580087702768582708) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443416757) (lf 8560054943508725055508) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597603) (lf 141304358887647) (lf 990885387516067876) (lf 1597603)) (node (lf 8338730055520019054755) (lf 878304192522305566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228243487) (lf 9150548914451132366872) (lf 4228243487) (lf 4228243487)) (node (lf 123710025179297) (lf 12013699092) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7600842271574514024582) (lf 3326223) (lf 122059079008326) (lf 7600842271574514024582)) (node (lf 8560081976655523119240) (lf 123158389325868) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7896134315035445444742) (lf 9297969753449839362088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139051561) (lf 8560027915313891016712) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 31338296188949) (lf 3391803) (lf 31338296188949) (lf 31338296188949)) (node (lf 11879702697) (lf 1026927929907249210) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269653364884) (lf 1117002666804314156) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 130857723297968) (lf 8559955861018387841038) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 990895282853200020) (lf 3539315) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 3825541145) (lf 1135024766928781398) (lf 3825541145) (lf 3825541145)) (node (lf 136903761928345) (lf 8412616119798322495546) (lf 136903761928345) (lf 136903761928345)) (node (lf 113643749955258445145505848) (lf 1044956069761974292) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1543577607) (lf 70927023611969) (lf 8191327236412815376420) (lf 1543577607)) (node (lf 99517145063557) (lf 1116999920575774750) (lf 99517145063557) (lf 99517145063557)) (node (lf 70922862583841) (lf 963857187447603230) (lf 70922862583841) (lf 70922862583841)) (node (lf 15772475619) (lf 1112511165160472618) (lf 15772475619) (lf 15772475619))) (node (node (lf 96767761809544) (lf 3277083) (lf 127557845188696) (lf 96767761809544)) (node (lf 8633913991695749628042) (lf 900815592314437678) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668906183) (lf 9371846801737359360040) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 1044956068956667912) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101715094446217) (lf 3227973) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661720085) (lf 1026926277485690944) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 1144050653250650156) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 108861181181966) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326799) (lf 3359103) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576050203) (lf 1117018065000661092) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 9372062987713613070400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 9445624763136495632410) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 22541666164743) (lf 141304224751809) (lf 15839084586) (lf 22541666164743)) (node (lf 11342766215) (lf 900827139132686376) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744801) (lf 7084387480700872769566) (lf 141300197744801) (lf 141300197744801)) (node (lf 1062977070778040484) (lf 16577708126) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10182981059645083369476) (lf 3424553) (lf 17181802624) (lf 10182981059645083369476)) (node (lf 91277957943850287122137102) (lf 1144021519413788718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794187) (lf 810743593928343596) (lf 1794187) (lf 1794187)) (node (lf 15906726117) (lf 120957688709162) (lf 15906726117) (lf 15906726117))) (node (node (lf 155035032076315) (lf 3539287) (lf 155035032076315) (lf 155035032076315)) (node (lf 516153) (lf 1026930675532202056) (lf 516153) (lf 516153)) (node (lf 66526426882073) (lf 8265096203806836424750) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131061) (lf 990876590349172756) (lf 8121131061) (lf 8121131061))) (node (node (lf 1297071879269629976) (lf 810731505138958360) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1548349) (lf 1144052856904466556) (lf 1548349) (lf 1548349)) (node (lf 1576329145255452702) (lf 9371981927318366765128) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 1711438235534524476) (lf 6494019613846566944800) (lf 1711438235534524476) (lf 1711438235534524476))))) (node (node (node (node (lf 1138821) (lf 9445872510601273245884) (lf 15839002656) (lf 1138821)) (node (lf 15101075617) (lf 1134990678310223896) (lf 15101075617) (lf 15101075617)) (node (lf 139101174472885) (lf 7822284261949826400280) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329689) (lf 891787497708085256) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 1400971) (lf 3383707) (lf 129757137469488) (lf 1400971)) (node (lf 89464347826477860678582280) (lf 107214463729708) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 827477) (lf 864783491727196200) (lf 827477) (lf 827477)) (node (lf 9076843046387410583718) (lf 81372987424776) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10671562903) (lf 3391797) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 1144013270727770164) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852433429) (lf 1116994970222805036) (lf 7852433429) (lf 7852433429)) (node (lf 16040960233) (lf 1933452) (lf 16040960233) (lf 16040960233))) (node (node (lf 10805747853) (lf 3539303) (lf 10805747853) (lf 10805747853)) (node (lf 1368215) (lf 1135023663659057236) (lf 1368215) (lf 1368215)) (node (lf 136903762043081) (lf 9371810779537410097204) (lf 136903762043081) (lf 136903762043081)) (node (lf 974951) (lf 108861583835156) (lf 974951) (lf 974951)))) (node (node (node (lf 73733) (lf 140203773386943) (lf 7969840206738331500580) (lf 73733)) (node (lf 29140078370853) (lf 900827138461597726) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 6862945487022662680606) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 1112511164086730778) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10805698697) (lf 3277077) (lf 140750776959046) (lf 10805698697)) (node (lf 1400875) (lf 136348770959404) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8412553059507934543912) (lf 1646665) (lf 1646665)) (node (lf 13282196222757233557544) (lf 103363220307976) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 84626873552489231146975240) (lf 3522875) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953460905) (lf 1135009370007896122) (lf 12953460905) (lf 12953460905)) (node (lf 52232641470535) (lf 1144030862041055276) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 7969714093854136991758) (lf 1007733) (lf 1007733))) (node (node (lf 1302559) (lf 3424633) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 1026943873429831776) (lf 12416622761) (lf 12416622761)) (node (lf 9150562459341049888920) (lf 8486511182484352008250) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 141303956185305) (lf 8191075029336124031002) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 2617368583) (lf 70926620958785) (lf 990888686453653546) (lf 2617368583)) (node (lf 810740302977712260) (lf 1144021518340046878) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 70922862567457) (lf 1116979577059901470) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876069) (lf 12616958003) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3490079) (lf 14899970142) (lf 10403094675)) (node (lf 33538393350181) (lf 963865987097739310) (lf 33538393350181) (lf 33538393350181)) (node (lf 127557845983430) (lf 9150593959243499175976) (lf 127557845983430) (lf 127557845983430)) (node (lf 15638012073) (lf 9933258772) (lf 15638012073) (lf 15638012073))) (node (node (lf 119307817394313) (lf 3227975) (lf 119307817394313) (lf 119307817394313)) (node (lf 93091568007182266614972436) (lf 1116998270033264704) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 9297969756748374245422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 14765113358) (lf 2023603) (lf 2023603))) (node (node (lf 122608365592719) (lf 3473791) (lf 122608365592719) (lf 122608365592719)) (node (lf 94905178124558541550665754) (lf 1144039662764933220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 8265105225299742343240) (lf 16980353243) (lf 16980353243)) (node (lf 17114816747) (lf 127553684439066) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205152082650513412) (lf 17249018081) (lf 129757137420330) (lf 9740205152082650513412)) (node (lf 11745419399) (lf 963877533915988008) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 8265006123018195828766) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892455) (lf 15973376110) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 3162411) (lf 1153042465382465624) (lf 117108257235091)) (node (lf 131403519221931) (lf 878307492533633076) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040714439) (lf 954858784151683116) (lf 16040714439) (lf 16040714439)) (node (lf 138554371817700) (lf 11812306992) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12550660251) (lf 3211615) (lf 12550660251) (lf 12550660251)) (node (lf 516135) (lf 1117002668079775816) (lf 516135) (lf 516135)) (node (lf 66526426865737) (lf 9150593962542034059310) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564565) (lf 990879888884105236) (lf 7852564565) (lf 7852564565))) (node (node (lf 1297089473536073752) (lf 864774700667502616) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 33539064504365) (lf 6420223625954293252120) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 8265105231896812109908) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180253) (lf 8191120068630932701216) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1138823) (lf 70927023595583) (lf 8191327234213792120864) (lf 1138823)) (node (lf 15101075617) (lf 756691608145297438) (lf 15101075617) (lf 15101075617)) (node (lf 1564735) (lf 8265042148516679974936) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922200) (lf 1112516660436992008) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 148436083138566) (lf 3260681) (lf 14765490236) (lf 148436083138566)) (node (lf 97318121808009) (lf 107215269134380) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229559387750471) (lf 1026913080728453160) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 66527500755045) (lf 8559955857719852957704) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429642899) (lf 3522869) (lf 14429642899) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 900822189384204346) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330785941) (lf 1035933474257109036) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040927409) (lf 140752253452416) (lf 16040927409) (lf 16040927409))) (node (node (lf 14832377997) (lf 3211631) (lf 14832377997) (lf 14832377997)) (node (lf 1515577) (lf 1008923973604081750) (lf 1515577) (lf 1515577)) (node (lf 136904298930389) (lf 9150593965840568942644) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023655) (lf 14765162516) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9463472261) (lf 9445881518900173848766) (lf 8781541981979301953572) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 963877533244899358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 9150341752166807830558) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 12013797408) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11879424137) (lf 3408153) (lf 999920076843630662) (lf 11879424137)) (node (lf 1342104577880981547) (lf 139647305891884) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57730333745223) (lf 9150449844055423057960) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608659625) (lf 118756383326216) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 84628054252200188107210760) (lf 3350935) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1466419) (lf 900825487919087680) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 1035951066443415596) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007715) (lf 93468018163726) (lf 1007715) (lf 1007715))) (node (node (lf 18144022421519) (lf 3539321) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 1117015865977405536) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 9150485886046581620800) (lf 14832853203) (lf 14832853203)) (node (lf 9445854497302812360888) (lf 93468823470106) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11208302727) (lf 141304359002337) (lf 108863060230186) (lf 11208302727)) (node (lf 1026919682161262724) (lf 878297596123529256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 96718788228421268288241712) (lf 8264925058224903012382) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307766132963) (lf 16577511494) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14161240211) (lf 3277089) (lf 17181671552) (lf 14161240211)) (node (lf 61026184060971) (lf 1026927929101942830) (lf 61026184060971) (lf 61026184060971)) (node (lf 127557845983368) (lf 9150611973642008690728) (lf 127557845983368) (lf 127557845983368)) (node (lf 15906726115) (lf 10738565152) (lf 15906726115) (lf 15906726115))) (node (node (lf 7969714099905612644488) (lf 3391829) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 1144019867797536832) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603593) (lf 9150422825756193669166) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859795) (lf 130851414065166) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843104910) (lf 711652313336627224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001394393259) (lf 1135033563021803622) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353237) (lf 9150593976835685220424) (lf 16980353237) (lf 16980353237)) (node (lf 16846119099) (lf 8191327230915257237530) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10268778631) (lf 9482770506747171569856) (lf 990900781484392496) (lf 10268778631)) (node (lf 1384489) (lf 1026927928699289640) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 9371846796239801221150) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214782563847118798918) (lf 1153057308789440600) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12147957909) (lf 3309867) (lf 129757943136360) (lf 12147957909)) (node (lf 105015105904783) (lf 954870335466537012) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040714383) (lf 1135002771930857516) (lf 16040714383) (lf 16040714383)) (node (lf 201219084509230) (lf 891816089708183612) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 14698373275) (lf 3342687) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123072213014) (lf 1144024265844047944) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287234073) (lf 9371972905825460846638) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114405) (lf 90169885884436) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100813471) (lf 954846693215076376) (lf 15100813471) (lf 15100813471)) (node (lf 68723839311925) (lf 9150341748868272947224) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612375) (lf 9150593984532266614870) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 96767761055776) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 155653) (lf 139104664395965) (lf 103364830920736) (lf 155653)) (node (lf 15100813471) (lf 1008913529116033048) (lf 15100813471) (lf 15100813471)) (node (lf 106115557187765) (lf 864774695634173976) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 9372081019704308629600) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 13490135177) (lf 3293443) (lf 127555160834096) (lf 13490135177)) (node (lf 31339370061833) (lf 1134999474403246120) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602263833815416992) (lf 9298167906335885885470) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777095) (lf 1044912088491556872) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117110136283269) (lf 3440943) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010555477762724118670) (lf 1026927929504596020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 1008905279020367916) (lf 14295916691) (lf 14295916691)) (node (lf 17114718415) (lf 999907978323411014) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684894363) (lf 3514795) (lf 12684894363) (lf 12684894363)) (node (lf 2023609) (lf 1008922877850550356) (lf 2023609) (lf 2023609)) (node (lf 123709622509781) (lf 9297996781644673400884) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980549813) (lf 1062939681945321492) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 141304358985967) (lf 6494019616045590200356) (lf 1597579)) (node (lf 15235063971) (lf 810734803673841694) (lf 15235063971) (lf 15235063971)) (node (lf 4228341807) (lf 8265096191712208519192) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490653) (lf 12013649934) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 11745353871) (lf 3244303) (lf 140750105870396) (lf 11745353871)) (node (lf 128105521160329) (lf 117657073008684) (lf 128105521160329) (lf 128105521160329)) (node (lf 118210990497927) (lf 7084360464600666636328) (lf 118210990497927) (lf 118210990497927)) (node (lf 57731273269289) (lf 90169080578056) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (node (lf 1369129474381414440) (lf 963877535123947578) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098999269854716114) (lf 1008916274136809516) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17248886961) (lf 5903624714399380570126) (lf 17248886961) (lf 17248886961))) (node (node (lf 14832607373) (lf 3482023) (lf 14832607373) (lf 14832607373)) (node (lf 4362543145) (lf 1117010364661170262) (lf 4362543145) (lf 4362543145)) (node (lf 136904298930377) (lf 9298023806540972556346) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955258445950943288) (lf 140747421515796) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11074183301) (lf 70927023841345) (lf 15839035428) (lf 11074183301)) (node (lf 99517145063587) (lf 1035914785042776094) (lf 99517145063587) (lf 99517145063587)) (node (lf 9371810785588751483038) (lf 864777994169057310) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023779) (lf 135805525065764) (lf 15504023779) (lf 15504023779))) (node (node (lf 96766553849992) (lf 3162395) (lf 8781695123058330501190) (lf 96766553849992)) (node (lf 1053937981793255562) (lf 878304193596047406) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7047028745) (lf 8486403086197690269736) (lf 7047028745) (lf 7047028745)) (node (lf 16712016101) (lf 130851011411976) (lf 16712016101) (lf 16712016101))) (node (node (lf 119307817394327) (lf 3522881) (lf 119307817394327) (lf 119307817394327)) (node (lf 1466531) (lf 963877535526600768) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 1117018059967332396) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 1062946278612533262) (lf 2056437) (lf 2056437))) (node (node (lf 88521357615247) (lf 3416479) (lf 88521357615247) (lf 88521357615247)) (node (lf 9150449853405299277976) (lf 1035953267949748324) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 9371954901322555981888) (lf 14967070875) (lf 14967070875)) (node (lf 8523849851) (lf 103364428267546) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355901063) (lf 141304358772929) (lf 14765342762) (lf 13355901063)) (node (lf 6912598055) (lf 864783496760524840) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 8264952079822667284510) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081079461) (lf 1802419) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10182836929063844724740) (lf 3309861) (lf 130857453863016) (lf 10182836929063844724740)) (node (lf 61026049777679) (lf 1135002772938129454) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794243) (lf 9298275998224501112872) (lf 1794243) (lf 1794243)) (node (lf 16040943787) (lf 129753379078180) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269787) (lf 3424599) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 963880284506996808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 8265042160611307880494) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389599349) (lf 5903651739295679725588) (lf 8389599349) (lf 8389599349))) (node (node (lf 53328528793625) (lf 107212584615960) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224227824150620029082) (lf 1144050654123114616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 9298185943824139583560) (lf 69825498701855) (lf 69825498701855)) (node (lf 14020102025499227619388) (lf 90170691190816) (lf 14020102025499227619388) (lf 14020102025499227619388))))) (node (node (node (node (lf 286739) (lf 9445872513900345000124) (lf 14765260832) (lf 286739)) (node (lf 15100813465) (lf 1035935126880305176) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021045) (lf 1116976278525018136) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918370892693662) (lf 9372081032898448162936) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1155211) (lf 3482023) (lf 990910677089189936) (lf 1155211)) (node (lf 89464347826477860678582308) (lf 95666840125484) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 696393) (lf 783718697226567720) (lf 696393) (lf 696393)) (node (lf 131407143297191) (lf 5682263782215928414216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5838675991) (lf 3244337) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 1116999922052169780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8043744303020015894674) (lf 864793387331960876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131407411994799) (lf 1802380) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12684845197) (lf 3359079) (lf 12684845197) (lf 12684845197)) (node (lf 1564839) (lf 1035944475614822484) (lf 1564839) (lf 1564839)) (node (lf 123709622509769) (lf 8486367063997741006900) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298276040562678857908) (lf 96766955749396) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 7158066364012550996100) (lf 141304358756543) (lf 96768029491236) (lf 7158066364012550996100)) (node (lf 1351717) (lf 864777999202385950) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9150593950447406153752) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490593) (lf 1044916485397217300) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9597722761) (lf 3178773) (lf 127556637229126) (lf 9597722761)) (node (lf 8560118005452542083208) (lf 125353654517804) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486430125394151096454) (lf 7379535391378320605224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 93467615510536) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 48930482233365) (lf 3440955) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953460911) (lf 1035930178205564986) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269854716052) (lf 1144024264971190316) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140753462198448) (lf 84671925010446) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 990895282853200012) (lf 3252619) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8120639529) (lf 1144031962425442390) (lf 8120639529) (lf 8120639529)) (node (lf 9150593986187843240136) (lf 9150485882748046737466) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 141303956283609) (lf 8560289130689348747284) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 2617319431) (lf 70926889590881) (lf 1044956070835716132) (lf 2617319431)) (node (lf 125906229469349) (lf 1134993976845107230) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222010417) (lf 1008893184392396830) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504007331) (lf 12013928496) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 3293467) (lf 15839461464) (lf 1204243)) (node (lf 26941055131685) (lf 900827139535339566) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125705) (lf 8412670153098246389800) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899561) (lf 8560289124092278980616) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 119307280490633) (lf 3260741) (lf 119307280490633) (lf 119307280490633)) (node (lf 93089501971846011145191444) (lf 1026927930309902400) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 1144052852273938476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056439) (lf 8560181040999756775438) (lf 2056439) (lf 2056439))) (node (node (lf 122608365609119) (lf 3383707) (lf 122608365609119) (lf 122608365609119)) (node (lf 67623924883483) (lf 1135032459752079460) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103322218715) (lf 9372081002112122585152) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 118757591285786) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 40134926082057) (lf 17249050849) (lf 130853293113386) (lf 40134926082057)) (node (lf 15503532199) (lf 954855489308098600) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 7379535385880762466334) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099005867797004452) (lf 15570722920) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10182981059645284720644) (lf 3457321) (lf 140753461313646) (lf 10182981059645284720644)) (node (lf 97318524510375) (lf 837768496066019380) (lf 97318524510375) (lf 97318524510375)) (node (lf 1925259) (lf 837765192095219756) (lf 1925259) (lf 1925259)) (node (lf 16980484331) (lf 999892585160622122) (lf 16980484331) (lf 16980484331))) (node (node (lf 155035032051730) (lf 3211609) (lf 155035032051730) (lf 155035032051730)) (node (lf 466983) (lf 1026930679290298440) (lf 466983) (lf 466983)) (node (lf 53332287332425) (lf 9298113871936450363438) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566565) (lf 8559982885914686996500) (lf 8389566565) (lf 8389566565))) (node (node (lf 1297089471455674392) (lf 878300893584719896) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 35738222026805) (lf 711652306961285144) (lf 35738222026805) (lf 35738222026805)) (node (lf 1576329145188270110) (lf 9298276015816687157320) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 141304224768237) (lf 7305676353091263610912) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 130852622024736) (lf 1204357)) (node (lf 12953329817) (lf 1135014318682636312) (lf 12953329817) (lf 12953329817)) (node (lf 16980123837) (lf 9371810764144247308312) (lf 16980123837) (lf 16980123837)) (node (lf 53332690018337) (lf 12013600776) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155205) (lf 3178761) (lf 108864268189756) (lf 1155205)) (node (lf 89464347826477860678565896) (lf 102263909990444) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1459221260487163908) (lf 900812289283031080) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 9076870068535266164902) (lf 7969660047360073564168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268893319) (lf 3424565) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622125) (lf 1144021519816441908) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623764) (lf 1135009369000722476) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248936173) (lf 15973056622) (lf 17248936173) (lf 17248936173))) (node (node (lf 12684894357) (lf 3211625) (lf 12684894357) (lf 12684894357)) (node (lf 2023591) (lf 1135023667417153620) (lf 2023591) (lf 2023591)) (node (lf 119311441666201) (lf 8265042163909842763828) (lf 119311441666201) (lf 119311441666201)) (node (lf 974935) (lf 7969885233938512265236) (lf 974935) (lf 974935)))) (node (node (node (lf 2483200005) (lf 9445881521099734106334) (lf 990895283120865316) (lf 2483200005)) (node (lf 55528357437477) (lf 954849991749959710) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 7379454321087469649950) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441441) (lf 765699901006102560) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11879440521) (lf 3293461) (lf 990910678565584966) (lf 11879440521)) (node (lf 32438747504683) (lf 136352529055788) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973286983) (lf 9150422822457658785832) (lf 5973286983) (lf 5973286983)) (node (lf 15638257893) (lf 108860778528776) (lf 15638257893) (lf 15638257893))) (node (node (lf 84628054144109948558278664) (lf 3178813) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953460905) (lf 1135014320964337722) (lf 12953460905) (lf 12953460905)) (node (lf 103367511432038939215151126) (lf 1008923970718318636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 8560009904213916385294) (lf 958563) (lf 958563))) (node (node (lf 18144022454287) (lf 3449251) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622745) (lf 1035951068926492768) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 9150593969139103825978) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956054201) (lf 90170288537626) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4764852231) (lf 14167680482238152835136) (lf 1062946280491581482) (lf 4764852231)) (node (lf 1026919682362613922) (lf 92368305225768) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 70922862534689) (lf 1134993975837818910) (lf 70922862534689) (lf 70922862534689)) (node (lf 7047258211) (lf 12617441340) (lf 7047258211) (lf 7047258211))) (node (node (lf 14161191059) (lf 3178785) (lf 15571058792) (lf 14161191059)) (node (lf 11068316686594672508964) (lf 1008901983371526190) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 118760746303624) (lf 9298167911833444024360) (lf 118760746303624) (lf 118760746303624)) (node (lf 136904835670185) (lf 10335911962) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 119309428072601) (lf 3293511) (lf 119309428072601) (lf 119309428072601)) (node (lf 103916265447589) (lf 1116999922857476160) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 7379535394676855488558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 122055320911886) (lf 2056419) (lf 2056419))) (node (node (lf 7010483411371519295630) (lf 3506559) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105016045559979) (lf 1117019160754192486) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103322218709) (lf 9150548940839411433544) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 15838953498) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 79791760605869319544422404) (lf 17249018049) (lf 1153042462295457834) (lf 79791760605869319544422404)) (node (lf 15503581351) (lf 1008898684836642856) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 8412616104405159706654) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273482311) (lf 17181335680) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 12147925139) (lf 3195179) (lf 9445777919608686968920) (lf 12147925139)) (node (lf 131403519221927) (lf 900818890849321012) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 1008901980485435436) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 120958091362352) (lf 1957999) (lf 1957999))) (node (node (lf 14698143899) (lf 3244383) (lf 14698143899) (lf 14698143899)) (node (lf 516119) (lf 1117002671837872200) (lf 516119) (lf 516119)) (node (lf 48933972287513) (lf 9298167915131978907694) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852564533) (lf 8191075026037589147668) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805829785) (lf 878307490654584856) (lf 10805829785) (lf 10805829785)) (node (lf 68723570860085) (lf 7084306412609045069848) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 9150548947436481200212) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180221) (lf 8560054950105794822176) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1335431) (lf 115457138711704186634747998) (lf 9445705831228323332128) (lf 1335431)) (node (lf 1335331) (lf 878294296917508126) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 8412616101106624823320) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976450662432) (lf 135802974732358) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 148437156880390) (lf 3293449) (lf 122058407919676) (lf 148437156880390)) (node (lf 128104984289445) (lf 109960491499564) (lf 128104984289445) (lf 128104984289445)) (node (lf 1468220762355195910) (lf 1116985074618040360) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 57731273498697) (lf 84671522357256) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10671546503) (lf 3359031) (lf 10671546503) (lf 10671546503)) (node (lf 11215908654132681343016) (lf 900827140340645946) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007239381) (lf 1116998268757737516) (lf 134705007239381) (lf 134705007239381)) (node (lf 17248936113) (lf 129757271392350) (lf 17248936113) (lf 17248936113))) (node (node (lf 14832607393) (lf 3244399) (lf 14832607393) (lf 14832607393)) (node (lf 4362543157) (lf 1008923977362178134) (lf 4362543157) (lf 4362543157)) (node (lf 123709622493337) (lf 9298167918430513791028) (lf 123709622493337) (lf 123709622493337)) (node (lf 2023639) (lf 122055723565076) (lf 2023639) (lf 2023639)))) (node (node (node (lf 10000343173) (lf 9408965512754617893054) (lf 118758262374436) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 1008893187278503966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 9371702681051725103134) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564909216) (lf 16577200160) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 11879587981) (lf 3424537) (lf 1044956073117417542) (lf 11879587981)) (node (lf 1342104577746755618) (lf 139651063988268) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 48933166964745) (lf 9371810772940340330536) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016103) (lf 14765064200) (lf 16712016103) (lf 16712016103))) (node (node (lf 84628054252200188107194376) (lf 3375425) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 434227) (lf 900827140743299136) (lf 434227) (lf 434227)) (node (lf 119311441748167) (lf 1117015860944044076) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007699) (lf 990885386039672846) (lf 1007699) (lf 1007699))) (node (node (lf 52229017165839) (lf 3187075) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711688377) (lf 1135030260728823904) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 9371846814931498893376) (lf 16846135515) (lf 16846135515)) (node (lf 9445854497302812229816) (lf 8560054946807259938842) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13355786375) (lf 17249067257) (lf 8191246174918057443370) (lf 13355786375)) (node (lf 1026919682362613892) (lf 810740301231980584) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 96718788228421268288241696) (lf 8412499010814847860766) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130307497681061) (lf 1153057307581481030) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7748434236364146507923) (lf 3178789) (lf 127558247841886) (lf 7748434236364146507923)) (node (lf 34637904994319) (lf 1035923581135798318) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695939) (lf 9298185926231953539112) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 1071944681640542240) (lf 16846266603) (lf 16846266603))) (node (node (lf 7969822190145161576596) (lf 3490133) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 134702859460773) (lf 1144021520621748288) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882133) (lf 7822284274044454305838) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 140747018862606) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843072142) (lf 878288798956634136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911211163) (lf 1144040758518464614) (lf 105015911211163) (lf 105015911211163)) (node (lf 1135030266232520916) (lf 9298167929425630068808) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9372081034554964132026) (lf 8560289133987883630618) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11342520455) (lf 3162371) (lf 8560181059691454447664) (lf 11342520455)) (node (lf 57727112241161) (lf 1035920282600914984) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595545776) (lf 8265096195010743402526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798886) (lf 127558113624115) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14295441557) (lf 3326251) (lf 14295441557) (lf 14295441557)) (node (lf 131404458746027) (lf 963869285632622644) (lf 131404458746027) (lf 131404458746027)) (node (lf 1071978770998018190) (lf 1144009971319816236) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718443) (lf 12617613372) (lf 17114718443) (lf 17114718443))) (node (node (lf 120409073901723) (lf 3375457) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515699) (lf 1144024269602144328) (lf 1515699) (lf 1515699)) (node (lf 66526963769369) (lf 9371981913024715604014) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114389) (lf 7969732111551181389844) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805829785) (lf 954870333587488792) (lf 10805829785) (lf 10805829785)) (node (lf 68723839311917) (lf 9371702677753190219800) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610245099679) (lf 9150621006130030886998) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653533) (lf 7969786161343779700768) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 286725) (lf 139104127525053) (lf 8191201133424225517600) (lf 286725)) (node (lf 123708011454623) (lf 1026904287253135384) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559227) (lf 900803493190008856) (lf 12953559227) (lf 12953559227)) (node (lf 8265145767599913156766) (lf 9150621013826612281444) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 13490266249) (lf 3318163) (lf 15839133744) (lf 13490266249)) (node (lf 57728186064937) (lf 1135014319756378152) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630403) (lf 9371954882630858309662) (lf 1630403) (lf 1630403)) (node (lf 128108608413863) (lf 5460875831733246869512) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230218758660702340) (lf 3457327) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 1035926879670681652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1116991671687872556) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 1044943974597197894) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832378011) (lf 3375461) (lf 14832378011) (lf 14832378011)) (node (lf 1564851) (lf 1026937272601968724) (lf 1564851) (lf 1564851)) (node (lf 119311441764553) (lf 7896071253637961613364) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443547861) (lf 93468420816916) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 141304358985951) (lf 6936741473815424745508) (lf 1335443)) (node (lf 11476983971) (lf 878300893987373086) (lf 11476983971) (lf 11476983971)) (node (lf 4228341791) (lf 9150539907251877609496) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 16577052686) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13892837519) (lf 3260687) (lf 118760544075846) (lf 13892837519)) (node (lf 6789194545579406164104) (lf 117660831105068) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 7379508369780556333096) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500738633) (lf 7969732104954111623176) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 18143619768329) (lf 3522871) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783081) (lf 1008908580441292858) (lf 106114751783081) (lf 106114751783081)) (node (lf 990910679573217428) (lf 1026930672914726956) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140753462198504) (lf 6051198666989325418510) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 846764701211852940) (lf 3359091) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4362543129) (lf 1117010368419266646) (lf 4362543129) (lf 4362543129)) (node (lf 123709622395033) (lf 9371810782835944980538) (lf 123709622395033) (lf 123709622395033)) (node (lf 113643749955258445950812216) (lf 990910675210141716) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1105927) (lf 70927023808609) (lf 130852890460196) (lf 1105927)) (node (lf 125905424130211) (lf 1035935127282958366) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 900806791724892190) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 12013879338) (lf 15772459235) (lf 15772459235))) (node (node (lf 96767761825932) (lf 3195163) (lf 14765719640) (lf 96767761825932)) (node (lf 1053944579064422538) (lf 864786795295408174) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 57730333745161) (lf 9150485872852442087464) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 140746616209416) (lf 15638241481) (lf 15638241481))) (node (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466515) (lf 1008911878976176192) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 1144039658134208556) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 7305757407988951777294) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326807) (lf 3441021) (lf 122606352326807) (lf 122606352326807)) (node (lf 1531963) (lf 1035953271707844708) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 9150611986836148224064) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 108861986488346) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 17249050873) (lf 122057199960106) (lf 13356032135)) (node (lf 11342766243) (lf 878307491728326696) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744829) (lf 9297969747952281223198) (lf 141300197744829) (lf 141300197744829)) (node (lf 1099008067021611234) (lf 1802359) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10182981044251920580612) (lf 3375401) (lf 140753058660456) (lf 10182981044251920580612)) (node (lf 91276186993368266130636814) (lf 1135014320159031342) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925315) (lf 9372062974519473537064) (lf 1925315) (lf 1925315)) (node (lf 15772442795) (lf 891806194103533610) (lf 15772442795) (lf 15772442795))) (node (node (lf 1270046982769172498) (lf 3473751) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 9002839869819446395028) (lf 1008916277022687304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 9298059828740921819182) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131109) (lf 6051225691885624573972) (lf 8121131109) (lf 8121131109))) (node (node (lf 53330676293663) (lf 783709907374686232) (lf 53330676293663) (lf 53330676293663)) (node (lf 9224218816401005428890) (lf 1144050657881211000) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418591) (lf 9371972920119112007752) (lf 69825364418591) (lf 69825364418591)) (node (lf 1711438235534573628) (lf 8560027928508030550048) (lf 1711438235534573628) (lf 1711438235534573628))))) (node (node (node (node (lf 1161947396767268868) (lf 9445872513899808129212) (lf 122056528871456) (lf 1161947396767268868)) (node (lf 1581217) (lf 1116976279800709144) (lf 1581217) (lf 1581217)) (node (lf 16980091067) (lf 1143997876691894296) (lf 16980091067) (lf 16980091067)) (node (lf 9371950412022486253726) (lf 666607519627640840) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1171595) (lf 3514795) (lf 999920075367235632) (lf 1171595)) (node (lf 89464347790445215167578120) (lf 107214061027372) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 827465) (lf 810740295393443880) (lf 827465) (lf 827465)) (node (lf 9076870068535266394310) (lf 6051198663690790535176) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5838725143) (lf 3309873) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959233624260750) (lf 1135006071473012788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 900822184887795756) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 14899314782) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14832328845) (lf 3408231) (lf 14832328845) (lf 14832328845)) (node (lf 1564823) (lf 1117009265149542484) (lf 1564823) (lf 1564823)) (node (lf 136904298930391) (lf 9150449850652492824628) (lf 136904298930391) (lf 136904298930391)) (node (lf 991351) (lf 990888684977258516) (lf 991351) (lf 991351)))) (node (node (node (lf 1409359877) (lf 140204578824415) (lf 990888686051000356) (lf 1409359877)) (node (lf 24741763391523) (lf 878307491057238046) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341855) (lf 9371954879332323426328) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474265) (lf 12013748250) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10805698701) (lf 3195157) (lf 15839313990) (lf 10805698701)) (node (lf 8560118009301034123400) (lf 125357412614188) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8486466154191170060422) (lf 7822257249148155150376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757368004680) (lf 96766150443016) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 48929945329673) (lf 3473723) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953460911) (lf 1116994971498381370) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 1008922871206674476) (lf 1761367) (lf 1761367)) (node (lf 140753462165680) (lf 7969687072256372719630) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 990895282450497676) (lf 3375481) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8120639513) (lf 1144031966183538774) (lf 8120639513) (lf 8120639513)) (node (lf 8265118743802991411352) (lf 9371846811632964010042) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 136905641238745) (lf 87971265249306) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4764803079) (lf 70926889590849) (lf 8560289139485441769508) (lf 4764803079)) (node (lf 125905424130181) (lf 1135014319085289502) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 1026907583170314270) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772442787) (lf 16577331248) (lf 15772442787) (lf 15772442787))) (node (node (lf 1812111379) (lf 3359007) (lf 130856380121176) (lf 1812111379)) (node (lf 33538393350187) (lf 954858787842981934) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595147913) (lf 9298113868637915480104) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016073) (lf 9530605582) (lf 16712016073) (lf 16712016073))) (node (node (lf 119309428007061) (lf 3293509) (lf 119309428007061) (lf 119309428007061)) (node (lf 93091568025198314593337380) (lf 1035933476740448320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 7084360467899201519662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 9445624756539425865742) (lf 2023651) (lf 2023651))) (node (node (lf 122606218076303) (lf 3408255) (lf 122606218076303) (lf 122606218076303)) (node (lf 94902964506261946789871642) (lf 1135032463510175844) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305051) (lf 9150539933640156676168) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 14765211674) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9740061028098481635332) (lf 17249050817) (lf 140748897910826) (lf 9740061028098481635332)) (node (lf 11745419427) (lf 954870334661230632) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728441) (lf 8264979101420431556638) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008066820260004) (lf 16577790056) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10268876947) (lf 3506473) (lf 999920078051590232) (lf 10268876947)) (node (lf 105015240155307) (lf 878304193998700596) (lf 105015240155307) (lf 105015240155307)) (node (lf 1053962173398139018) (lf 864786790262095916) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 139104127639781) (lf 1153014972491497514) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1270046982769172498) (lf 3342681) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 466967) (lf 1035937874786959432) (lf 466967) (lf 466967)) (node (lf 66526963769429) (lf 9371900848231422787630) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566549) (lf 6051252713483388846100) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756967207516225560) (lf 837753102903230488) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026797) (lf 8264852997332330070040) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862875) (lf 9372062992111659581512) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768221) (lf 93469226123296) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1335429) (lf 70927023726687) (lf 140748226822176) (lf 1335429)) (node (lf 15100813465) (lf 1143997877564981272) (lf 15100813465) (lf 15100813465)) (node (lf 16980091061) (lf 7822320290746845429784) (lf 16980091061) (lf 16980091061)) (node (lf 70925010329633) (lf 16577003528) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 1171471) (lf 3211529) (lf 990900782289698876) (lf 1171471)) (node (lf 92919941079177) (lf 107214866432044) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 954855485616783400) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 990873291008933896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429659287) (lf 3473717) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 864793392365174842) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237843) (lf 900825483422728236) (lf 121510599237843) (lf 121510599237843)) (node (lf 16040960177) (lf 17181016192) (lf 16040960177) (lf 16040960177))) (node (node (lf 14832378005) (lf 3309929) (lf 14832378005) (lf 14832378005)) (node (lf 2023575) (lf 1144030862913814612) (lf 2023575) (lf 2023575)) (node (lf 136903762043033) (lf 9371846808334429126708) (lf 136903762043033) (lf 136903762043033)) (node (lf 2040055) (lf 8560181044298291658772) (lf 2040055) (lf 2040055)))) (node (node (node (lf 172037) (lf 9445881521099734106302) (lf 8191201135623248773156) (lf 172037)) (node (lf 55528894308389) (lf 954870333990141982) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 8264898036627138740254) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 792721498770374688) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11879587983) (lf 3326229) (lf 8560262136579375169606) (lf 11879587983)) (node (lf 10994520702001000833058) (lf 138547794247724) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 7047028807) (lf 7379562412976084877352) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 8191246156226359771144) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84628054252200188107210772) (lf 3244349) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1450153) (lf 1144016569262653498) (lf 1450153) (lf 1450153)) (node (lf 103367511405016791359471638) (lf 1144031961552699436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958547) (lf 90169483231246) (lf 958547) (lf 958547))) (node (node (lf 34636831121435) (lf 3473785) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622837) (lf 1035951072684589152) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187708924056) (lf 9150611983537613340730) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136904835801273) (lf 990882088310046746) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 9597689991) (lf 141304359002361) (lf 7305757423382114566186) (lf 9597689991)) (node (lf 1026913085091496068) (lf 107213658357800) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 70922862469153) (lf 1144001175226777630) (lf 70922862469153) (lf 70922862469153)) (node (lf 7047258149) (lf 1112511166368432188) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403111059) (lf 3211553) (lf 1933532) (lf 10403111059)) (node (lf 1433647) (lf 1008913530592428078) (lf 1433647) (lf 1433647)) (node (lf 127556839325832) (lf 9371954888128416448552) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150634525732254580904) (lf 738678309214519328) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 119309428007049) (lf 3342663) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716973625493) (lf 1135012668542779456) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 8264979110216524578862) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 127552879132686) (lf 2056403) (lf 2056403))) (node (node (lf 8191075032088930599054) (lf 3539327) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001528627387) (lf 1117019164512288870) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101305045) (lf 9371909869724328706120) (lf 15101305045) (lf 15101305045)) (node (lf 17114816699) (lf 130852219371546) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205152083657170950) (lf 141303956119745) (lf 103365904662576) (lf 9740205152083657170950)) (node (lf 15503515783) (lf 1008913530189774888) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 9150485867354883948574) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273482279) (lf 135804451749976) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14295408787) (lf 3244331) (lf 129757272047710) (lf 14295408787)) (node (lf 96218744414351) (lf 900827139937992756) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845519) (lf 1026916379263352876) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 999895883695505456) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12550627475) (lf 3277151) (lf 12550627475) (lf 12550627475)) (node (lf 319511) (lf 1135017066589290568) (lf 319511) (lf 319511)) (node (lf 66526426865689) (lf 9371954891426951331886) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852433461) (lf 6493992585651732906004) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319071) (lf 900803497686532120) (lf 1319071) (lf 1319071)) (node (lf 68723570860077) (lf 7379454317788934766616) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862863) (lf 9150593983432754987092) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067049149) (lf 1062942981285560352) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1597575) (lf 115457138711704186634747966) (lf 999920074293493792) (lf 1597575)) (node (lf 2885984291) (lf 107212987269150) (lf 2885984291) (lf 2885984291)) (node (lf 4362592303) (lf 9150485864056349065240) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450662432) (lf 1466508) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 148437157003279) (lf 3326217) (lf 127555966140476) (lf 148437157003279)) (node (lf 101716168319113) (lf 109964249595948) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229558448218118) (lf 8264925063722461151272) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 57731273498665) (lf 8559982879317617229832) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14429708439) (lf 3408183) (lf 14429708439) (lf 14429708439)) (node (lf 1369121227842879528) (lf 954865384912748602) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 121510599237781) (lf 1135012667535654956) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248919785) (lf 1071978766501003358) (lf 17248919785) (lf 17248919785))) (node (node (lf 12684796045) (lf 3285391) (lf 12684796045) (lf 12684796045)) (node (lf 3825639465) (lf 1026938372113596502) (lf 3825639465) (lf 3825639465)) (node (lf 136903762026697) (lf 9150611980239078457396) (lf 136903762026697) (lf 136903762026697)) (node (lf 2039929) (lf 127553281785876) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074084997) (lf 2105473) (lf 14765293604) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1008913529518686238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 783713199668428830) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691488) (lf 1071944679626792992) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 11879587977) (lf 3473689) (lf 1153042464174506054) (lf 11879587977)) (node (lf 1342104577880973346) (lf 810743599766863918) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 57729259986953) (lf 7822320299542938452008) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 122054918258696) (lf 15638257865) (lf 15638257865))) (node (node (lf 84122774184073) (lf 3408193) (lf 84122774184073) (lf 84122774184073)) (node (lf 483379) (lf 954868683447631936) (lf 483379) (lf 483379)) (node (lf 122610110881991) (lf 1135030259721961516) (lf 122610110881991) (lf 122610110881991)) (node (lf 811091) (lf 8560054940210190172174) (lf 811091) (lf 811091))) (node (node (lf 52231030448159) (lf 3219847) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416524441) (lf 1135030264486920288) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 8412724209487914467392) (lf 14832853147) (lf 14832853147)) (node (lf 9187586568371679461560) (lf 8781415875692177211418) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10134610055) (lf 141304358969537) (lf 8560181056392919564330) (lf 10134610055)) (node (lf 1368103) (lf 878300894658461736) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288176160) (lf 9297942726354516951070) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 134706081112293) (lf 14496981080) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1220629) (lf 3195173) (lf 15839510622) (lf 1220629)) (node (lf 61026184060943) (lf 1035935128356700206) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 9371972902526925963304) (lf 1794255) (lf 1794255)) (node (lf 15906726059) (lf 846766899294863396) (lf 15906726059) (lf 15906726059))) (node (node (lf 7969822186296669536392) (lf 3539285) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 134702322458773) (lf 954873081494143048) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 8265006131814288850990) (lf 48934106603545) (lf 48934106603545)) (node (lf 1728691) (lf 8191327224318187470862) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140077751713934) (lf 756688309610414104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001260044443) (lf 1144040762276560998) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 9371954905720602493000) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 1062971568185655322) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13490004103) (lf 3195139) (lf 118759067680816) (lf 13490004103)) (node (lf 26940786647049) (lf 1035935127954047016) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545760) (lf 9150539910550412492830) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214755541699262988326) (lf 666609719791747080) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117108257235077) (lf 3457325) (lf 117108257235077) (lf 117108257235077)) (node (lf 131403384971407) (lf 1008905281906409524) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 837768490630152236) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 129754989690940) (lf 17114718439) (lf 17114718439))) (node (node (lf 8043618172539877081226) (lf 3440993) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564857) (lf 963886877818667092) (lf 1564857) (lf 1564857)) (node (lf 66526426767385) (lf 9298276001523035996206) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712114357) (lf 990882087907393556) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677910169) (lf 963853892469833752) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570810925) (lf 783709901133545496) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612319) (lf 9150612004428334268512) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653501) (lf 990888685782564896) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 155655) (lf 9445872513900345131228) (lf 108862389141536) (lf 155655)) (node (lf 1319065) (lf 1026927927625547800) (lf 1319065) (lf 1319065)) (node (lf 139101174472891) (lf 954846689523761176) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194654) (lf 9298276031209849946212) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 110512261243017) (lf 3416479) (lf 130853695766576) (lf 110512261243017)) (node (lf 57727649128457) (lf 1144006673658003496) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 9150611968144450551838) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 78074452492296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1237015) (lf 3178801) (lf 1237015) (lf 1237015)) (node (lf 8781442908838841073806) (lf 1035935128759353396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1135006070465789996) (lf 14430134419) (lf 14430134419)) (node (lf 16040714415) (lf 1153030365654286406) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094669) (lf 3391845) (lf 10403094669) (lf 10403094669)) (node (lf 1466535) (lf 1026937276360065108) (lf 1466535) (lf 1466535)) (node (lf 136903762043093) (lf 8265006135112823734324) (lf 136903762043093) (lf 136903762043093)) (node (lf 16443547829) (lf 990885386442326036) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 141304358985919) (lf 93469494558756) (lf 1597587)) (node (lf 15235113123) (lf 837756401438113822) (lf 15235113123) (lf 15235113123)) (node (lf 8523341883) (lf 8265105198911463276568) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490649) (lf 738671710735466516) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13892968591) (lf 3293455) (lf 14765572166) (lf 13892968591)) (node (lf 8560118009301034123428) (lf 123154631229484) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489772093634) (lf 8264952085320225423400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500738601) (lf 990882087102087176) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 18143619751945) (lf 3359035) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702697) (lf 1008913531397734458) (lf 11879702697) (lf 11879702697)) (node (lf 1098997070630109332) (lf 1035937872303685676) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153052362330144944) (lf 81373390077966) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 990879889287708812) (lf 3391859) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8120705081) (lf 1135024763170685014) (lf 8120705081) (lf 8120705081)) (node (lf 136904298930329) (lf 8265042167208377647162) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643491687329514818043960) (lf 999920073488187412) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1006706695) (lf 70927023808577) (lf 140748495257636) (lf 1006706695)) (node (lf 125906229436579) (lf 1116979578335592478) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356162593) (lf 954849988058644510) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 16577282090) (lf 15369789603) (lf 15369789603))) (node (node (lf 96767761825928) (lf 3244315) (lf 122060286967896) (lf 96767761825928)) (node (lf 1053944578863022218) (lf 878307492130979886) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12101532535098123534344) (lf 9298059825442386935848) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638241449) (lf 9445705818034183798792) (lf 15638241449) (lf 15638241449))) (node (node (lf 119307817394325) (lf 3195205) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 1008913531800387648) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1135043453861691436) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 103363622961166) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282383) (lf 3539325) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064422427) (lf 1117018061242564708) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846119067) (lf 9298276011418640646208) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 8560181047596826542106) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122313) (lf 141304224751841) (lf 127554758180906) (lf 1122313)) (node (lf 11745435815) (lf 900812293779554344) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 9371756724247253647390) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041039229092) (lf 2023644) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10182981059645284720658) (lf 3408169) (lf 15973843054) (lf 10182981059645284720658)) (node (lf 91277957943850287122169894) (lf 1144009972192886830) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925339) (lf 9372080988917983051816) (lf 1925339) (lf 1925339)) (node (lf 16846250155) (lf 11409653802) (lf 16846250155) (lf 16846250155))) (node (node (lf 155033153003538) (lf 3490135) (lf 155033153003538) (lf 155033153003538)) (node (lf 9002857884217955877012) (lf 1008916280780783688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 9371846805035894243374) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121131093) (lf 84672327663636) (lf 8121131093) (lf 8121131093))) (node (node (lf 53330676293657) (lf 878297595049787416) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224227823600260169882) (lf 1144052853146370172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576312652513853470) (lf 9150620998433449492552) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 1711436586065756220) (lf 1062939682750627872) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 127554087092256) (lf 1106053)) (node (lf 1843361) (lf 1116999920173121560) (lf 1843361) (lf 1843361)) (node (lf 12953559221) (lf 9150395792063801491480) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 806234502379896840) (lf 1843297) (lf 1843297))) (node (node (lf 1269899) (lf 3547567) (lf 1044956071641022512) (lf 1269899)) (node (lf 89464347826474012186542088) (lf 98965375057964) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6778691657) (lf 837761893560320040) (lf 6778691657) (lf 6778691657)) (node (lf 9076870068535266394278) (lf 7305577260705321746440) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10268893331) (lf 3375413) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 1135014320561684532) (lf 1450033) (lf 1450033)) (node (lf 5973385237) (lf 1008908577555300396) (lf 5973385237) (lf 5973385237)) (node (lf 9372022478413690945710) (lf 15570403432) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14832607387) (lf 3457383) (lf 14832607387) (lf 14832607387)) (node (lf 2023615) (lf 1117009268907638868) (lf 2023615) (lf 2023615)) (node (lf 123709622509721) (lf 9298023803242437673012) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040503) (lf 103364025614356) (lf 1040503) (lf 1040503)))) (node (node (node (lf 2483101701) (lf 140204578824383) (lf 103365099356196) (lf 2483101701)) (node (lf 29139809902627) (lf 900806796221415454) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575611) (lf 756691601769955358) (lf 12953575611) (lf 12953575611)) (node (lf 123709890961569) (lf 16577151002) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11879440525) (lf 3227925) (lf 130855172161606) (lf 11879440525)) (node (lf 8560118009301034107016) (lf 126456924258348) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486466157489704943750) (lf 8264979106917989695528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282128667113555558440) (lf 990888684171952136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48930482233353) (lf 3506491) (lf 48930482233353) (lf 48930482233353)) (node (lf 1450159) (lf 1116999922454822970) (lf 1450159) (lf 1450159)) (node (lf 52232775721031) (lf 1117009263874179116) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753327947952) (lf 87970459942926) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 990895282853150860) (lf 3408249) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953526453) (lf 1026943869671735392) (lf 12953526453) (lf 12953526453)) (node (lf 9150593986187843240088) (lf 8265096210403906191418) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905641107641) (lf 7969714100451206758426) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1543626759) (lf 70926889394241) (lf 96768432144426) (lf 1543626759)) (node (lf 125906229436549) (lf 1144001176099864606) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 1035914782559272990) (lf 70922862567473) (lf 70922862567473)) (node (lf 8634112179769926238370) (lf 1112507867028193328) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10134659219) (lf 3440927) (lf 140751984918616) (lf 10134659219)) (node (lf 33538124898341) (lf 954870335063883822) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668906121) (lf 8412724196293774934056) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016041) (lf 999877191997833230) (lf 16712016041) (lf 16712016041))) (node (node (lf 101715631349897) (lf 3162439) (lf 101715631349897) (lf 101715631349897)) (node (lf 93091568025198314593337364) (lf 1035935129564659776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 7379508373079091216430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 118756785979406) (lf 2023635) (lf 2023635))) (node (node (lf 122606218043535) (lf 3441023) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558541550665770) (lf 1144039659006836836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853205) (lf 9371900862525073948744) (lf 14832853205) (lf 14832853205)) (node (lf 16980598971) (lf 122056126218266) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9740205143286557491204) (lf 141304224555201) (lf 999920074964582442) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 963862688562855976) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 9150422816960100646942) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008067021611172) (lf 1933491) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 99516071190675) (lf 3522857) (lf 1044956074325377112) (lf 99516071190675)) (node (lf 97318524510351) (lf 864790093830291508) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966972615) (lf 900815587817930796) (lf 14966972615) (lf 14966972615)) (node (lf 16980484325) (lf 891809492638416944) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671579283) (lf 3162463) (lf 10671579283) (lf 10671579283)) (node (lf 417815) (lf 1035937878545055816) (lf 417815) (lf 417815)) (node (lf 53332287332377) (lf 8412724199592309817390) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566517) (lf 87970862596116) (lf 8389566517) (lf 8389566517))) (node (node (lf 1297089473536073758) (lf 878304192119652376) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 68723839311931) (lf 756688303235072024) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195679) (lf 9372081006510169096264) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768189) (lf 990885387247632416) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1597573) (lf 70927023726655) (lf 990910676015448096) (lf 1597573)) (node (lf 123708011454617) (lf 1144021517937393688) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135012671898730676) (lf 7896107267041817853976) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 70925010280481) (lf 1044933528968298504) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 1215997190170861574) (lf 3227913) (lf 118759872987196) (lf 1215997190170861574)) (node (lf 128104447402121) (lf 105562444922924) (lf 128104447402121) (lf 128104447402121)) (node (lf 56630687899719) (lf 1008898681950535720) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 8191020976244990836744) (lf 1908841) (lf 1908841))) (node (node (lf 10671546515) (lf 3506485) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 878307492936286266) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 1008911876090232876) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248936169) (lf 130856648802414) (lf 17248936169) (lf 17248936169))) (node (node (lf 12684894349) (lf 3162479) (lf 12684894349) (lf 12684894349)) (node (lf 9076653869361316282518) (lf 1144030866671910996) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709622493385) (lf 8486511179185817124916) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089207) (lf 118757188632596) (lf 2089207) (lf 2089207)))) (node (node (node (lf 303109) (lf 9445881521099733975230) (lf 108862657576996) (lf 303109)) (node (lf 55528894341157) (lf 963857191004717086) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 8412471989217083588638) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976714764448) (lf 846775146974248992) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10805682313) (lf 3375385) (lf 8781623065464292442182) (lf 10805682313)) (node (lf 1342097980676988962) (lf 138551552344108) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 4899528713) (lf 8265006128515753967656) (lf 4899528713) (lf 4899528713)) (node (lf 128108608659657) (lf 8560181037701221892104) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 84628054252196339615170568) (lf 3277117) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581233) (lf 1144021520219095098) (lf 1581233) (lf 1581233)) (node (lf 103367511432038939215052822) (lf 1026943867054456876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958515) (lf 7305676343195658960910) (lf 958515) (lf 958515))) (node (node (lf 52229017165851) (lf 3506553) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 1117015862219309152) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 8265042170506912530496) (lf 14967087323) (lf 14967087323)) (node (lf 9445854497302812360920) (lf 7305676349792728727578) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 10134560903) (lf 17249067261) (lf 103365502009386) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 783718703467708456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96716463925156082222497824) (lf 6862972508620426952734) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13134604255219359170596) (lf 13289021510) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14161207443) (lf 3244321) (lf 15973711982) (lf 14161207443)) (node (lf 26941189349391) (lf 1026916381881040942) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044953874296258696) (lf 8486529186987256873000) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 891800696545394720) (lf 16040960235) (lf 16040960235))) (node (node (lf 6789122479188201341064) (lf 3490121) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702591025301) (lf 1135014321366990912) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 8412553062806469427246) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 15838855182) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140627843104918) (lf 3178881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399583387) (lf 1135033559263707238) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 8412724213885960978504) (lf 16980386013) (lf 16980386013)) (node (lf 16846250171) (lf 140747824168986) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205152083657170948) (lf 17248821441) (lf 108863462883376) (lf 9740205152083657170948)) (node (lf 8486285992611741450374) (lf 1026913083346157608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695649) (lf 9298059819944828796958) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 1044953867785797683) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136283283) (lf 3260715) (lf 1071978771869712478) (lf 117110136283283)) (node (lf 131403384971431) (lf 954862086377865268) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966972559) (lf 1116988373152940076) (lf 14966972559) (lf 14966972559)) (node (lf 201218077802542) (lf 129754184384560) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 14698111123) (lf 3318163) (lf 14698111123) (lf 14698111123)) (node (lf 974871) (lf 1135017070347386952) (lf 974871) (lf 974871)) (node (lf 66526963769417) (lf 9298185929530488422446) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980582645) (lf 6936714443421567451156) (lf 16980582645) (lf 16980582645))) (node (node (lf 12953329823) (lf 900827138058944536) (lf 12953329823) (lf 12953329823)) (node (lf 35738221977645) (lf 8486258962213521129496) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 9372062998708729348180) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 8781415878990712094752) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204363) (lf 115457138711704186634616894) (lf 1071977668331552800) (lf 1204363)) (node (lf 11208532131) (lf 783713205909569566) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 9371846792941266337816) (lf 4362592287) (lf 4362592287)) (node (lf 1585337444088872992) (lf 2023564) (lf 1585337444088872992) (lf 1585337444088872992))) (node (node (lf 1215997190170861574) (lf 3162383) (lf 15839232060) (lf 1215997190170861574)) (node (lf 128104447385737) (lf 116557561364524) (lf 128104447385737) (lf 128104447385737)) (node (lf 1468229559387742214) (lf 8412499016312405999656) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 66527500755017) (lf 87970057289736) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14429642887) (lf 3424567) (lf 14429642887) (lf 14429642887)) (node (lf 1369129474381430828) (lf 954870335869190202) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134704738771093) (lf 1144019866924613676) (lf 134704738771093) (lf 134704738771093)) (node (lf 15906709681) (lf 129757942481000) (lf 15906709681) (lf 15906709681))) (node (node (lf 14832279693) (lf 3309935) (lf 14832279693) (lf 14832279693)) (node (lf 3825639449) (lf 1026938375871692886) (lf 3825639449) (lf 3825639449)) (node (lf 119311307448473) (lf 9371972909123995729972) (lf 119311307448473) (lf 119311307448473)) (node (lf 70926621024345) (lf 15838904340) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 10000375941) (lf 70927023841401) (lf 122056797306916) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 1026907585788018718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 810734797835304990) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 12013830180) (lf 1859683) (lf 1859683))) (node (node (lf 792721504878035080) (lf 3490073) (lf 8560289158177139441734) (lf 792721504878035080)) (node (lf 102816082649251) (lf 878300895061114926) (lf 102816082649251) (lf 102816082649251)) (node (lf 7047159881) (lf 8265042157312772997160) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 127552476479496) (lf 15638257833) (lf 15638257833))) (node (node (lf 119307280507029) (lf 3440961) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482931) (lf 954870336271843392) (lf 1482931) (lf 1482931)) (node (lf 122610110881943) (lf 1144037459110920236) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 96766553096206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915343) (lf 3375485) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622825) (lf 1144037459983581280) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 9150593972437638709312) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302006923448) (lf 96767358402586) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 11208351879) (lf 17249067233) (lf 9445624771932588654634) (lf 11208351879)) (node (lf 3154452519) (lf 837761898996252712) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268019740704) (lf 6862999530218191224862) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307766132901) (lf 16577658968) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 29138736029715) (lf 3227941) (lf 130856782774366) (lf 29138736029715)) (node (lf 25841409253391) (lf 1116988374428614702) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925327) (lf 9150620980841263448104) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 11007000612) (lf 16040943843) (lf 16040943843))) (node (node (lf 7969822190145161576584) (lf 3359063) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6936804533563976614036) (lf 954873085252239432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 9298023799943902789678) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056518695862450) (lf 129757137190926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 878294296514854936) (lf 1318945) (lf 1318945)) (node (lf 7010609527555859234970) (lf 1135043454868357240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 69825498701911) (lf 8486529204579442917448) (lf 69825498701911) (lf 69825498701911)) (node (lf 1711438235534573684) (lf 6493992592248802672672) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 110511187370119) (lf 3227907) (lf 14765391920) (lf 110511187370119)) (node (lf 57727649128485) (lf 1116985075893731368) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595480224) (lf 8265105202209998159902) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118569510) (lf 738667313829806088) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117110136316053) (lf 3359023) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384938639) (lf 1008913530995081268) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 864790088797028396) (lf 14430150867) (lf 14430150867)) (node (lf 16040911055) (lf 13288702022) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797013) (lf 3473761) (lf 10805797013) (lf 10805797013)) (node (lf 1515687) (lf 963886881576763476) (lf 1515687) (lf 1515687)) (node (lf 103971162662587912732344344) (lf 9372062977818008420398) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549861) (lf 8191093040436098662420) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863954585) (lf 963877532842246168) (lf 123705863954585) (lf 123705863954585)) (node (lf 11658630518499585720364) (lf 810731499300421656) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 140202699579551) (lf 9298276029010826690656) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527069) (lf 8191147090228696973344) (lf 139104664527069) (lf 139104664527069)))))))
set_option maxRecDepth 524288 in
private def p40321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471e3ab8396a38b0ea41488139117b23ac4d188bca38343ec4478990a2c32e645d9849716c93a5e27484e1011e0234011802100320044302916103fa074a745c78706c93a16047808d1d0a3a5c0df8e8a85e71e5c21f883710721d5c1798396a377133c8dcc151011146ce0e98604a32702348c7c08b01894626090839691db09dc1cb44c7a326463c4768719098d2b5e44688be91db0c3c34b8adf14ae1b0c35d86cd15b60cdc47683a3158923b656b864114ae09843c88ac900220064545823305162394448898b0cfa125c5688595011227940359188898f464c18786970122023c046808b098e29fc12f88ed16e2133c3628bc7066e03045588b5103be08cc1d1841d051623a4444893f08ae0fa41fd83ed17be45fc596519f8bfe077273fcbb709d213845a8916d109e1e5c8dc48ed8e3e29fc34b84e1003200442588e7f0d6612ac5e991bb236602243c8825f061e023c19b8ab116a20e8c20e829111ca23a4448888911fe249c4c5893f11da2e8c24b867f0cfa1bd439c8be3223a2cb41a0919e91db2d44187879b0b1e2edc8b6884f10922f7c3e4877f106623b42ff845703ca291a8ddc091011a12dc82c8f4905c242ba73fc4b114fe008400c80110daa2f1c3cc848f171a0cdc12a8ab1046646ec0448a0d00d639fa8ddcb5109d213842c4859b176e45b442791b997be1f244198835088218128dac3410f2e1f543af44c789c2006436186bb0d9a12ac2638a7714ce46d42d0848f14d546d6533808b0032004404491b3096e3bfa263c01923261b3400891b9098e46d24abc1df018123b61f48091011e45fc40487c9166a0fb455c44c7a372097c35d80230d861eb4187869709d2007c2aa85950b42169c28591bb066e47041d1829111da22344ab84c6a3832d242478b3ca377008c27580210d761b0c32786cd0f2a47128dcc25f0d9a1aec36187ad0f6a1a5c8dc91c1237547165b291c5066e2ce28e2c84f10922dd45bc87c9106a470e1c2875ea383019c8dfc08d0116081c0604aab955608cc1188b0095572aac11a8a8ea37b2d241198a9686131e443208308a3770c3c4fa8a05141219043c8833713c227c411983a305162394448898b096e19f28dcc06704be0c3c046808b004200441d4806b16d20cdc060825515362ce40ef8233083a0a2c4748889127e115c1f483f715e646de19f836086cb0cfc1b251b5811246ce048808d1d863a1c1708eaaa36300840088254a35f2a0c531884f14e546b65008a11109e27c2263c4c7235a125c5e1848f171146b65ce848f16f946ae00c80112353052c04451a797be2f8c4218b50a34b108c8d1c2b323431f141e7c33d079d467e3ea9116a33b213c5ef518fa31e464a8ccc08d011646640615193811a022c00c80112326465c8cdc089233305440625197811a465604580c2a327023404584cf0185463e38c918ea32308cc145518f812202341978306a31b272c4af518b8f9220d28c4c08b1d0139fe0458e7e8613125c33e4307860e0e2c18451878dba461604882210585460e8c080e482bb0ef40ae4c0b981615b4603415d822a05728c0c94b11632674458481189fe149a1afc33f06bd20364088743101945fe1a087cf07c9328e1d383a1194545f63cd811509fe15328b4c7950ef245a28b1c34107bd203e3c0880e9977107422f83790cdf44bc49d46698f2a458a241c79904de192c34741618cd21d14337415982c20e040ac447f89060df423f4cb9997632dc4228cb8a2f70ef40af8391055545e63c2866490c7218c21a883688eb0ef4156446788ea119c1cb49958a7a12a2442c885132925264d58948a2ef0edc156838b08f545d63c98536a2e70eec3df44ab890a12aa8b8c79522df0efc3df516d97c62edc4248b508a571e6c37d84ed0a0a17e43e9854d071a20da292c5250e8e14aa8b5c7430eaa148a482c9a312090abe135869285530aa41bf82aea2d30efc3de51618222043c30284e9005530968b08c251852155c615516781fe149a8b2c3c10f7d458e1e087bca2c33084613855b184530862b0856d1841457e139915d8c861a3a8adc7790f6d456653386a116d944fe25e913ea2af26ec47851558366454e0298098a2a300bc140807091f3221447c514f8dae13b2471c97711c5453689182b691e726f4479514b808e026a8a4c053228f0b7404d51458136448e89188f2a287170c2765141806e09f425b913f809a01c289ec2d9056d44ee3bb87baa27300dc13f8655047944de1dc8480a26b1cfc4b091339386269a4a7c9bb129d44c61bc890f225f272c48d512d8052006c34184aaa257014c04d485988821f2442c51299376227a0a0c141072d449e4dd88c2812f025c892c8c5224726f445048df9356237a890c36d06e6116a88fc76d0fc526064c18980a23b106c19e82b307da0f3a88dc4fd0a6521663cb85f710b220da88cc79904d60e5a1e6c33d05660fb41e651178f2e10ec1f3883505621bcc173511588761f541f1511389f202a2888c245049a00aa043c3bd022a16242a7910102ba13bc02d80870955443e1dc820902b5443620f81e508bd1c363cb870d221709cc34a510984d61a3a883c593220144162a58553022a16d2881c39b067608dc1fb834ca20304542a64dfb8f221e4c6fd50ff883610746ac50fd87360fac22c50fb8c8219ea3d0c78d0f41303e1cd83a5181d) (ReplayFast.packedGroup 6 0xdde07091d686df131c3ca8b9d0f7218a41b9836f076a0f041dd839906fa14dc1bb859d0b222df457d8b4113fa2e643ba80e123ba213c42481e707d62e9c5d5834f0f92244441a88870e0a24f47134377898e1e545ce87b90c520dd41b983b507820eec1cc837d0a6e0064008808906ee161c57d8b4113fa2e645b091dd109e21240f3806b07d62e9c5d587c9106a1c1437e8ad117420c543518457052223a649f89b311d10dde3ca87b9076a0f041c0837d011e023400f8011020a16b41bb8afd170228045b280e1021201ac74c8a2f14750dde3ca87b9078216b41da83bb07020df4047808d1d2a0ddc57789e910920424588919f14450dde008801f0f2a1ee41da83c1020a0eec1c0837d011e02341bb8b3d13e22ce4070810900d629fc5154a2f948607721bbc011003e1e543dc83b5078204141bb837506e60e041be808f011a21248f08109145e28cc8cf8b94a3c321241e0839906fa0dec3ca8091011e47844fa8a150d461f241f38835106e27b437987050a7217fc4f2875f13b20fac18a863f03ca115c33d893b23a7272c4c54a2f811e023408480e1145e2de4527806b14ff077474c8a438a7a474a517c7c9106a20dc2ff8a2f14fe1bf45214e95803e004408284e9011e02348d685db02123df48d780e11d2a2d54525884903ba17fc5f34e95909e3a5459c51af9722213c59e4f7d961a213c5774b9d8a6e131c274801900221de43bb877b0efa2e7457d8b010b2216342ca808915e6176c4f4806b0d523b225cec0210efa00443bc82570ef61ddc29b84c709d2007c00c8b9d0b2216342ca80890bb604147be89f993f22e145ae823500d644d63548ea89efb3df411a8a0516d2038474ac06b1d293df67158a0513ea1aa48254e2b81c23df2706ca1510822842476c021003220d441b87050dfa14fc4764b9d80421df4008877904ae1dec3bb87430f2a14dc26384e9173a2e9c11a8e0d1732176c427884116822eac82584350d3a20d437e8ba09c1b1de45ce82350ef62df4010877d0022095c00f80190b4e168c08289fd01122d84070806b1d1918a63ca85370aaa0df41cc83bb07823834314859d0b0e16645b08b4113fa47745cc806b08360fac427884903ce2e9c5d581390f9222ec41a88890e0a24fc713ce2715a118a629b8e0d07820eec1cc837d06f61e54048808f0aaa18a44fc8b7d167a16442c68b5d170201ac427884903ce2e445ca81390f9222ec1f3883511122c74382893f08360fac5668e27862a115a706c3b507820eec1cc837d06f61e54048808f0aaa27a45778afb0b2216345798afd00d6213c42481e7161a2c4409c87c9116e0f9c41a889115d61c1437e891b067a106c55e8b0504be29de3c883788c53007c00883b5078204141dd8537098e008400c85550eea18a43c891e101c238ac53b85910112383414082511c4d29de19d839907020df4047808d168247741f5834f1222221c45c813503be07840e98a368c530eec1bf837d0a6e131c048808d0c5244d45a091dd14ee097c8f28ad0a26b131c29b8629226a4784070801f00220ed41e081050f5e0eec01080190b2202248d78b3900d63a643548b4923b3190c128866aa35f004400c83c10b2202242c684c70a6e18a489a91e101c21dd400f83b5020a0e641c0837f06fa1e54270808f011a008c2aa91af0ea61a44347899503ba476437e91daa3b32d948ec8a3aa3b7213c42491e30f9e2f9a314d135003e00441da83c1020a0e041be808f011a18a40ee91daa35f0df41bd8091011e0f9c2c684c70a6e44d48f080e10eea0e641bf808d0aaa46bc8f18b2514ee097c56991e58e020c328f1c33b1092079c59a813507d622fc1a7888d122d46be1be8795235d47861e083bb06fa1e544f88a0913fa16348efca01235a212450a87c9235f1bf441a5135803e00441da83c1020a0eec1be837b0122023c130913514ee46bc8eec37d06f602440478b2107ce1f543e78bab10862e9a8edc019002228245d08a4301c216440448b6d23b301ac7424629803e00441da83c1020a00643148a09174203842c8853d01122db48ebc06b1d32474e25a8e8e8c53007c00883b5078204141dd837d06f602440478261226a29dc31491af8b1a46bc4f691ad0f9e0f9a8d7c0e1235d18a61c0837d06f613a42708091011e023459083e70faa180c306862903a546be1e0837d06f602440478019002216442c6808914fe2d9458c884907ce1f545bc513587820eec00c8011168227c42c880e101122ce453fc06b0d463a6253bc77506760f041cc841b07d60de448d8891121e0d3c1a680e10462278229bc4c70122023c2aa8a7f0f2a474c5398a7714c646bc4248777150e1ee43e4837b06fa0e641e083b5106e20d41f389dd14b6177438286fd14be079c19d8a5714f6106c3c882630a6e29bc2c385ff14d628640708109026a44be1bc912f116d14de3c8855502160de4491888d12ce446c29b8a6b092e16745334a77a3a629cc3ca8091011e008400c855507761ee43a187490ec21de43bb877b0efa29dc5418a6b14b6210419d8a87086a20dc41a83e70bba1c1437e8a5f14f609dc3e287910c820e5c083853f14de13f489a911aa3a7006400885a70b4602248e951d584e61c0434951d3811a022c8e451d1917626cc49f51cf811a022c31480c0a39b1ddc3dc51cb9d2e20da8e4c20f0181)) (q (ReplayFast.packedGroup 6 0xdf41dd8aef1efa212458887c90ebe20d437e864e93eb1e4c3ca87430eee3df45868841162210d441a88370de61bf42ee8b052236098434e90fb12ca263e4d1898e93c30ddc5808af7091e2bca224c37715ee14b42708023003200442d385a3011212a44f48af300d62b245828449091e2c02224c7950ef2389c1bf87b886ef1e543be83b50f7107761b7852d0f2a14dc26384e10046008400f801900220d1c0ee87b90e8a1de43bd82570892169c2d18105011212a44fc89e1140a0ddc5b449e1846a123c4fa80e11f023a3434e828716da3e0c7ba866f8e2a1a32224c021068e0044263879503ba1ee43bc82570ef61ddc3b087490e8614dc1ce833b06de1e4c048808f089219bc4f08b91170a210411a8b95086a0f9c41a8b1d0de61bf41f98b89069a098434e91c112312786263853706de1e540ee87b90ec21de43bb877b00420d1c00882570cde112427485db0e8614b400f89e1179621045e78435106e3a5c0828a05155638aa4f0c4e90bb614b43ca848f13c216a45ba884116f210d48e549e1846a0d1c00f8011020a38ac7068435106a412c34e86fd141119be27485db00220d1c00f8b81175e08d42478b650b5204147158a00889300441ce834706761e4c00f85550cde27845c08baf177608d41fc834d1222221c45c848f16ca16a408291ad021603847c08135026e112452149e18cde0e742aa884f235e2f2c11a89e1235a16a42478b7493c30cec08580e103ce0d4474281348cdf13a42ed8011068e007c59e8b49046a123c59c85a9020a38ac8d641dd8a6e0e741a3836f0f2614b43ca84c709d21384047808d003e00442aa837b06fa0e041dd87af078219bc2d1859d020a27840ee8b3d168a27c43ba80e1021628cc58a8b7d16b22e743e488370bba181488d81d312be077c44888b702692e7659e877509d2024404785db1f523da47c383c98792290a5bec7930a5a13a427088130bbe109c3018a431f5528ce048808f07ce1f3c3ea8b5510822d620eec52d0046007c274850b00220d1c082838106fa0dec3c98a3302162df45c084fd0eea03845ce875303ba2c943e791b51776210c5df41dd8eea0e7419d8793011e023420d83eb14860d3c7948f6b121e22444af911b0bba06fc0ee8a3a973b0e7419d8091011e0f9c3af8b250c7e106c1f58a43069e3e247b5890f0796269644889a50e7d2df6085838106fe0df41bd839d0f2614b4048808f03ce21245ce8e9507ce3a645be8b949d33079c08587930eea038409a91e3116e20dc44885dd12be446a74ac10b0f261d4c74a869109fa038424a81350a6a3a268c688b6973b2124011801f09d2142c1ce8b9d0ea63a543ba80e11d1246d48ed4e95a35e1f245ca4e89909e079c1ce833b0eea038409a91e3116e1f244488bd71662246c1308e98973b138442484e9073a024404783e71d12181441b8b9c9d13023c0468a7f83ea074a519c023003e13a428584eb09c2023c0468021235a28048ef8a7e93c30dbc2968023003e13a4337859d0a16168c1e087af07760e041be837b0a6e0e743ca84c709d61384047808d004200642aa89e1095e3a5451991ad140229fe4248a150f921d7c41b864f0c0a1bbc0e9880703362022519c37d06f60e7419d87930122023c0858e89170229fc51991af109204e45ca88b70f9222441f3891b163a3a6620d83789d2b2cf44f88e8989fa1dd4070810b026e22e44438b9992b2144a4f0c66f0b3a168c1e087af07760e041bf837d06f614dc1ce834706760dbc3ca84c70122023c01080110aaa28fc12b89e109961a443a983e717322cf44f88b490eea03840858235026e0d44742cad111712e6600f8011068e04141ce852d09d21384047808d23be042c58c860303ba2e644248b9d972a1dd407091e2973313a429684e10c062e045d78bbf1476038411a85e51efd28fe010801123b12786296801f00220d1c082838106fa008412b89e123be28fc5bec6fd06fe0df441a87530d1d28fe27484e1011e023430181dd16fa21245c08a3f14752df65ca8a4f147f038474249e1803e00441a38105167a27c45a480e1046a3a32337c3c107760dfc1be837b068e0dbc3c9852d0f2a14dc26384e10046008400c80110aaa02242548b7d0b322784085866f00d62b2451f8b4d1c4e095c5ce8b48947f01ac2708019004612a41c0837f06fa13a4047808d1732180c0ee8a3f1c4e2ecc4248bda9c4f190c3484a3f868e00840088257147e1aa45e78849175d28fe047808d1d123a747658ea9037e08d451f4b9d846a44d25ccc37f06fa0dec1ce833b0122023c58c8bb303ce213c09c8bd7116e1f2444883e7106a246c595870508362b6c12f837896331bf43494ac98d46125c75b466f873a0cec048808f16722d94427884903ce2dd45bc87c907ce20d458c86fd0e0a106c1f58b6d1592098418a83790cde115a4f0c52d09c2006401184a90122023c4f891ad140227d44248a150f920f9c41a89ed0dfa1c1450489e50d46125c82e82b313c12df61b7852d003200441e08089011a022c8e485ac95a3270c4884acd8faa20da519c38106fa023c04681df03c2074c5194a7f84c2097c5c491d51599290e1ce833b050209ec517d13106a118a6448891b06f10dbe3ca8537098e1384011801f003200445ce87b907820ed41b785990b1a168c0828b7d15f627f42548b610112) (q (ReplayFast.packedGroup 6 0x131c29b820f03be28341a585af0b660834224cba302162edc2708023003215545a8916d1cfe213c37e870517be2f4c2578adf0f921e0413083150892201c8e286ef0d3a2f1a1a5c1dd0a6e0a241078a0d176e077c584808f0116007c00889f5148e04244fc820d16a2213c20f8bdf0f920d2c0d6880b0a3e04121a5c39d067615541f48ab104620c5c22b893d127e221c444891111760d2c09c80e100d62e342c28b7093f308348b649f583ee45b4179c44113f10a260ee808f011629fc14481a7035a10542078bdf16a2213c1078bb6851329fc0ee82f316e20a2419f8537098e13a40108011155618bc0cd85db0f060d8c1b383af22da1f244fa880895572e34047808d011615540d2866f07d21054204840f0b4a162c3108ab117be2cb45a88a0d17460c5c19e87c50746106c421879302162f8c5558a4703c2115c49d893f1122222448d892712be22ec1bc83d1223604e413d81bf1e652aae047808d0882076253fc1dd05e62dc41448b8d0a6e0234045855501ba03e450683a914fe06840ca8aab0b16175c5d18bdf09fa042c3b6851312b22db644388b9026e2c7603380c0955713a4048808f004200445db85db0f0645fc5968aab16a245b40f387c910121bbc5588bc704aa0fb41198fe095572edc27484e10122023c1d7847d086a10cc5f18609148e178c0f190051f620f1c7f84a7f8a6e077407c8a0d05e62dc41448b8d14fe064c107820d15552b263c1880a95572edc5a8916d109e2f7c3c187c9101529fe1d4808f011615540d583e9082a10242078ab117be2cb45a883171086106c4278be3176e162c31c8ba30bba17dc3c9810b148e446c0f0896908ae290e447894286df0cdc06242f383ba0a2429b84c709620dbc5068a4323560544179866e94ef0cdc21a84808cdf13a4047808b034e069420a85da85e70774263853705120dbc5068a43028a12c400c815123560ecc01184e10122023c046808b0b1e12a48cc8a7717be19bc0d381a5081e18842048b5103aa2ac45968843148e2f8c1798adf05663cf47f981b31f7519be35186a917a62f1c3cc86430f0e19bc3324a77867e1e0c20a836294870774263853705120dbc8df8a0c93c31a8c5e986ef0c8619921b7c01109620064091806b011216d44f08ec9024612c42da89e100d62e342478bc70f0e15543518bd30c8619943778ab117be0dbc1d4808f0116069c0d681df03f208441f48a4716a2107c084831708ae28168e8813893d326cc45d49e1811a022c31780c086df0234045855501ba03041d481df03f2084409d8a4716a222fc20f831707f6115c446894085130cfc0ee8537098e1384048808f0046006400885550f120dbc2cd85970b0628345b884a901122e8c085806b0f262b245e9828913d228144f08b2d146710bc1ef4a0581163a0a4f4c06b0f12022c2aa8403165a3a0c4f0c7990d522f1c8ea8e2715be0e2c4f0428983ba131c29b836f0b062e8c2cb8b7109c2006401184a90022166c0448a0d00d62b245e987990f26042c3c480210aaa2d444f48be3108610845ef91d50ba62b7c12f83150512201c3778ab1178e0954119913485131e641d487530f9e1a44596837f067a0de448d8891116e239409b828901ba08ac1b249e983ba131c29b85831746165c5b884e10032008c25480110b360224506806b15922f4c3cc89e90dfa20d43a9868c93d31e641c58b1886df1e2419f81dd0a6e15545db836f17461e6c2c2858909fe2dc4506806b13d22d448b6884f03ce2f7c3e4875f140a10fc2208adf148e097c18a8109238a1a8c3548bd30c862f1a502c06b0f3627e441a8a470dfa1c140848bd315be09843518315238927a629b81dd06de2e8c2c48a0d075216145b8806b0f362edc3c4833f098e15541d789e917be21045f1843511da1f5459689f9148e04240f18139116e224448d8a0510721bf43828bd315be1e444f04a058faa2cb44fc8a47084a0cf43a9879b0a7a14fc416868d072e2f4c12e8a7693f3023c046811d233d27a61d78789067e008400889f886df07745db833f09d21384048808f0a5a0dbc1c7874b0f2e0f9c3018be322da2cb442085df17be39247188411078e39521b7c1dd176e1e2419f8537098e0084008836f075e27a45f1884117be27e6208836106c6147440689f58dde09524f0c33d07520ebc19f825f08460de448d891d1122221c45b892913c211f41b181df01ba04d24f4c435081e0ebc19b847a93c3108c1f4841117be468c558436f8a5a2edc3c4833f09c20244011801916a245b473f884f0dfa1c145ef8bd3095e2b7c3e4836f13c2283407f859f06c62dc420584970d462ac459682b320b927863828adf083a0c5437e8bd304c21f2429684e10046006425783a30f262edc04785550246042c0f385b3089204e445b889111fe246c88b8379067a2cb2224c06709a90dbe29684e909c2023c046837d070220dc53f860483bb14dc26384e100460064008879506de14b40ee8377089216742d0877b0b3212a457989e901121ee457e806b06fe0eec5648aef160a212434986fd16211126263837703ba0dbc29687950a6e13a4270808f011a112457e89e10ef21ee41be838107762bbc7be884916221bbc3e48807101220dc0cd91b293c30ddc57e8af70a5a008c00f84e90a161e5427580210aaa2c044f085a913d2042c4fa87b906f6) (ReplayFast.packedGroup 6 0x3a0e3c1841510152d9649f89b1936626c251fc3f7098d18fe0ec834b0f920244047855510a2298c31f8aef1402131c1f483f122fe2c52500c7970d2e1a843538b4d1692278637e86430d1e0e2c41a463f87561f243cb878d09d213842aa833f0f06201c37791bd16921a9c3b287a7135e221c4c386570c7e19043af8b4d0dfa20d44198537888214e430241dd84f607642aa8a01147e0774425840f170a2db457184350f2e27841d58a0107d214dc19d87690462131c1a686a1080a243c5eb8b3111221bf41598423124e20d43e083ce83bb076451f8b8513c2155413d8a0107d21e742078537098e1a9c5b28baf0b5e1e140ee4b658f2e1a5c35586a10d4e2d945d98baf0dfa190c250868c970b2e145df883f17752e16425884517cd2db6048808d065a383259ec02100321bf43828276947f09ec2098a01841a0a26047808b035509ee0ec879d09d2007c00882890bb616bc13d81a1032a04143c18a3f140228ee19b847e940300840088e2b1402214453189f116b21f24179880914561bbc0f18255237a2db2500ce2b004200445398a01168a2efc3e482f3101228ec37781e104aa2ebc1198b6c947f28fc1d7847d086a2a9c4fcc845157109ee0ec828909d2176c047808b04f619bc0d2820d147d19be2098a3e84f707643ce82890b5e13a42ed808f01160084008855504f6069433783e9082620141288e2b13f221445778b3d14c627c45ac823101c20bcc7b681e3145527e6010801104a215544fc427b84f60834715427b811e13a42ed8091033645fc0ef878d170a29cc5c08a01177e2c941d5876705e60cf451d8109084a08345a2831707da115c49d893f1122222448d88bb13620de409c827b0f4d395609c8e4995ae26da5c2c851170a1f241068b58970b023c048917f0042004472487ff041a1bbc12a8b8506cf0cfc1b34e49811e02448bf88090f061dfc1068b849c630fc42634b85804200441288b3d14c627c458a8aef237a03841f88f76851307642aa851d0a360a240cd8b849c5721144238b4493f327e45394e0d8e0a0c1a5c2cb851c1a2e345198e2b1096211471885d9150538c62ec8e3103b928ce048808f068228ca718c091011e2c345f383f1086a458c5984e2b94e62c9457e83f10bb20772706c5d906952e165c28aa697bf0a443d38b9d91d6268c4da4b8590962e125c6c33f075e0d8a5c2c5d915690a26047808b051206925bec851152d2dc6377880896db022c76a42898bb20a2251fca9710a22a9a4fccafd098e1a5c3538161175d27d61598ff485130fa41a5828913c2103c0ee49e194e6212c54141dd8a6e0774263453795fa212c58644c787561e3419d8769046211263d3834d07932b444d7434b86962eec4268b448697212c4288b5485132a9c4258ab483bb1a5c35086a703ba212c5d78a3f176507765e58a3f17ad0766047808b0a6e07741448b0906760e741a581d9079211245db84c70a3a17640d28bdf07d21dbc4278b51080a2ac459682310f8a0d344898889138a1f9a263cbb7141a2c24274808f0116008400f8011171a04142ed80e1034a104c5a88ab104a2079c1188f6c88932834584833b011e0234045801f0022155431085d70baa07545ef8b8d020a291c3b780e1034a04241f4834f16da24421e4c53703ba0a24584834b03b2023c046808b079206940a580c087930d2c22481dd05122c245ef876f0a6e07641ce833b098e13a4010801107d22ac41288231069a243c448895f13c22edc2ed8841109e146c2c4859f17c62d445b8843507923a5c7f2861520992786047808d0aaa18842cd85a50b1e07545c68b711746291c3c984fd021a14d425a9040889314dc0ee828916120d2c0ec839d0676023c04685d70bb22edc5c6877508920fa4209840d16a245b45968ab1083608c418b834d1222221c49e845703ca291c08885938882074a224c1dd011e14dc1448b090696076404581a50296023406041d9840e18bc5db8a0d03b203845c685d9089107663178bb703b211265ef884f041a2d420ecca0d033618bc0ef839d0676024404785550bb245fc5c685af165a1dd44fa8a47021204d445c888712220d3c1f88ab083ab07541c681d887931a8c3548bd3147e2f1a1a5c08f01160d2c0d38593069607741448b090a6e131c01080110a3e0f245b891ab13f203ec2248a0d0ee62ac4128806b178e08c44f08ea893f32c245ef876f089303741ce833b011e02340458555035603ec1f48a0d069e01ac4888887117204dc083810b02122e8c523858303a60bcc219916c879303742c9834b0a6e07741448b09073a0cec2638091011e022c01080110aaa167c2c28a0d174606ac3c9810b07d21124209840517be2ac41288b2d0ede08c41a78911110e22e409b904b20520f247da44498b3e28342cb8bb70b0a2d440f384488b270d2c29b81dd051227e4584839d16122e343ba833b011e022c00f80110aaa069c0d580dd020a0fa42c9834f174629fe48b84fd111a256c28949f983ba2dc42458b8c86970774263820f176e0d2c4fc85890b262e345b88a7f15562f7c427820916a12aae3bf86ef0cca1d4c4034a7f891e2f1a4fcc34b02a207742638537041e2edc270802300322e8c1098b5122da39fc4278bdf0dfa1c143e48bd3095e2b7c18a89f909aa16aa4fcc59f0f022dc440384970d461c5483d434b83ba)))) (q (q (ReplayFast.packedGroup 6 0x3e40a5834f0ece1da457b434f869e1e344468a6b14ce29bc50c84fd021a2e644438961135e14d425a87a6911b0d3c2708019004612a43c6808d011622345118af715e62bec08686ab09fa1e9c4d6889112be446c29a85e5096e125c2478b11160a2c04321870d157a097c5ef830f017d223645f833b0f1a24641a88911122e221c44689af12b61e9c28986ab09fa2d8248cc78d04622a8c27e851312b2221c4d787a70d562a6a45fc33b0f1a2d7435587a7135e221c488835104622a7a45dc20b011e022c31081a70296473a447c88f12310d3e1d583a114b50b7e19d834e85131e5c3e4883284f7270c4ac41dd877229da0d6c1d9035a077413d8289117622fc423883f16aa2a0c047808d011600840088211034e246c31085d5161a07545c88ab504a20384525823105be3d940d98f24917f0a241d6878d011e022c2aa8a8717ce21343b18b5913ba165c2c18b79175601ac355810b0f4e26dc44688bf0272077c2ea81a693bb2e544ee80e112362c424eeca87011e02340458021002208440d3891b0c422c440ea82511572293c11882df1e4a06ec7bf491b811e022c108840f034922ee0ec81dd04f606b445d8a8717ce21345ac873d1235276672481369237023c045801f002215540828b110baa08442cb81ab16f20fa435588ed898e2ae245dc1d904f606b4047808b003e00442aa8847107e2d54541873d161a04142ea82110b2e06ac5ba83e90d56131c55a473d8422103c51d4289942220fc50a427b84f606b410c85d705111c9619f8411075e1e0c1b1436f8f321acc713427b835a083c0ee81ad03b21e342aa85d704f6037439285970b060dbc42383a7150e28545bc8bab0d5601ac0858137116e22fc448888d12be26dc3d387350eca14d45e7849715561acc5ed436f96b227c41b78a628e4b023c045801f0022041420a81aa86df0eb43c6808f011a15542cb858316722d04355806b021604dc45b88bf112222344af89b70f4e1cd429985dd0bca0754515427b8bae0dba0eec1d9035a077413d436f811e022c0d34339898e2a5a144c41305110b8e20a8aee83bb083c3e481dd0ec21d943b485d71016201c3778415160107762eb81dc85bf023c0468f231ee606fc7b141dd86722cf43e487970f1a0244046808b0aaa0dbc20c843b087e27b441985dd0be21c944ee8a6314be295c50c83ad03ba0cf40f088ed119a246c0e0837905be0b8c7fb47258f921e5c1b789ed106617c421f843b08320ce459e878d0aaa0eac39e87250f4e26b4448891b117627644f289fd04be04341bc48bb8f921e5c41985f1167a077445d49ed906218e245dc3ab087e106459e878d011a022c2aa87250f4e26b44db8891111a246c45f837904be2b1450f81e111751c961c58797011a022c34b86ab0d421a9c39286ef16d22f0c06084cb16311cf6048808d06760cf458a89ed1582289c575831503c21e0c71a8e331c42201c17087151c790dbe19c8b3d0f921e5c3c685550c7e20d441b86f30dfa1c142ee85f106de0eb40ee8a370e7a0cec19e8ba7162a2b045138783062a078440387151c6928de046808b14c6297c52b8a1914f60cf420d81e104c60de448d88ed912222dc45dcb1d02710ce659e87c90f2e1e34046808b0aaa10d44318b6d0c7e20d42ee86210be21bcc37e836f075a077445d833914a6297c52b8a7b05660cf4211826306f2247c444890305ce0c3c06243398f2e218c2f8855516da10d431f85dd106a1bf41b781dd075a1bcc39e8339067623b41d78ba68e7b1e342aa873d15b62cac5d0825f08460de448d8923112222344d689670f4e446c3558b890b2e456239ec78d0d4209843d389ad1122246c4af898b06f219ec39e85331642109451b4ba78f1a2af45828aeb04be108c350833d16630de43d3891b1413272c4d648bb8ec21d943b4880b100e10443778b0086df1e344ee89d913ca28244f689fd0756097c21186a1067a04341bc891b1246224444689ad12ce1e9c39a853284f70dbc0d681d9011a022c2aa8e95174e2a0c5088b55062e3adc7548e9d075609ec3cb878d0272471445b88bb0d2e1a84353889111122f5c5e5891b127e1bf4598915f15c53ade0ef81e1167a292a74ec091011a0974130825f17ae2b8c706c6fd087e0c325d3c1ad03b202440468555109a1d8c5318ba71d6e3a7418783111c1a2b1275bc08d01163aa603391c89d3b0eac3c687a7136a222c475879717be0a4c12e8261237a2d3435986fd22b92e9e53187970d2e280435586a10ea62ce45a686fd0d1e1a341c584cb174d2f7e1d5878d17bd3a664d188ea9663023c20e825f08ae0de41f48339067a44545984e95952e213455a4ba7a39e20e21b7c1ad04320234045836e967b023c04685f703a923b63cb801f003220d441b88ed167a17dc8c4463f8122023c1a087d507cd07760858109146d06b60ee8aa703ba07644228ab903b2212c0ee81ad156909ee0858109174e0bcc52541ad8f92077413d81d90f3a06b42d787810cde202a0d6c63f086a1e5c3e4883503ba09ec0ec808d011600640088e95035a1e042c2880701123a5e38a80c29d2b10d43cb833f075e23b20d6c08f0116007c00881050cde06b231fc1d910a22a5c0eec1d903ba38ac31f8e8d96b221445df463f83b207741a5827b0aaa1f2431f8a73168a3a3434b86a715562eba746ca3f15fa) (ReplayFast.packedGroup 6 0x2fc171830d03ba0d3c31f888b05e60e2c220841508920cf41f4866f03b21bbc19a872688931e5c27484e10dfa2c64144853d0c090bce0d681dd069e1f243cb82e3017e155441a86fd05e610540ee834f0c7e222c19e87c907d2066c337853703b10bce4038021004613a427581ad061a07741a787c90f2e20d437e883709c20bcc3028539110e1f243cb833f0f0611243af86ef0c9d221e0d681dd069e1bf431f888b067a0b8c18680bf07d2155433781d90dde1cba404c3bd0102055a403c335035911263e48797067e1e0c3af864f049605820ecc44910a22d2457781d91699112657e8baf176607663b482370d320762179c1ad03ba0d3c3e48797106a023c04682f303a60e041c881110b5e1e0422487150bb2201a224c1ad061a02fc0108011054e1cbc377841504b10b8e0d681dd017e0fa4048808f011a15545db8449069e2d443e482e315be202431f888b1112291c22081d3022228340f38887156122260d681dd176e11245a881e510120234048834f05c62b7c4448ab0912314543af488981220c4c15983351fd1202605f84151011221e1598b51062610741a7879705e6110473f8ba3106e1bcc37e87930bba2f4c13182e711fe24044818891110e222449d892912c6115c88e836d0e7614ca404c1ad03ba11240468091069e0b8c56f80bf16122d441cd81df083a0d3c3e483e903361034558888b0626115c49d893d1122221c4938911223a1cc48818bc70a6f1dfc37788068893104c05f430d817e104c1868781035a077436885b508921c648cc4449835a1b440ee830d0f020d3c3a085b5077a1e0c05f88030e861b1c047808b0042004441a838b0892069c12c814b066a0a92224c6d1040e16d20ecc1d906c31e341d08448861b008c2758021035a1b1c35f864f03ba0d841c183b7061a0d3a1b0c1ad0da207741b0838f0f2e1e6c1a785b30666084c2404361835a077405f836108260d3a1b0c02309d600840d686c70d7e193c186c3610f9220d418691c286c306b43e486d103ba1c6438888070bb246642da430d8f9213a427082890a6e20d2171c43f0e0a099c18640bf835a0b8c05f81478d9e0dda05fc1ad05c60cfc1d8878306c20d8c0a387c911d6202c404851d0b6a16bc0ca80bf0da20a6438a88ed051102fe046808b010a02fa445cb2d162a2144592414785c606b419f83b10f060d8c27484e1069e0ccc23f847b028e0e341c784330c1204040ca888b0eaa202a445c3330b6a16bc3688553099645da171c1ad05c607763ca83bf0eee0772171c08f012245fc0d680210022222c3e4888d05c60ca445d82591236257c4288b2515fa2ebc55388bf15a5257e008802104b2024458a8aef158a2d2454b82b3046e0fc4812491b8022008412c8091165a2c2456f8b51178e2ac445fc2b307d608dc81248bb8efe2dc2171c1ad05c622ec0108011117e0e2c1be82ad054a1b1c12c48bf91161f243cb8837035a0b8c45d88bf040e16d42d786d111db14f426a48bf811a022c05f48bb811e022c00f8011117606940a581049177054404285b4911b0edc21a833308f5222e17181ad004200441a783b7066611fc23d838b041216d436882a70e5e1bbc12c434f911a45b2171c08f01161e042ec880b101a06ac3a587c905c60d3c106888c85c70b8c0d6434f811e02448bf84e909c200840088bb7165a2c245f1916d03ee291c30486ef0bc62f1c5588259046e0fc481a42e3877e077636787b883b32bf44288aee835b15540ec878d035a077445d888b10a20d3c45f8a6307560b8c4758aef0ed21e9c4d7888712221da4428808f012245fc58a833d14c60eac04581a501ba2df4118835091d70cfc3c18339876603e41b142e383ba076445f888b10a2298c1a782e307d2155419c48bf869e076444588bb03ba06b42aa891b11d6211454388bf16220fa447649598f1a1d9c88d87a7123328244af434f83b2222c4288845117607741a781ad0d2e246448d8a870d421a9c5ed8bcf0c861dfc377866492370ee421a841308f922fe048808f22fe22fa48cc88d14c61f2450048bf908a02440108011077211f421a8431150e2c4459a89f915ce0fc411882b304a24092445c1dd069e076401080110aaa29cc4458919117e1a5c35086a717662ebc321877f0dde09443334919835a077444588eb81f21c9245fca7315fa22fc5198b251c622a9a45fc3e9098e2a9a445c1d9069e29cc1d581dd035a1e342aa888d168a1e5c3e488bf123625644c587a7136a222c475828b12322bf451f8aa6923308ac1d980f91231262e1d5878d0e661d843b287670ed22ebc5c08afd0dde16242cf833f076603fc48c880704561454145875f11ca190c4488bb322c2262c33e4959862e2a9a48dc7970d2e1a843538bb313c22eba48cc78306c922fe048808d04ba098412f8bb31c1a2b4a45dc207035922367158e8c83bb0d3c0d681d90696084c0d681d9069e0d2c0ee8b84869f06b40ec808f011615542cd85a504160d3c0d385d7111a246c45d88bf0d5646fc0339199065e0c3c48c8bdf04be2b144268ae292331d8c3b38b90917f2dd44268b38911b023c045888d034922ee541884d14c522362aa9199111a0fa419b8e95082e22ec423884d17ce18fe21d863e9177298c59c86ab098d2236586884d066e2bba1a7c08f0416023445d81d50b1e16942cd855501ba)) (q (ReplayFast.packedGroup 6 0x19ea299c7930a65268e3c9911a8f4b1e343d247a98f1a1ea23d1c78d0f451e9e3c687a68a6b1e4c29a481f8f1e207a40dc78f103520863c78820903b1e3c40e434d86760d321a8c33b06a1260e20d90fc879b108c1e6494586822c0249cc091164124c64a2893091df251447748c1928a230248ec9b3123923ee49c88fa916b24e445a48a9927222a243ec9bd10f923764de88dc92cf260c4b3495b9306256a4c4c9a3131123f64d188fc932f270c4d34987938627024b7c9c3130d24a64e18928919b272c466487f935621fa4a8c9ab12a121ee4dd887a924726ec4cb4921937625ba39fc9a90e7d0de64918378923f24841bc491d923e0de2440c91d06f10036440800c90fb21f400648839106003243fc87f001921ee43d800c946721cc5194a1f8f2a287a3dfc8730f7d1b4e3ca86d2900f1e6440346bf8f321afa52fc50714bd39263cb918a85c70efc1714e3d8f324752713c7991c4d2236430888c90c71e5c4314ca38756328a71ac79522c938ce3ca915a9c631e548b94e2b8f32457a157c799055d05f6047817c858f024416342c181220b02257c485095d129e24284a69c43023488940a9811a02a2419c7971065303e1d38c0e87cf0d041f343e586820f9241dc797107520d63cb883487c30d041f042c581220b12164c09105910b0e04882c28a17121c28547bd8f2a1ef23dcc7950f711ede3ca87b690731e5c41c40db868a036a3ddc7950f750d8e19f83628d231e643484e0d8f32442a34ac7990d291a363cc868c9bf71dcc8814c4f8f324422347c7990d1d1a4e3cc8692895b121425644a9890a12a2327c4890c9d08a61a18228988b13c48964be78f36441a586c79b2201152e3cd854a8aa71e6c2a9454d8f3615322a8c79b0aa12a7e0488b0c8ea31d4454f41dd90ca077205fc83d017d06b641e81ac97c716248be4bdb8d9645a24cec78d1bf525d64ce897497af13c42764bc38b762f0a4cfc03d044200aa4bbc977133d2f4e40a86f894ef13dc2db862514ed2f3e02b8059072d2af60488abc8d5b19dc3564bcb805a04b4037489d927222725c8c04d17212f1e14f825484b70de439f91331239094e12d801504a52f0e2dc875e976f00240364bb385460e5a5d7c10503512eae47c88ca924b0de44a28924918b26f44624ba7804a04125d1c3b708f12c363728b0c974300f414f825a97330a1c03a4b95890e13b25c8c12f097601ba5c4c34122292e165a38b5b108a2d4a5c0c7d3106d2df66718cd3108a339a5bac2f9072d2dc61dc8b2d02ad0f8e1a0843907c52db61c081d696d304bc0374b6194aa2a6418a8a8c96bb1d4c37086910e1d153e3cd84ff0b0a153a5acc34107c52d563cd854e96a323640f448c3918603944dd88aa969b113418f4b49811608841634b41850e44fa4d3c9a70e7d2cf600d82549673006c1284b1585fa1b8c58a48d19306234259ac0e5115b225403bc9bd115901d603b800100e92cb61c68478912f0c8c44b89ab121522be4d588ae965726c44be49639366258a592c22104ad2c8624486e509d92c760f488c31376234a36fc4ed0dc21b7c3af4b19889a07ba58ac2c9003602a2588c0cd01c52c3611382c8961320c43044b058f021d7a580c7cf07c12bee2768af789121d7a579c6e309d910061e3840095df0ee423c48f1880223c44dd893295d705241cb4ae780822b8e1108250926f267449b48d9933a236256fc8f11376241a56dc5b70c112b4e2db86230c112b3617e8ac18dc6461255ec6e305912ae63cd87970c192ac63cd87970c052a8e62284a1189d2a7e1c3875b0d1d2a1e14e80889193103c08247f9933a23223f7c7ef0ff21d7a23bc22104a911a62348477072d2a0e1a28343005529ee3828878921b25dc4864a7783921812537d0d90c224342270c48522320e5c25584ad04ca1384277802b0a0e1532535c6dd09d9182e13090fa8c0f182c26e860694cf137c27386048df71c0c37d84ec94bf04642a64a5b8f2e10ec56648378f2e20da527c3bf05590ce619f833887bf0d041ef4a4b8f861f82523d1a7148e2d5441f8b58948f211c4268be693bb0264037889f913e26ec449434b93ba0d2c8ce8bb687bf10e41ef4a378f2a168c3694a338b521efa515c071144f26ac44b47bf8f2a0eec36687be94131e543df49c994122722511c7952275287e1e0913a943308c48114a158ef62846367898a941b14740d24a01886a218424049fd81f6056a4fcc2310566408a1e8c33d07a127c61c0837d03a5250e4a1894513db271c3f049e5939627224f0c1b31e8127761a58b5093171e541df87b892bf06fc0b34947871a1202493c21108fd246e106847e922726f44a346d38da645ba488c39103a5240e4a889ab114523fe04c88ed800e059a475c9b3122522fe07082de9177272c493488983be031235fc6bf100d02fe05f820f1111222e19a80c4911306b4443c3352325201e135869085e710c41794727871a055a337c6590ebd14de08684fd0a6911261e482de861b1e541df91cc85e7099c192830285c71e5436587b883b31e548e640bf835a0c340ec83330e5a02fc0ec8411035a0ccc1db830d09d613a427080230042004417187f310021bbc12c82a7070e0e2c1c9826704d61204387864f106e1d7c29c82010c090b8e0ec81ad06660c3439741d983b206b405f8415066a221a0ecc555035a) (q (ReplayFast.packedGroup 6 0x425c45788d3114a25c426591fd0252450c04c809d0952426c0ea8051009e0b7416d852d124a42842f385eb13aa456430a881d0ba21f0c63b51fd80b612142658994a3f7002c15b4f779df63ddc0c69098a13b0e843d1502f85c244aa7bbcefb037a3ddc0558f469eef3e3c7e18ff3200606cc02980cd1eed3ac645088c502cd2d762db853d079613b432484ae83d7033401a81ea879714f4900868f095d07ae8b988ab224e059a0decefb21323e0c0f5902f00c242647588f8f1fe6400c06683cb16ba426c8fc88c7224e289c45788d3037a12c426189cb21392d7677d808b0b6e456484f45118b6e14f431084af0e12180a1e5cf8f019a3fcc8018eb1024e00d41e5909b23f2231c8938a27115e234c072848b037b3e3c01a8ff320063ac409380e50a2207ac77d8e511ca601bc03a8049009647fc0de827d23f90f2e8508f8f019a07ac817806109e6121484c8eb123f6225446a8999079612c45ae43cb83d640bc2798efb2132121404585b709da17747c780cd00c23fcc8018eb1024e00d47288e5300de01d40048049009647fc84e9201212e45cc45988ab11f2449c0b5909f02ce1b740d881b520ae02a41e580af05aa41d415b8283062e24740f886f9139e185c40f5201890a13244ca51ff9df60a1c8fec0af20e947ee2db8ff320063e3c093803500ee45cc07290970a1a14f431086030bb618142208e490ff6427a817d093213247ec817909aa3f73fcc8018eb1096e3e3c026803522ca22544628efb1f0647e606691bea05f3ac402684b71fe6400c7c7803522ca224c4a7849b0a5a2254462807721323bec8178f82a28b1f5421d8834a05f42642db81eb09ee3fcc8018f8f006a03348b990970c4218140d8816683d73ac40f5800f002e42647a3902f21263bec7c18f8f1fe6400c06681b323da39fc25884c11142425c462899512be426a817cff320063e3c77d84b723da3e0a0f5d09923f247ec8498eb11e8e3bec0f58f83831a3f0a35ac2e1045f451479141eb8986427426090970962011c7f990031f1e049c01a80cd036639fc45088a3114a01dc462887d144e236407280e312be086c03681eb0a1a0d1c84d8279045e183c2778f830a7a40bc2d586b504ad47e67588f471fe6400c7c791ed23f23f0a8fdceb11e8e3fcc8018f8f096e47b47e1909923f3063477d51f78d4e16028fac2e11ed547ce026802d097a3a747c39164a3e31bdc8f7c977114d47b6016804722ca224c8949188a3d706cc73f51e9a35202727b6c053036621f47b651e780da0d1c8f2c27904a1478e31085daa3c30d1c11c51df823a15425d9c297176547760aa8145072d2bee3f8912d15f5476e22a90a2a3b30ecc1b151d5891e2d2a8e7c1e301c90bfe17f8301072d473628c912ca3970f140b24b7585ea2dd28e4c55d03d547160e781d1072d470e2a1850aa383091c01541bd824e038c03a839d069a243c48a86291d3206f4145844703d146fe0db8166a37b18b42ed405f80ba017c1cb51b388761f541f04f779eee059a8d7c62911ca0a428d6c6b30e1d46ae891809c96d313045b45159890a45628d4c8d91149469e449912922ed45ce2879172a34700ec8d44129825207a41cd80e2a33f00f404482990189467609e8396a31701941cb5189836602628bec0cd01c945de0dd8098a2e704ac072516f8a72142a8b6c6d71ec7023c7b15169844e193a8b3c281227d4596093806ea2c3099c182515f85860b1c133915d886e0c2a4e5c4f11395456e16b809a81bf0874165823901be21fa8acc6d717ad453605b84d48d0b1a14256514389e213bc850909b05ba44d289dc77d076a1eea175c2eb058544d60df809ca26719dc24c512d8db61b643af511b8f1246da88cc78706cd445e113866aa22b094412a866306c5444e297849a9e470874791510b97861d7c36d84eca2130bf416451078de21fec39651059e4a227c0365103804a0952880c5bb0b7a2d6287ec6dd058543ee3f8875e8ddb1bb4276507b8b8a1d7a7ddc2d505ae3eea826c2fd230d2e563ff87f117862e543af504b8c9e19c424e5035837e0262814c8f911654096004849ca04710ec3ea883a8cdf197433750058c861a3a7fac2d722553fce77d819921313fc638f866a9fd30bbc8c34141829e05027f2c54902413f8611082c69f77461c82b4fb5886e2d627d8c1790b8a171c1638fab844e1d7a7c4c78110153e1e4a788929f0712c426084a70a7a425a7c0c50301b53dfe3ec83e282370e5c08b811b00553df689480989eef1fe445280989ee703340b34f6d914202627b5d14d013d3da63c285289ecb087415b46838d06129a7b1c4f522852a7e5ac8a9e9e7b016c0154f3385860b1410d83c510fe231c0b54f2995ae04e2792c047228d3c8e17082b69dab24a449e4ecb843e00aa75bc93113a93aa6066816a9d3b19dc24e4e95893a1bdc746c97712a539fe0238098984313c42544b5d932a130484b4b2189e601840544b158dc60b12584c29f01112c060df895f000e02624e5c6830955267e048805b090a267a4dec4f9137914ae381852a93871d2c5ae408789fe021a4e0c79b22090d863b4836092b3156c4ac49bd81222c524ddc09114d526ce27a8b088a6f1e4c29b460b8f22182a4cac4ef132926ae3c49166935315ec61049a78f2243ea33ec7910cf919fe3c8867e8cf31e4433c467b8f22) (ReplayFast.packedGroup 6 0x1e9497ec7e3130e26ba8d5d1ab1e4542863b190a0a5f71f1c40f4fd983763f6297cc3b10f0e092c1b252f78f8e178c40f47bd8efa1ef297ac43308f94bce1da83628f7b0ed43de52f1876a1df48db52ef843a08e280cc78902022e327aec43722c53cc680c8f31036e3d7280cc1bf03664062976c485090e4982975c18d03a94ba6139830aa5cf20ac0e586089207452402989031d3925e64548978a5cb09ac1534a87813a2a1c18f52e3807a0d4c14e8250969b0b445a652e1843a44f296fc53d0c05200e401875ea5bb0e5c5ba83d305814b6e5c48606a5b3018401552d7843a0aea96aca8706394b4e272870ea487121492152d1819a23140b552cf87220a92966c3b306bd052601e8148a59714f494052c987b60b02963c3c705754b160298e9ca5871b140b052c189ca00aa71ac5a71c694afe4248db8967b003c59e52bd8036120c2555167805e459a95dc03d08ed4ae637b88fb91f6268295bc05b09554ad6321868c80e701cc456c8ad01c544fe02684bd227e3e1c74e51e9836647a40f752b386b20942958c295043e0942957c0cf027a0412956c6dd252d4aae331865b0ebd4aa61d08350a54f0cf42128924a54b098433ec6410cf94a8e0dd8d06a5430f5c162529f8a5a16b294ec6630cb62f0a94dc6d721322e04276529984aa094c111835b0ebd4a5e11083d7058d1276026849ca52b115430b81f0a52708841605291a262483a947c6b31c553e3e2db86231f1d37862db89ba93470e7c6f0413b821a268a099c13b06da04ca40dc7c310354a361d087a48d0b0194342518b80c6462a945d2831d814a264dc87a6a50f020c1038158a50b0664788528381723c42940c5b709de180a93fc04d096e01ba93ec025002a04125d3c043174e096293dc28b24f32e743d352778442096293ac19f1e2149ce2bb86a50f4d49c627e8512a4df400c1a8526d816e3c42935c08504a5499693290ca97af12145eb425b8c82096a934c06109e612a2341c4f10d05499e228804ea4cb13047605263877211f2930c11516a9057e1c6837d02bd497e02691128e4f0ee4393847ca4bb0f241a8525b8366059292cc0cd12bd495e0df8e7ea4ab15d43b387a4943f169c50f52538bee3df622088389def0cdc062847f034618f2729cb551ca61532689c5550a9a26a2683c0471efa01c2635c1bf078e31aa60ecc1d1ded33f667e8d1d1a0e0fac6894cfd99fa342c1f98cfe99fb0fbc1fc8cfca42312dc8524fc79d7e13048644c2781fe309a77ecf4b037e3f1a089c4972169043e089810f005537e617b82fb072d2c0689391291601374e13f83490481374646f88c6985704640154c298f321e5c3874c278f120d9260ecefd05a23b8a60cc7c324221f8c4c389cc982f309c60b8c291832158460e4c298ad2158c6ec4c17984e374460b857b1ba5309e6158df9184e15dc6144df98afa15e46fc4c2b8abe15942b38c2aa4a3223c39f524f8bbe268a65dc31504be32ea926c4b51dfd492e029809ea13b1da484e5249911e271a923c04700e137d60668df09be70c7c543912a9be344d4612d12512bd26a661289a91be2158c2ae8df49be337cc2b78df8935315d44d485691be1491635b8e26a48701844ca524180a61272579c09115e548fe40a85e8a47b14bc91dc053093548e636e82c6a46f165c2685235809a126a919c127019a0394455912923d523a61d188e8a463132c0448595095148be130869d051d48b612882550d860dda915c7650f4148a625b8eb8a44f09cc347522580d61aac2be8bdea447099c36582a6a44313fc2c48b5491d30a44474845e8f9b04240f181388f971f2c3e684eca43f07ec05181daa43b10ac40e521b8d32269a90cc00f0036096290bc2d90571272e266805b139548563b487a6a42710bc5ac42118422103c23e52118f862072907c76d074a0fe445f520d90ae10fc3828e48a417210c904c42108b5481e3a187470be215341c68836a40b1bf441c5203883e116a8ffc55b1345459620a8338a28715b43d24de7821215d46f0c0e10269377e0b883e29987377c6628cc30d3233026efcde10d4e1a846ef4de19bce1a746f05109883e428642683a70f4a2d9422d509f8f6218cc2d7509b8f9220da84cc5b709ea13b284bc7cf058d424e3168f8ea0eb137c82bca670c06110441a50039d3224527f9c28b12df25bc32b4f778b6e3dda4b7c96f11cd3f0e016916482a7146c896414382a6050c1cb4f7d9efa224a7ddc21d10f93db60668f6c9f1f1fec2ed4f83843a08f27bbc4f70c093d1e18e809d150f44a4483414982922a1a77dc1bb01390b6e24282da9ca713bc2554e518dc63d8a63bc6e322111b7e5d5816a837b170437384ec809f426477d819f009e3bec05581bc809f3d1c0278efb0916427c84c86df213606347f9900303763bec0de8039017241d402784b11f1e00d40458fc3019a059c46387f9115e2294072913522ee048c16a82dd05ae3eec02280530112428482b909313961b5c161822522b20b1415385bb06fa2d6236fcefb1f0606f47c780351fe6400c06681b302ce231c3fc88af114a45cc04c909700a647f484942db89e21b7a094c2dd0139014614f8256809f3bec0de80ab1df642640c68ff320063d1c77d81bd213e02e483a90991eee424c02d8f8f006a022c7288e531f8603340d9816703d6231c89387f9118a))))) (q (q (q (ReplayFast.packedGroup 6 0x3348b990d5115622c40d1912712962264027816b09262e445e583c70ca242b40229069090a22b2039cec1006201cc86a4511859641a2039d0110c42067c7cf81270a22439c968904304fa01d444a889300ee253c0398fd3039a3ddc296853d246a42b2039d011033e3e7c09380cd00e60394026850d16ba42b2968c18d0346013c7e993c1280241a2288c19f1f3e02342888fc3112a4b44821827d00e650660c68fd280e7049c066807306924ef2968c19f1f3e2b340d19069009e06349688fd28a23011402685112159505e43b847ea82b04ac0f85413886a20e2a03c517280d504629c875ea81f1f5c1f2540d836e17a2a05c68b095d50261e39396a80f034c8b753ffa54e25a29a6d3ff09b12d762db84f300c21214046853d0c424d345ae92811eee176c1c8837f10aa055c09f48ad808208849fe8259005609e41a380cb115a01d2a02c2230c9d500e1e381688a231214288540185b24ed2968c3c725a14ffe29e84aea7fb010423b53fb85b20b3418f45118a2242629fcc4c9095526364cb898d0c1526168e98984a7ef13e43cb879905fa1b8c3874b09807a133c58453f5871a0e4418253f387f24caa06ac0d500554fc65ce828ea7df0cfc1a1825687930f2495453ed8cee4ec29f5c38b03ad4fa614e8295072d4f9e26791a2a7cb14bc9db4c9d862e0c4c64e53e3899e4d6a9f0c0830b5d033e01580cf16e904f609e80cf02414f7e0db8b18a76b0b349da53dd8bfe21e21aac03d053a0d529edc02504a107460e8830186022c829ecc43f086221e29ebce15096e39629cec4f327394f5652f802aa7a7395c25a8e6aa74b4e949d793cca45348449148eb2a7a3038c4578934a79f0b6437c53cda15a12dc76053cb801603a29e4d12723f14f1e18081d11c414f168ee85b4a787115430a81eea78316dc0cf862109ee0234020822103464f047bb8609267a14e45c480db1692139416080a100554f0611080a3230a0b043738ddea74b4e949d78f1127864f021aac35504a14f0e030920124c94f069dc90d51fa63b0486e90110062122c46193bf833e3e7a461c12723f2033446153bd8346013a9ddc2cd078e485c5d59396a773063486a53b7836e179a9dac44d078e0c7c9808906a76724a444053b185b21bda9d7c0ab1e214eb62198478a7574eac25a84c31d654eae85584b71d7d49369268f0ea74b3c4405593a521c14ea622a8322a74f248c48353a589863b029d1c45103dd4e860468055007a2a0a8e0c24f2381440e0099102a73f0cfc1a18258a71306bc9c481aaa73b1e643cd8061095d073e27f8522827f17dc2ff85ae80bb01740e7853f019e04fc090539b8f3212ba9ccc04d26e94e5e0db8168a72b1b7417782c4a72708847da507b8b8e41ea7dac2c71f6a0b0a9c8c4e70de14e3e29d875ea71b005c0148250a71713dc054538981a205f29c3c4df0de14e163c391b6a7071d0c3a9866aa7031e6c08e8396a6ff0ebc97a537d8dba0b1c50f9116a6f71dfc335533f86b2094a6e9c0331ba532ee1d18cba9f63139c7d853318ed64cc2502c1e1140946ae17091aa928721344a1523180b648c26f3c39f1bcd44263b19108a2e700d48b943cb89de0f2a288c4ef0a212da60188b68810f1e6c043532b87424cfa973c76b265549ce31592e6a49f1d94939521189824842914c4b3245148ce2ab924ea44700b49194211875e08421dfc3bf2445450e3b39142a43f10f490f4fe580c63f921b0c33b06c14d062199340a66b155c99a52af80764aba98ac3a126294ac601e92b0a60f108498352fb884e4bea952c69d25494aa63b492a8a42b0e8490a516f8b7e45ba305c69d0c1545a627b81d1087e02a280cc40f2031287e36e8fe090cf219c50f46e58dca45a2613c3b3184d45963c19164a44304549104a5f8f36297a171c77905c54de6892816ca6ef16f45eb5375896a3a729b9c43106154dc616a9186a6df24842f4536d8f0e19924cac48513294c2e01e930a837b02440de536b8996468a959c04325654da645788d6801b22c40065367824e038a9b2c8db22ae0aea9b1c8ab224e05aa8f1c5b723c54d8636e83d305894d7e01e829f04424d7632f8254a6b747740445359936224aa9abc4ef09d94d5646f88f48b97172c27646838a7a13243415353808e45da9a8c06124014d3e2768af7890e2bda8d3c047234e2da29a6c48509e616dc310853d09da299c30185db0a220744724534b824e45f29a4c77b0f6d4d1e004823c9eff17dc41b417b82f63dfa9a2c0712687224c894915aa3eb08748fa534183fa498a586c58f16193ade21387c7079e3adc40e533fa62a0f2484e4ecb890a0194765533d8a7e18122c4c1150b12056a99dc7c50fc14ce63b982dea66f1dac99353358bc204ea999c78901fe4762998c3fb0fc14cbe3b286a7265b0eac3d1532b87fa4ca611b834ca64f1f141fa87e0a4ab0eb492a52f7884e4bda4a0d0a7096a434a30fc9411302187a502c109074a281490153259176243a991c20d01894c860358290a63f1d8c3f1531d886e0c0a441c8e311054c6e12f828aa6331dbc16f4943874e1d8c1f787c51286116a98bc6cf22e14c563b4834ca6271e0c8db531190d20eec511530f81f20692986c57b251b1da4946530b853209527aec08f01223d72984c43f10714c1e42193058f86207a981c55b0bcd4c068ab82b8a5ff) (ReplayFast.packedGroup 6 0x540e25c8902aa0306cc4ee54ff836607aa92fc12724bd5116017827d00e1196632c94448c9f088c343864ea9fb02bc02254fb8442425a5a8cb5111492e662618b98a51f1c0494750bf8e0a10fc41a4efd9dfa42faa7cc39d29b553de21e830aa9eb10f49c054f3908236faa78c83f108a370278fc325076e507a771cf1f0caa3b8a96ad2d50135497e0dd89dc897712ec026925f1f0e2f2a385c70b04e61922a77c53b0b91199e2a985ae8c8b191433354ed808a030a9abc5c3011e12149ab54eb921a0c7a9bcd379013953a63138926a71701549c55301878e4c0449983fea9cf09bc3258690819f023411080cea9cb04242be92a72511538e43986c30f710afe15f8228a9c3169c89d54df84de00aa9f9c84d27e553760f09202a9b70d34801828ea9b30e7c0708350931b1e44320898c9f030b4467e464f8db2193a0b7c5870b3a12a208bc11702de03d47c054d7896a240aa6ac7c7079d17d618b84588bdb17d42f684ec8a0f064406341198a0e046406d54d38ef61eeaa68c435085e1f6a891c06109e612aa7b2d1231ec94d1613e9344a99f0e1c1bd94cd299e197c15654cf86860cfc0498258a68b011c9a254cd86860cfc0208250a5b302341a18345090a4b62a65c6d7213101461a1833f0cbe0142034c00900d1517e36e945ea99344f416c8adf95be0c7263bc343068231da5d0c65f1741531e2be8360a98b0e1c1c2834306820b0416386e30615530604594c0a9870874a4ec0332939530601c8f3c85e30d0c1a082f0a4730d0c1a092389e7b0d0c1a284851e7952fe2428343068a00ec79e54bd882a094aa22c65d22154f5603084f3090a0234a2292bd27a952ee004806ea9630cbc59051fb823a1532072d1fb01c91926324868ea95f1e1c3af539988822c8282bc53b20ad303640a8c0c9fd302bc76c86af815e1abca5742af855e4ad4241825495f70b3c7b246af815e1abc57d8f111fd23b9a57dc0af15f652ec9cbc1a11e152bee0578f0b009e00c425b804d2976023478881891c3e387476983c7272e3c3427b8afb1e1204bc0378893129e4e629cbcf11272e231c4a89399a73252c257dc5b70a3a501c8f187ff15f54b5e10e92d6a97702bc0598ed91d023b44a3e91f31e1d51f638f8f10a0af0364a3e453989be188429c9056a97314b42d954b781b245ba357c6af1dbd17a60db85e923f152d627b8de0a967073430646af815e1aba96bc0cd078e21fc47a92d6a58f0b3c96346afa95e3c4425b871f1e1e195433b82812732254c44286ae801b0034a5054b18e3e3c3aa57c0b31d0152b60178281227d52ae00582bca9530eac14554a78f060d9a812c6f71332266c4798951204a0adaa52d12d28d92eae5d58ea8a5734ae47b254a3952208d455654a180660d24071549f846a4caaa4ec349047d444e309852f036e4edc4b88973118a25448898166a937410425a9036a9332eac0b25497896a3962a4ad0e1096a42b2a49c2ef21f917a646289710bd1524601b8ede92db143c32a84928aff15fc45ac8b512d935066a08c990d42350aa47c5d10de152367458416a917147484954898222075a401c7cf1005515e33587870f0a49f2401c40d16b11fd63fa88028e9b1e543cc87410e9a515a8e3c74b238d521e1dc815aa90b1e1429194838eb219aa9b5c05b26d55206228861703dd51fe0238fc2a8fb145428552c98b6e512a176c2ed2591248e4918bd2a8f70e441bf815aa227001c8895479825a143c60a40698472001c03480e2a8ef016c2658089131616d284bd0971f69500e0d99402a8eb15d42b78d3aa8e7237411c52c7843a4b1aa38c1b71e5551be26684a8a8db2014378523f837e48faa35d13b0f761de412b5469867e0d0c128546785aa0272a19c33f28650bc61788abca8cb279440f54638222055aa30d0b1096e3b12a2fc34106860b22a2ec5c909d9516e72b84b71c2549ee1d5927aa8b342a425990c6a1df43bc25f84b5216543be87784b321753a9675284b31d41515e33686d4a8ab1e1c8ec52bb80b612b270cc2992575385e70c8e17072d514e8c58549095d51462ba87a693bb011c4ee51efa3de2f4a852d451097e12d48525451a19212cc855544f8ef61684334544da0f605f2a25c53d09de1812a24c14d0a3e16d2a23c5db1123146c448544580c212a29f2c61327c947262ab91c881df0a7c01e84cd133e03bc0445443878e4c02a20c14b161150fe143913ea15f42bc871543d8912088c0154e2185fa3882857c4b5215d50ee2a985aaa87316f40be53e784f24f9aa1bc14b0a3a16d2a1ac6e7058550ce1d78396a8631ed42d9542f810216d27e3cfc7097e130c75c542d878e485a022c045285702b478854298f361e5c30354278cee1aba9fcc4f327f1509611082c8a8471b1426a542189ba4ccc8b285daa83f10c423d541d8f2a16ca9d2c7950b5d01169d293af1e2201148424b11824e0d245884045808a4042a0dc44f202922b60db81e8808b3b0402288aca78344f456f93fa915b22b486e53bf918a47e4a0c48ad915a049c86a81a3009e1134a0c8b1d836e2c748fc53b9825e049c7cb4073878a05aa022cec1202201cc02290d5283200c4865812f208609f403a889500ee2e449df52d189fe2d525c8c50f22f901167608073011a01145aed3b91fa501168659011008a22b67cf819f21a9011609780310a1e)) (q (ReplayFast.packedGroup 6 0x261c3ef426993921e82104c209261d01fe622951d08661064a8f846703fa386499984690412459419c80f9286611fc3a387610efa1e1c966910f00ce20f411585550c5a478c8de88092842139c9fe80ab0de201fc04185ab0aa62f9c3388aa3009e09a4618828d183225fc4e88cdf1a8527865ce8c5a93a33f7467d8311190e3d040d98ffe92ff35dc6ab83f519e90a3661c8c37051a35f46ac83f519ed0a3614689d112fe186c6288fdd18ea0c444f04c519a22314497b8d48851b097c74c828d062234bc2478d2898731e844d689b513ca3a6461c848f18ae316c6568c9498b70eac12f828e98af332c9828d6a98731e844da8e9918720eac147825f19de354c1fa8d64987332b46494c31986230e435286a7198e32ac1fa8c92987330dc3548dab1bd60fd46944c37993632cc1fa8ce29863306461886ab1a86381c1fa8db49863378c6d483f51a49306666d8cb107ea3262134cc570d2e1ca4379826895472a8c34b87290de630c4134cc19186e09a46fe4c378d4a1aa46684c319862178c61b8c7d0d4a1a9c6644c3798de37943558cdc986330c46378c730d5630da618cc7d0d4a1a9c6194aa398ae30c45518c390bc6351261ccaa30bc634c42478d2a9863316c61c8c7d0f4233ec4d789871996178c618933718b9332e6b3848f1ad931f663a85e31bda123c6fb4c7598ea123c63e4c39995a48ac61c85e319c932b64d7898719964cdc655848f1959332e663848f1999316e63787a1135e261c62d8cfb19b632c466587c507ea447a62dcc5b0bc635e2637cc870bc6382262bcc5718de37f46678cfb1add31be6378d711b663344159831120a531be3d089b5135e3a644c38c6f0fd2334c9938cae8fd30eac3f44c6f9aaa4cdc6b94c5799e6325c69d8d3704be0eac9f8932e986331bc62b8c3119f70c4476d4c199bba369c6ed8c191a4501fe02d807f287511a60fe84692119311e02280c688d3311419f951d071e11a46234cdf84be1e841d593f0988f03e40d44c45aa3a10cc70c8c4509ce05f4104833901f21e1c9668809220530661fa8c18988b5474219951f08ce07f470c9333088a0ecc1049165067203e4a19815b0e8e1d143be8787259a5094a93930b19be2024622804f2616311ca868b210de243d47af909119f641c2623c083282d3116041930b284a00f42d580ab00f2440c12a86f102fa13742e1855317ce19c487c8c45009e16ac6238f431ec24ec479d4cfb859a0b5c61e8cfb0bc633ca623d06f2122311c0dd8aa3059a41c2623d01f27623fba551cc47189a123c551552783fa43daa92c48f19e1505e34b8691198543de10b9416a11b084c23f506fa11a43dc9d8906eaa4753f4063552184461d7a9d8d3b1274f4e9c9fd50f18ada212c878551d83fa5472a8fc1fd076610c4a7b54398866075aa05c06509e2502aa19c3b328714c2e2de85daa577087c12a52799d360f1c7554edb84be49ea76bc25f29520eac3b3927899b33b6c7f48ed683fb07f4985413b8bca04ea0fec3390f0e0d7470c83b3042620240ab910303fa02e466c4dd7a57612a4278848288cf1e5c21a943284d3333c3558dd683fb0ecc1b18741067e4d040fe8467043e09a2a1cc2091c0b03e40ab4cdf81f206ba66cc1af2872069266bc83f19a9330e6618cd70d361aa43528cde99af335c34f86a319b1335e66b86ab1c0954761d994f7842611e270cce19261703e49664e19885e0ecc109847907660ce407c87430f0e055c70c83e097cf2f9c255855284d30ecc1b181570f0e4c2a132c26904c953c613380a329ed4b3e1de880901024b3a9fcc7c7117627949fc82d924393b5620e8ed4920324a44804883843a220c7c1544b8e0a0c12a18c6e109d9050e29e89952896072c342918b028650c2a2ec1bb02510996132802a9dab0c4c88e8ed508b1453e323802aa11f1f444194fd984ce0c2a7d7c08d09f2453a2c9c6210b6e14f44ca944b2502018c2c94f31905610f43044f2d9e623ebc7ec8f2ca05b175c209880c9d931b741624241805e01b211dc241000a08ea757c7d91f693a9e757902d29e23a9a757ceaf211e09f47644eaf84fe0a0475751df8be6477a810c7590ea617227f3cfe72041297e3a18a5e8c9b00a411487590ea61934a2e551b822254662fb81d69fb706ec0d98fda9fcf19547f346c18d82201a52fc7530cd9154652f802b094a047c2a8464b84de192c11455178d52545611a9040aa270e2c1be82a49ecb0b5c8ad82cb1ec954460df8d06a69f1fc437587ff269d543e0e281cb27d154362e1944aaa17154c2d9523d896648f2a7ac51b23c54fce012817ca323181430385c1217d3616353823527e51fa612f831123211f9613394f488c31f9439887e888bb0cfc1d8839686d311841b4845c9b03216c85f4d359b2236142f28c609a670ff41fa8d8098ab1da4224909c94df29bc8624c49989234cc62585e51a7d312669a8c490bbe315269ac5e10bc634d26c1c3ed07f60fdc6c155098332031aa83c27d29e30a1c82054e3908e53c2a6ec3a529b91abe0ef86aea8931ebca245377811e4dda461c02d1185250e20d8942a5c30b2c970464f8cb6193aa6cc3bb29c553563ba94d8a7f3109ca6a4051807a014215fc26d057d415e2e29056827b015c09e53ef80c24fe290fc111243d13868c584e0a5334fbc94c4ef784323bdaa82c7d109d9) (q (ReplayFast.packedGroup 6 0x49be10a80889c0b1bf443c44a78f361e6425344dd8dba26ec26e946c828718bc2db81429c033804701884d1b85352e1c0837d03b535261d98e049a8f351c68e883f1a35351e42388431a8d13a66a58d1f109a352226ec5b909d2137432c5217875e0edc12b51fb89ca00a416182c7065610c4202847f08f20dfc389830aa3cb47640fe4c55874231523f5c7eb0fee2bda8ecc7f310022bda17ac22505ea43f25d1d513174543e636e808b09f20bf487e82c5003600a4054817b14d543d636e86f10082461c50f822127fa0be4206880304b2061c1d890918f060d8a7a0c2cb1e8142361c5837d05593e0e32a8f828bf717ec8fd492f84c61bd44d348d191a224ba838c43303b5274e2ae89d2a0df097c18a828aa0a7364c1fb8db6a04b1074850501f889e0b4418f4fff87ce3fc636e86f08b2706342c94fef907a4caa441c0cd11053fa602d84cd011117d61d185f49fc3099c1524eb1a4ae06fc0668eb0827b047c09e4fdd8dce0f647f04f61918a05a27a1c6dd143e461c32f843710061bc22a8c08b00721542032c0650d1612aa7a0c2d925713cee16a90fc9e2f0b648124ef3913e026a56fcadf25c13ba602392471dc3227c8a34edb821e056a744c4d924d13a163f9875e819f010c0674e738676107c8988e189ce30eb42bd8e6b8ec64bfa72ec7670ab604ec48c87a49bcf0e9c3b381e11bce3a1445f4e4b87761ee26bbc3bb10ea35da71bc4351701265e3b384fd132d046e21e811a9c331dbc1fc834c9c2f16749a44e0f8b324d22704c77b078216843dd4e0783ce116a6fec77b0b0e1eea6fbd4d51d0a268a39dc5c10c05144e398873b0a2537ae2b38de3821604e26dac40f26fd36be1de92cf01022024115839126561a5c15649d38bca10b409d930512ce274a098c06b026136ae3b186ab0f4535661e08d589b531df49794da782e2028c0ea43df82e20f7a615c7650afa1e9a08fc11f185535e607c840f0efa47626bbc77b0b321eea6b7c10b0aba04da6b6c10b09fa038429a8e89026d35ae3b9823524de0a3a4adc76d05be245c447895b138e144c39d87e297f70b3490b41ab820a0d640d542ef85de2c825fcc5d50a452fde72e84b31cad2fce31392de8bd320542f44bf1841a11e21c3d4cf1c390146737805124720e1c7258e1d1c8a0b3402781a31cc50e1e02887570e920e1c1c2837b071235ac737871f0e2a1c8491c87511ce220d43dc8e731c8a39ac71f82cf1c3a013c05c8197033a384c1558e391c52055c140812717ee2fec5fc86f5108e2fc41968bf29ad708ac6b58e1c9ad313dc31281c915b51d6e279806124d21af425743438d3a5452028c051068602e470e43439c3a01441a1871f1cdd0d0e1a1875100a21d6c3a4838706f635a43dc8d6d0456332c1558e6b0caa35026b6c0511ad738fc19a94cc9ad301443908e6e9acb32e45be8843109a213c7004d598b4e1eea6aac26129b5354e47789b92659351641f88411ae101466a28e4b068639c402882791c460b7496a804700a6350c7094d4580a20e1c1bd8d45054a3874a6780449a8b02ac70e4c9f8cee2dba028ce4b193e0144709827d1c7e3874a678e6e80a3398c1a18c9f1c96354c0288e23275e1c747398055011a39c491c8e4505b238741c3838506f602dc0d19239007212046b28305158e2a0a028c343193e392c6a98e711a8a0e1c1c2809505ba0c2c7318e6f068639c4028945f1c7e391410e913d11ea237ca2f8e45043a0cfc6aa823519d13556a4e804f034638726a2ce291a8a398a6a9cd591cd535160cf8e1c9a87395ca608e1c993f392c64f8e6e99430b7496a4c9f868639c464f92391c89327e1a18387070a0ac416c830519150d0e7378e1d06861c546a2837b070e0ab46a98e6f1c3a0d0c38a94cf1c7e35147258d551cd61c4c739837b0e921ee41c382ad1c2648e4650802f1c8a392c1c383851c46350c1818c9e99430e141bd80ad090238e422a8c90993f4d1464f86a51941359622784551c6d0d0e1a18d651cdd0d0e70e8d451ad20254a60803906860cfc72b8d4300a635ac8f292d49ad702547358d431c7e09fc96a4d699c3a02ac7114d658e2a392a6acc343067e09e413f8e3f007a094263bcc772989355e34f8bc89aab541c1c3838506f60e2470b827f1c1d354e3ad8749299a19aa6a2c7111cdd350e1a1834105aa2af471182d71c8934c62ff8441023a20dc3aa855299ef10a4084862899eb02bc7854ce38bf22e0266fcdaf056635a266ed3590f4d336e244866b0e3a19b2374c24f048e1e1c19f91c109d630dc66746458dd21912667c7db15ed333619986c709020e2c1534ccb9fe219b2659c72d0cbe1caa658c431065a1202656c3371401326e1d585710d561e9a64cc5f70c71325637a8eb6990f0acc21183ce98fb1f0c97e4c759dc23bcc1658ee898e71e1c3364c6f815e3c047f48f1698bb10d441b485d886a21742404be7807a2f9a62bd1291155144684285112085314643b872e988b03249d780c4987326bc3d342719872089413882c09873089416384eb89d64b0261bc4e909c600aa618d52519e9306602a80a897cf0a5495d407f881e01fa595c11901b6140c2d54aa3819206740ab49d18dae1bc20fec4e50de101fe1d981fd00fe0e2ca7b497f8bc610b498242098ada1e84595861a80ff311403f820888d3136c969428d939a) (ReplayFast.packedGroup 6 0x93c664839d01e2057443480fd1bde2bbc3b782650cd21a5ca0e82df122a0cac1248e991a564c6c6b34265907a0e742aa85a11b9e50744ad415d81e2093c664839d01ee040c1dd87bb1c1211f42aa85951b9e0fa46ea877514fe0b7a078c24f19920e74081815d1bba0eec2188433085e359c63c8dad04be09943dd8e090b2a03c46e78dd5266a1e4c9ff4265885e36b41ce886901fa37bc1f9804e849f040c12140f781ba03dc2d08159049e0204664424f81ee16849888def1c120e7407e941d009d03de06e810302ba37746e780f7262221a420985951c964d04931872708fe375463c8431085e0a843c980f1266a359c6d68cc912d2097c1ce92a681ef03741dd8def01ee0e746648081066220240ac838d072212043d882ac848721cc50840f781ee090c6f24249866224c2121c10329b1057643a8d5881ef373c3ba810301ee392c41e815d283a11840afd2490699057606e822b046a332419892ce81ef03dc3678cc881ef1a5c3ba8235283a0d3448a888f1312271c07b41038ef237943bd84911b9d03de32b87390fcd03c6084810d183e16546ea40879a5603dc6f680871b2a03c44d789871b763774428810322ca11846f7410387f645946f740f79bda021c6ca80f11372290c6dd8ddd10a20e9c07b8cc9020634ac18b836b221a31e2081c0f7199237746dd8c1f03ce37b40438d9501e226e4521885113da0da207bcddd1b76307c0f38ded0af6021c6ca80f11372290c4db8ad7067e21441d38b7b16f20ec407b8243049234ac081845b29ba0da4890841d18f20c3c09c8d6700ce099c3f2811b29e20ab42d987171cf1040e1d383e907f60dac6f78c790f060424237836281ef021c6ca83b11bba36ec60f81e71bda15ec07889b9148626dc56b8851074e03dc1f4835f236e4c4c3c48def10f2373c2da90f1032a406a07bc45b06d2448420e830f0272359c0338fe081e336ec6ee8851074e2dec5bc91431b9e03c460f857b03ce1e943d487630eca1a5c6f78de502ba332497c83b10496037407b8103262609941f482ab054e019c187813323a20da20aec3a70f4a1d946f287631bde1ea439b87310f120cfc3c686a11bd21e6494786431ace107418a8cbb08be042c695893b1baa22ec27f911d077e1d7a078cdbb074e377442891431b9e2dec5bc83b3184e4ccc07f80f119924cbc6f28d2b048e093c0ae8555040e3b6a0aed32f1bca0fa41d387a50f521cc43b186a11bde37a4205928f1b5a3b546b340f19b760e9c42891431b9e03fc97c8de50eca1e942aa856102ba3752043cded1b76377442883a711fa021c8a18dce810f37b46ee8dbb10a223f494685611baa1e6c2aa880f183e508427f8be3244213bc04380f1199203ec0aec08102b903c66f6909d0d2e1da41a383a716f62de40af86a11bca37a43c2864300a24a3c3af8d670b8209cc49f88eb069a08ac32284ec810f37b46dd8ddd101e307c42888fd251a15846ea8115213a50843b483a7010e2b4449e80f103be03ec4048e52810f0c3c34b8b7b069a0b7c115827f01ba33241de92e5010d03c66dd880f183e508442883a72406116c63c8419083636b41a081fb01e20ef4729ccc913db0c5c69548fd9b7637744dc8a431bda203c60f942110a20e9c47e8273221a0da422c89831ace31e40ef84191b5a239e08888e691fb37b41d38769284226bc56882df01ba0d344dc8a43101e307c428830f11fa077c6d78931999208c469548fda406116c63c8419083a106c0f981111ace36b4473c1710146074a407d4210ed221441d3857b261a079c4d789b713722b4456b8a43069a0da4890822b061e04e4033827d199234ac1548dfb0d8e37922c4c5d9101d0dae1fd836b1bdd11be06e8101026a15d46e743c9821637da1dfc7cf1b590dae1f68dad05a705c421c88028527069c05581d281fb11bc41e83e910d237bc3b78d2b01fa359c2028dad0f8a1f844e288eb25ce0d346f2822b04620efc66440fd8ede0fa42028dad234a1f1449889ec81e30e845bd8b79251a450c2aa857b0ac2373c60f8dd50b1248843cd811509fe03f4078918b072e537c7294273883a11620afcd95284234ac6f686a71b2a08d49f88de907561d941a689151d3241bc6b3870104e62b4449e88fd06c2155418b88e729520a4c1b5806703be0f2460f815f060a0ac416948e791ce36ec6ca82351bda1a9c3b283ab28420d3448a8e9920de0cbc6b348e79b2a08d46f686a707563f7c6b3825f0516239c4778ad113724c54997883d066e3fbe1f4891a9fbf3654328827904a610c411a8ded0d4e0cb41068fef1fbe307c11a86a70eca0eac1e4829311ce23bc56889b9255204ac3d343c9825e049c1e487a69fdf0ee4577848107d23fba1b5c36b06e2115ca10c3f71a5550761fe8d2aa6370c4498d54118ef253629f8c3a30c8208d43b9834d122a262432b53c184c21a8c14753b1a31612ba9d6c79306f2259c8ba537f8af63954985405f80be02a29acc06b2689355611a806b1aa94c661cf9318a69344c498c53458ee608d4a6d53278f22098c67b5137842644da987c109254d4c2e2bd87a6a5ef1b1426852f393e24eb296fd4e70d22122401551af883a097c1d191ae8f5b16d42d687ad28214b4e22782cd27814b360dd8f469a8f00dc7c144e99a8e13a250ac5ad142a16ca960c79b28394ae62658687256d)))) (q (q (ReplayFast.packedGroup 6 0x54fe5c186c32a7b123c5d8553b890e54e63c48528aa6751445ad8b5710822d1a5c2d533170954de3ea83e7217e0b0aa9ac59b13555076a0e884d108e2fa29b6c48926d954cea998bc1108e2ee2a99c85110922f92a98cdfb156d54be3638160aa5b2ec44288bc8aa57121436685a309a154a61278ab2aa4f08cc54c55258052005c36186cf04a94ad624384852569547e2728029087e1c1485f83290faa0b1c8b0551da4a62932a8ac489046208cc5878c7317991b2e24486650cda1b2c9c64c9f8052005c3bf8c9eaa1b08dc1b054f7955229d456a8aff049e2ef2a6fc2130111536e0848df6a9b317dc52d53258912121499254d1866e1cbaa62ca8516ee2f34a8b8b0ea9531224014801702c219941ad8250a947307c272802905860b1c6588705080e0eeca37d46f29462f0441f8bbca94721144258be8a8df2f845f288411771383624484850e023832a30d4a3046208cc581545f8d8a1b0c7f04e799cf22dda32ec65d0cbe005c00e86c50112105c1d980f906c95146a288be910922ef2a28c84f10862f029aed35d17c221445de51bb802e00748dd543b8f02148aa19c55b173550c601480170cbe095aa11c095038150861d68c2aa83b2f944218be0a7ff110472453f1983e4d74426884324a62f929bacc1f16ae2d4c41f884b16b6494c5a3535d909a213c5dc5341941e21344f953318f9e2b228f2c7db25564792992c6fd0d194c6e2448485169e201c532531184321202985c6a90d562f22972c489090a2f144038a78a56b16342f8854aa51f1e5c3e48af69e3f2d4c34c8b4a9c330e6c70c488d9e3e223423450e589ca136c23783b719621c3a6abd0e51aae2daa872c69b21c9498e5af869b170d475635086a316e54746106846ea36f086407e516f890a021426a514f96e62ddc41f8b7a86570cac5635121a2422aca80dd01b150944865f083fb16a543c62448029002e48b4874c7790cd5439634c8b7286f70dec3a487b8a007400c5ec4aaf95661a7c55750a195662abc3508a54a03729944268a80a0072f544268b4e9fc32cec5b9884d16ed3f7e27284e30776534423e4ed589ca00a41634e7980d6284a72ac3b71961394e41692aa8abf394c2bb855f1749394e5b9856116c537be4fb857b16e534be27184db0c1234bc3064d959b2a28f40f38a2c9a5f163c9764c9f8f06095a60fcf1521d212148588489183e02e4a30871f0e2a439426a868d193e43aa60fd089090a42c460f90150052005c6f790a308fe113454c82d1059a411c83690fd05aa34bc055935f1eb6439471e912b096a2d3c4538b3b121a0214190922d0d422d4a697cdef2146422460f9015089a11fc54c82d1208e0b34836848528c2031c6978b3a9bdf068c86c4ded8f120d9a6f4caf107e62c5a6f2d1d5167d37562ea80fb0b3614926e7cdcf07da0fbc55b4dcf95320fd45ab4dad9b5a2a641f88af09b5b0fb41f58a909b2b078c0f08b469acf359c54a83fd1665359e1f883f3156d34be24280ab284643d2695c4e509b6339e3cc838f07261e5c181870e9977277c0f38a74983f307c78a80ad1eb5307e04a8c1f1976019c061819921b13326014801726b932ee76280b71e29307e05d8f1498170a1c7744be396c64bb44fb4b7997062e3c5bac487090a15ec2b089fb24c22dfa577c55b0aea27fa525c4f7011a1704a1849ed96ea017a4ecd1a1264a4c624adc10b075a15a44ec87a4928f0e044a3493180b651ba48bc60d0c12160c5aa4915811e16f48ac409980a606ec04c91a9163123f608085da868b0b8c91640d9868a036495548bd86fe0d8c958487580a64dd2434c5bf2555203e2e092aa8fd3143c7cc47e7912245ba3ebc65f1e1d1ce627984d48e6f12248a747278e62207a35bc05b04ea1a421b9c5df13ca46349828373246519a63b18a4a8c8b0df41bf80a31a960c2c2ee86f31035124621981f708f111be1db83331401104635387e88817104443683af065a507a1efc2330ed61a9c99789b5135e26244c386570e724cc21dfc21315dd0dd611092e286d7302c2b7857b1a5d0cae572884d15c10c963b190a10f4a0dcc72a40d5909a211c6734057811e015c06a42db875a276413242ab80a2165c3c282db25ed0a8635b92b48537044422085f703ae062431c4131873e1dcc11a86a906a235ac48b837515ae04c2132c76728a10926084841f0c5105761d487650d4e4c2a081c76310961e92078c103048603c207ec431064a1202078c0f1183e33241d483bb041a057407e804f1a56040c72586971962359c2098def0492093e3b78231069a400c98d4249881e365207ec0f1183e09242078d95073e03f2124c04f02bb03c460f83e90492093c1958d2b02ba21a443a8def1bba0ff41fa81e31b2a36b463c92f107be377c3eb918482bb34ac12483e9041a03c460f83bb0206392c97a847d18f210bc0f18dad1bba0fd46f785d702b9093e12483e9041a03c460f83bb08fe11e443a84331bba078c63c424981e2307c1dd81030492155498887bb1bde21d46ee856f1b9e34ac1fe90191b29092643983e9041a03c460f83bb0206392c23f92f508fa1a5c1878c79086204246b382491b2a36a497880dd04560a6c66483a904be04d445e828a84930eec1f4820d08fa10bc6d683f11a5505761f4847f0e3e203207bc40f171903c610980f11af23652078c10301ee) (q (ReplayFast.packedGroup 6 0x2e4c13289b911022ea42d88112910312142f88d3114b629349878b328da71b1c24484870f0a46d43358b330456092c6e78361161d16660a3825b17c2307c9ae844517d2121436292f7264a13542aa85a50b16165c801806714262ea45c9810b0b3245bc80d45998ece0e9c350826104ca2f7c4db84551e51096e2298147179a096c5de952b16ee123c1748b9284b7051c5f4845717b22f3424484870b321b3c3668a8516ee123c5c98e090ef6284c8da81e704b62cca2ccc14717d2115c5ec879106ee2c3c19d839b0ace2ddc70b8b9306861b4c50885550b2216a43a18ba91426360408581e715ca268c20e8263225d0d0e5878bcd0052005c54282570685159e1bb8bcd0052005c258848f17261dec50882572989115e35d9324876b1b3470b425b84c21e4420d833d1c12284c1d2806b03c22c3c89d85871752042c8978dea83c31a7413083eb2689060e3bd825b06ed051e60f8489090a213c0c1814703c2514438690bf08a62ed43a187d5176228445938a7508ae0fbc1d182610d3a1b345b3953f1c12280c035934515fe096e1da81012a4a0d920f0c14703060ba4229952b1c1a0b9495a843f0e0a42fc92988390e861f043ea85dd1ab228440f0829b083e14d45368b8b13f62dfc58f83a304c2042c2b3825a8a6b123c53c8bc5140e2e7c59483a304c2042c2ae825b892e0cf49d641e194d22d7c5b589f716c62c6c5b783a304c21db4085879309fa0cf420d825a828f060c0f0814705d2166429a952b08a60b9229ad2b529b2494c7bf87430f823564a9584530de614d45348b5f16d62d8c58d86fd0eda13f419e867d931a2dba29ac6fd0cba123c56c8a79178a281c5cf8b29062a1e4435185348cbb2b3c5368b8b13f6498c5bf8b1f062a1e4429ac06b021614d22ccc2e3146e0b947bf874314210b965bd8bd1091e2e5a0a3cc1f109e1224242945115aa34c420e8b9b0f260b9417181470d9e4c5c4c586bf17622bfc3bd8bb506760e6c5c18263091e2d9c2d48a0302164a42172cc1f28a229d422b83a304be0c5434b86bb0d861b345da8bb116ce54fc24b8e090cfa280c4c888ef264107860c18c1f109e0784a288ad5147a0b9453a859908af115c2298bb08b330c5460f94510912121c34b86bb0d9a2ed45b387912a7e38243bd8a03236a04240358b270a6b0cf48d744578ca229d4014801706ee4c9412b8aff06862ed2172c41d183e213c244848505c6051c367931713161afc5d88aff0ef62ed419d839b17061e44131848f16ce16a422b8a0283c3060c24484852a560b9422981fd05d207840a386cf0d7e38d429a9495159628c45b78af513ee1e44131839b046e04247394535970e2b645208bc51606281c20e879104c60cec1cd8457a41e042489841e183060ba4172845307f654ac0f086970d76115c5c38bd115b229045b58a79178a4ad418983a304be2e7c127810d09fa156424b8b030a6a53844b28a071d324c8222bc76b08ae123c2cc445794d22b2c22b8b6e8b332b3c5368b8b08af0c4c1d1825f046619047f941e185ca060c229952b002e00742428e3506ee383c04481e127560fec5bd8a6915962bd499283a3049e1a745b741e1970e29045b58a0714f22c0c0f081090ae608c46fb445385c61b0c87842e5830654ac54e82e505c61b3c19a81fd0e5d0ba624385d50ef6166429142e5aa56005c00e82e505cf12149d592290d861664556848f15410b960448e091ab22a843bc848f15590a6e520848f146906e6244848516de1afc5344183983e2134222801d09b64d74a0e829b149222040dc8b2f0faa296c21d90bf0be220d419580a9174a1bf4086900304c62acc222941d08761f5442684e500520b0c8d983e70812062c0c18b0b073639cc118888b203506e614d8c1f283a4d74222884d09ca00a41e287c507de0ba49a0820b0372114c1d1839b20362c2c07c92f903fa0b1c559951f13ea0caa0dccc1f05ce4d7410583c5088a507444081b9183e5074222843f09ca00a4163951f065e0c1c9fa8305008a013c396837f0de2197455141b985ce0cf4524841f088a1224242832b15660acc1898c87125624b44948905127a115c0dc825d04c61a5480141b9923a06e417242e79492107ca0e84450de61bf438290030656098c55982b30626321c48082e685d30fbc3e2833d088a307c426935d283a220414d8a49083e0e940f0810905d2247446786fd0e0a400c131832a919f097460f8489090a1a54801826304c20cac80d843f26120ca42ee830b22c2025415881c111a20f3a440cc1f091212143c8879320062e9437e86950be20e2c41c42e9983e213414d8a49021207841d283ef083e5074467892b127e468422b82b1061e0ba43829309060e1774a1142e9a6ba111400e84db065602a416b820f1e5d0a6e60f941d26ba11144268485088207e49f894d90bee34c490286f30e0a2cbc5d29003133a0cac87f833d0f8a0fbc131829b05d2283c1d2810b123a24ac8d28ab285d3307c222935d283a17dc22092052006098c0ff811102c6076c1e88095125a2024482901b062a0ba214dc263088217dc60f884d29b22cbc1f7833d27e21c1487f84851a6248144ce8ba503f24d2414d8c1f109a2e3c3b680dd04c60cf450783a502161574440827b24e14d2606e80fb0202283c6078b0b02164d220ffc44103fe546a7bfc4411efd) (ReplayFast.packedGroup 6 0x85c65886f515c91df65428be107421da42aa86970f4e26bc5688bcd0daa08d42d294d51425156660f828b10261b1c3688bcd091e453a102c3430aaa2c3c0898b57183e0a2c409946f0ab215cc10245598ca62f64587828b17c22a143508559271a4102102c11316ae307c145881300a251bc27284e3090e0edc19982a704560814397848108fe0e3c21791e4840b077c1028217149a536c509465385162f840898b57183e204ca378489090a194c35986910ae70e2c1bf833726210d0e1458be1183e204c24283430ca64bdc35985728ca7122424286bf150a2c3c0148017179a095c24786a7046a2ddc35e9040868712141a18653179a123c5bb86d109a1194e1458c1f1026121497b86c70ae742948a7434397b22c3c60f828b10261214542834325ee453c908856785162f843b48c9b136a3a641d093c10ab308c455b434397b22a141308be10d422c3c3b483a1090a2f341a182350daa134c033922f1ad623bc28792888517239440984e3002e136c013828b0ab228cc3df952b0d9a0ed45098591177a0ddc5c985db1752180c58781050bbe03847d3455988a60a2c5e688e50776204c2718017003a136c2428b77091e159c5c9891d0d761b3c7048dfd177a2f6454280891cf22ea430185df092e3ad2145c45300a223941dd8813183e139426d848510820a2c5d882e92a561df45c38b6b0ae6085c2d38e3519624bb435d8ad90e1e2e7c5e286f50ab2125c85b457388a62c0ca958b6b05d22e1c00b801d004e121450381050ae6038432986bb0d9e2f140448a7900d63a4c747858d092e2e7a329c2e9170e281c070839f16d615cc2428e310b1a2e7c32992e5092e35b42618f948ca7005c00e848504f202248eb428b8f86307c42088e50f1e138c00b80270ed60a2c51987bf2a561b341da8a030b220ddc5c185db17362bfc08284fd01c2194c7d4428b983e210447283bb10261e3c2718017003a136c242828b120224745c18e090ef637f45018e4b04862e6c30186bb14ea02240858bb500d60ea424b8261254a384475a89911032249248ec05111ca0eec4098029002e1214174877d15f2247410b85a71c6a32c498b92ed28d61aec2348acf14da2dfc5c586f5046a125c81c491d85d22be448e82371541247617483bb15f224142c68b7f002e114c2448029090a247453686cf0d7e2e2c34d8259208124764fd8af90052005c00e848504f201ac12b80891d42545c24b86bb171524164fd8029002e0074242931728d629b4044823500d63a92480cb6705d22d7a145cc1f1082014447283bb10261e3c2438485091e2d9c48286970d761b3c5b78a6904c21df457a833b073a08d41458b630b1a2d5497691df020e27dc51894d5085a44c2145c235073a098460f8841091e2d9c3b587c309fa247444788ef12020d3414589f707d20c3c87b477d8f2a1394271877d15ee1f6c2178210923b19043c789910e7e24bc19d833d15962bd458d832d0806507a482c48f0ed638c471a83770aaa16344fb8af516c60384480895d24e124061cf848f111e4b9c54e465386761954329925129a923964098113183e54cc399c2e9167e114ca958b4b04b7123c59d4113983e11140898813108654cca0e952b05d2114c0f0cb77028f2e4c2478bcc8227111460f814717d2096c5f08113179a078434b8699264a400a0f0c14717d2307c12d935d088a2f841d38113179a1ccc7f088cf17521d94243848503c21c1433d832b1322474c47789ad0f4e15542b4855b09a2284c5c986d11356406c587823520dd07860a38be9183e096c9ae844517c20e9c0898bcd0e663f844678ba90eca1e34243848524a645145268b33083e0cf408688d1124a26e43d385550ad2156c26984d114262e4c03386bd0da226ac801901b03c22c3a468cc1f0912121412e86d30d2a406c80186d104c61cb4194832a919f121c24285f10b16152a399cbe1183e121c24286a5091e2e4c2cc89ad1372474c8c6867b24a629348a28b330e662ea42f885830a951cce3c68565021a4a9c398cc1f0912121412e86952006098c24b832b22ea1774984467b8de61c1437e832b2006098c4d345998d4a1d942428c2b0f4e284c2b292211751044e0a3825b17c20e9c60f935d088a2fa424285991fc2044c80d86ab0da62204801873306561cc418a88cf0de619ec14880672755233e243801d09b6121492980a9119e125c5d485f10aa60e3441c48cf89ca00a424290c31e960b84161905c8e67307c222825b028e2fa4440900326ba2f841d385990226406c3698fe1087e1c1485f883924a61f542ee85f1149a2ccc5d4841f067a159424b810d27591cc660f844504b6051c5f4935d17c20e9c2cc811320361b4c7f0832b0e622ada33dc8ef137223948e9867b0cfe1ccc25987a68e630c5435583a7090a1cc4148906f096e08aca8a871f20ed1cc618a86ab074e239447788bb13721cc43d392250aaa159450992ed17511cc624484870e621d8488e91b51665220635993248da7098412f90031c1a0caa089cc1f0912121435f90030226098ca8f832a82272f8460f8fe10912121435f90030d3e1b1c08988811726488436985651751220634f87670ae21e9c4d691d3231a22042c78ba9092e19fc29b86f32a39220624292ed216a125c5d4411397c2307c7f08489090a1afc801869f0d8e1e34509857d0da6))) (q (ReplayFast.packedGroup 6 0x60c57884e3002e009c59d83b5167e176c08280e11f31096e0ff81130e6507fe089818315e21dbc19d820516b6307c243848516a6212c1d08b4704b6296c58b83f303fe2d0c698854b0aa62c345168583071a27cc59f8839240a22fc3829003121e4c9c19541ff983e044c098820516b6060c578876f16a60e844258b4704b6296c58b83f304ca3f843e28565051e0d949ba81ff0e0a1bf40b1832b2006108c34f8cdd07a10d96147811316a6307c098820516b6060c578876f0742212c5a3825b14b62c5c1f982651fc215945168dd5167e123c5a588812006125c34f853712321e9a147cc1f022604c41028b5b03062bc43b78b530742212c5a3825b14b62c5c1f982651fc20a3c59f85d50c710aae0df8fac851f27cc5a985650a5a2bc400b8027090a1434070848f020a16c47c98b4b092e22045a74265919e18ec5a185550b4a165c4f98b3f01c229fc45f425b8226307c5a9884b168e060c57883a10ede0cec1028b5b026217742f885f7168628b40868265162e1f141f9825b13e615a41b28fe1055647fc59f85d5051d0aae0898b5307421e341028b5b0f2e138c243802312c225a44b38ad1254e26dc98a88bf11a2485432a8b3f05562d2a1b2c11316a615a419d83a104ca2c5c086878d183e0d944b48967254e26dc36992150d2e1a7c98d436582262d4c2b4810d0f1a08145ad9175092e12d45a794e50dfa1cc2147c5970c790996086811316a61e3460f820516b6122424387d5236a451485f86f30dfa0cac801842904c6247c1bc898f12ce486c8ff8b4b0f0a2cfa12dc113040a2d6c60f8b5310962d1c2f88b430bee28b408685dd03062bc41d0878d0676375459f91ff12b225844b48697132e4a9c99286752005060e0898131183e060c5a9876310962d1c0898b53183e08145ad848505162cfc12d8fe1119e2d0c14787430f0e3dfc5a58a2d021a18a499284d12006169478f89f3075a0d94132462982262d4c2ad8c1f040a2d6c34b86d120360eac3d3836592b226b42ee91d30cf620ca147cb531fc2233c5a1855b0f1a0cfc3cb8489090e2bdc8da87c1162e0cf4147869728be1b4435e8b4b2036400c32083ab132e30e2147c487091246d458b833d0f2e0cfc57b87c1119e2d0c5a9878d090a4c9426884d52006169403389f3075a0a3c5a58f1f0c8209944cb89ae851f0eb49c1822b0496406c36986a1051e2e74132425b82260a2c59f8b53183e08145ad8489091e15c412d8b4b264a1e1c33590030456092c34f8a99203633ec3698ac724f61c141878cb28517121c08085d52a71096e34b811316a6307c19f820516b61e5c27284890052121c2478571169622043c386c720062bdc8da901b162e0eac3698c9b136a3a6412d89f301f20ecc1b28a99058e08ac67d93c124f62b1c033830f0e0a4fd40ab425b983e1b1c80d86d302262d4c1d586970f1a01aca72828f145a08ac9ba871114bd060e089837708a61b340c1825b169504c6089820d0516114c5a5813106ee060c366825b84b62cfa098c113051608341078b470792077c578862902610f262298b4b0782382459f848f16761b342d48a0882632bc42298b4b002e009c4f98131167e0414247856f01c22cec7d286cd0b223ea45a18655079104c62298b4b090e1dec1da852914222cec06e8a6500d604c2314c113041a0a2c107845316961dac1028b5b08ae2d3c27185db03360614704877b076a2e244f98a1116762c5c1cf8a650d460fcc6aa428b8226083460f828b1096083c5a34599886a139401495368517044c1068b52840b044c60f8813051651bc102883f16a6166410c83370c52101423f4629983e20fc5978337128e2c2c1f984270ede0cec3e1878f09ca00a4243848515660b1c39e8ae1086238346588bd506fe0e641db83b90ca60c145408a0f121e1bcc13089e5104218a42ee810b0aa62e9239ec4e500520b1c60f883f15662cbc19b8b0b07e6109c3b787c309c612240138485234a0acc495892911d627343298481086629240be867f0d7e43945ea86f51fee20840db8fbc8cff2acc5858029002e2a0412883111431194e1cc83b7069a08c454045998516044c60f8205107e2d4c409873d28dd159e1d7842f080611f2102cc1f0516204ca37811316ae1cf4102434389ca138c1c7842f199d085e2439534840b0a2c5f0811316ae307c409946f0912121458783a1040a2e4c1a183b70d7e2f6410b86970d8e1b445e6914f0b3226b48e9892f0acd085e60f828b102612141028b9328de15648a790a505162f8460f8813091212141a186bf17b251bc1028b930ab2453c34f811316ae0edc587876907420cec10b82630acf46dc5724343840a2e4c1458c1f102651bc00b801d090a0d0c2ac914f0ace166c04493aa8acf12148524559890a48da1a1ca85040a2e4c1458be1161e1da41d08c1f102651bc242869706862f3411a85590d7a165c5ec84d30c82019c4b7922e8ab32a145e68be10742453c36a85991c1a26d45728e9908222ada1a1c697040a2e4c1458be1161e1da41d0833b183e204ca3784870d661b143c28bd9229e09845fc82178f1e15542cd85830f4e284c5d489ad0216125c8e98629102e19fa102c28b17c22c3c3b483a102262d5c60f881328de0d0c2aa865317b2081434b87a7135a474c2ac8a8504c21df4362914f0ace12dc73c867f0772) (q (ReplayFast.packedGroup 6 0x10a616792d6884b1d5429c44238702514a1f9c8771ded0f26016936686cb191ca2b4333898251e2077c05b01dd08460178b10830700d45c8413185a2374a078c489090a1b02035c183066e307c078806b28de060c09884e5005211fc10894a3228a0b1a108c029002e060c0988c1f01e201aca37846f14020ebc128847f07d20e641bf843528960ccc37e821115022acc5708b0b062208c48154333983e03c4035946f030610d40988a0106fe512c23f83e9075e0e642378489090a451434a83790423212c53a94f70d422ed2035c21100d6085e24285a50106134a108c18302620cdc23f8405040a04c40c18211042e01ac19b847f07d206c42728029166e0b1c212840f16260d942188cb106660dfc022830286cb2aec50b801d09b62ba405482b31dee27642cb80e1172d085e00e82110362136c098818301e20cdc1b280a914020ebc23f846f09ca00a416184051dee155410b8379965e2acc57082b30cfd085e0c1813101e201ac19b847f09ca00a41b2840514020ebc00b846f04a20fa41cc88cf0422121410b8559264a314426a86f100ce4e0c43185dd051e07fc1e4837915ba2afc35084c686f3005c01381050ec60c441bc8bdf0d422c1a1e4c9e321422a94550810912b10de6127831104621a847ba8a0b01c22e2a147c9df14c2295452c8a5d14da108c15980e113b1085e3b18183026211fc1f4806b0d2e1af436287a703fa0a3c4d689af0e56474c56886f3042e29f452c82632435085ea30860b069a2c1a108c1830262085c1bc8337086a0844237847f06ca10140c78c9901f90de610b806b01e2060c098820517ca285c5288337086611fc24083e9076e0ebc5448b1306f2352c2f98bad0ad20ccc62886970d8a0d8411a8bd086f307340c78638842f060c0988205042e29442198337128e074c0228333840a060c0988481076e2a241bf838308fe03c45f2805100d613942718029002e121c24282111626101455d82510fb608c4378866f248a41043508bdc842f060c0988337086a08442cc846f128e0d94a8c80fd8052005c12884e50592286c50e8a21144a28a418889f880d703c40c18131040a307c2718489090e007426d8027090a014403583b7066611bc35f80fd128e12045f2914f17ba2ba4219842f06861e343b1869f04c62944054817d166e085c1728789122e2c4c2a983a1175a53942b28a170b363cb210bc333076e333436386630e5d01ae0788183026201ac10b888106f22a045348a7d066e1a7c3b1878d086a121c500894708fe0d941cc83b9075e0fa452c89df14ba098c2be833b0f4e26b44d78cf715a2286c98c88bf0bee3dfc06e8a6d03ae1d0c0c7852886f322041bc8b7316de0eac8ea8337140211fc1b28a9d075e0fa4565824f15e90de61bc83b919590de6440837917aa283c35183a9066e280423f8365075e0fa4570952916150de600b801d0112136c1bc82d5066e11fc06480c70346326405443798ec60de4187832d13ce2b74130922486f31aac500847f075e0fa41b28abf13ce15f42638a8c86cb28041bf843509ca00a485f87050faa0b1c182421780d603c40c18131040a307c5f2914f15121aac10b8b1306ca2ba41968cb108fe0ee41f48a170afa131c55d4365840a01ac60f80f1229e2a2410b8b1317ca1aac1d5876300a2060c098825f06ca0ee41bc847d07d2093c55d437987561e342438433085e0d0c5288d2f166e1e145868b97175a326c08692a713710d96544825f142e48941888aba842f08140788be50ec601440c1813109ca138c1d785670f0e32c43ed834315d22bdc240825f072a0c3c03f9225142d01ae02880f1030604c41028c1f06ca2f941728bd1229e2a243b1837919622ba412f806b16261e2410b8343142e1204187922480d708d40358dd5142d01ae352942100d627821bccbd117ca1a945448029002e0ee41d79217142e2c4ca10806b2a2e08d44da86d51d32383462d8ae886cb0d9400b801d030604c465683b9011203240fe952286cb0cdc0c140f1830604c410283bb01e20ba4229952b195a0b92195d46114f2297411b8a54851f2b6453c8aad16060e74127425baa7a2e0a121c59d29a503c60c18131040a307c271801709b6009c121825b068e09945e080f114661efc1da8a170b22176c5cb810501c2180c7b886151f4d09961dd8cac84b7060c1dd825b040a2c4c13286cd06ed090e0c183bb026212c41218cad04cb114c0288795030604c410284e509c60b94589877b0ace333a12dc183026232b2121c4b103060eec0988cb108a60814121850d091e0b9456c843508de115c23e8a79178a0fa4556839d0d46093a121c4b103060eec0988cb108a608141218e0905ca2e1c567843508de115c23e8a6d17160fa4550839d0d3a093a121c183077604c465880510f2a08141328e4b04862bdc12d86971fbe279c4ef83e9073a093c4f14265868e12c4229805107761e542448029002e12143a1877b05ca2e1c2378c5d120a095c53687ad28c2526a12dc39f03060eec0988cb108a601443ca82051c96090c57b86970d763f7c1f4826504b62b641278aac84cb32b4544425b873e01ac9a281ff84be098456e4183840a044c244848716b6060c57881ff08a6115c1e48b4b169e27cc1cf825b091e1a6c59f877b236a284458b8a6507e609849ac425b822607fc12d83c913e6) (ReplayFast.packedGroup 6 0x15540358b7708ae2dac3b286a70f4e26d474c83a996e629a45b586a70052005c12a8a9d046610448208acb1c1a1b5212fca6900a2183c24484870f2a21c42d384530b1a240403589f716d62d8c3b88b770752042c3c984fd0eee4a3c3af8b7b0f821f3c58d833d084e0a3459d83ed065e2b2c54e825f276644721f6c06b16ee1e540288489090e1ddc3af87cf16360fcc8ec8a9d07da013a1f9c06b16ee1e540288489090e1ddc3af87cf16360cf43e0845316d61cac39786f30d7619f2146c3370432104c23f426384c62dcc43881dd00d62dda131c2790372122424286bf066a04342aa80510f3a098c0358b7708ae2dac6ab828d167608641db847f21ca1204395838f23b10a363b2806b16ee307c02883a7108e1e9c5bd89af251e2b443c18af51bf62a72131c2790372155441e887710d6217c59d8b7716f60e9c3b187c308421e944d689b913ca290c983881d10321bcc565846f146217945b1858f13ee2c0ca6e410d87e629a40dc878d16e6043441e887710d6217c59d8b7716f61f0c14688190a622b2a086c3f314d21e345b981b90f22014460f806b16ee115c2038b6b1aae2cec3b283a7108e2dec42c920d251e28c456587810f06481c20f826316be2bd45b1855b06760434598478d90e24c5a146c06b107a1d8c146453188421f0c035883d090e1214983881d0bba1bcc2a5846f16c61794518440790d6122424286bf066a086423f863d21ca201439543f394462dcc203830f161a14c45bb886b183e1e3459d821908fe18f4402804507e51e36423831516f64834565453194462dcc5b586a70eca1e3413c8487090a01ac41e887710be4cbc59d8b7b135a0c543e191d313ca2b2c9838e0d0bba1b545b7854b0c824a945b185310a5e39dc4d24b0d88ae2ddc0358877167626ae18b8a9c880f288c5b983ab080e115c5bb806b0ec620f443b885f16762dec21089ab16be156c3d289b914861164581c3fb153926ae243878517f1115e028886b0efe1bbc60f928f16f6211c22b8b3a880f288c5b98b6b080e2c0c4d58b76960701ac43b8b3b1b0a0a2c57a440794462dcc5b5840716ee01ac41e887716760f7c54e440794462dcc5af855b16d61a9c028886b183e2c0c59d884705ca48349478acb0f06101c76b4b0390d601442448487066e0864727847f0fea18f22adc55b0aea2f8a511c2790c1e00a400b8487004e121443882e908a644ec480806b16d62bd412b8b77046a219c511810513ee0e040708b551ef615745b14ae9971e2b765b9848f17912b3e4fb848f140d2a8e37786c50cc92a363bf8783160529fe34b8b531e3e2d2c353931a867f0cfc3c1875e9357174c4d54a7d87ee2a52535c79b274928de5c78b8b0d322e1a519c4691dc62f445e28ad90dea3c8250ccfbf078e413a505cb0b07ee2aca2b6c9910ada4a343d2876715f12826210841b166d27e65598abb1542287455289f5874e39724f3c4890dde19b24b4c10112d115b62aa856c93c315542b7856d8cea4bb42b6943293b31e543cb8b8492bb257454449ab890e50ea4d3c383071e11e24d1c777251d265e20984e509c6122401184db071e10bc2198b952711264607d898f8f0225a24bfc781251d25be25b8ebc92d3121c2ec8528880f08d457a43e18f9e10bc20383e092bb25742f18a1a92cf2f243508bc492cb29d45d88aff168e098434e823507f253e2148c3ab04c21a846a9829092c3121438e84d092bb17742ef88e514e1256e2ee85e30bbe29344728ba8925b420c83b8677210d24ae24387890a4523be3b488ee925310bc1f0492595224cac559491f891231ca48ec489090e0cfca57490593e62bc45a98b43120a2cfa48cca9907f22a42365c6cb1bd115a65e48a070ad22e7a460cfbf210e3cfc84081bf14421cd639a82dd05b23ce239acf3f05c2413a299c10b116e23048c689b90a661cd4467465387020e44156456f8cea194c2ba856f1771194e2aa8a030ca6283a2b1c55510e6218448785618ac2158c5cd857b174915865018a0f0ac227fa487c4e3090e136c242854b16aa0474304490581c2256a477c3a124ba4a32472c487090a04742a948d189c6009c248817c919f0eb43d248bf875a0e945a948638ede1d8c58545638ad2158c5dc485d860e10dc50f48219aae4b945b786a517a9206637a921c84cf099c9b94817902e2d0c5d289431645205e6f189f313de250c50743cf96a60f3c59747bf856632521e7c7c508360fbc1e747ad874e117c49f89b10f461d8c3b28bcc8f1f099ca89830a8efb044c2438485023a2d542a9862727b9044e089806b16ad0816035820517d11dee0338bde8e7b12243b0876b0ec619b45e44733822241c2398c5e117591b4e3b1932d0f8610b42f2946513591b2e1fc83ef15d91b0620d83ef08b11a6e24490e88cff08aca8a44258b721092211c4e720e90e261c48422887f10fca254343886a0d0a33dc7790d9519d62aa8b788ca715b45ba4647806249fa1b9c84106e518a6166942c8c1707d46d345fb875636aa2fbc39f117d17ce0458a6a8be3016c6eb459987f634ca0c1c12b030515ce43b85728acf1a94a104565908225fa2acc4f1257107de0fb8db48a730eec42e45378c424b22237c32729e1115e437902c85e314142fd406589e2019206fc2f118ed01ae3ee806a801b00cc006406991be037a000c00100d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e43909083096a41da208c017003a1c8c38e86c7008a031c0ed81110111101e22080ff090e101c41d874302761044391871d008a31140ed81d5030e04442d98526882303fc2429083275602e4926413b8d2e1aac09d44078e2e1c6c37e90830d5620821f9c3a7183e215c2718489090e136c52686050d8228a48da90230f0a1c5c38d8a410d4a420a1f6c4850efa48844ed43a981fe014418483a7021a26dc4c08577183e215c2718487090a176c1d485ab1382177430c43a987521c8c83e43a9890a43ba1b4c4e301fe01441848c1f10ae176c0dc81e505361df42d590c486134d74947897f0efe54b42478b8310a22e3a0dcc05101fe06e45dc83a7061222045da869f06da2e0c4f087670f4e26e4521836926ba0dc63bf928e86d3307c1b48857177a0fec554436d97720e9c244848712fe1e149ae8bbd236a1d8c59387a316ca1b02184cbb9074e01445d8848f0eca1a945c1897f26ba1eb43d18371083e10744d68a3d15aa474c3be8e0d17360c245da41b980a206e49ae8851251e1e043bf8ae88373307c42b81b907460e9c45f839b15022f845078b0b04f62cbc3e283ef06d224f44c3911f171e309c1258ab3266e2f2213dc7970912121c3ea91b5123a1e2457441b983720da4886845f07d2107420d827b14420e94561427b81fe307c42b81b906d2117c20d9121021a26dc4c08577221a29ec197825f204628a43be921f0b6607d47fd425f8bba18720dcc0ff127e26c4086861f0aaa15e42af92ed141d04ee9928820821b307c42b8577249e040c3d48bcd0d3e22045ec40ff821a2d9c07f8b3b027606e45b98851074e307c13d825f10ae2ddc1b683a9127e26c4081855525da157a1d4c6c106d2443458d83e914620e963ea8dde86db2ddc59d8b73074e2144272802903be079451884410efa04442af81031372290c3608b1b0faa0a4e0b883e703a6028c161427b96762d9c0dc8b7310a2307c1d3887904f607940f38a3113ee45941698af50ada2c6c5b2898284f72dec2108b6716e6214460f83a700a21224243845f127e26c48a18b5f04f60a4c3cd87ef009d0a4e49d89e5127e26c45b98b630abe177c39387a484f726441b641b99676098c0dc8b7a84c7014413d413b80a203fc086813b04c609ee42d89a30225098e08680ff02762cec5b3848516e621441d38c1f10ae2ddc12f82632442157c08189b914860a4c13d8a3124060fa41fc933315e909ee0868b6701fe2cec09d8b7310a2307c42b825f04c604440fd80fb04f50a4e0ef81e5146203ec088827b901226ac534426396e62ddc3b18b3b074e2d9c42884e316be176c4f09143135a26bc4db918d04f6261c4c0826303be07942268a31223e4cec220877d0222144c58d85ab01ba05c4149815884c72dcc4f08b5f16ce121c242861b0bba27045b185ab266a405c0fd8a3084bf2dcc59d8b6710a2307c42b8b770ec6138c243848513ee37bc0f388cf136e260412f85db0b6a186c80b85dd03ea270451885e116c5097e59d8b6716e6214460f885716ee1224243825f07f20fbc57a8b1b0f1246d212fcb671bde2dcc59d8851183e215c5bb876313ee233c4dc8a43136a3a640f383a70912121c884902508b628c4565841b14f62c6c23791b50f0a0ea209dc05116762d9c2448b7b1092108460f81b916e621e41d3813b074a27dc6f7825f03ce1e0422d8263127e4b044d887eb0f52233c34b87650cca2daa1d2cb6716f60e944c88b5e874b0e9c4249143135a26e44f28a432412079451882d316364fe497d8acb0bba487a09dcb6716f606e45b983a710920144271848709b61214226836d13222d7c4f09143135a46348b28af507d62c6c16986091462270409d8b6286db2dcc1d38b6716f62124244848713ee37bc12f878104c64b043af87cf16360fac4b48af484c72dec5b38487121e149c5b180dd0bbe042c299813484bf27dc5b98b7b16ce2d7c2da9255121e26b45b1918d0bbe042c8ff41b99092307c4328b771606212460f886516ee06e44ea8a43139a261c3e1911f16be097c90581df03ca079c51889f70b420f0408889fc84bf0e8c1d28a6913ee1b3ca2741b9a60e15942ee85df146223945b140ff866e03fc4368413123503fe5bb806b10c22ddc035883d021a2d9c27184db16f61f0c07f8a690372180c5b185df04c62dbc4398b7323aa157c3b187a1135a279440c825f25f62b2c518860b1635098e0dc8b7700d621cc5bd8b6716c6177c5bb87c300d620f45b9855f075638340818acb135a10aca3241b996ee2dec3e1806b107a2d9c487855503722dbc4398b73075638340818acb135a10ac4f2881f0aca17744728a3083732ddc0358873121e15545bb8b7b0f8601ac41e8b6716e647543b183370f4226b44d789e5130e20642b28acb14624f64100864508f20fa433440ff96ee2dec3e1806b107a04345b38279076e014443981b916e61d8c07f890f0aaa098c4d689e51032159456587e51461098e94688cf15ea27dc08a807e81ff2dcc3b1806b107a157c5b185df04c6273c4d8896302061e8494688cf06da355c57a89f724664be407f8b5e84c71f0c035883d1032097c40d8acb14621bcc237425f885a1794982410d821a15541318a6904be2dcc1d583ed107a21ac42f8b7716f61d8c3d289af130e1f0c5b98763107a1f7a1f6c26314d2043412f8b730756) (ReplayFast.packedGroup 6 0x10d489b805101fe1394014920d251e25fc16187610f062ba41f0813b07da04342478571159e2a345569215075a03841f88448821b2be45c38aa113f608dc1f894c681f3014407f80f910be044c947897f06e221643c1829b15d204ec6f2810d03722be40f28b86841312cc85641e5841e175c31e8aa10aaa54320dcc0ff021a0e9c3c18761091e15c454687a706c2379c4d7822b159e2b4410a82df01ba0cac19a92ce821b1e0c086848f15f20fdc550410d951a0fdc55640f984e60da407c83f907de0434585827b165d04361b4827301f20fe41f783fb0372113422583e915221d8c07f80510612307c3cb8489090e1214088813b0f4626b48c6810d0f120404999875f0a4e0d8c41283a882231e5c48e87d5152904363b180ff00a20c24243848504b604ec1f687d51bbe0a6c550848f04124cd42ee89c1173d03e61b480f910c603fc0288273061206e418787970912121c1f9810d17722c2c1cd8421165e1f548da843b0f0a2f240f28111127e23ac6fd8ab283cb2f2421d87d501fe01441398309183e215c0dc8029002e107c20e844714922b840fa817114f638347ff846f0daa09647f3411189ca00a422d836d03be07945078a4902220a4a210c41b08422f24215842d266e2aca216c39b138a271c4758a431c32116c1b6822b046a077c50792cf150110ae1cd80dd01f64ce45078ad1127a0db2210cc1f00a2122424387850ebe101c1158e19111e271c99d410d86d203e443180ff00a209cc18483a7084204343d284bf213910864d7827306d203fc4c3805106121182086caff16160e9c08643f381fe09cc1b480f90372122c43180ff00a20c2460f8857061e1e5c5c7867515f20e9c3d289af15a2261c70c82df045603741f9888117161a7c210952f14da0c5c55044218cea2e3c07f84850e3a2a848528a3f0b6a29b410392ce880f4e0c38e8a5e87e7218c24484870f161d7c3e087e081f30da407f805104e60c240dc80f9079e096c2038b8f0cea0e9c3b187a5135e26e44c38a4326760fb43ea83f2880f03fc56e87670ad60e9c3d289af1372261c521933b223e0fb43e083f38812377c14d81e524050fb658f848f16510f3e60f87970912121c3c48101236a1d7c29387c1104e208c2aa83cf074e39aa1e7c30f0052005c5dc8b2f1792106c3b587e3137e271c45d8a43079e0ac41b68a0f184e0954559916106262b821b6c8bf1c0d03e607f805104e60c2460f8797123a208c3ea88250f820da40dc836d07da03e497c8a81062e2aca1f6cb2f08362ee43c3830f090e121450788bf03ce116c49d893d1176261c1e7911f05622e3c080852725f216cc5408553062a4fd4570436d8f2e24743e080ff00a20c241d3876306da0fb42be92fe87db1d8c1d38797123a1f0450192fd02190db63cb891d0f8203fc07c92f9263e27144d8810d0bf629d21b4c0ff00a209cc1848c1f10ae06e43cb8be1177a0e9c08689ad135e26e445d8ad114860da44408bd90d3e0fb42038b330836116c0ef81e503ce2934509844107e62c3c48e87c1104a0db21f9c30f262a315411580dd259e0fca203cc1f10ae0c3c3cb8489090e1f548da891d0ec21e145878b9318aa17dc06e8a13040e36bc1f9ca85062e2ada1f6c8570f2e373c59987d5123a0f4658783f7156d0da607f80510612307c42b8be1177a0e9c08689b9148626bc56889ad11761e5c2448487090a2f342478b9306d22c3c3c491b50ebe2ccc3e08825104e0db41f4933302020d8c29383a98702542a1b6c41b07a2116c0b181df03ca079c526948914250da660f88572a6109ce02880ff04e62d5c4bf83711bc909ce5a380ff16a615dc4258369169604ec91589af15a2261c1b68b4b091e2cfc2448487236a1e241394369968e212c3b187dd0aee1e5c4408b4f0d3e0ea20dcc0510f2e03fc0dc8b4716a615dc1b48881169e1a7c1b8811316ae20f43b183a98f4226bc4c383a90faa2474578846107fa2a621d4cb570ec6044c41e8b171b9e4cea1b4c1b9168e03fc5a9857700a22d2c09d848f167e25fc089883d245626bc4c383a9168e15dc028848f167e25fc089883d245626bc5688368875301444bf8113107a2d5c24484870f1246d41b6cb17266e2a621b4cb5704e72bc41d092e7153106e602880ff0912121c0dc81df0612307c42b836917722ef41d3876304e604ec5d887a3091e26bc4dc8b8315a2290c3608b27236a1e2457f92e7155109ce5dc8c1f10ae2ef43b183a700a21e5c4408bb50d3e0db43d18b83135e26e45688a430d822c9c3ea843b123a2bfc1fc920f08b209cc501841f15aa239c51e436981fe01441848c1f10ae06e43cb848503ca079c1d48a49141e11043be8ba506d222045ea849707da1c8c83b43ed97aa03fc24293ab084202043518a8086d30ea407f80510612307c42b81b903ca29243be855f03ce283c088844103be1e5c1b48bc901f6202454086a908561104272848900521214391871d0daa0114622870d03a606340b882c32a760de21d4c1b903ce079407f80510612307c42b81df0f2e122424383a70aee04344dc8a4307520fb41f98441080e20943af87890f0a04ec21687230e3a0114063907d0052005c2d9808104ae0cac815442d8f2e10ae992842180a203fc0148017003a121484193ab214a0cd4197808904ee4772203c44101fe122424284070822)) (q (ReplayFast.packedGroup 6 0xce61d4836d00fe03e407f801700460074013848507c24db448f83390dd24f5c04491bb23463114a2a81a31ccd0ce603f83e10f0e0ea41b68051026603e419c88790686100c1d78bf08673005c00e8633188e0224204833887c301fc3c383a906da04cc07c80ff0912005c011801d004e121438e93ab07da19ac04491a30dd21024a2a43a9826601fc07f84850d8e0fb41d4891d0496101a1d4c0ff00fe1b1c242813307c20fb49d584890d7e0db402880f909c60ea41f991bd090a25021f9c4e509c6122424387850a52336c3af862d053a1f6c1f98878875312141f693ab0102155441e84e509c6122400b8487004e0374a4581050f0a336c115829d0ebe1f6c1f983a91e160674027912111de2c3c1fd8af087e70834202834308f10fb6a4b8e6c87c301fc363823687532abc55b891912490e76139945886db04cc07f848507510c269758636852f2aec55b8aa513c628744e98aa085270e141a1428d817206ba13dc27b14d909a65a98b3f16862d6c1348a2c84f72a045388a89143609a66518e5c84cf1dec623413380fe03e4102877f09121bbc4f386650d8e04cc4068209882a4e32099c0f9040a175c03f80f9040a1dfc24486ef0cca1b1c4f38051183e139400b84db170a0cdc6598045026646b4695840b15c504ce07c8c1f170a081407f84e30912121c26d81330fea180c23f8213040216cc139827a83c70cac820407f81fe123403f413389c6122424384db090a014419b87f508fe0804304855307020e3423d40fb8eca0e9c42387a7175a09a450b407f80fe0a4c4c780ff01f603e403f81e3179208242428c1f0e3a4f3207dc0dd01f20a4c03f8bc90412307c5e880ff01f6138c26d848500ce099c5a583a710d62ec42bb87a9136e2b5c0998a072442052c3018b9f0bbe5162099c1e7026509a64db810b15ae04da133c86d00fd08265e8883d108e21145a5828d1761078e149807f0f0203fc07d80f90912121c00e8485214a4eac9e9855500ce39b43af87c10f9e078c5948bd11792109c104852901ba468c0a58279140e4b941348847108a099c5a58bb123b20cc46284269875a1ea44d689b713ca2b5c40e8819026e1bcc56c810908de2902133c4850912201c41e884716960cc4446872c8413174c3f68bb1108a307a0f1c48d01fd03ee24484850d2e078a03fc0ff0912121403f80fb03c74c2c6ab882125ca201c3528a8081f701fc07d80f901fe123424290a50aaa081441e8bd117922f343b18c7d0f4101fe07d80f9040a20f414980ff09c61224014801709b6121434b820910f20cdc38e8717008a099c1b4806703c6488404086030daa1ccc34a839104ba01fc12b827328b2155414b830904d22f245cf8bcd14f21b4c5204309961e2c2c57f8a5d144a1cf42b289c9265909a63b982a3150a2a0453a8a1b04d21592151c39d26890a5e5f28bd11626527c544427384e62f043988a5084e709cc51e85df147109ce2f185e51735078e07c80fb0412081443c826707da03e4102820910f203ec13381e308ca013a133c20508e2013a0f1c0f9040a082443c83370e2e1c740228267076e03ec14980ff06d2311423c8067040a122424286bf10f2158c0288697107a121c0d1819d080a14a429287410ec216cc5d9811d020e078c14b87a1135a26dc8e989e515ae09cc1518ae515aa159451042739782285c1398a50854724bc5ec8bb50aca291214bcbd517ca2b8455987bf165d0a2e1598eb6841303e4102887701fe0a4c07c82050e3a0a2c2cd8208851703fc07c82050526083c39183690e3a011438b80fb07da09e414f82970412189c808804f21ce0a2c1f9915d082d03ee07c8205052603fc271848709b612141f4830901f60db41f083ed066a0da4210842b0e3a1c5c14f82a3008a11bc20e911b1fb20e3421b92d1122e1b2ca2c8be917521794526442b81fe03e4102830906da0f841f683350912121435f827901f60a4c85288210b0618b4841900f089a4c6c5a184972175108607c820506da0c241f083ed066a122424286bf04f203ec07f8469084220848579083201e113498d8b5b0dea2b1a210c71d0412107631690d487e70114272802905863d5c2888735210a4b3486e43ed81fe005c00e848501124eac391836887c303e410280fb052603fc242859b075342941cdc71d04110db607d80f910ee081207dc30907d203e4102829301fe138c00b8487003a136c242887900a20cdc1b4901901f6158c04483b708f212441c68431085e182405488d10aa616cc7968d67144903ee1dc83bf01f60e342178343221e234428d81a886d312149d5833f8192031c38e94fc861303e4102820f05bf083443c429b890a493407f429381fe123407f848b170d09ee242945884e70eb43e641e39792281c5d88a41075a078c9bf423781fe1214a4a4209890a082486542158912121c19f41e5868e0ff448c410d8ec60e9c97e87a281f303fc02880f9086a218419b913700d60434440837117b2284c5f0869f0afa06e458783af041a28020dcc33710c210d489b806b00a20dc450984e5091200a42438769242a26bc568813b0faa46d485f878505862e4c8d983e90bed04ee430806b156e359c8e884c71509043607c886100d60cdc21a913701fe043455b8a1317c22f341d68567091e1d944d78b9315a240645878fef2651043607c833710c2) (q (ReplayFast.packedGroup 6 0x1bd427e898c851b0d8457888471625099e24284d5035220340e6871f018d03862eb820f01c221ac31e40e181e2021403385d7041e085c07c8017004e15542d185970b16133c08280e110de104c146892681c303845788b1305be2c2a070c3c3004e005c082829b135e26dc5688ad704ce0b940708a17141e27cc16fc84705bd0b9613482df90d6307a133c267117e04dc16f810b16fd099e50b8a0f13e6277c42392a9046a307c1338a0685bf1dd445f85f71ade2d0c1fb8aa4853712241728775053622fc07082df11722b441a8822b26f60caa14dca17141e0a6c4f942e5971e09a494642df85be2d4c4f98b43074235ba16fcc0f05be35bc50b829b141d0b7e5d68ba50537211c9464269972e2e3c4238b3e84cf1dfc2448029002e199433587fd222909963ca877715ed096e02782499b5a2c5c53e8aec842b065c06341fd866e246a07cc7970f92085407880f90da21b14195938d208603e407886d103f908de24280830b3e134a0fec1fd00a20dc20fec1fd0f2e1f2410a832a83fb1e5c3e4821501f250c427284890046136c71f8b95207903e63cb87c9042a03c427284e30052005c013848509aa45bc268808301f2014457b897f06e2327c0828857241a4c9419582c32082428407f87ff23b246cc0fe8c75016e06a40be8441027e426a0fec0bd051903fe39780b91dbd03e63bb885506f64a3a078c48501fe03c407c93aa828f098489740f181e202dc14d80f980fe051c2298147183e03c410781f5040e083403f81330eee03fc2718017003a136c24281fd011248a43da945b251e182413382731bfa096c07c8de483fb077403f414781e2083c0fa813300fe03fc27184db090a21543d88609121e0e72099c0f100fe005c00e8147022604cc10380890d9e07f2119c249116d07f60788147022604cc05b829a826701fc07f84850265051e10680f082674eac3d8922881e301fc0788133040a0994089413381e204cc03f826300fe1ddc0a380f1002e0074508808900fe03c43bb8a1101fe12149d586bb046e00a4078801704aa121407f922900fe1ddc0a387950912121c028875f0f9e09a46f281fd14120b9c2c685d70c72177429a8b8714da19741198317065e40aa134c07f0eee08dc01480f1002e095424280ff2452307c27184db05d225a44c785d90b0e180c195826704e609a4406819d1dbd09a6014801704aa12149d587110e3e4114063902b102a028c5b08b5b062e2a2211bc0f108a601fa0a3c14700fe139411b87770ef21bc211bc237028e01fc1e080f101fe13946ac87bb0f72165413486c30de109a602884e309b61214209928f08fa4bd423f8603132e09cc05c826792de42a211bc0f100fe38241e081130eee219c0ec8051251e1b0c0fe414781e201fc1338147022609a43bb8236828f01fc704806b0f2a03fc244848700a235e43af867b0eee051a134c07f02261ddc737928e84cf03c403f8e0900d603fc3ab8743046e4a3c08981471af219ea11bc07f01e23564704820522ca19ec0fec205183e03fc172825b10923794099c413147503c603f80ff01e21ec41cd40f1890a03fc03f81330f2a1224243801d214a4eac3d587b30ebe1f0411b87eb03fa1a6c07891a302bf1e54014801700460074013911504a2216c20486e881e301fc34d822b090a03fc9d58067214a155441e80f104960204389885b282242bc0f2815f17d22f645ab8a130dea2814572846f1499057e0af825d16262c1c4f586f5140a2afc2378a2484bb1dbc70c92490fc1057e57889f30ede0e7c0af87e083cb09745ab81e515e109761e883fb123107f624280ff00fe04cc3ca82370fd607f2099d3d30f622fda07cc84905c901fe2448017003a01fc099824f01f21dfc37786650d8e097413391650111099e03f8133049e03e412e877f10d603fc242922922ca25a42da425d826601fc12780f90dde12243bf86650d8e4e344f3424f866a1c8c39081db82c24db49c640f987520db42aa8133107a01fc07c80ff091200a400b801d090a0ce416f824f06d21c743898089028a0fb4128868d0cd6526c3b0878504ba21e4313858f04ce487c92684e500520b0c41e80ab03b6075420c843903160de465187a51372290c13483439ace013a134ca5d15222bc46c185f484cf09ec13489f9062e08c484191d5160d097600b801d0112051402884e30052121c26d848510ee16ac4e0860908660efc8ee8277014603140c581d2849f03e4099836d06720b7c1d48017003a311c044824f04ba10bc20283be84bb0db41d48017003a022409980f910f2163c2cd862700fe0b7c028883d091200a412881610cda1d3434b86b30ec20d0c12e827b0872104212ec69700ce09745ea8ab31616282c130823129f1097634b86270aaa20f400b801d07c210dc30593e313f2097418b826686872d5c5a98a6515e22a6411881e52655093e07c807f02660db419c82df188e0ea400b801d011205548d180450aaa1394271848900520d0c12882c702c219b434b86b30e2e1d843c28307237a0de40d4816311a2328c1e68b5714ca2bc454c8ac70b32093a1e6c83d0f4226b445d83e114aa29841e68a5887c307fc133831716c10b7e31982de8687011419c83a906da0144099807f09ca12240148017003a52a412882c7082e1acc38b866d0e9a0c1c106887708ca1e1413b93c5188d) (ReplayFast.packedGroup 6 0x4c3490a946f0d2e1a849928bd88277038407e9019161e1e7403f8147150a0eac24289b51d3204ec26884d30d7a1b140338bd9179a08d4917413b81fa038480c879d00fe051c54284890a3604ec34b86a7179a4e34335413b81fa146c3ce807f01c2078480c8b0f177a08dc509857b0912121c102946f236a04ea102c0e1136e260407e81e1177a1e7403f8237142615ec60f886117d2256c30c41e181c203f46bb807f090a165c26884d300ce021434b8219066e21dc2b986bd0d8a251c23f806b040a2f645e6846707d22a1413082a3161d06e62678c46824b16bc09f88e481fb06e407e843501c2218419b806b226e049422986cd03c10496035869701c2139403f8be10da21b14378872b0e0a04920dcc0fd03722184a684209a71a05840f141b9866e08340dc41dd890a45320dcc0fd01c21394242853900fe45bc3788861264a2804268806b075e15545428be117b22c3c35081b881fb0384102887701f904965428b9314262b9455b867f0ece15d467d40fd81c204cc0708205090a03f4041821309aa1c7410440fd841a03841028337090a03f419f84d481fb038427181dd0ade049413b805109ca03f41348af7080a1f6a13bc0e109c6176c5358e7484d3038427185db03ba049407e8293040a0cdc0a3805109ca2e344d3847915ee0e043ed856f09c600a400b848709b612140d4817104a218242038553065616bc1344125840a0cdc2b784e3107a005c243801d09b6009c2428105024a0ebc24884790c120e3421793d90aa6234405485af1e5a013c14b8a4d07ea28a207ec0e103ba03f41d7840f066e15bc27185db090e136c2428479071a10cc30485530b5e09cc87640fd80ce038410284e30bb607740a3878b01fa06bc0558277271a4b0a146c381165909de070878b0e861d8419b8147107a121438982a123f60c1c494837904ee2c1c5488a5d157e0c44148427781c20d0a07ec0e109c6077424282050f161b1426885af0e820cdc0a38051090e136c23680fd188a031438982a104ee028c304855327ea101476a42778052007426d80a904ee471447240fd88da11941f4848501c21e2c36284d10b5e1d0419b814700a212c42718029003a136c0558405051a1c4c3318ed503160a841838277072e4e0499e80fd051e0c1c46082db04fe403c7ed8f54851f0a3c54242db890a411481b904112063cd2146c6c52951077607088730409049600b8027119103fe243848513c219d42b78bb90aae49845d240fb8052005c12b832b04923b7207cc08506620ab2070c4e30052005c01184db090a03c407c80e1051a03ec60f8b8513b207743668453024a014426a837704ae0cac12480ff269e4764819429b92063c0a132c4890d921992092c3410f9e099207dc0f1091200a400b848700a2051c09280fb082a09543fe87ef0656390a07dc0f1024a051c14680e101f213942718029002e121c26d8485053603ec26984d503fe08240c8820703ea06640c08255131e427c30490970aa645fc1c0909104920cac81940fb81e2038414d8125028e03e427184db05b6182430181f5121e133c16f80f1028e049400b802901c20a6c27184db01f20b6c30481f504aa0b4c9d7828d01f6096a16fc017005209542448485188a0cbc38d868d14650b6e078829b10ca005c2438023003a009c24282e705b6133c16f855311ca0e041c892df05d10cd619a895d0673259c353869d17a90cd65d88bb90d4e29d2174c0f1024a051c14680e101f200a400b804f04aa4c4c195904114fe42841fb8b1315fe178c51242df81e2020c14680e10b5e0b7c02742db85ce03c4070829b275e03e448782db04e607d46a542e781e2038414d808310ca03e417384cf121e158486342e7809e03c40418125051a0384243848509a20b7c2d7855307020b9a092c77f02490b9e07881470052005c12a931305cb0cac81f42df8f0225a42c487cf04910b6e07880e105364ebc0418865028e03e427184db090a134448786c50e46180c2b082db04e6431a16dc0e109c603e426d890f0c060a34014801703ea0b4c0ea8c45030e424412a832b049240c214dc14700a200a400b87fb0fd61bbc1c1825526260cac720428d882621b40fe426984e64122104c48509aa1c8c62341ff890a135439194ec83ef336478986af1dfd051e368916e824b122455140e190d6038207dc4150f060d9c989818713e10386070878312d2175c107841501e2085c07c84e30052005c011801d09b6009c2428c1f159218f431c880d0f9e15542d1858b0c1a07dc13486ef024a13548b7806704aa0a341b3931301ba0dfc1cc92df133a07fc50480fb141e2cbc5d28bd51ade0cf4085814681f7211c5e886a701f507fe5a989f3168629fc08582da824b03e460f80f10bae083c31e85a301c21e0c4b484e309b6162c31c860d03ee09a42ee8555082a203410b8697099e1b4435e871f1992031c98980a307320824027828d03fe3fe42288b5313e62d0c3b38bdf024a2562146ca89051a2a02104cb610412099c544828d908e2992133c31706222b1a104cb53062e2a02070c0f1042e03e4271801709b6009c242820f0bae038426984d50aaa168c2cb858b0d2e04144358c1f0c721834169826707d2104c13480510da21af43628209065639048ec8c47065e0a345858b2f17ca2b845408bc9174a2f5419d87750f8e)))) (q (q (ReplayFast.packedGroup 6 0x5c5408339201e077478740fd81c201ac089883d02760c944db83e907de2b5c6f187cd16460e9451c40fb80fe005c03580e116ae2e4c5de8a8517c2284c5e6858503ce1a9c1d187651752042c9bf402980fe121426a808309a201ac070811310f2143409285af09c646f40338555002e20f401488bf1b2a03ec4db925516a62a045dc8a4917aa0ce43e6879104c239ec11940fb93022b5c070806b022620f424384850272041c084855304be28f2014c07f090a135404184d100d60384089850d09c646f400b8a0f140e277c35390d2804f01fc242801d09a2038403581130c5a005c27286f121a9007603f8147002e03840358113107a121c24287230e3a011400e8029004e217c10b80fb0a96083c6228637031a0c2414b80fd02023cb42b480ff17262cfc5c783df14d9040600b80e100d6044c41e8a41145a293452483df143503fe577855d174903f6070806b022620f44fd8a0f13e6285c4ff89f513b503ee070806b022618cc0dc402781c201ac089871700fe00a400e87230e3a21e481180fd0372133c0ff8197004d00a600e80e100d6044c03f871d005221e407d80fd81fe432a07dc0e100d6044c391871d0372133c0ff8181032e2e24013402981c201ac089871d0c46435200ec06b01c2044c03f80290b2e21e438e84cf03fe1c8c0dc8181032e06440cc8b892a760074027402980fe038403581130e3a1c8c0a3848509a603f4495852522d600a407d8c45026e061c1f2825a81f7005c035817f016e064c1f280fa80531394014810102fe064c7da410181c201ac089871d0e4613940148c45026e061c7da40fd80fe0384035811301fa175443c40fd81c201ac089871d0e46051c24380fd0a4e1e240808c45034606345c4825a8203005c035819b030a06645c480fa81fb06540cf8c44802f005c36186c500fd03c61f7810c804f013c03580e11b9e2c5c59983fb1529008e20b804e803b01ac1244017802e1a6c03f84890cd61e1c3c2876127060584070806b022620f4242824f12c2051c38984d5054207940338083003a013c20b902310f2162c4828023005210e40b8860b21fa0f9a011c0e100d6044c41e848504f627e418b902b125a08c4583401d802e1a6c03f848501c201ac08981610e262584244866b0f0a135427191bd049e12c401180b10039008e00b869b00fe12c4070806b022605844b084890cd61e1424284d50106189c2d7853f0e821d243c38147078621e441581250e260a8427191bd049e136c01180c51e1e27b463a90a0804702ac00ec4851ea2435c853907f1206434a00bc0e100d6044c243848501fa0404078811100a2093c00b84d50c4e020c5358879105220949558728802f044408080f101c201ac08980fd090a051c0ed87130542005c0ae80e100d6044c27191bd21a5005e08080f1090a03840358113028e057c0ed87130542198c26a80ab0106044407e84e3237a434c2428029002e0944070806b0226093c27191bd09ca122424380272142007443c85af024a46d42a982c702fa4fd486b806b11821cd41338a58803b0384035811300460074013885f009e102473386e882bf040407e815e82bb428403580e1224205743508a6507f62a120afc0e100d6044c27191bd1e15044607084e509c601ac13187950202044c3d5805115ee1f6c24280f104ca1c4c1508029002e45bc12885a30b22136c30184d50b521ecc25880fd237a20f40af840902220644055818703aa09cc14b804f02ba437c0d5867721b506ae24290b882bb01ac0708bd907f62d3a088c4e309b6180c070806b02261c4c12791bd002e009c24287d7022206ac05881f504e63c74767829b1de9044607084e509c61f6c26d860300d6044c41e817107ba09cc14b8ef5009e0b34775410181c2121408040fd81c2121407e810189a204ca07ec55509121e14070806b022620f40148017090e1214099823722de13542cb859d0b0a019c43c80510f2e22048da8af704a21f0407e810102222c5c59389ef165e0fec738410181c201ac089883d1b9e11844e289b113d2040409d8bb916a6079c507413b81c201ac089883d0ec6233c3d283a713e5040640b88bf141e250c4f940fd81c201ac089883d16ae2ef45098a8517c22f645998ab703ce1a84130841b062e23a2035c4890052005c07e810100d621cc03f814702761b143c2866b2032094209dc10100d621cc03f814710c2078407e84e30052005c26d8485027613442c286032032095c1728029020201ac439807f028e005c07e901904ae0834242813b09a2161443081e104e6057419a81e282bb0784271810100d6218426d887300fe03f424284d10b0a180c19b84890d221a341c88713008a41c209dc337020201ac439807f0e3a01140f080fd046e158c0a3886109c600a400b84db041a406406281b904ae04dc487832b051a180c824907104e504de0d1819d0a490406070810117c2038407e83bb10e6090c099410181c207845de80fd0f3a01fc0a38237150a284c1d5857b027604045e6815d0d4e26d44db898915ae04dc35e8bd90c8240640708a85179a1a9c3b28b0f046a195a09bc2371426139424284d109aa16140338ba9021604dc06e953b0de20822080c147091200a400b84870d8a1e1433585290202094209dc0e103c22ef407e879d00fe08dc509857b028e2a1480c8b0f0276) (q (ReplayFast.packedGroup 6 0x2b405584d527563454172900a85671b5c24a8713015613549d5840b00820acc3788d251002105412982591316539c6948d270d32434a159c0ab299e0aca205c2a91d4e324a159c0ad0e26062c205907f1cce3e6480590d91f9a0b240938455163a434206fc41b01bd046e16682d1204d037e15980df1ebe0acc06f8ecd1c463cfc712808b007e0674201804f0322031c168811b1e69037e02284951e16037c0ce841d009d1086a839083050240aa20ed063059a41fa164c28f059221a2159c2b3083733d47a842b385663d4424a8f0b20fe106c06f94fc883740f4104c2cb20c5037e14786d709f20bf406f90f927ee0b7c10492a10036539c3a387430b9238842fe870e8833117412c42b388223d44785804500ce12549d58acd009a02b4389906320fe434c7cc900b21b20b341438fc308aa013c44a889b031623144868fcd1d520acc19044119ea2102e75d80ab1e15100e79f8f39059a013a102c205018910063f691bc87e714848e643e1851e03121efc82d13850f4601e809102350da636d8368879f1b64a024107820e4b7a1e6c6dd25410f0658088da877f0334074439b819a0e6a1ddcfab212d078e06681e2875716e42ed43a99f0e48d21b0c3c506c10e9e1108039053e0954573866106c622f41be830b286a2d6494943a5914e0b5ca7541758442461c50f817507b60166015805906150e8e0ba802a87431b5ca47828e873f1134166840083cf19dc0f341ff8cee07fa1cec4f504c21b8c0ee439b80663eea162c2c5041e065c96d437b881a3ffa1bcc6d706a213d43788231082a20042df952104b1078e02981e286e744a410d8f3b22550dc6110808b230a0774053823086db0b44027435189ea0d421b4c5c104610d86462816486ab0c446ae42f789ee0bda1a8c5c10dc208c21a1c395071e074c55c434187ba069219fc6dd28d90bde31085b7156208c417c871d05ed0cf60338095018d0ce616c930085cb0b949339088866b022c198c5b7065713dc1184325806610a2184c2d925c223ec5e942f98ffe53d217bc425225903ae01982d101d50ba60298f6485cf1e443c9849885cb11348ed42df85fa0b0a0ffc05303fd0b6e1ec82c680af096c2e44017802e015a164c01714950a8e00b84dc8543005c376429b802e172a08fc017023d0a5e00b8eda8527005c2f94291802e1542087c017021d0a3e00b8fae84f7005c8b64277802e52d213ac0170bd909ce00b94ca84df005c32c426b802e4702134c0172741099e00b910a84cb005c6f04263802e4a6a130c01715e5097e00b8e5084bb005c541425b802e1f2a127c017213106f600b81bc8493005c7b14243802e26ea11bc0170df508d600b852a8467005c8884231802e13b2015c0170055085e1e982f90589082600b871301221b5c27c8faf05fa4d8458a90fd07b2089ca73875f0e1e16fc07e417b802e024436b805509f23ebc17e8e2102f62af4a73870f0e2611042fe80fc840b0154a2041ff85c23a520f3c2cd1e2d033e00b80550442461c1aa80ce83cb0b3c79141e3984a40d20b6c2d7027b0f1c0df91351142231447981e302d9046e00b918704420d5417b8df9023604f20f1c00b0569078621e89110615077675782c683b7526415d41b98fb20f920d5c629078e2eaa050c0170082022c8c38a1f044243d405380a10be600ac3ec817d8a124aaa0b8c8af0005058616786b482bf0b3ca61415d878a4a4a02fd1c500bd051e2d686cd0b5d04ee227832282731d1c2e4413785b209f41658ade8267095412982230f121d7a092c6dd0591044e6c48d9d108e367a088c26b0d72389a075c34927965272073d08b0a1e3e32001c0eb0006039a086c017228a532c52d410b818a30640644107802e09bc13a802a8203215472440ff86622e8a07ec0171702541441b40fb9a7234dc34e8c9681e30fe412e40e180fe1dbc6af831719f101fe67483171a9901ae1619185222d00a620b81a8804f52e424f401d8342013a00bc0e109ca005c378848501c204cc01484d5004e134400e859100d6044c43884e304c6136c30184e500a21e543d58af70fb601fc13980f103ba3c6a078c0e100d6044c00e887109c6098c26d8133090a00a426885910c06403203fc01701c213940fa807e804f038427284e300d6007413180510f2a044c0998485005213443d58af70fb621c426d85910c061354013801703be365403fc17103aa02cc3788044804f009c014c01d01c21b34099402781c201ac089801d10e2098c41e8485026613442d485910b3a284c5018a1713fe27ec3b683730f8626fc3ef401d80a2005c070806b022620f42448487090a01fc0a3801d09a213540338083004e21e43cb9325005203ec07e89fb141e27cc50389df0d4e36144f58789236a2bdc4f787c101e103f603f8147090a007426884d500ce020c013806b01c2044c43c9325005203ec2aa8017117e03f45a98b4b14ca2d3c09d89b51d32549c91740fd80fe051c242801d09a213540338083004e01ac070811310f24c9401480fb00a2005c41e80fd1b2a079c65d812517722ed43b18965052211341e740fd80d622fc014848500fe135403384d1002e038407e877d0b0a28d45c38b8f170628dc084876526fd03f603588bf00fe121426884d500ce020c01480fb01c2044c43c855501fe04ec07e89b717362b5c6f140ff80fe) (ReplayFast.packedGroup 6 0x14c38883650556454c45288d906de1c4c20c804f0346031220cc2d11fc64f0c823436f80a61c441b2836f03460254062436f80a61c441b282ab012a07541734365816e3b7c7868ed31e1e40d432a88a111ba066c027834d832a04c4768433b832a06647408ed31d623b42190d3c31e290b9e38982bf9236108462142ab83760aaa15ac1cb136509c630990c480d309f48ad9343114601a403641d98e22008e011871520fd037e05c8f0a8053420c8b38eac80470c3c24a802309a2434c86284b5005240f413f865501be013c1688c931a4a0aa40408bdb290a301469485751a41037e86984b5005240f4785827f0046431424a84d1033a1c4c2928f9921b2143c3cf8dcd262e32f2014d0d3096a008c862849509a2037c1878f0b00821c4c86c879f0052013c0fe844f1a2a36e420e93170f7a38cc5924029833a062c0cb8f991f9a53fc80540239e16434c38980df00a60254187849521b212d401184d5018e3aec0cb819103020a1c018804f1f323f349238d07089e06fc06688950052434443e841d04360e7206ac70703ba08c203cc653211a1062014c20d1a29008e011802900f209c40ec804f0e261b5c24a86f1016e246c210863921b203848318ac11d921f3c4058f890e8e1ddc06a8cb9010a270410441d98e26022c36b82d50e0e076413ac23104b64e42138c7130dae014c0cb818b0de218e420a840d0fe609c458a906322b6228c4a8923b0a5a082412980d508b640f2138c63900a200e4045805305aa1c1c8958231114e399c2e488850a021414284820904a640f413f92d50596418c17d827123ba16bc3ce86550d6108260428081142901e601480230e2600e404586d7092a13d41a8807903b20b5416b870f29ce43f483141d9a256229c451890d12a2490437880b71236202c210877706421a8434e8dc480f31b5c04584f5046216fc1a880510de220042068e670ebe0de481e80790e1e2c54338924112aa22a47fa906280f309fc029849505aa38f496a86e5041100a6011871300a2022c36b8095155602dc03c863900520b54383912b0462229c451890d110a254492081d91236108486c832104f21a8403f87950ef20ddc3dc837f06fa0c0c5738fb10509076616a8039016e18e4328818b21b2076413c86a1050a198c13a807f06ee1ee457192b106fa0c0a142d383089509d62078ae700f901fe27483171b8e53cc6e4407d881e10c49588302805302dc38980790c722aac01186d70052013c48d842121b2038403e877900d6418a03ec07f00fa01ac6b28785010a50ba070c2cd083501fe20e84e880fb01f418884e8805302dc3898aab00a21b5c0ce818b00fe4e0c07094110ef20ddc3dc806b00520df41f340e18c72194407090631d9243f40359361080a08943a0878523ba16d4042903d04fe05166b290d881c3014c8ad82d7114e243444290d900fa076203fc095007202dc0c581d5033a0fa4389863915561944029822b0cc62b04831915b05ae228445388a311e62434442895121b20b9c91d92410a5a19cc0ec8279050a0514916941106ee1ee410d801b01c200a403f837d02aa02241a683c507ce0cec1da888f056a1f0418b873f09fa356a0ecc3210d621114426885129c6380a0a2c14500fa43620a2c2d706223124832407da256228c4a892410d4235c46bf88411af901e601c80b70e262aac011805101161b5c27a827b06a208c42df8e67255601e40ce814b009e246c21083651f6a0f9408d8d1519fa03cc22440798ca2125403e870f05aa44ac45388a3110a254491d852d00f21e7435880d584fe40f203ed4e706de190c35b802b0722036a03ccf6915560b5489588a7121a221486c807d0b6205540a2807919623a2c06d80290e6e0afc61b407d8ca2021481e827f0642035435840238e26022c36b87030e0a1bf411b87d3004610ec13a87d3106e0e2c1be82a7071a296c04586d7092a02dc22b803901161b5c3788b1503b2330c03e808308ba062c2e28f890ccd11762e4864d0a1200aa13ac08b046e17e42df86d704ea1c4c37e87d3004610ec22e939108b216b42d5815503b11176418827b0e0a021436b86f110062c5481e827f20c6116e16582d7191511663c08f89033a14a221dc79700a2022c37894051d0602dc1298457010a0c340408a150b6a13fc5824023811608dc3e987050e26014401c8aab016e114c0118a5b106e31742258b1506fa062c9c2804f023633f2011c6d70e26115c028823708a62aac3e9870504f620c42df85f900461164a08877906ee01ac1f38417009e046c21d44598b5616cc03c845880472aac03e8083207a11642d794110ef20ddc03583e71f02008a22cc7850cd614a407a873688af09d431c44538fa61e5c95586630b7e140428288370c720df43dc93e10b55112e81085c90e8e19aa224c03b00fa020c1b2802a81a3023c068802a888f09fc02982d725a9106e02983a5874a456a06fc0df1ea104e612d813910150ace389808b0836345c27a863881bf435406f82b319ea111a216ce811e1e3b9c76f828122ce225446e8d46884310b4027440b8842102c75f4447892a3c2c0ce80ad015613549d5843b809e1c4c0fe8d15085b0b94a0d8ff88837347468a8aab04b62b2493542b38836037c1598f0a88171084756827f1d450ace1598495081510ae01584278a12036a205c71303fa))) (q (ReplayFast.packedGroup 6 0x112c04c891504e202e417382bf1e7d0b9e1a6844b013224540f78271011609cc22d81d522b216e40d1804f298202e427886d7036611a42658559094e099c5ca819f05ce1c4c37882d108fe0b943c38f8b06923182234c1b30346013c045827301720b9c389819f05a20b948408f8b20fa04ac58e445b811609cc0ea81a3009e02e47958fbf1f9e0b4422d43b79e1e3c243cf8f1484e30d3423241ef8896026448a834d1e5e3f8c7d681ef011602e40d182731ff2013c80681d505a206fc17341ef869a3b6204cc44b1396016c1a6846d1e1602e401c8f51207a434c83f865501323f340d981ef23fa43140f58f99033a013c2339481047b1c4c86c41ef8dae022c5eb81d5081a0a14234804e81330d347a8903d006e112c4e590d30caa3c2c05c907f04fe11b413d818b009e0b4404c90d10376113436b808b17ae17142e38e67298200e4278805b03de4f0c0f4860f04e2436409184cb0ab2022495b80650ebe0a9c3d587f7076e381204cc8d511a62374894823d00120262236c34d201511a61688c4c88cf235446988c5225223fa206c08b081911762658c20881b1b5c5eb84f1050a1bc412d840d0b921414a0584af08ba1c0476444658e2a0312068c03b01a1112e1a68023206e3d2480383e5011602e483b844b034609cc02790a905a206ec97582e688c3352c97a445f83762c6446991291602027416b8fb688b706ec173444b8046429a224c2d703762a1a223d1c90bcd0d3605b834c87c311742e4850528150d361f289cb069a47f47858915032a02f40cd804f07c23bc21a6cf0b03360f9478589cb009e02f43898edf1e1e3bc47848f150caa12fc13f879f0d62264c46e834c885b0b541e28ec887cb008c77f43e19d9a3b7c7698f0f1e1a3b4432a80cd026237444af413d84b62b2209dc7f30b9103862de828e80471c540114099a01645dc86840298c2a4e8a011c6d7005204ec0458711004606340d18199049e1c4c02781d901c238bc7df8fcf1f5a3f5c1b2861501323caa070c0290276076438880230332068c389847f0842067c36b808b049e063409e80e083b3010404594cd299e01ec12e413d809e1e6c1ca8383071e1d043a587971c7639a40eb836316b206dc69a8c4307e231a2070c02902761c44011819903461c4c23f8421009e067c36b808b049e063409e80e106ca07647974365851e4a741d041e38cc61d7a0eccf5303aa100c0db8c4281c3038484081e31f15038604a81d501c245540d988a518862364166836520c903860708fec827b068c0c6808b0dae46141108fb50e0e1d543a1875304cd04ee09e827b027504f6769813b09ea3bc401486d703b2093c132808d1dce3b347fa82d7114223cc09e804f02ff066c062413d827a0b3415c413b83b204ec70e8e1f00521b5c0bf946d0cb60c863318bc307c105fe786817f027600a40c48ed31db206dc778804f027a0c840b4417f82763b647868ef103b20f9476985bd051e3b3402991770376229446c817e87cb3b4409d8ed91e1a3bc40db83d1a3f20c8689388d302ff1c4c190413b8276076209ec3c5078e287c773413b827a3a04018813b018504f678683e51c3a3bc470f802907a202c47738ecd05ae05fc7698193009e0b3409e417f82fe0f960ec8ed1085a3a0401683e5027738747788e1f00521b5c388828f209a1c4c78785b90b763b9c78a828716824aac44d946d121a013c166813a885b076476880b107cb3b340f1833b830a3b4a014c02903b105ee259911280530cec01485bd051e0634766402986761b5c0bd8ef120563cfc7df8711066a02ac056802921023fe444a88c5088d05ee19d86d702f610b4045824f08920f947518f35207e3ecc8138711208202b40188fe31682225446291f928123de40ce804e87cb0cec0bd842d03460f92214c3c70552112a1f2c429092a05ec22480c707ca09f402782d10e220aa41b743e5851e16ec1f2804f1d363aac38883c70552102c225d3ab09aa32aa214c4490dae0cec0bd842d015a3a1c7958f39009a00bc13e82cb0852064ca368f270ca2220a214cf2b009e06542148f2688931b5c19d817b085a022c1278713033e115c7a984490895115e0d190f888973a1c7978f2b1eb63c9c09384551639112619d817b033210b67668edf1d0200bc3888f0f097a2d04449894f093a19c41318ee7059610b2131c4f9011a1b5c17e870f0e2604341318441137905ee19d817b057f068c02786d70116093c05b80ab1e5e3cd479581d51ea61c4c0db82d1057d05ee24a8ecd1dbe1c440bd8ee705963c3c13f803701623b647c188df12164ea43898f1482f713e404686d702f60bf4389833f26c20bd41318e270e1d0cee19d8ef1031a0cec36b8ef10116093c8408053012a3efc81a88a1118a542405b8ff9088f47e421dc19f1f15106e3c294830a4d10660d1804f016e0b9c389841886770cec13d8711031a06240298edf1e1a3c3c7688655030a3b648bb88a111ba04c41b9c18f009d0d967f693c320d90cee04a86d706ca0cec8ca824e86770d9404a80c706ca1c44029819506763af481f90db1f9e3e6c0179167019a01a444a889310fa0dcc832433b86ca0cea1b7d3ab09aa324a1b2c7110dae0d9427a824f04ca022c7738edf1e1e0b2c22343658e22014c04a836503aa0dbc81f8fcf1e1a40340d981a3009e0b44173436f812a) (q (ReplayFast.packedGroup 6 0x644103820f041a074426c81dd0dae00548ac842904923da42d784a30a820a8407942498a0a14042d741d1807e1bbc00a86d71e16022c8ac8139030210a40c8820d03a207766d480f283a3019401f86ef0e26005436b8f0b0116456409c818108522d241038191015a083c10680bb03be198c27880f306c6092c1c0837d05420c0c5c0870f094a305c2d98a6f04e20d5c84490f3050e3b1a0b9c70506f504e600a803f0cc63c2c04591590c9e1b5c38a81d9018e01849ce81d1035210a438986ef03fa103407941138e0a4e645c0403f9e16022c8ac8015008213c436b86f10e2a096c389813d1f1207f44058ac9211a0f843b0921924ee09644a282c5043e11d45d381130302083c09c803f0a7a13647e38087009e05cc0ee844b108a4afa0eecd151a020fac6864173a0a60f42089c6d70e2607f400a87150456008c37980c7035205cc1248b210c721c0402781dd07a2115c225811307ee36f20eec1dd21b221444228d1f1b220fc46d241dd88b6112c0ee844f05ca3ff222dcd1b1a220fac682445787a2115c22d86410d32195c4c2867888b736c41f88d9688af36cc1f88d9888974224166907282fb13c402d8217007a3cf4015817d22b1109e02d84cb0b6a308427f8f68854309ac2139158839f0d44955411f89e2016c10b803d01123084122811f27d103c654b80f11569034e02d803d0cc6034c08285010a2e073c15084a900420214128444789e2016c10b808f1e7a0742222c4f107060e4c101821706c60ab40078ae288570234030842b051d10a60dc87d9272503ce02e804e802703cc009440d81e609aa009c01327b50ff602d84f10dfa4adc25784cb04690f86527917128161644032413d827a094a1ecc28d290d0076032801c87a3343c68183eb1a2d0dee6db83131ac50dbe08c802a86af32bc65b8cd11286334a1a6cd731a8a35d217ecb7d19ae334216fc4f10a8616fc25786fd0c190a16844828521450b4e57e80f117750b1627886fd19c612ba0f7c4f10dfa07ba142c2cd1dd909c670094e31bfe210c6df42178f364e6a101c4f1273a339a0eecd8d07e2368201fc03f09510746047827080bb017467e85991b1e0fc46d14145828a07446cd83f71b8107461fe83fb1b0d05166818d3d07f2345a070cd931a460ff46ed4069a4fa4abc575405d888a360c67e403f8b5e136200ed3812316308200ac203007e068c388804f00460054101808b007e09cc854801d1d6640dc01790ab050201747a484c32546401c05d907705520b441b7405d8046005481b801d1d6642ac140804f007e080c070828f08ae02bc7e281b90852416201fc023214e00563888203002a068c00e8203002a1c54a84804f003a080c00a871508160aa436b93770116456422b81b9007e40ac8138fb302360d3201fc203002a115c027801d0e2a102c1548713007e046c02e403f8332108423f8c90802b1c4400e8ebb207a080c38a803f003a08540e8806900c2080c01f8713003a1c5420582a90116456436b82df05fa085c7108015044e3b2420683d905a60dec20285fd0bde19ac3bc814480d3080c38a8069007d074601f818b040501a60ce80ad20c641fc1658356807f00fc81e405d859e413a01fc2030e2a00fc1f0804f003a102c154808b22b213c436b805d00d20774063801b03ea083c10681d106a21c4c162853d09b212ac3808ec916b20df41af8fc7192632d41fb8ca483a3022c8ac8285088d01a602e8715007e013c00e840b00d10176101871507a200fe030801d03a200fc02e84b1132a3f1a0e8c203015a080c38a90f90896013a02ec2030e2a398c9ce801d08160aa4045915909e202b401f835103a21c4c2df82bf084211fc3458687196a1d7c26c84a100b900fe10190f9007d0f8622d82030e2a06041f0406988ce00bc2618f5520ce420c0348f9c88cf00bc7a89247112a23748699063083a351a22dc203009e1c5487c80ad030e112e83182cf20fe0d5e10e90d32272238c8058f991136049c5cc416d859a05b21a6c3c7191d09d640086f0807f0184101808b22b213c436b803f030e0a1413a834c829b20043af405d8a3e01741cb87af06ae05342d794e90785111e045915909e210669c8871302710b168c882c484c7098c65b43e1803a031a1e8c01d0a0d0d3627883e0857f01849a6912280d3011c03442039dbe008c77f8711040509c683d915884c7334c4218cd4840700747858715055213c47408f0f122a3b4c38a8ef109860a0401b82bf05960b443898ee7009e3c541328f0d0406544476642038dae0cfc402806104c60bf471086fd00d60324100820304e10afe38a80c31d022454769871500c20afc7738e2103ea032215fc281057e013c0cd80c885cf0b3c15fc037043a3e0c1e39364854f001c04f42718ef235920f7c5ff095d026626b8635197d007604c80ab1e160f9404c808d04e603840f7939d139602cc27c8e1d1dbe3bc476982711da20a9c7868f091e1e0afc168801c854f45642dc89cb099615649b5806504ce0a9c2e69448857f06dc32a8037097e184c1738167001644e446d88e111c6248446c894d057d0b9e30988c7224e23144a488d312e20afe223849284e30384769808d04e63c340db80b307a23bc20f7ced9016202661a6844b013224540f78271011602e413981d5057e3ecc79a903f205606cc2338418857f) (ReplayFast.packedGroup 6 0x2140408c2100fe14148ac828f0116467a03fc015007a4e7c278805b042e193c0e889d0803b13c400a803f003a004412980830e2603d40898639001e016c07c84af21b2105403f40f9802a00f412a802109e24cfc1be838d00b6085c36b80f9256e02240ad853b25321bf43f983d527221f6a07cc38d0dae132c2a6850517ad007601f801101ea003c07c8015007a4e7c278805b042e4fa414e82990dae021495b8c21003a151c380810b0116062c378813b22b103e600a8011007e094c20a89d08107005401f80110e261b5c13a808281eb003c076c0b71e1501fe37e827080d33024a3a8d2c803f016c26591b8802313c4007805b042e005401e803f0e26004400f91fd0c7a01a414c801509e2016c10b86d700fe0524031918f17ad01a636b946900c62f5c010808b04a2103c0ee401f80220054327800f0cc600f4223871309e21b5c31c801f1c9601a414c829d048a39544a38481070a10bc21a84330e1e0c0437780ed018a0a5414e805b052203e425440ed8cc613c402d8217007a1b5c2658c210a764aac3ed8c37165603b407a947680d3007c03486ef08660c042188435085e00fc00a87130022044c3318e4b0c72193c007803d088e0fa437981768227044c86c417782f2321462c8c6d189605dc145417982f240747a981b31f9d05e615594711e5d05de6428c83107e3202034c015007e003c01e94690e26198c00f8e4b002218e4327844709e2016c10b8023029e29bc38a894709020dfc1cc92e306a60ee4010915903ae019c0bc92ab0a0a14044d4806902ed05e60eb80670eaa45ac2a680691a2605de0d380ab1e5a31ec5f68c7f1ada318a0a7c4f100b6085c265806526b5007e01f8011001e007c3778015048a092c20b888702f901fea6082690189007e3778015007e003c00887130c9e198c01e8447003e38cc38a8a6f0c72073c1fe807f0479007e00a803d28d213c402d821709964dac0328c21011214ec08c91dd25561c543f9882f07aa46643748416802300540078663007e1c4c2788023029e1ee40bb801108c605e46a184f100b6085c36b821300c64fa45eb81c5003e3f920bcc46323fa02f438984f100b6085c01e86d728d2018c0c98bd70a4a4c44100801f2386394c3044011a3fa005405b803d09e2016c10b802302f207bc6a186ef0dae13c402d821700c62f5c00f824b082e082c0fc8fe505be00420f7c7130dae51a40318bd7003e0084959852523864aac3f9882d148e3c620bcc015016e193c331803d09e2016c10b86d703ba092c14a80510dde05e4031841725560ad48da873b0a92471a0eec7130dae51a40318bd70dde039c78c4177841a083c00a803f0e26003c0bb8a6f0cc613c40a787b904561bbc0ee824b048a105c52d827102fa2d145dd8bbf0f860b4a0bed1590fb205f20eec6ef002a00fc389800f02ee29bc33184f1029e1ee405e80b7039e0ff41388f14839f2a9c5a28a7301ce073a0bbc66309e2053c3dc81510326109a0a7c03d053a053c9188e32829f0a741a9846b029e0f0a008d2ab07aa4fa2007c015007e193c36b80110e2a05dc378805110021fcc0ee84f1001e150c2df940b17ae0ab48d841dd8dae005437887f31002014432783830ebe16fc07941d190023a120e7c3172111003e3af83930406085c156800f08ed05e627885430b7e18145eb8603003207ba0bbc03f0e2a00440bb801503b2052410a4177802a1c540088e1d018605269ce82c880c716fc40740118e26004403182190c71047e01880351cf9018e38a80630022005401f87130dae047c0458041033a065c10a91590826251c71b86f108565044122814921b241fc75d90d3050e2df4420884b19c9052686c82fd028b3aec83f828721a5047e01f87151c3a004474b80c9273a0184278846308d60804590870105fe4ec4255854109b10046008871301a503ce36b8bd7051e4652008c7150e26018c00890d880c7005401f864f0dae023c94b818b22b2080c2e285c71c3a41ec955827480231c5400a803f0e261b5c07986f100a220043f98083002245642e4874f0a0a1404a05806309b2092423a94bc80c730842d5800f2432018c59e8353211a1382008c01100420d3c12a908d213503ce37780f28227434430a900a81e71c5401f811f002a00fc38980e722b2198c38a80f3209a044c09c807f049a0914329842a82730ddc3dc841706fa1f641f340f381e6031a08fc19d03260322079c1970185039e0088021068a0d2a069c20f0c71020e1bb898b04a501fe27482711aca41fc03f831729c6212c6e5403f802a193c27886d71e16022c8ac803f00b6530405b8217010609ec38985bf06a206a4955875f0de20d743c0813d01022e9a041cf0b002a00fc05b80b901164564020864f09e21b5c04187130352246c31c844702ee05e4331899f0de204f43c187810eee020404285b5256e29bc380804f07a2034c166906281a7039c66f904e8107005405580b72982016c045915909e21b5c0c3842903aa03cc041871307fa07f431c80d3010a132c0098a6f009e09ac0a240d389e2016c10b92b700ca05243808443233a047a041c4f100b6085c8ac825b02fa4aac12380d30a0a020c61040f38116106201fcf0b0116456400a86d7007e198c09c80bb0322398c22280f30b7e073a079c03f0dde005436b8f0b0116456409c81810852))))) (q (q (q (ReplayFast.packedGroup 6 0x50f401084150e2a034c089813d0e0e41e403182b3192e0c546794063993a0d5465b4021816e066426a94172175007e00a80190046003c72b8011167a440c38a86d700c6023427c801f019200f4a1e8021027a386c5ca401f802a018c82684f9011a0064011800f1cae004412983770e2a1b5c00f8099027a3c1c14d80b100f74eac26a8d231a52214468a4063802a0064011800f04a60ddc38a80c3007a11dc12a94e700c602647838ef91e0a350403d844f20ed01ee68c869d1921018e00c801e804351b4785401f8dae51b400ec00f00463c0200cc023001e395c37780118e261b5c37880150e2a007401080110032015405882c9278e0e0c24040198e2a0074010801109ea003c01186d700c601ec783809119ce031400c8091002a198c32d803d001e1b5c00f81ad09a2537a00fc4f5052a044417983df0e1e20c400f40218e26008200fc01f0ebd008601089d080fb00f459e919a8043003c01084d1003a0044011806300f63c1c04281ac80430074008800f002a008c01082c90156386a010c0150022003c01180631e0e01ec01082e30496291c31f80f080c7005427a800f00461b5c04582311cb2018a010c715002a007400780231e0e01ec01080c480f7005400884f5001e008c36b82311c36018a010c03d003249bc073401f853a0a549f4950f179e05042a280d7024100764e880150022007400780231cb20b2200ec6d70de21c5400884f5002a1b5c74b808b0462031c10781f52852018a008c713001e008c8588023001e1c5400e8015003e004483b81a30116038448d80210c1e013c03e844f20b20b3407940218046003c38a801d002a007c00880b7031a1b5c37890770346022c07086630cb6246c055807b0c76173411b802109d201fc1668feb1e6e117c82d407fa0aa40047e08f4505ae11548f440218b46008203dc07d00f5007e00e800f002a008c36b86f10cb6198c00f828f1cb22f0a00fc71526461b5c011800f0e2a007400a86f120ee3c1c00880c5003e183c073807d0336013c22780e100fe03ce68e884b1a35038636b8a1f230e0bec3839101046101f636b86f10cc6196c3ca8bc30bb60ed4010401f8dae008c0078715003a00543788f070cc6196c00880c5003e083c03dc34b04e21e5c5e18236803f1b5c011800f002a1bc483b8f070cc6196c01e879506ee0b8c7198bc3256203c40d68ae30c5e08dc98e80e0803b004438a800f002a008c36b803f01161bc405580d3016e044c85e80f3282211fc4a3818b033a101450f807d20f2007c1a6801d05fa0c4469e8d3f107e34ea00ec08500f608cc00e8b2b214903ce01f8011002a02dc08986d70de2198c06980ab01161c54007802301e609c411b845309a242946ed8db7109a3762079c03d06ee0b8c3dc92b115c60df4181907901c21c0c07e40e181e6038413140f39a7e345c4218d3c81e3017420b8ef881c332741aa4099809e01fe77782cd1dc900fe00783e48043198c01e837705c638cc3dc815516720222008c6d700221c5400793ab09aa008401f86f08043003c00a80230346066448d80c7051e0d942e687950f2e008472d403f802a003c00887150046030c331865b051e386c5e140118dae1bc438a800f004613549d58011217a034c01f820d018e044c1478e37003900fe00a8f0b01a6022c011800f0e2a42f400893ab09aa00843cb8703046e03f43e9908d2556141428085ab14de051404c4021810e0074a7192be803f38dc11b401d9bba376c41f8dd88023003c00a93ab09aa198c32d871500461e541bb8e4b05c600745738011051e02b483d8639022604e4070804e80231ee41be8215018e06048b18010803b1c5400a86631c961e54007865b00461b5c061904d051e41ec09c8429002342541bb8e4b00b9003e38880230022350c00e8715003e1c4c278801100b6085c00a800f0c9e1b5c23f946d03460c8200fc20d003b1c5403f808d01160314008800f003a005403f8021007e00f4377825904aa0ec40ca9090803b1c4c03f808b011a1b5c23286f1002a198c03f803f0e2a0044007864f09e2007c00a86630f6e1c54008800f122a022c04884f1003a092c04292b70dfa291c14290a3156a2a5c1fc8a8e803b022c048801d01e20a148518ab5152e0fbc54940f1841e0d2a00ecb891eba291c00e9088803f022c048805b042e00f4115862f02a2007ca3b816f0696092c4488285151e1f04078407f89e2004402d8217002a003c32786d7172a2f5c2dd85b925561bc201fc71509e2004402d8217002a003c32786d728da068c3318bc3051e05fa00ec01d007e294c1898a56807f0c5c18a8a8a803b2a5c53183111589004600880150e2a0074a6780c8803b1c54008800f122a005432784f10dae00fc00e807f23262e5203fc00f007e1c5400886d70de2005448a801d0c9e198c5e19159051e463a01fc7150022003c0d180c88023004400a800f122a1b5ca36801d0e2a193c27886f100a2465c5ca401d871e0072008c0150cc6003c3278011071e0e145e19159051e022c74b401180220054331800f122a193c00e871501e60e1c5e1401d89e21b5c1c9874b273a30a45ac8715143e0c0a008c19b001f00fc007801101ea007403f8015007a13c402d821704aa0084041d39f06f1007636b803f0022007420986f0803b00fc00880f5001e007403fc01500b6) (ReplayFast.packedGroup 6 0x176a11dc19f046f063408c41398272445211ac02d1dd108ce19f801505ea4012104cf8f041108be36e821f270e0614a7d421f943e461c12184372201086635993ee83b70f1c0d98f6111424624004800703b5085645088c511e6084ea55816484170cbc87e42018fe20eea0dec5b7037a14dca45851d0401042e27b80610a7a4d440858b20841316dc19a84f70c420be42128ab12259080e197918684034ffc8f141f985020b9a00ec19903dd006600e801883df06340f741f5859e46aa0f8c21120524b1a0f7c08b09de14f42db83430a6e06f400c823113e211049d881d3072219220eec34917fd073e40981bd8c424b2a0d6c60f03e105d61c893ea828b1e6c0a2417185c22f4a0b7c4ef037905263a98a9e81db05c447a40d98de21ff40d74059a4721b741e683d7058e0094112822706164dcc1c7837d087a5134400948d0de1005e1108a1f007a0f7400b80d927d211da009c08b007a461c1108175010e21740d4801300b1039e4cf83db023101f614f9102801f06b405880ed0336039c07680b71d9a003c77382d70292013c0b78eff039e3c4c936871d1e2a01f478484b303ba3c340c28ed30c5223d447c88f312a2229c4cc923b24964f3c29681b11026189430341dda47a3a345e940e781da02dc0078ee7035e039c0e8c19b009d039e05b8ecd01ce3c440088f13030a3b4c31488f911e6229c4cc93cf10260b5c04e816d03623c342778ad281cf3c3c7668eff249a3c440ff80e6801f003c05b814926be3c42007c0ed016e052401e81cf001d05be01e82070275003e1108051035e1ca431886dd230e1fec007915f10ba0c2c331865b15c60e4c1bf8bc311fa066c88a4149829205bc05b80b11dce3b7c766821d05963c440088f131e463d0447a867111be44e478784cd0e3a4adc27781be829302c40a441bf9dce3b7c7868f1306123c520a4c16f016e3b9c7668edf1dfe0b2c0298f1100220524789416f816205ba0bfc48f047505be0e880ed02de49b405b871d1e2a3b3478982dd037e05540cd8f0d009e03840bf41bf9d9a3c4c16e8eff0336452402788a7121a05fa0b7c1d101da02dc3948ecd1e260b7405b8edf1e1e09fc0c28ed302de05540cd8f0d009e06fc1688f4682df3c3c0b78efe83a302dc0e7c0111e2101f641e81af0cbe0a7c03e41af8e5e004439641ad816e3bc20c9c50d23c505fe80f8ede82fb1fa4862417990ba4ba20bbc4a9257a0dba0b9c2cd078e33aa0b7d24d12050556277826482a300c48d3414f80b611720a4c735045d05163cc84ac82874fa40a74141a50a435209ec61327bd04ee14f8fe881a308849fe8ae703160344a2a413986fe0c2a090c05b0a0613fc2f8802a8227049c58e4111a52e06ba086d03d06923e62085c70b095d041e44f8bca81fb04ac9dc8eb881f706ec9a991a9005103e60c68fac81eb423c41987d3046103ce0568f0a81e306fc19d40e780223c4a070c923120d034e0c48ed2819f0d2476840bfa0464c2476440a1a4ae25e491f406986d601a204cc2cd1dcd01f6267807c8123085c9c784ae810f21747ec408584be0e72041c269019d020691c80a0803f1d7400f40198992006203fc4ef17e501ee2dd840080c713bc1c4403f8dce0b6a011c63f0219008632d83ce803f1d3c3f3401d8992050a00cd2430b25003e0079106802b48e415140118e22003e011800f1cae004400a87fb214d0056011800f1cae004400a841303f9005600a801d0082006400f808b04e6008c0078e57002213d41b48e8304b2087c01282530dae08c42df827b0e2a116401f80ab015a008423a8083175d00fe00f801d0dae13d404582310b7e008c0078e5700220da41398459002a010400c8e8304b20094129927704f61c546738083007e02dc0408bae807f005400e80410032007c04582730046003c72b801109ea0da474192770dae1c5411885bf08b20964a73821f04a60c3426a908d08ea031c181820f0e1e16d411a8c172165007600f84f50046003c72b8011003a201413982650e2a026478380bf09a2429454d402187060e4c156401f802a00fc00c87150dae022c011800f1cae004400f830d00421ffc3f88805031a176407083a1033217442eb917f03aa41dc0638231046e021404086ff0b6a5014852806321823d3482f90a318d63f22031c091009e416416680e68043005400c803f0e2a008c0078e570022007c18680d320f242f403193ab09aa423403d909b015a044c01040638046003c72b8011002a00fc00c90bd0e2a41e40698041003e0c3405b80850226018c04380f100fe0082078c04f089e36f468b8dbf059a1a9482e4063802a00fc05b8113003e0214011800f1cae004400c90bd0e2a41e40698041061a20043f9841504b2088c031809100ff05cc691407b81a601041868215010e01fc03d4091810a018c0104087943e4cc493b4063810202141f690a50ebe082427f85b4804337646db8847010d007e00a80190046003c72b801104a6007c0458415004213e41d0813c8043008c00a800f1cae004400c825306ee007c02092bb22062cf4045943d0042041c20a93fd0e2a031c031818d0ba2175c0ea9077046e01fc048804f2162039e2278d1b108a347a048c0fb1dfa312a03fc04f059a4162031c0150032008c0078e570022094c00f9165167a010404484b10fba0ddc95d91030116)) (q (ReplayFast.packedGroup 6 0x1ce14b816f03463cfc0278f57031a067c7958f27280203340c18f391156287c8938072852f05bc02081df0de602e47aa8e871e9e06340cf93b9098a3cac0ac8f27019a47cc7a484d904d6143c60a8651049217647ab938704f24af412a4295889a06cc148428f8062130c605416f82de3f1c142c18d033e0a141478eb923da3f2a147c28529fe091416a82e104b6461c7dc42859d223d9c9dc827b806254020b7c0b9050a068c02780b904f60b740b790cb031a067c7e58f9703664ed4066812920c222841b08a1e82df068c02780b904f6113416e86f3051e06340cf829502563d9c9da91e91f0a184c0b78f9a852b067c0c6805b0346013c22682dd0172010404586f3052206ec0d98fcf02de13bc1838fb902ee0b349438bfc85232d44094428faa0606340cf8fc529fe3e4213dd07d031a067c7c594ff1f7d091674d8f67008e3bcca3f4237846e3d547a78f350caa12fc0d1804f04f6067c7934237848a08dc142d0c9050a067c7ce4285a1060b74083818d1fa108de0d1804f046e41f481d82dd051d08de0d1804f050a0b7411b828f84fe0b445a692d51212002446e9138846f067c11b428b831a3eca142c04f2056195425f843b04f700dc09583490a1e124c8c0800281c706cc06680e284eb06cc7e242458172067c12281df02b23d547438f4f1e6a136479386550666106c13a42458172067c13d82451f2e3ae47e391ed04c706347e54245833e0a140c6802f008e0914262915104c622540d9891312da3d9a142c4d903be056475f8e910256143c7e38655182a106c60d427b833e40ec11bc18d046d09d60ef8f551d0e3d3c26c8281098a04bc660917b183509be26191ec84c74ee426289dc84bf06340cf825b9f3e53fc7e942459d7e3e747e88fc723d908de7bc94ff1f65077609581dc842b011c7798b68802f005c7854133859e47d2076c12b0a1e03b200bc0d1002e2222083c1b30306315c04e401781a251f400b40ed869203b40f2401783be255c06281071d9a04cc78880171da2080c77382e103423b9c0c4804f1da606cc1e382150139005e14c8f091c3a387ca7f8ed3002e3b9c1708373006a3c24287812b1e1e12fc0b984930ca21c841298f15076e0d1c30b8003116a160200bc99f04420bb400b4235854e05920b9c50f129a252c47c88b122e6000c00582b707e20af2099cf0f1e1212fc7668eff258a014c4aa88a91e2207fc04d93711dcd041e7878ecd1e123b7c25f8655006e041c778890304fe091477f8f111dce055478681bb28ba184c45088a7114a244c442897509264c0c35841079e223b7c01b8f0f0caa3c2425f8ecd020e013c0d08f091da2143c249894b116204660c1818f1da5041e78781071dce04640f28ed111ee1fe40c494031da5041e7878f09097e19540838eff0e42055478a83b71e1a185c22881bb102a214c9b789d6820f3c3c9628953110a1c841db86ac81a3034409990c51ea2402c05d907f001e3aec08381911f31041e260810682673c2c068c173046a3b6412f826301a2031a07cc27d1fc503460cf8f2f04c63fe416e8f6f01f2096c02d803904c609d47978ff905ba38e471d808b0de613bc12c8931256e150c11b829f01a2068c7f68307009e0b34808836904de04cc6184237a0220994325823709d5096e0cf82631e5e3fe416e8f6f04b603e68068df501f1096e7b790090a1e098c13a8f2f1ff20b7471c86f309de24c495b85430d02096c7f180d103463fb4183804f059a33ba12dcf2f1ff20b7471c8e3b01161bcc808826504ce0c1c6b087890346096c6a74275899a031a12fc25f1db109ae01a850f019a460c249425f9e5e401c12f82638e3e404212fcff905ba031c80881a32292229c486804f1ff21c7480a8421203e4fec7f1935f1fd908d60cc82351e1204ec2608e8082c30584773425b8692013a11ac199032a05cc09d8e811e123b44096802d28fa3b340238ef11dc201ba083c047020e3c920b9c173218a3c2c8698f51201608d475d84c50176097c83f423582e604ec805417384b63b640cf900f20123cbc7b782631ff205cc11a8e9e82e7403c7978ff92a06401c16e808b0de609ac7f181a3009e06347d68df5201a05bc12c83071fda503c0b9426b85ba00cc13f81a3009e0b441a48ca1063a0024a39890884c73dbc807900901723a7c02384c5025a00b45e58895031a01dc5c88fac84b7065412d425f850e00c4774425b83323b447668f091e1e096c12f80bd1d02011c262812d005a2f2c4ee88932252026c1708ee71e220554078c0f11e19097e778800f1d0208d614384c50469096e7878f091d9a3b4477f950300a612e47788e9d12aa22745e580bd1d01096627785b70461094636f8628848f023417b415f865243f20a2ca1f230e004c11080878812021c1284139a30e0884043885d027104ee05e800e823319540af40ef859a1122068c0390276133402d8145053e022c110899f27fa2b9c06880ef28aa0ecc08c82970d0a24c49f184df07a62d22071c1e926d2038a06ac1a30116088456086e3031a03520b7c18d033e13bc02d81a30b6e08840b783a7048e24e425792270d1e0b041c58b58849b068c0c683a6810b0884042424b9ec223520afc1e526aa057a122c27f048909260168b3500e9091e020808b044208ee11d802a845f0cfc1174245843a0b2ca64423da722) (q (ReplayFast.packedGroup 6 0x4ec438f848280970b3c76f4049837203cc78580ab008a01240ac900b1d7604bc292817d04521c740ae863d1845012675d8f0b008a41fc805819d009e113406e812f21ae130410b9063083a061c16c84c12016013c226812f1cc239947e6862911ea23dc9808a2711b224dc5b4807503d20e7c0258049050609f40da876f145d085e7338081207a0b4413e80751136243410b42299f8e136460a421784fa0c8a10ac4bb1e19039603b88f301c900161438215000a532210ac2d9050e0c74a64890b001228aa0e9c27d005e289c46f9347288906e67a7814f828602bc7844143808a04de784907d011a397c86690c5026e02b404081a3201241840c680ab033e013c16c8fcb02b203f41e382cd17fa30040538106826f3c2483e90cd2076050c830813701563ae20a1cf09218a40ec056900920fa02ac13b819f02b203f40a182d12779050e81d907d1d7209f486390cd17de0aa4a89871d10723034867407d8cbe01f2098ceab23d63ee2077c0d51f3103b67b78eb12019016e008805b21a9039e30a845518e10196445936a80b749d4008805b1f3e019407690e11e22130c07340ed9f3e3c4400990cb0d06019c9e680e781ce47b45ae40e7a022066486a40659e22435402d8f9f03324374018901124be130c87080650e324212031c6210a7a03b40c6806280cb0c3c19e405b9d82016c941806521a9037e0298fcd019a06cc8c48f6d1142086c46291cb058d035686891f91f990216066925a80cb3c440079085215a404402980652086021427a85b704c20ba48344085801e40447cf90dd22ee4efc4504065a10a068c0278065010a063483480871fa5019684281a3009e113486e80d501de41a202dc0e71d8213c402d89cb01be132c8fe8559029e01949418f111f3e438484290dd2086022c01c865521aa050c0d18261009e16f409883c11fa5054613d8290828708a411d40e7a5163b04278805b042e12546a1803d01be053c2a0814302a21b8c17d80e7284905467cf91fd1e2241a486a908521ba0b5c6fa941881bf004c865405981be3aea009c01302a2435c009815100b23c4a0a8c01121aa3c4402cc19900b1041ea0781b9046103b6045824e80b3004c02c80ed2025018e2db84f515624a0430288310e12018c0e940ed80b20044808408f811e16f4118405980b203b40a8819f020d076e2869222820f016408380131f4253fc7ea405780ae08c2083c059020e054600990d6820f0634076c05900263c4a02cc01100b1021e16681da80b3435412f8f108027004c1534017943e461c11080870271004e3798151012a01641838013053a0a5c16e8235055a0a842aa8017046e068c38e804f084211fc67682cd1f72041c7c2405980260a5c16e8235002e004c14e82ad0aaa025411b8f4301d9005e7e681071f31004e14e829705ba08d40a886f3012a005c00983070aaa1494831817d0316013c1668cf080270a7400b82ad052e0b7411a821502a20a84379809500b215542928f9902fa013c75d812b002640f41688cf1050a301a14bc2b3052e025411a81511f161cd40838fbe8567054483f8017812a15540c68016852f02542aa8017046a08540a886f320fe3ab414b824d01d908d60a886f3012a0a740ce82b3046a0c1c0cf907f05ba0254027841d1f9a0ad6226829a846b054414e82ad033e41fc16e82b3033a0a843798095018e3f3402780130366113411a903c8567061c14e42ad855a0b7414e90d5033e3e7c0839418855b0544842409d8e6a027214bc23720fd0a16a3d830b071a09d61be815a8253452413a812884f706cc14b421580ce054404a82a1018d057630b90d882a30574153829d02a2067c0c3812f04f63f320a8c29d050a05440ae82a70e3e0a842aa806702b202540b784d90a4a0ccc7cc4151850a0a740ae82a7025e019c15080950aaa03b481e802f0982054410a89dd21a20b840d990631f9a1b740c3935702b214940be84d318290a9e04a855501a10a1614e815d00ce0a8404a85552022499486a828501d9057614e82a7012a155406880b91d76067c0c68e911d36060c06681b3020e22ac16a82e1224e3aac0ae8164854f0a7405c82a682d3449c4768168853b025414e42a7812a15540768eba8547449404e42a1812a15540ef80d080b34ab402c401f8eaa007a112c22505d5018e1c68062840b003c102405f89ee017a14ec555002d05a68949127013e10b40b4429185564032131c0d1002e03b4148826285331134168831884c7098c75c81b323d622840cf88c51ee63e5a148c18d03463f2c0d9903b009e02e483e82dd089a08d61688a8681db034400b823701da08d213dc4c104f5096e017804704fa441211ac18d03be031c0cf871f04b503f69dc80fd1d2103b611b80b90522063439a8235277a046c2268299033e03b214dc3e903be06cc61e92f319d903b61f487350de60c1c0ef8ced25e630f40d98fb901da3d9a14cd02703b63eca11ad02b209e068c0278afb11ee23e43fc88a7046a06240768f8a846b3efc50c81b304690a4605c819f0346013c14c818d089a0b7414d82911f3e3d9c8f4871d0c2e3e8a148c44d05ba04ac2878349020e0a440018fd3037622ac7e7912902aa45247e2429b9ef2041c7d942998346013c0ef902b210a3e2c01b812b0692063438e8fbf0842038a14bc1bb1f9d08de11b816f1e9e) (ReplayFast.packedGroup 6 0x3a6c93c87f9010902760d1804f031a1c840cf805b012a082c0128227013a3fc488c8ccb03fa1d0c17c805d07c609ec6328c3f07f63182050c8a1114601dc4628a2701420b5417080b903460634027809b1d920f140428e9b0e3e06d47e840a191e6237403b8033012a08ac13180b900b6068c02781e50692063404d804f0e42067c115820b004a086c113809d1fe2194488c81fd065e08fc6a883fb1a9902760cf8051017602e43ff87f10ba2175c2ec8293013a1d7c1ca838302ae29aa04ec01f0a1614ec27d409b9d5608447dc4059a1aa506486a819f1f3e033401081a3009e06641a4901100b23b048f58c570791016686a8199202206cc010804f00b6439c05c908505ba11341b68a868043028401090d51e220164808818d1fa6026c09291eb054e421204dc0a100424354788809b033e3e7c020818d1fa6033411080592022004c8658e6f00b6025445088a300ee2314513895124b243740f790ad00a60ab476080b9049a0a8204dc0a1004201648088f1121aa068c027805b21ce41a4170819f031a3e7c7e983c703660a8c042405981420504010c05b0026025402c8f0b1c3a3c4c70f8f0901361b7401f809d0042030c37887d7016e3bc4007828f1d0102de101809a804300848c3409d8136016c8c38095013a0086010832f02f1027602c8ed91e16016c78980131e12026c01f918705aa387c70e8095016e3c5406180c10c423c348f7809c8187087c36e87ff0fe253ec3af889120ae52dc27d40c1943e461c21b91010446176c1ee8a0c816f287c8c3843722021fec316948b0682088a04ec0591e1a06ec04d9467230d00fe1108e1f1c3a201495681a1007e0a6c7698ed11122088c0cd91e30c1e18b476c8f0d0bd23c5204dc0591dce016c02c8f1305c2004c7848095010e1c8478a809b1db2030438f8f0f05063bfc8fe82db1e19026e02c8f0b012a004c78480870e423c5402d8f1305c202f474080470136229c4bb871f1e1e130c0ff8eff17a61be40e78f0c810f031400780c280b3004c04a805904c24314068816f0346067c0c6871f009e3e5c7e58f43019a0a2c830405980b6025404390d7016e013c0cb819d0522062c8058f9920c63f3406682e1025206cc6f880591d76027486888a323fa2544853803510ea3db4869821b055d02de043804100b602541f4815d016e02ec0c88138816f016c04a80b70406031a05bc0b70289057602d808721ae418c0ae80591d7641fc20e80b7201611340b6913d11f2229c1278ff5042743440c0d1fd214d05b600483a482bb016c86b82e1008e026c45088f302ba02ec0c0907f0c523f320aec05b21ae0b84023809b114223cc462900b0252061c7e681b302d904a604a8067018e402c02d90d705c2011c04d88a3144e229c4bb8f990e3e00b40938fc302ba434a043c095034606640cf818d009e021c03380c70e3e0144101806700b604a47ea8fb91f5a3f4417084c3048904a602d812920263e8413790e2825304a40d991eb1142228c46288f3144e05b47c281b520cd05b61e382e1042504a602d80951fda403c07684c303fe007480340878346013c020818d033e066402d8095047a02e409c808720263fe47f68fad0c5205b447c900d114e47f47fa8128810f025402d823d017201040cf81a302720c1c027818d0332021c7ea8fbf1f721cd422682cd19da11fc9798c3d0e3a0aac7e894d702f9021e020819f0346016c04a80b90272013c1428f8b010e3e12142c041033e068c02d8095017204e4027818d019a0a2c835904f050a0a54267865f053e048c59e8088851706cc04a805b060e0f1c0b287f9114a0274843844d05ae0a2a04ec09501390a1602d809520d6419c39a82851bea4192157c0410cbe2f1a11ec1a3009e06340cf8199012a031c74f8e911d3603340d9820300b63b0c74d8eab24f20b849bc422391220eac44892ab047901e601082230cb60abc344807904a90b6e8f78efa85371d643a2865b29490a2e166829a81430284009809500b63b7c71f9043207640f40cf801d1ef240dc16d8fe305be02e475184b723da0a2a16fc2db1fc638fc02d8edf002640ec04a903d003a40dc02981a3009e067c7bc90452056451c45088a3118a23cc0c68fb3019a021431483c5204e1b74163821b006a21fa16dcedf033240f2050cedf208640f40cc903d207e016c8228edf1fc60284815945d1142231416d819f1ef10b6e7f191f90515028681f8fe300b6411481e8edf01723a8c39090470c2a028414542d38846180c2e087d104610a0e33b8282859325dc9f642c585aa0b847648ee685833c3c77f86930cee35ec1948ce0857b23e44538f248573529c88c86f0856723c415c42ad805a049c8f383c8854f02e476042a180b6439c856887521c10a767f19007295a403a14bc2dd1be505f60be8fc48523067402086dd230a287c00b8409064e2b9a142c0b923fa413ca6b9058828b00e405c814485070b848f8902e82cf3a048fe8efe812f3ccc0b382d5012d0986009805b2199097e36c8649189e51ec044424f9df651741709050847718542f442358a2a52da114c2f9225906d6261947e825304a4803417d9d3647f47e7415d80da1a8c37b412580b6439c79282dd1d82004c8658efb225643748fe90ac823b4fcc09240499ea233d40244075a73a13cc9ca949305de10e40eb8381023a)))) (q (q (ReplayFast.packedGroup 6 0xc1c7ab8ced0e3a11fa023c013008d0196009804b002e3d447a7800f1e5e01cc029c0471eb1005e0098f5700263b340098017033e3d4200bc0130072019479c804b1e7e003c7978053009e11340088f27002e3cd404e82d10692008423f8f51031a1fec38e8f2b01423fc49c181b724263d4c17c937c80cb004c008804b05620c1c79f800f1e5e014c0278f51033e3c9c01a806500d706347954065802600447ac82d9059a113431483c72776510c06688f705663d4c45587f90fba18848f181650a1a473c679405b80263b32029c0131ea2068c766404b802602e4766404780223d5a017c01308210096169823080430d2467f401f89ce1b6436d86eb288d006e15c8c8c8027008400d8f110026025404340139e1600bc76c804b01e23c2c0178ed9030a004c7848f0b005e3b640ca8ed10336013c1a4804705f200cc70f8e1d1da603341928ee70416009410d822710f6007c3af88ab0fe2064c1df404b8e423c5478580131e1200bc76c862f1c3e016c7898e1d0456012c17c819b032a0d9c0278ed100660d2402381331dce1b740aa822504ca014c0c28ed300ca086c11682c3058e057c84b8ca90e3e0b545c48ca710820b02032c05b1e26033443f88a3118e027c0b283c50589014e61f8d03038a072c30083971a1211cc4248cfe808f004c784804700a6059a025cf0d1e1600bc76c8f1500ca3b9c0c2804a80cb00bc76c805b1e2605c44d080bd115239fc740404b9e1a3b4c02d8f131e2a205478580131e1200bc76c862f0dba02fc025819b009e06547688033019a0d244af8169012e2314455804700a607cc4b880e91d023bfc2f5850d09964a7a025c6dd032a3b440cd822b009e0d2415c8c66805f016c789809503be00bc77f80651da606cc3908f1500963b9c36e822500d63c340ea80bf0e3e205478786930cee3222035c04b1dce1b7403281df1e16004c7848e1f1c3a0be403581a50a3a501c10091e280d73c2c0258ee70dba019476981b3005e3bfc02981a11da200cc06680968097019476981b3005e3bfc029805b1e263c2c115821d05c23dac925804b1142013c0d0839b1da10196785818f005e3bfc029805b1e26013c0b0804f1e1616f40178eff00263c2470f805b1e26387404a86dd0e42090c1128f1509f6114417c82350e3e1a4c03293870dca43ea032c71f1e1e19dc17c86dd009e08ac0c48ed106ce01ac1a4832d1b1500be0ef8f0b00263c2470f805b1c3a00bc0278065010a3c340dd80b7011e02ec7738721017e3c5422881891e1a016c7898f15102a013c11580951da20d240619119294e4e1a061cd9108c2319a05dc05b03ea3c4a05bc05b1e261b740fa8ee6810b415c114935680cb00bc02780131e12016c7898f0b1da601940aa91fd037a0214768406580ca026e3908f1480cb3c340ef805b1e26004c784809501f608ec74080651da100be78588050e423c5400e8ed3005e01660d08ed0805f016c78980131e123c2c11d8f0d23fa478c0ed8e80803b063c785401b8042016400e802f2016026c05c8ebb008e02ec4518a270036067405b40c183163f3200dc01d0182429c05d88a111e600bc04d805b21ae013c0f2801b20c502de7cc812704820a0405b401b8dba089402780b91d76402c00990c500b6082c00d82270796434407d872121b1030600e809b01723aec02d90d7295a02da05dc01d005e402c04d80b91d76016c86b91eb22964d4c7e682e121a2061c2e190631f320a4c27790a723e602de38f90d281370074017900b00b6435c00990c520fe026c75d80b728ba452410940b7803a41fc04d8ebb00b6435c16e802f2016004c86288a1114e2314479890d25c2418c36e8b4d009e06740c58f9901de00cc06f81808137016c00e90d705ba00bc805827d04b63c9409388a71f3224340ce8299009d00be02d801d21ae00bc83180bb20fe003c97082bd1d7500be05d805b003a435c115809520fe003c16e8ebb0a0e09f40cb804f013a04341688ce90f1e323200ec09b0346013c0c6819f033200bc02d8013003a02dc0608fd51f963d9c7df81f5010a0ba4155806702f9030605b805b03660a2c0fa80cd1f4102de04a805b060e41ac39a904f1f720b4415a401d8136068c027818d033e00bc02d801d1f423e2c7b382dd05a211340d98a86803b08ac0d1819f013a48e404d804f031a0664017805b002602541a480c11faa3f2c7df82d1089a02dc14b8151003a3f12060c1a3009e0d24019822b033e027436e809b031a06640178095036602dc0618c3f0182318421083fb0ff63192061c01320fa48e402d809503c2075487e801d04363db483b40c188fe4bcc3fd86f118ca101c1fa921318bd02de168844d014330fc9798cfe813b4464a538ff08137068c027818d033e0664017805b002602548098e391ede40247fc8fad00660d2416e82d1019a37c480685b7003a401c8a488a100ee0efc14b850d21261082017c0bb005e06347d680b91d3e004c804819f00b6404c028822b012a03b400e871f053900be0cf80b900b6026c7618fa10e4200bc09390eb00b6068c0c6804f1faa0d2422880e28137067c02880b900b608ac04a82630e4202747488fa30346013c07d8f9b003a3e44a56871f1f39021604288a100ee23cc0f2809a813b02541158263017202840d1818d009e0d2404e808582620b840f2914b11ee) (q (ReplayFast.packedGroup 6 0x1c748834900b200bc1f481df031a3a6c01b80111d860ce4755827719fe3af414681b7287230fa01bc04500b1009e0038003015e0162003ce810007005c02a808d0006097401c8e1c8007005c0558017005e4ebc023851b0a2a001c0678002800f387c8964003808e0fa40ef81a5002e02cc02993af002208ac6f6808f014a029c0018ce91e263bc416c8ee68007005c0ef93af07d2069404784f3008e17542e780b300a600dc286811d078a0f7403183ff126624d44a788af11be3b4470f8ef11dfe000c07480eb1122048c00386510caa1b9478786710d7a1aec0134063802e02cc2268ef080a70b44778400d80b602dc0c680b700c6005c02c80cb01ae003446388af04224ef2006c0cb00c64ef48fc80c31d52014c1e380d1078a033400b8059024e1b740aa8073058e013410d800c80c7005c02c80cb024e00d405e80630176143c260805b034601040c6804f01ae03349a5826b049222ac3288279224e11dc0b583c701a1018e05e801700b2032c09380a100b6068c0c6804f01ae033405f806300e6191c44a8077118a0f241a38ea9078a0f1c0688ae725260c9c06340bf8196035c066804f0116005c02c8127018607548fc81b7118e449c45788d3079222b41fc83eb07ee314c5f58c4101da45fa031c06303dd01b625893ab017e490c86d4033869200cc168827d024e03bc00182391162002444c806c81df049c47088e31162226ca508007048103b60208221021e35240ab83bd15c5038e6009213180503867c78f0a8027004c0dc40498026012206fc0130381035e0098f2a81a3004c79c40cb80263c9a062c0131e5d030e0098f52817f004c7aa40bd80263cd205dc0131e9d02de0098f508143004c711407380263d2202cc0131d0d014e0098f56808f005c007802980224eba007c0651e16014c0278065002e02cc0078055011a011c01480dd034a16f405093af04ee090c78684f31dfe016476f834900e6050c09586130a1e12cc297857f000501ce03e8053009e019400b808d00aa011c059800f005203740d293af00b23b7c1688065002e011c9d782771e1a3c4c029804f00fa028422680b3001e00a406e81a50b7a424c78a847f102a01ca050c065002e02cc0078ed88053019400b80b3001e3b640328029013f034c7684059807a08841d18a1e80530194789806500fa014c02780470142016400b80b3001e058c0d280b7089a027c48388d31c3e3c3404181b71dbe00a478a871d1e1e02e613f8322816f005c1688edf1c3e020a04fc921129e449c00b8055011a014c03280b3001e058c0d2803b00fa028402c8047009e387c7868083036e46fca488edf0196002c01580b70286052c08292f1013e238446c93df0052183c78a94370b5e1c7425884cb0a5a3c3c8998efe813f052c032801700aa44e404f93e71e1d02de00b8613027a4f949db88d51dfe14b446e84f3126244e478740a1808e005c13b93ae808f01940238ee6813f086c8f0927c80a701f402380651dce014c9cb8ed080a7005c9d78e1f0166003c70e806701ba014c76f802f012f005c9d782f51e2602cc0078ed904ee063c19f8f0d1da619448fc80cd0476232c4638f15110a22bc38e91731e1e40140a1827f012e132c89140979e1e3bfc926942680a70bd436e8055011a00f4110805306ea3f7401592dd053651b406b81e2812b461c053821e80fb019400b80b31de101ce05f8d1e808f019400b80b3008e3bc2035c617282901669d78016808f01cc03280170166003c70e8ed91c3e3c4c9d7806b1dbe016402390931f1e01ec27385bd0b723c3476992ab277651b4027404780b201940358edf00e6005c9d780b3001e3b64023807d1da606bc00b80b3001e3b6470e8055011a081458482f71da2048c58e8f0c80fb01947898f15002e02cc0078ed9008e016416c93af1c3a01cc046818f009e06bc17b8f0d01c24fea02cc065002e4ebc78980b3001e3b64039814300fa3c3c02c81ae810f3b4c00b80b30286003c76c8ed1030604ac45788d72529016616c8f8f1e1a021c76993bb036e013c0f58058810f3e3c7868613097e06240c78ed1009e00d4095850f02e60b3422680e5092624244b591f7063501f600b93af0e3a005c059814300ca01ac76f8f1305b2003c76c80730562011c03e80870312063c768847f0256143c6088d5b28f64fd413a830480fb005c0598065001e3b6402393af0cbe0a7c01e8e1f1c3a015404682cd00fa094c027943d06b20d6c1a9880528da2f0c768912d0bb603dc095850f0a1618ec608854502b5021e0328ed3002e02cc0078ed9008e0b640438ed1030653ac459408780ca3b4c00b80b3001e3b640d09401009d01ae039801700ca4ebc78982d90166003c76c82cb25c2455c48380871e1a3e3c035408780ca0b2c10e92e111ea237c89c8f0f002e4ebc18480858e3a3c52039c0651e1501ae023831e80cb02ac00b40538222069a025c2d11dbd011e77884551e29005e0098ecd00263d4403580131ea24ef40098f51033e004c025800f1e5e005c7a78f51008e019479c8073046e014a039c013008e3cd4793804b1e7e003c7978f5705a211341f4809d00421c740fe406580263cfc79a82d1089a0f1c0cf8f27025600cc1a480cd27a20ffa023c0131ea2067c009804b1e7e003c7978f510346013c2268065008e3d6412687350806) (ReplayFast.packedGroup 6 0x12475d807d043202bc042405589ee0da2015d3bd00aa1b5c27384df001a013c056802b00fa31bc853907f001a02b40558ebb096e01340ce8f992016049c01890d7011647cc03790d31126226438e894f11b2436424d84550a5a06b4012407d801a02ac75d80ad033a062c041402b801a0184055819d015a1b5c02486d909ce137c03e9201057e0f2c085848307220dfc0ab80af035e0034030808b00fe216c09f8117012600aa03ec00d01563aec056819d00fa1c8438e8085a0163e6483f90d3024e2e6444a818b118a035203ec6d7001a02b40ce90d721b2402c7cc90d104760302039c0af20fd015600680110092013c02a8073273a132493491230a761a0435986f100a20532039c055001a02ac75d819d015a022c0c5807d00e6020e8058f99214e035409388c7144e191a03ec0110e3a1bc4400807d00a213dc11885bf0062402c7cc8e671f9a429c093875f019a013425b8647112a224c43e894f0436412a03ed0d720163e647e690d104764362039c32b0b7e398c733866e80ab00340558ebb015a067402a818b00220124006808b00e613cc934924329de08c2039c01121ae00c400680af00e63e6486991f3214d01ce8078ff9287e401a02ac18b001a02ac26a939d00c2022c39c8231033a02b4008804900aa16fc15f853d0ea201cc7b48e2b200a190c054837f0ebe17bca3187790b5d01ce00686f10ffa016605781ae80ab01842e490210e8e1d7404892270d1e05d4054403781de00da006c0b70332067c00680c4807f0134018844d112e01c201ecbef01fe300a01bc2cf25dd00be0088017258e07c40fc88f71c523e743fc82f728123e6a014c1df0351005e0038017015600a4001801d009d00a601e8029006e001c00b80b3008e000c027802f0a3a00fc7898ef11dbe3b4c7688f0d012e47e477388cb11f24b8201fc02f000e005c01b93af008e023427b862100a616dc1b486d915623874448403d800e005c0598ef11c3e00a4789803d04d200dc023850d011a000c02781df275e3c2c01f81a10a2a146ca52829b1dce3b44328865f0fae099c01a808f09e6124c77f82c9129900de00380170156001c00b80b30052050c02480370006013c7688ef11e2604ac9d780551dfe01644cd88d712e6063c76993e51e1a09dc77393ed252a0214787405580e6001c00b93af1c3e02cc0148143009200dc0238003009e13cc95b9269046620447738789031e001c00b84f3275e3c4c0598ef11da2023402a8ed3030622cc47c92e11dbe00f45d0817680e7001c00b93af016600a40a180371da204ac02480550006013c25880731dbe01f427984cd031e3b4c0f5826b036206dc32880a91e1a0cfc5f3843f15a606ba03ec007002e4ebc001804f00e63b7c0148049100a3c4c0598ef1006e3b440a1804709a201649af8ba10e3a197c4cd8ee706b63c549c3939105b220445e993cf1e1a204ca59808680e7001c00b80291e2602cc77880371da2050c0248003009e016447a92e1012e3b9a02cc003009e22bc08c4037800e000c0278017275e00440d08048805300a4003cebb0006013c0d18e80800700dc00180071d59000e00180371d46385402c830f008a01cc75580811d0101ce01b8059061e01140088ec305b23aec740818d276a3a6a01bc003002e00bc9d7803700fa1134032803d002e09a4023850d00aa0fa40ef801100e6025404184b11da23c4c01a80991dce0b64047829f0112048c0728909063d023e70f84b10022005c0468055008e4934279812102ee448c047815304bd026600b821f26be13cc926408381060256032801701660fa404a80268107005c1f4809500e60194023850d1da200d40088f131c3e01f4226801704d2015405983e91dce0b6404184df09ce1b6436d8891026e04ac072817311aa24244cc8493013e3c3ca0a929503d2183c3098f1503623c349c58a671e620c1427f826d0131027e37b869d0635020e0398065008e0044789807d007a005c046805507d2014c78693bb1da6023c2798eff010644f410d802b0a0602640f38f0e813300f432f829f04ae4ccc3c48b090a4d020e0088f1305b223cc4cc93ed1e1e1c745e98f1480e7019470f804701ba004403e8065002e09a41f9808300a63b9c7898f0d2776027a031d39d1cb100de0328ede804f026477840038006009c75d8049005300a400b40278006009c00b80ab006e005c02393af0a32148402a808d0076097470f912d00c613cc2e7823080c7005c02393af0a32148402a808d0076097470f912d00a63c3400880b3026e3bfc0bd80d280a70234198403980aa023412e84f3273a4adc12c82670d024f5201bc3e90456011c6f680170166014c1f481df1da23bc4784834903ba11341ec8cfe804f3b04013818d1d01009e0088ec31d36001c75682d1089a009c755833906923a440cf8e80804f001c74d80031d72016411583e904ee3af40138eb32452444a013ce9b00b209dc75e81b71d72184c2798243004e0aa4205803705e23a2201bc5cd1869009e02c84f3048609dc75e8ead03be1c743ad8ec50c7611fc17880e6800f01640578e80800700bc001851d008e3a04017819f000700bc11583e903be000c02c8007004e3ab42268037031a529c1af8367075e37b474d838106fa1d0c8f1804516b2075c75e809d036e49e463440378006009c756844d05a2))) (q (ReplayFast.packedGroup 6 0x370c6dd86390c7616940c48c13024e3b42020c07d1e21007600680af003900f60fb800c806f01f4a3e4035816a0032014c07d0e423c42013c12d18590086046800d801a016a003ce81001a02b40038e9e801f003c02d800d001f03cc0138813001e02c40568a771e263a0429680211dfe02d425b8ef1008a48d413b89531dce25dc9e74021804e0084007808d00c202d48b4804500aa20d2013cd6901e5008601080ad1c39008601a81c90c5650a400784f7004200dc02480130b6e02b493980b5007a009c1328c1d00524bc4020804300d1010608a83b313d900a6106803509ee07240078037009202b405a803d004e099460e804f0b6e49cc3158adb005206145c44029809201040094027841a13dc0078037009216dc93980b5039202b401e804f004e18ac56d91b3006a004c0208029008706546f6404180ba081c08085d900d100f600780370336012201bc037015a1c747884037816200a4010853d0bba077c0e4883d0c561554910853f0a9e161c01a80b508160aa49d58cc518662fd465f83ad021218744be897b136227a4466930d020604d406f8ca5198e037420f8725196900d6a158021005200dc01a84ff01e60724315942900a60144114403589fe00d429140378052008401b81c90c5650a400784f70e9202d4a15803d00924b441328381071a0e449fa805e807b02d40568ef1005200dc056942b05f2147c058871d1d76003c7898eff1e1e047ca1f40378052008400780b50a7a012401b804310221e143c4804509ee16dc93981c9164202d4007826522c2094a01bc62b039213dc010853d001e02d40248adb104a16dc9398b210a9200a427f9429011a4b6401b875f0a4201141328185060a036c7654037804214f4007804900521d1401ac195102100a605680b501c20112010c1c90c563ddc07940198e3a4aac06c400f81e602d404682730089002e000807d033e41fa004c001033e000c039800c8007003405680032016067c0004003800200cc001819f1f9900160cf903c800700ac0008011033e500486b400180660044015800d004202bc05680011ede3e847c28f6728023e2a000c02b001a000405680ab000600cc1f481a9015e07640108011006a00147f68fb9209e113408990650012225403b81832696053c286820880130084002802b001a000405680ab00063fb40198fb9015e413c226811320ca03340938e4707d206a40ec80110c8e2e6482c906700321c74009906d22e64da403540058056003400080ad0156000c0198041015e00440028fd51f7e3eb422682cd001e455c89e80090016086c9fd8909121601dc51382ac801f00447ea890727f50016015800d015a02ac00180af004200cc00883e901160f1c00290872026113416681270226437c27b8369020e038c5b88d0a800b00ac1e3800d015a02ac00180af000a0b347fc8127001e003400080af015a00ac00282cd1ff20334055800300660fa40d481d900221434287814f00520f241fb811304124202014c02b078e03349b1400f819a00d49b1917c800b00ac1e3800d000202b401a80ab000600cc1f481a9015e0764045800f024e00a4002917d116622c447c889929760aea002c08b001a00ac00080af015a076401983e9035202ac00780290006049c02080110a1a143c0a78005163a4eec2108e4d0ff618b403d871d00f2088a002c02b001a000405680ab000600cc1f481a9015e07640458037007a3e3c840800521b500f602c800c806f004417b9401210100a6001848b002213040a784c3024e0f1c01a88c322fa01b445982f711f22fec840400f80560f1c066800d015a02bc1288ff88007000c74f4001804200cc008802b005200dc0178fad1fc63fb401a92c706920b3c19288f5115e237c1df80010a1a003c74f403780523dbc017c0ad001900a60158033004200a403e80032056413c7df81f11f1500a6045800d005600cc01081df07d200a4017800300ce0c3c226811b006e11fc5b8803d0e3a102a01bc02b0042046c001844d0116003401981df07d200a4017806700de0c3c03381df0022300c0ac92cf1922102c13e82f7010900be001806701fa049c7c28f67005e3de2010c03300560fa400680ab015e0bd403f809d006e077c041802100560fa400684f704ca06a2010c44d00060084042cf791f66044c81f4021889a000c0ef83e904fa0b440108f671f3606dc0428c911886544c5b682a4810b03fc1469439185d00860ef83e90692008407f8c8c8107000c8158fbf20fe3e2c13b821121024f24455407f8dba00ac1f48371001900de00680ad00560fa404e800d015e1b740558ff91ede3a7c7f1808906920b4400d82a917461c742108cfe80670034056818d2016061c015800300fa063483f844d1f32049c01b818d1f3200ac001807d20fe1134733800d0102021c03f903d021a03bc01982d102fd00de03e818d20fe004486b800d015a00c40159063083a00dc16c804101060212044c0f91ff1021e03e818d001a02b4015900b1f3241fc0938216810b0c64484890b11e6289c5db82b6810709e400890d720fe418c14390d30cbe1c7412a90d904364b4a01bc03700ff40f413e907e806f00c48058f99207a418c086803680fb02bc006406f9c5a38fc7148e131c7207c4722402b80564ef402787f30db61bc4008800d01560674056808b00aa) (q (ReplayFast.packedGroup 5 0x6e77f82150039003e00e802b001e18bc78684bb0025006600c820f0055006600580350e3a3c5400e80111e26387c015800f00f63c3440a80190026081c30880268033004438e8035001e01ec028801f00d21aec3408077041a00a2005cf0f00160094001805b003a00ac01b8ee70dba006476f802f0336013c0108349003500de0c28ed3003a004478980090356074200cc03500b216e42dd806b00a2006410f4025804a00b400e402580223c4c78780251dfd00ce0df80088063003c0154017802e3b62017c06700a9001e09d8006804b002c89f40218096002200ec0031da10036001800080170a1c004400580de01e2001c00500063bfc0028003033e429a001c003033e015c02f800b008a01cc006400b80ae000c28e804700be067c001c045002200d400e804900d20184264806d0a763c2c019800b0006418c36e829300421acc9c8400d8022012400e8005001a011c01d84cd0a4214641f98038803b009400e8f0a804b007401281df002e00ae033805e804b00740ca8ed8803b067c002800d21aa00bc00e8065000d007600580032016418c03e903d21a6130c32a800b00560b4422681d3121602e2002c005001300dc0058044800b015c00e80050012067c02b8045003a001400480172282224c490889511e600440188f13287e4b847878ee700ea3c3438e8f15004a034a004cf0b002e09f402284b700560b4401f4005808a00140318f0b001200cc03f906280c7015c00e801700ce067c02f4005800a3b7a02bc195005e3c2a00eced9033e402a00cc01d00310036031800c807300e400640218042015a03ec081001901ee01080f480f3091c006407780422e5203ac277001901ce01094be80df0084139406da4d20032022c00d003a0112035d39d001901a69f7800c80c34d44006405f803a032202dc01d035d0166010823080ab0074154405383860032021c1c700190106051800c807b02940064037803a3bc201ac4f3001900a61388029109621144288dca805300a4424884f1c1500a66e388411b91009640a86152819007600680af1e22003405a830f0016026c0068011061e002c01e8ed9003a3b4c7898051004a3c3430a881504765034768897100ea23147739409272e013a012c00d004220f4008830f001600f427980290a7a3c2c2db8621004900a6006802903620044187800b1db2007476980b3000e01240a78277025e185c77381eb1da2068402783c708a2092c0f64029801a0044187800b296200f200ec00d00fa00d40208011007a52c4006803500fa01040088f13003a013c0148f151db211440598007006e3c3c26181cd1e1a18547be8337102a) (ReplayFast.packedGroup 3 0x14001804500023c2a002c045001a00140038016800b004400c8005002600c400d40058016006477f84b700223c4c38e8f1500a2001478688151c3e003c00f801d005a00240158021004a00cc76f827d2282224c4a79235004614b40208043007a07ec0298059002a051c2dd81491121008e01186d118f217846ee4025801600ac0088f130e3a3c5402880051e1a2054004865f033608bc0278ee7089e4e9c9e74023809a01c41d48cd50bc230ea010c00b00a2001438e80110006504c0118289106620e43a1837d0336013c1b1805c801f004400c800f1dfd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40321 : (runProg 6 (evenMask 217) (s40321,get4 s40321 0) p40321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h86 h98 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3202,Z7435,(R u1 Z3 1)⟩,⟨(R u72 Z811 72),Z4094,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1524 u14 14),(R Z4954 u86 86),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2428,Z5851,Z2428,Z2428⟩⟩,⟨⟨(R u72 Z184 72),Z3323,(R (R Z7662 u40 40) u104 104),(R u72 Z184 72)⟩,⟨Z1005,Z4304,Z1005,Z1005⟩,⟨Z1657,Z5295,Z1657,Z1657⟩,⟨Z2623,(R (R (R Z6723 u6 6) u40 40) u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z504 78),Z3538,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1194,Z4446,Z1194,Z1194⟩,⟨(R u121 Z2096 121),(R Z5433 u86 86),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2839 120),(R (R Z7003 u6 6) u46 46),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u78 Z699 78),Z3762,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1381 91),Z4594,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2249,Z5587,Z2249,Z2249⟩,⟨(R u121 Z2978 121),Z7211,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3237,(R Z7483 u54 54),(R u65 Z29 65)⟩,⟨(R u65 Z862 65),Z4200,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1560 27),Z5021,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2462,Z6109,Z2462,Z2462⟩⟩,⟨⟨(R u72 Z332 72),Z3384,(R (R Z7710 u40 40) u104 104),(R u72 Z332 72)⟩,⟨Z1034,(R Z4336 u86 86),Z1034,Z1034⟩,⟨Z1799,Z5337,Z1799,Z1799⟩,⟨Z2656,Z6797,Z2656,Z2656⟩⟩,⟨⟨Z560,Z3577,Z560,Z560⟩,⟨(R (R Z1226 u8 8) u56 56),Z4482,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2162,(R Z5464 u86 86),Z2162,Z2162⟩,⟨(R u120 Z2900 120),(R (R Z7034 u6 6) u54 54),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u78 Z716 78),Z3825,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u27 Z1398 27),Z4630,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2265,Z5660,Z2265,Z2265⟩,⟨Z3073,(R (R Z7270 u40 40) u104 104),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3267,(R (R Z7542 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z909,Z4232,Z909,Z909⟩,⟨(R u91 Z1598 91),(R Z5210 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),(R Z6380 u46 46),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3439,Z7790,(R (R u72 Z401 72) u104 104)⟩,⟨(R Z1089 u86 86),Z4374,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u34 Z1833 34),Z5376,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2682,(R (R (R Z6860 u40 40) u54 54) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z596,Z3618,Z596,Z596⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4522,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2205,(R Z5494 u86 86),Z2205,Z2205⟩,⟨(R u121 Z2930 121),Z7113,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z749,Z3874,Z749,Z749⟩,⟨(R u91 Z1430 91),Z4672,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),Z5736,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3105,Z7344,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u120 Z3299 120),(R (R Z7605 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u27 Z945 27),Z4268,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1632,Z5236,Z1632,Z1632⟩,⟨Z2582,(R (R (R Z6605 u40 40) u46 46) u104 104),Z2582,Z2582⟩⟩,⟨⟨Z475,Z3493,(R (R (R Z7812 u40 40) u54 54) u104 104),Z475⟩,⟨Z1164,Z4412,Z1164,Z1164⟩,⟨(R u101 Z1897 101),Z5411,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),(R (R Z6953 u6 6) u46 46),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z617,Z3718,Z617,Z617⟩,⟨Z1355,Z4558,Z1355,Z1355⟩,⟨Z2229,Z5542,Z2229,Z2229⟩,⟨Z2946,(R Z7161 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z783,(R Z4062 u86 86),Z783,Z783⟩,⟨Z1495,Z4724,Z1495,Z1495⟩,⟨Z2389,Z5776,Z2389,Z2389⟩,⟨(R Z3180 u54 54),Z7400,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3206,(R (R Z7461 u40 40) u104 104),(R u1 Z10 1)⟩,⟨(R u78 Z815 78),Z4102,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u78 Z1532 78),(R Z4959 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2432,Z5861,Z2432,Z2432⟩⟩,⟨⟨Z191,Z3333,(R (R Z7666 u40 40) u104 104),Z191⟩,⟨Z1010,Z4312,Z1010,Z1010⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5306,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2636,Z6744,Z2636,Z2636⟩⟩,⟨⟨(R u27 Z518 27),Z3546,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1198,Z4458,Z1198,Z1198⟩,⟨(R u121 Z2109 121),(R Z5442 u86 86),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2843,(R (R (R Z7009 u6 6) u40 40) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z704 78),Z3780,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1385 91),Z4602,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2253,Z5602,Z2253,Z2253⟩,⟨(R u121 Z2982 121),Z7223,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3245,(R Z7495 u46 46),(R u65 Z33 65)⟩,⟨Z878,Z4208,Z878,Z878⟩,⟨(R u27 Z1570 27),Z5033,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2468,(R (R Z6202 u40 40) u104 104),Z2468,Z2468⟩⟩,⟨⟨Z352,Z3390,(R (R Z7771 u40 40) u104 104),Z352⟩,⟨Z1038,(R Z4344 u86 86),Z1038,Z1038⟩,⟨Z1813,Z5350,Z1813,Z1813⟩,⟨Z2663,Z6802,Z2663,Z2663⟩⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,⟨(R u120 Z1234 120),Z4492,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2168 u98 98),(R Z5470 u86 86),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7049,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u78 Z720 78),Z3841,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u27 Z1402 27),Z4644,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2269,Z5666,Z2269,Z2269⟩,⟨Z3077,(R Z7279 u46 46),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3274,Z7547,(R u1 Z90 1)⟩,⟨Z923,Z4244,Z923,Z923⟩,⟨Z1616,(R Z5214 u86 86),Z1616,Z1616⟩,⟨(R u121 Z2525 121),Z6432,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3446,(R (R Z7799 u40 40) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1094,Z4382,Z1094,Z1094⟩,⟨Z1852,Z5381,Z1852,Z1852⟩,⟨Z2687,(R Z6870 u46 46),Z2687,Z2687⟩⟩,⟨⟨Z605,Z3635,Z605,Z605⟩,⟨Z1324,Z4530,Z1324,Z1324⟩,⟨Z2214,(R Z5507 u86 86),Z2214,Z2214⟩,⟨(R u121 Z2934 121),(R (R Z7137 u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z759,Z3880,Z759,Z759⟩,⟨Z1461,Z4684,Z1461,Z1461⟩,⟨Z2325,Z5751,Z2325,Z2325⟩,⟨(R u121 Z3132 121),Z7369,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨Z149,Z3303,(R (R (R Z7609 u40 40) u54 54) u104 104),Z149⟩,⟨(R u91 Z970 91),Z4276,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1642,Z5247,Z1642,Z1642⟩,⟨(R Z2590 u98 98),(R (R Z6612 u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R Z484 u14 14),Z3510,(R (R (R Z7816 u40 40) u54 54) u104 104),(R Z484 u14 14)⟩,⟨Z1173,Z4420,Z1173,Z1173⟩,⟨(R u101 Z1902 101),(R Z5418 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2780 120),(R (R Z6965 u6 6) u46 46),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z3724,(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R u27 Z1363 27),Z4566,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2233,Z5552,Z2233,Z2233⟩,⟨(R u57 Z2950 57),(R Z7182 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4070,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1500,Z4732,Z1500,Z1500⟩,⟨(R (R Z2406 u39 39) u45 45),Z5782,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R (R Z3184 u46 46) u54 54),Z7411,(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3210,(R (R (R Z7465 u40 40) u54 54) u104 104),(R u65 Z20 65)⟩,⟨(R u78 Z819 78),Z4114,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1539,Z5003,Z1539,Z1539⟩,⟨Z2441,Z5993,Z2441,Z2441⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3341,(R (R Z7675 u46 46) u54 54),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1014,(R Z4320 u86 86),Z1014,Z1014⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5316 u86 86),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2644,(R (R Z6756 u40 40) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z544 91),Z3564,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1202,Z4466,Z1202,Z1202⟩,⟨(R u34 Z2137 34),(R Z5451 u86 86),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u120 Z2886 120),(R (R (R (R Z7013 u6 6) u40 40) u54 54) u104 104),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u78 Z708 78),Z3792,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u91 Z1390 91),Z4614,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2257,Z5607,Z2257,Z2257⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7257 u40 40) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3257,Z7515,(R u34 (R u1 Z39 1) 34)⟩,⟨Z894,Z4216,Z894,Z894⟩,⟨(R u91 Z1584 91),Z5196,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,Z6276,Z2477,Z2477⟩⟩,⟨⟨(R u72 Z384 72),Z3417,(R (R Z7775 u40 40) u104 104),(R u72 Z384 72)⟩,⟨Z1042,(R Z4358 u86 86),Z1042,Z1042⟩,⟨Z1818,Z5357,Z1818,Z1818⟩,⟨(R Z2673 u56 56),(R (R Z6831 u40 40) u104 104),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z586,Z3596,Z586,Z586⟩,⟨(R u72 Z1244 72),Z4506,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2181,(R Z5480 u86 86),Z2181,Z2181⟩,⟨(R u57 Z2915 57),Z7075,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z724,Z3860,Z724,Z724⟩,⟨(R u91 Z1422 91),Z4652,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2273,Z5688,Z2273,Z2273⟩,⟨Z3095,Z7302,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3283,(R Z7572 u46 46),(R u1 Z100 1)⟩,⟨(R Z930 u86 86),Z4252,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1622,(R Z5219 u86 86),Z1622,Z1622⟩,⟨Z2541,(R (R Z6501 u40 40) u104 104),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z437 65),Z3465,(R (R (R Z7803 u40 40) u46 46) u104 104),(R u65 Z437 65)⟩,⟨Z1106,Z4390,Z1106,Z1106⟩,⟨(R (R Z1865 u98 98) u104 104),Z5400,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u120 Z2692 120),(R (R (R Z6909 u6 6) u40 40) u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z609,Z3645,Z609,Z609⟩,⟨Z1331,Z4542,Z1331,Z1331⟩,⟨Z2221,Z5519,Z2221,Z2221⟩,⟨(R u121 Z2938 121),(R (R (R Z7146 u40 40) u46 46) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z770,Z3884,Z770,Z770⟩,⟨Z1470,Z4692,Z1470,Z1470⟩,⟨(R u78 Z2365 78),Z5761,(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u121 Z3142 121),(R (R Z7373 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u120 Z3307 120),(R (R Z7620 u46 46) u54 54),(R Z164 u8 8)⟩,⟨(R u91 Z979 91),Z4284,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1648,Z5261,Z1648,Z1648⟩,⟨Z2594,(R (R Z6622 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨Z489,Z3517,(R Z7822 u46 46),Z489⟩,⟨Z1178,Z4428,Z1178,Z1178⟩,⟨(R u101 Z1996 101),(R Z5422 u86 86),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z6974 u6 6) u40 40) u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u78 Z647 78),Z3752,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u27 Z1371 27),Z4578,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2237,Z5569,Z2237,Z2237⟩,⟨(R u57 Z2954 57),(R Z7196 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4078,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1505,Z4938,Z1505,Z1505⟩,⟨Z2414,Z5789,Z2414,Z2414⟩,⟨Z3192,Z7418,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3221,Z7469,(R u65 Z24 65)⟩,⟨(R u72 Z823 72),Z4190,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1553,Z5014,Z1553,Z1553⟩,⟨(R (R Z2456 u40 40) u46 46),Z6016,(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3355,(R (R (R Z7706 u40 40) u46 46) u104 104),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1027,(R Z4328 u86 86),Z1027,Z1027⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5321 u86 86),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2649,Z6760,Z2649,Z2649⟩⟩,⟨⟨(R u91 Z554 91),Z3570,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1222 u8 8),Z4474,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2150,(R Z5459 u86 86),Z2150,Z2150⟩,⟨(R u120 Z2892 120),(R (R Z7026 u6 6) u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u78 Z712 78),Z3820,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1394,Z4622,Z1394,Z1394⟩,⟨Z2261,Z5635,Z2261,Z2261⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7266 u40 40) u46 46) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3262,Z7537,(R u65 Z62 65)⟩,⟨Z904,Z4224,Z904,Z904⟩,⟨(R u91 Z1591 91),Z5205,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2485 u104 104),(R (R Z6318 u40 40) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u72 Z391 72),Z3433,(R Z7782 u46 46),(R u72 Z391 72)⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4366 u86 86),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1826,Z5370,Z1826,Z1826⟩,⟨Z2677,(R (R Z6856 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,⟨Z1254,Z4514,Z1254,Z1254⟩,⟨Z2197,(R Z5489 u86 86),Z2197,Z2197⟩,⟨(R u57 Z2923 57),(R (R Z7099 u40 40) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z729,Z3864,Z729,Z729⟩,⟨(R u91 Z1426 91),Z4664,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z5714,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3100,(R (R Z7324 u40 40) u104 104),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3293,(R (R Z7597 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R Z934 u86 86),Z4260,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1628,Z5228,Z1628,Z1628⟩,⟨Z2568,(R (R Z6572 u40 40) u104 104),Z2568,Z2568⟩⟩,⟨⟨(R u65 Z450 65),Z3472,(R (R (R Z7807 u40 40) u46 46) u104 104),(R u65 Z450 65)⟩,⟨Z1152,Z4400,Z1152,Z1152⟩,⟨(R (R Z1870 u98 98) u104 104),Z5405,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u101 Z2732 101),(R (R (R Z6938 u6 6) u40 40) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,⟨Z1350,Z4550,Z1350,Z1350⟩,⟨Z2225,Z5529,Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R (R Z7150 u40 40) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z774,Z4054,Z774,Z774⟩,⟨Z1482,Z4704,Z1482,Z1482⟩,⟨(R u78 Z2374 78),Z5771,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 Z3150 121),Z7378,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3313,(R Z7654 u46 46),(R u72 Z172 72)⟩,⟨Z989,Z4292,Z989,Z989⟩,⟨Z1653,Z5276,Z1653,Z1653⟩,⟨Z2615,Z6652,Z2615,Z2615⟩⟩,⟨⟨(R u78 Z497 78),Z3524,(R (R Z7837 u46 46) u54 54),(R u78 Z497 78)⟩,⟨Z1188,Z4436,Z1188,Z1188⟩,⟨(R u101 Z2000 101),(R Z5429 u86 86),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z6983 u6 6),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u78 Z654 78),Z3757,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u27 Z1377 27),Z4586,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2241,Z5576,Z2241,Z2241⟩,⟨(R u121 Z2974 121),(R (R Z7207 u40 40) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z807 78),Z4086,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1513,Z4949,Z1513,Z1513⟩,⟨Z2420,Z5820,Z2420,Z2420⟩,⟨Z3197,(R (R Z7426 u40 40) u104 104),Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3203,(R (R Z7436 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u72 Z812 72),Z4096,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1527,(R Z4955 u86 86),Z1527,Z1527⟩,⟨Z2429,Z5852,Z2429,Z2429⟩⟩,⟨⟨(R u72 Z185 72),Z3325,(R (R Z7663 u40 40) u104 104),(R u72 Z185 72)⟩,⟨Z1006,Z4306,Z1006,Z1006⟩,⟨Z1658,Z5296,Z1658,Z1658⟩,⟨Z2626,(R Z6727 u6 6),Z2626,Z2626⟩⟩,⟨⟨Z505,Z3539,Z505,Z505⟩,⟨Z1195,Z4448,Z1195,Z1195⟩,⟨(R u121 Z2100 121),(R Z5436 u86 86),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2840 120),(R Z7004 u6 6),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u78 Z700 78),Z3763,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1382 91),Z4596,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2250,Z5596,Z2250,Z2250⟩,⟨(R u121 Z2979 121),(R Z7212 u54 54),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3239,Z7489,(R u65 Z30 65)⟩,⟨(R u65 Z866 65),Z4202,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1564 27),Z5022,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2464,(R (R Z6138 u40 40) u104 104),Z2464,Z2464⟩⟩,⟨⟨(R u72 Z334 72),Z3385,(R (R Z7711 u40 40) u104 104),(R u72 Z334 72)⟩,⟨Z1035,(R Z4338 u86 86),Z1035,Z1035⟩,⟨Z1800,Z5341,Z1800,Z1800⟩,⟨Z2657,(R (R Z6798 u40 40) u104 104),Z2657,Z2657⟩⟩,⟨⟨Z565,Z3578,Z565,Z565⟩,⟨(R (R Z1227 u8 8) u56 56),Z4484,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2164 u98 98),(R Z5466 u86 86),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u120 Z2903 120),Z7038,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u78 Z717 78),Z3830,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u27 Z1399 27),Z4638,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2266,Z5661,Z2266,Z2266⟩,⟨Z3074,(R (R Z7271 u40 40) u104 104),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3268,(R (R (R Z7543 u40 40) u54 54) u104 104),(R u65 Z69 65)⟩,⟨Z911,Z4234,Z911,Z911⟩,⟨Z1603,(R Z5211 u86 86),Z1603,Z1603⟩,⟨(R u121 Z2516 121),(R Z6392 u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3441,Z7792,(R (R u72 Z402 72) u104 104)⟩,⟨(R Z1091 u86 86),Z4376,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u34 Z1834 34),Z5377,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u120 Z2684 120),(R (R Z6861 u40 40) u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z598,Z3619,Z598,Z598⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4524,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,(R Z5496 u86 86),Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R Z7115 u54 54),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z752,Z3875,Z752,Z752⟩,⟨Z1446,Z4674,Z1446,Z1446⟩,⟨(R u101 Z2317 101),Z5737,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3106 57),(R (R Z7345 u40 40) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3300,(R (R (R Z7606 u40 40) u46 46) u104 104),(R u65 Z129 65)⟩,⟨(R u27 Z954 27),Z4270,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,Z5240,Z1635,Z1635⟩,⟨Z2585,(R (R (R Z6606 u40 40) u46 46) u104 104),Z2585,Z2585⟩⟩,⟨⟨(R Z480 u14 14),Z3495,(R (R Z7813 u40 40) u104 104),(R Z480 u14 14)⟩,⟨Z1167,Z4414,Z1167,Z1167⟩,⟨(R u101 Z1898 101),Z5415,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2742 101),(R (R Z6956 u6 6) u54 54),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z618,Z3719,Z618,Z618⟩,⟨Z1356,Z4560,Z1356,Z1356⟩,⟨Z2230,Z5544,Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z7173,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z784,(R Z4064 u86 86),Z784,Z784⟩,⟨Z1496,Z4726,Z1496,Z1496⟩,⟨Z2392,Z5777,Z2392,Z2392⟩,⟨(R Z3181 u46 46),(R (R Z7403 u40 40) u104 104),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3207,(R (R (R Z7462 u40 40) u46 46) u104 104),(R u1 Z15 1)⟩,⟨(R u78 Z816 78),Z4104,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1533,(R Z4963 u86 86),Z1533,Z1533⟩,⟨Z2433,Z5872,Z2433,Z2433⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3335,(R Z7667 u46 46),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1011,(R Z4314 u86 86),Z1011,Z1011⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5313 u86 86),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2639,Z6748,Z2639,Z2639⟩⟩,⟨⟨(R u27 Z522 27),Z3547,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1199,Z4460,Z1199,Z1199⟩,⟨Z2112,(R Z5443 u86 86),Z2112,Z2112⟩,⟨Z2845,(R (R (R (R Z7010 u6 6) u40 40) u46 46) u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u78 Z705 78),Z3784,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u91 Z1387 91),Z4604,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2254,Z5603,Z2254,Z2254⟩,⟨Z2998,(R (R Z7230 u40 40) u104 104),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3247,(R (R Z7504 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z883,Z4210,Z883,Z883⟩,⟨(R u27 Z1571 27),Z5039,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2471,Z6219,Z2471,Z2471⟩⟩,⟨⟨(R u72 Z380 72),Z3412,(R (R Z7772 u40 40) u104 104),(R u72 Z380 72)⟩,⟨Z1039,(R Z4346 u86 86),Z1039,Z1039⟩,⟨Z1814,Z5353,Z1814,Z1814⟩,⟨Z2667,(R (R Z6810 u40 40) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z578,Z3593,Z578,Z578⟩,⟨(R u72 Z1235 72),Z4494,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2169 u98 98),(R Z5472 u86 86),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7060 u40 40) u104 104),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u78 Z721 78),Z3854,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u27 Z1403 27),Z4646,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2270,Z5669,Z2270,Z2270⟩,⟨Z3090,Z7283,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3276,(R Z7553 u46 46),(R u1 Z91 1)⟩,⟨Z924,Z4246,Z924,Z924⟩,⟨Z1617,(R Z5215 u86 86),Z1617,Z1617⟩,⟨(R u121 Z2529 121),(R (R Z6462 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z406,Z3447,(R (R (R Z7800 u40 40) u54 54) u104 104),Z406⟩,⟨Z1096,Z4384,Z1096,Z1096⟩,⟨Z1853,Z5384,Z1853,Z1853⟩,⟨Z2688,Z6874,Z2688,Z2688⟩⟩,⟨⟨Z606,Z3637,Z606,Z606⟩,⟨Z1328,Z4532,Z1328,Z1328⟩,⟨Z2217,(R Z5508 u86 86),Z2217,Z2217⟩,⟨(R u121 Z2935 121),Z7141,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z760,Z3881,Z760,Z760⟩,⟨Z1467,Z4686,Z1467,Z1467⟩,⟨Z2358,Z5752,Z2358,Z2358⟩,⟨(R u121 Z3136 121),(R (R Z7370 u40 40) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z161,(R u120 Z3304 120),(R (R Z7610 u40 40) u104 104),Z161⟩,⟨(R u91 Z971 91),Z4278,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z5248,Z1644,Z1644⟩,⟨(R Z2591 u98 98),(R (R Z6614 u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z485 u14 14),Z3512,(R (R Z7817 u40 40) u104 104),(R Z485 u14 14)⟩,⟨Z1175,Z4422,Z1175,Z1175⟩,⟨(R u101 Z1903 101),(R Z5419 u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2781 120),(R Z6966 u6 6),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z3726,(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R u27 Z1364 27),Z4568,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2234,Z5557,Z2234,Z2234⟩,⟨(R u57 Z2951 57),Z7184,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4072,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1501,(R Z4922 u86 86),Z1501,Z1501⟩,⟨(R (R Z2408 u39 39) u45 45),Z5786,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3186,Z7414,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R (R Z7466 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u72 Z820 72),Z4116,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u78 Z1542 78),Z5011,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2442,(R (R Z5998 u40 40) u104 104),Z2442,Z2442⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3351,(R (R Z7697 u40 40) u104 104),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1015,(R Z4322 u86 86),Z1015,Z1015⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5317 u86 86),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2645,Z6757,Z2645,Z2645⟩⟩,⟨⟨(R u91 Z546 91),Z3566,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1203,Z4468,Z1203,Z1203⟩,⟨(R Z2140 u46 46),(R Z5452 u86 86),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u120 Z2887 120),(R (R (R Z7014 u6 6) u40 40) u104 104),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u78 Z709 78),Z3794,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u91 Z1391 91),Z4616,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2258,Z5610,Z2258,Z2258⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7258,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3258,(R Z7516 u46 46),(R u1 Z43 1)⟩,⟨Z896,Z4218,Z896,Z896⟩,⟨(R u91 Z1585 91),Z5198,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2480,Z6297,Z2480,Z2480⟩⟩,⟨⟨(R u72 Z385 72),Z3418,(R Z7776 u46 46),(R u72 Z385 72)⟩,⟨Z1044,(R Z4360 u86 86),Z1044,Z1044⟩,⟨(R u34 Z1820 34),Z5360,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u120 Z2674 120),(R (R Z6848 u40 40) u104 104),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z587,Z3598,Z587,Z587⟩,⟨(R u120 Z1245 120),Z4508,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2193,(R Z5481 u86 86),Z2193,Z2193⟩,⟨(R u57 Z2916 57),Z7078,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z726,Z3861,Z726,Z726⟩,⟨(R u91 Z1423 91),Z4654,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2274,Z5690,Z2274,Z2274⟩,⟨Z3097,(R (R Z7312 u40 40) u104 104),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3289 u56 56),(R Z7575 u54 54),(R u1 Z101 1)⟩,⟨(R Z931 u86 86),(R Z4254 u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1625,(R Z5220 u86 86),Z1625,Z1625⟩,⟨(R u34 Z2544 34),(R (R Z6503 u40 40) u104 104),(R u34 Z2544 34),(R u34 Z2544 34)⟩⟩,⟨⟨(R u65 Z441 65),Z3469,(R (R (R Z7804 u40 40) u46 46) u104 104),(R u65 Z441 65)⟩,⟨(R Z1117 u54 54),Z4394,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5401,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2693,(R (R (R Z6924 u6 6) u40 40) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z610,Z3649,Z610,Z610⟩,⟨Z1344,Z4544,Z1344,Z1344⟩,⟨Z2222,Z5522,Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z771,Z3885,Z771,Z771⟩,⟨Z1475,Z4698,Z1475,Z1475⟩,⟨Z2367,Z5765,Z2367,Z2367⟩,⟨(R u121 Z3143 121),(R (R (R Z7374 u40 40) u54 54) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z165,(R u120 Z3308 120),(R Z7622 u46 46),Z165⟩,⟨(R u91 Z980 91),Z4286,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z5271,Z1649,Z1649⟩,⟨Z2597,(R (R Z6626 u40 40) u104 104),Z2597,Z2597⟩⟩,⟨⟨(R u78 Z491 78),Z3519,Z7829,(R u78 Z491 78)⟩,⟨Z1181,Z4430,Z1181,Z1181⟩,⟨(R u101 Z1997 101),(R Z5424 u86 86),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,(R (R Z6976 u6 6) u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z648 78),Z3753,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u27 Z1372 27),Z4580,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2238,Z5570,Z2238,Z2238⟩,⟨(R u57 Z2955 57),Z7197,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z804 78),Z4080,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1507,Z4941,Z1507,Z1507⟩,⟨Z2415,Z5793,Z2415,Z2415⟩,⟨Z3193,Z7419,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3232,Z7473,(R u65 Z26 65)⟩,⟨Z830,Z4192,Z830,Z830⟩,⟨(R u27 Z1554 27),Z5015,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2458 u46 46),(R Z6068 u6 6),(R Z2458 u46 46),(R Z2458 u46 46)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3357,(R (R Z7707 u40 40) u104 104),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1028,(R Z4330 u86 86),Z1028,Z1028⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5324 u86 86),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2650,(R (R Z6771 u40 40) u104 104),Z2650,Z2650⟩⟩,⟨⟨(R u91 Z555 91),Z3572,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1223 u56 56),Z4476,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2155,(R Z5461 u86 86),Z2155,Z2155⟩,⟨(R u120 Z2894 120),(R (R Z7028 u6 6) u54 54),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u78 Z713 78),Z3821,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u27 Z1395 27),Z4624,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2262,Z5636,Z2262,Z2262⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7267 u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3263,(R (R Z7539 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z905,Z4226,Z905,Z905⟩,⟨(R u91 Z1592 91),Z5207,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2486 u104 104),(R (R Z6320 u40 40) u104 104),(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨(R u72 Z393 72),Z3434,(R Z7783 u46 46),(R u72 Z393 72)⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z4368 u86 86),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1827,Z5372,Z1827,Z1827⟩,⟨(R u120 Z2678 120),(R (R (R Z6857 u40 40) u46 46) u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z591,Z3614,Z591,Z591⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4516,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2198,(R Z5491 u86 86),Z2198,Z2198⟩,⟨(R u57 Z2924 57),(R Z7101 u46 46),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z733,Z3866,Z733,Z733⟩,⟨(R u91 Z1427 91),Z4666,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),Z5716,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3101,Z7328,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u120 Z3295 120),Z7600,(R u65 Z118 65)⟩,⟨(R Z935 u86 86),Z4262,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1629,Z5229,Z1629,Z1629⟩,⟨Z2574,Z6600,Z2574,Z2574⟩⟩,⟨⟨Z455,Z3488,(R (R Z7808 u40 40) u104 104),Z455⟩,⟨Z1156,Z4402,Z1156,Z1156⟩,⟨(R u101 Z1894 101),Z5406,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),(R Z6944 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z614,Z3713,Z614,Z614⟩,⟨Z1351,Z4552,Z1351,Z1351⟩,⟨Z2226,Z5533,Z2226,Z2226⟩,⟨(R u121 Z2943 121),(R (R Z7151 u40 40) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z775,Z4056,Z775,Z775⟩,⟨Z1487,Z4706,Z1487,Z1487⟩,⟨(R Z2376 u102 102),Z5772,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3155,Z7388,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3317,Z7656,(R u72 Z173 72)⟩,⟨Z999,Z4294,Z999,Z999⟩,⟨Z1654,Z5278,Z1654,Z1654⟩,⟨Z2616,(R Z6657 u46 46),Z2616,Z2616⟩⟩,⟨⟨(R u78 Z498 78),Z3525,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1189,Z4438,Z1189,Z1189⟩,⟨(R Z2009 u104 104),(R Z5430 u86 86),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u120 Z2834 120),(R (R (R Z6984 u6 6) u40 40) u104 104),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z660,Z3758,Z660,Z660⟩,⟨(R u91 Z1378 91),Z4588,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2242,Z5580,Z2242,Z2242⟩,⟨(R u121 Z2975 121),Z7208,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4088,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1515,Z4951,Z1515,Z1515⟩,⟨Z2421,Z5829,Z2421,Z2421⟩,⟨Z3198,Z7427,Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3204,Z7439,(R u1 Z6 1)⟩,⟨Z813,Z4098,Z813,Z813⟩,⟨(R u78 Z1529 78),(R Z4956 u86 86),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2430,Z5854,Z2430,Z2430⟩⟩,⟨⟨(R u72 Z186 72),Z3326,(R (R (R Z7664 u40 40) u54 54) u104 104),(R u72 Z186 72)⟩,⟨Z1007,Z4308,Z1007,Z1007⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5297,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2630,Z6731,Z2630,Z2630⟩⟩,⟨⟨Z509,Z3540,Z509,Z509⟩,⟨Z1196,Z4450,Z1196,Z1196⟩,⟨(R u121 Z2102 121),(R Z5440 u86 86),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2841 120),(R Z7005 u6 6),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u78 Z701 78),Z3775,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1383 91),Z4598,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2251,Z5600,Z2251,Z2251⟩,⟨(R u121 Z2980 121),(R (R Z7219 u40 40) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3240,Z7490,(R u65 Z31 65)⟩,⟨(R u65 Z868 65),Z4204,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1565 27),Z5026,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,(R (R Z6140 u40 40) u104 104),Z2465,Z2465⟩⟩,⟨⟨(R u72 Z335 72),Z3386,(R (R Z7769 u40 40) u104 104),(R u72 Z335 72)⟩,⟨Z1036,(R Z4340 u86 86),Z1036,Z1036⟩,⟨Z1811,Z5342,Z1811,Z1811⟩,⟨Z2661,Z6799,Z2661,Z2661⟩⟩,⟨⟨Z570,Z3579,Z570,Z570⟩,⟨Z1232,Z4486,Z1232,Z1232⟩,⟨(R Z2165 u98 98),(R Z5467 u86 86),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7039,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u78 Z718 78),Z3833,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u27 Z1400 27),Z4640,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2267,Z5662,Z2267,Z2267⟩,⟨Z3075,(R Z7272 u46 46),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z88,Z3270,(R (R Z7544 u40 40) u104 104),Z88⟩,⟨Z913,Z4236,Z913,Z913⟩,⟨Z1606,(R Z5212 u86 86),Z1606,Z1606⟩,⟨(R u121 Z2519 121),(R (R Z6418 u40 40) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3443,(R (R (R Z7797 u40 40) u46 46) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R Z1092 u86 86),Z4378,(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨Z1838,Z5379,Z1838,Z1838⟩,⟨(R u120 Z2685 120),(R (R Z6862 u40 40) u104 104),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z600,Z3620,Z600,Z600⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4526,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2209,(R Z5498 u86 86),Z2209,Z2209⟩,⟨(R u121 Z2932 121),Z7119,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z757,Z3876,Z757,Z757⟩,⟨Z1447,Z4676,Z1447,Z1447⟩,⟨(R u101 Z2320 101),Z5740,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),(R (R Z7362 u40 40) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z3301 120),(R (R Z7607 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z964 91),Z4272,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1636,Z5245,Z1636,Z1636⟩,⟨(R Z2588 u98 98),(R (R (R Z6607 u40 40) u46 46) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z481 u14 14),Z3508,(R (R Z7814 u40 40) u104 104),(R Z481 u14 14)⟩,⟨Z1169,Z4416,Z1169,Z1169⟩,⟨(R u101 Z1899 101),Z5416,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2745 101),(R Z6962 u6 6),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3721,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1357,Z4562,Z1357,Z1357⟩,⟨Z2231,Z5549,Z2231,Z2231⟩,⟨(R u57 Z2948 57),Z7174,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z787,Z4066,Z787,Z787⟩,⟨Z1498,Z4728,Z1498,Z1498⟩,⟨Z2401,Z5778,Z2401,Z2401⟩,⟨(R (R Z3182 u46 46) u54 54),Z7407,(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3208,(R (R Z7463 u40 40) u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u78 (R u72 Z817 72) 78),Z4110,(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨(R u78 Z1536 78),(R Z4965 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2434,Z5963,Z2434,Z2434⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3337,(R Z7673 u46 46),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1012,(R Z4316 u86 86),Z1012,Z1012⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z5314 u86 86),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2641,Z6750,Z2641,Z2641⟩⟩,⟨⟨(R u27 Z531 27),Z3550,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1200,Z4462,Z1200,Z1200⟩,⟨Z2117,(R Z5444 u86 86),Z2117,Z2117⟩,⟨Z2850,(R (R (R Z7011 u6 6) u40 40) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z706 78),Z3786,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u91 Z1388 91),Z4610,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2255,Z5605,Z2255,Z2255⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7232 u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3251,(R Z7506 u46 46),(R u1 Z37 1)⟩,⟨Z884,Z4212,Z884,Z884⟩,⟨(R u27 Z1572 27),Z5041,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2473,(R (R Z6262 u40 40) u104 104),Z2473,Z2473⟩⟩,⟨⟨(R u72 Z381 72),Z3413,(R (R (R Z7773 u40 40) u54 54) u104 104),(R u72 Z381 72)⟩,⟨Z1040,(R Z4348 u86 86),Z1040,Z1040⟩,⟨Z1815,Z5354,Z1815,Z1815⟩,⟨(R Z2668 u56 56),(R (R Z6821 u40 40) u104 104),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z580,Z3594,Z580,Z580⟩,⟨(R u120 Z1236 120),Z4502,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2170,(R Z5474 u86 86),Z2170,Z2170⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7061,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u78 Z722 78),Z3858,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u27 Z1404 27),Z4648,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2271,Z5671,Z2271,Z2271⟩,⟨Z3092,(R (R Z7299 u40 40) u104 104),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3277,Z7557,(R u1 Z92 1)⟩,⟨Z925,Z4248,Z925,Z925⟩,⟨Z1620,(R Z5216 u86 86),Z1620,Z1620⟩,⟨(R u121 Z2532 121),(R (R Z6464 u40 40) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3460,(R (R Z7801 u40 40) u104 104),(R u1 Z411 1)⟩,⟨Z1097,Z4386,Z1097,Z1097⟩,⟨Z1854,Z5388,Z1854,Z1854⟩,⟨(R u120 Z2690 120),(R (R (R Z6893 u6 6) u40 40) u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z607,Z3639,Z607,Z607⟩,⟨Z1329,Z4534,Z1329,Z1329⟩,⟨Z2219,Z5510,Z2219,Z2219⟩,⟨(R u121 Z2936 121),Z7144,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z765,Z3882,Z765,Z765⟩,⟨Z1468,Z4688,Z1468,Z1468⟩,⟨(R u78 Z2359 78),Z5758,(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u121 Z3137 121),(R (R (R Z7371 u40 40) u46 46) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u120 Z3305 120),(R (R Z7611 u40 40) u104 104),(R Z162 u8 8)⟩,⟨(R u91 Z973 91),Z4280,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1645,Z5251,Z1645,Z1645⟩,⟨(R Z2592 u98 98),(R (R Z6616 u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u78 Z486 78),Z3514,(R Z7818 u46 46),(R u78 Z486 78)⟩,⟨Z1176,Z4424,Z1176,Z1176⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5420 u86 86),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2784,(R Z6970 u6 6),Z2784,Z2784⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3732,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1365 27),Z4570,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2235,Z5558,Z2235,Z2235⟩,⟨(R u57 Z2952 57),Z7188,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z800 u14 14),Z4074,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨Z1502,Z4930,Z1502,Z1502⟩,⟨Z2411,Z5787,Z2411,Z2411⟩,⟨Z3187,(R (R Z7415 u40 40) u104 104),Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3219,(R (R Z7467 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u72 Z821 72),Z4118,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u78 Z1545 78),Z5012,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2445,(R (R Z6000 u40 40) u104 104),Z2445,Z2445⟩⟩,⟨⟨Z300,Z3352,(R Z7699 u46 46),Z300⟩,⟨Z1018,(R Z4324 u86 86),Z1018,Z1018⟩,⟨Z1765,(R Z5318 u86 86),Z1765,Z1765⟩,⟨Z2646,(R Z6758 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z548 91),Z3568,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,Z4470,Z1206,Z1206⟩,⟨Z2144,(R Z5454 u86 86),Z2144,Z2144⟩,⟨(R u120 Z2889 120),(R (R (R Z7015 u6 6) u40 40) u104 104),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u78 Z710 78),Z3799,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u91 Z1392 91),Z4618,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2259,Z5616,Z2259,Z2259⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7261,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3259,Z7517,(R u34 (R u1 Z44 1) 34)⟩,⟨Z898,Z4220,Z898,Z898⟩,⟨(R u91 Z1586 91),Z5201,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2482 u104 104),Z6301,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u72 Z387 72),Z3420,Z7778,(R u72 Z387 72)⟩,⟨(R Z1063 u5 5),(R Z4362 u86 86),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u34 Z1821 34),Z5363,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2675,Z6851,Z2675,Z2675⟩⟩,⟨⟨Z588,Z3601,Z588,Z588⟩,⟨(R u120 (R u72 Z1246 72) 120),Z4510,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2194,(R Z5487 u86 86),Z2194,Z2194⟩,⟨(R u57 Z2917 57),(R (R Z7087 u40 40) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z727,Z3862,Z727,Z727⟩,⟨(R u91 Z1424 91),Z4656,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2275,Z5695,Z2275,Z2275⟩,⟨Z3098,(R Z7314 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3291,Z7579,(R u65 Z115 65)⟩,⟨(R Z932 u86 86),(R Z4256 u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1626,(R Z5221 u86 86),Z1626,Z1626⟩,⟨(R u34 Z2557 34),Z6516,(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨(R u65 Z443 65),Z3470,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u104 104),(R u65 Z443 65)⟩,⟨Z1148,Z4396,Z1148,Z1148⟩,⟨(R (R Z1867 u98 98) u104 104),Z5402,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2697,(R Z6932 u6 6),Z2697,Z2697⟩⟩,⟨⟨Z611,Z3651,Z611,Z611⟩,⟨Z1347,Z4546,Z1347,Z1347⟩,⟨Z2223,Z5525,Z2223,Z2223⟩,⟨(R u121 Z2940 121),(R (R Z7148 u40 40) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z772,Z3886,Z772,Z772⟩,⟨Z1477,Z4700,Z1477,Z1477⟩,⟨(R u78 Z2368 78),Z5767,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 Z3144 121),(R (R Z7375 u40 40) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3309,(R (R Z7635 u40 40) u104 104),(R Z166 u8 8)⟩,⟨(R u91 Z982 91),Z4288,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,Z5274,Z1650,Z1650⟩,⟨Z2598,(R Z6632 u46 46),Z2598,Z2598⟩⟩,⟨⟨(R u78 Z492 78),Z3521,(R (R Z7834 u46 46) u54 54),(R u78 Z492 78)⟩,⟨Z1186,Z4432,Z1186,Z1186⟩,⟨(R u101 Z1998 101),(R Z5425 u86 86),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,(R Z6977 u6 6),Z2824,Z2824⟩⟩,⟨⟨(R u78 Z650 78),Z3754,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u27 Z1374 27),Z4582,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2239,Z5571,Z2239,Z2239⟩,⟨(R u57 Z2956 57),Z7203,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 (R u72 Z805 72) 78),Z4082,(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1509,Z4942,Z1509,Z1509⟩,⟨Z2416,Z5799,Z2416,Z2416⟩,⟨Z3194,(R Z7420 u54 54),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3233,(R Z7474 u46 46),(R u65 Z27 65)⟩,⟨(R u1 Z836 1),(R Z4196 u86 86),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1558 27),Z5018,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2460 u40 40),(R (R (R Z6070 u6 6) u40 40) u104 104),(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3359,(R (R Z7708 u40 40) u104 104),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1029,(R Z4332 u86 86),Z1029,Z1029⟩,⟨(R (R Z1788 u33 33) u39 39),Z5333,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2651,Z6775,Z2651,Z2651⟩⟩,⟨⟨(R u91 Z557 91),Z3574,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4478,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2156,(R Z5462 u86 86),Z2156,Z2156⟩,⟨(R u120 Z2896 120),(R Z7029 u6 6),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u78 Z714 78),Z3823,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u27 Z1396 27),Z4626,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2263,Z5640,Z2263,Z2263⟩,⟨Z3052,(R (R Z7268 u40 40) u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3264,(R (R (R Z7540 u40 40) u46 46) u104 104),(R u65 Z64 65)⟩,⟨Z906,Z4228,Z906,Z906⟩,⟨(R u91 Z1596 91),(R Z5208 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2487 u104 104),Z6341,(R Z2487 u104 104),(R Z2487 u104 104)⟩⟩,⟨⟨(R u72 Z396 72),Z3436,(R Z7786 u46 46),(R u72 Z396 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4370,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1828,Z5373,Z1828,Z1828⟩,⟨(R u120 Z2679 120),(R (R Z6858 u40 40) u104 104),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z593,Z3615,Z593,Z593⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4518,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2201,(R Z5492 u86 86),Z2201,Z2201⟩,⟨(R u57 Z2926 57),Z7103,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z734,Z3868,Z734,Z734⟩,⟨(R u91 Z1428 91),Z4668,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),Z5732,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3102,Z7330,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3297,Z7601,(R u65 Z125 65)⟩,⟨Z936,Z4264,Z936,Z936⟩,⟨Z1630,Z5233,Z1630,Z1630⟩,⟨Z2578,(R (R Z6602 u40 40) u104 104),Z2578,Z2578⟩⟩,⟨⟨Z459,Z3489,(R (R (R Z7809 u40 40) u54 54) u104 104),Z459⟩,⟨Z1158,Z4404,Z1158,Z1158⟩,⟨(R u101 Z1895 101),Z5407,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2736 101),(R Z6948 u6 6),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z615,Z3715,Z615,Z615⟩,⟨Z1353,Z4554,Z1353,Z1353⟩,⟨Z2227,Z5535,Z2227,Z2227⟩,⟨(R u121 Z2944 121),Z7153,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,⟨Z1493,Z4708,Z1493,Z1493⟩,⟨Z2382,Z5773,Z2382,Z2382⟩,⟨Z3158,(R Z7389 u54 54),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3319,(R (R Z7660 u40 40) u104 104),(R u72 Z174 72)⟩,⟨Z1001,Z4296,Z1001,Z1001⟩,⟨Z1655,Z5282,Z1655,Z1655⟩,⟨Z2618,(R Z6714 u6 6),Z2618,Z2618⟩⟩,⟨⟨Z500,Z3531,Z500,Z500⟩,⟨Z1190,Z4442,Z1190,Z1190⟩,⟨(R u57 Z2067 57),(R Z5431 u86 86),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2837 120),(R (R Z6989 u6 6) u54 54),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z670,Z3760,Z670,Z670⟩,⟨(R u91 Z1379 91),Z4590,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2243,Z5584,Z2243,Z2243⟩,⟨(R u121 Z2976 121),(R Z7209 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z809,Z4090,Z809,Z809⟩,⟨Z1518,(R Z4952 u86 86),Z1518,Z1518⟩,⟨Z2424,Z5840,Z2424,Z2424⟩,⟨Z3199,(R Z7428 u46 46),Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3205,(R (R Z7453 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u78 (R u72 Z814 72) 78),Z4100,(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨Z1530,(R Z4957 u86 86),Z1530,Z1530⟩,⟨Z2431,Z5860,Z2431,Z2431⟩⟩,⟨⟨Z187,Z3331,(R (R Z7665 u40 40) u104 104),Z187⟩,⟨Z1008,Z4310,Z1008,Z1008⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5300,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2632,(R (R Z6740 u40 40) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z512,Z3545,Z512,Z512⟩,⟨Z1197,Z4452,Z1197,Z1197⟩,⟨(R u121 Z2106 121),(R Z5441 u86 86),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2842 120),(R Z7008 u6 6),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨(R u78 Z702 78),Z3776,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1384 91),Z4600,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2252,Z5601,Z2252,Z2252⟩,⟨(R u121 Z2981 121),(R Z7221 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3241,(R (R Z7493 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z875 65),Z4206,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1566 27),Z5029,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2467,Z6179,Z2467,Z2467⟩⟩,⟨⟨(R u72 Z336 72),Z3388,(R (R (R Z7770 u40 40) u46 46) u104 104),(R u72 Z336 72)⟩,⟨Z1037,(R Z4342 u86 86),Z1037,Z1037⟩,⟨Z1812,Z5345,Z1812,Z1812⟩,⟨Z2662,(R Z6800 u46 46),Z2662,Z2662⟩⟩,⟨⟨Z576,Z3589,Z576,Z576⟩,⟨(R u72 Z1233 72),Z4488,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2167 u98 98),(R Z5468 u86 86),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 Z2907 120),(R (R Z7045 u40 40) u104 104),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u78 Z719 78),Z3835,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u27 Z1401 27),Z4642,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2268,Z5665,Z2268,Z2268⟩,⟨Z3076,(R Z7278 u46 46),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3271,(R (R Z7545 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z918,Z4242,Z918,Z918⟩,⟨Z1614,(R Z5213 u86 86),Z1614,Z1614⟩,⟨(R u121 Z2523 121),(R (R Z6420 u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3445,(R (R Z7798 u40 40) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R Z1093 u86 86),Z4380,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1843 u40 40),Z5380,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u120 Z2686 120),Z6868,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z604,Z3633,Z604,Z604⟩,⟨Z1307,Z4528,Z1307,Z1307⟩,⟨Z2211,(R Z5506 u86 86),Z2211,Z2211⟩,⟨(R u121 Z2933 121),(R (R Z7120 u40 40) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z758,Z3879,Z758,Z758⟩,⟨Z1455,Z4682,Z1455,Z1455⟩,⟨(R u101 Z2322 101),Z5750,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),Z7366,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z141,Z3302,(R (R Z7608 u40 40) u104 104),Z141⟩,⟨(R u91 Z967 91),Z4274,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,Z5246,Z1641,Z1641⟩,⟨Z2589,(R (R (R Z6608 u40 40) u46 46) u104 104),Z2589,Z2589⟩⟩,⟨⟨(R Z482 u14 14),Z3509,(R (R (R Z7815 u40 40) u54 54) u104 104),(R Z482 u14 14)⟩,⟨Z1170,Z4418,Z1170,Z1170⟩,⟨(R u101 Z1901 101),Z5417,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2746 101),(R (R (R Z6963 u6 6) u40 40) u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z3722,(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z1358,Z4564,Z1358,Z1358⟩,⟨Z2232,Z5550,Z2232,Z2232⟩,⟨(R u57 Z2949 57),(R (R Z7180 u40 40) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z796,Z4068,Z796,Z796⟩,⟨Z1499,Z4730,Z1499,Z1499⟩,⟨(R (R Z2404 u39 39) u45 45),Z5780,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R (R Z3183 u46 46) u54 54),(R Z7408 u54 54),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,(R (R Z7464 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u78 (R u72 Z818 72) 78),Z4112,(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨(R u78 Z1538 78),Z4988,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2435,Z5974,Z2435,Z2435⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3339,(R Z7674 u46 46),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1013,(R Z4318 u86 86),Z1013,Z1013⟩,⟨(R u34 Z1726 34),(R Z5315 u86 86),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2642,Z6755,Z2642,Z2642⟩⟩,⟨⟨(R u91 Z541 91),Z3563,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,Z4464,Z1201,Z1201⟩,⟨(R u34 Z2132 34),(R Z5447 u86 86),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z2858,(R (R (R Z7012 u6 6) u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z707 78),Z3789,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u91 Z1389 91),Z4612,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2256,Z5606,Z2256,Z2256⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7240 u40 40) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3252,(R (R Z7514 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z885,Z4214,Z885,Z885⟩,⟨(R u91 Z1580 91),(R Z5193 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2474,(R (R Z6264 u40 40) u104 104),Z2474,Z2474⟩⟩,⟨⟨(R u72 Z382 72),Z3415,(R (R Z7774 u40 40) u104 104),(R u72 Z382 72)⟩,⟨Z1041,(R Z4352 u86 86),Z1041,Z1041⟩,⟨Z1817,Z5356,Z1817,Z1817⟩,⟨(R Z2670 u56 56),(R Z6823 u46 46),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z583,Z3595,Z583,Z583⟩,⟨(R u120 (R u72 Z1237 72) 120),Z4504,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2175,(R Z5478 u86 86),Z2175,Z2175⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7074 u40 40) u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u78 Z723 78),Z3859,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u91 Z1421 91),Z4650,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2272,Z5673,Z2272,Z2272⟩,⟨Z3094,Z7300,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3280,(R (R Z7570 u40 40) u104 104),(R u1 Z99 1)⟩,⟨Z929,Z4250,Z929,Z929⟩,⟨Z1621,(R Z5217 u86 86),Z1621,Z1621⟩,⟨Z2537,Z6468,Z2537,Z2537⟩⟩,⟨⟨(R u65 Z434 65),Z3463,(R (R Z7802 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1100,Z4388,Z1100,Z1100⟩,⟨Z1864,Z5397,Z1864,Z1864⟩,⟨(R u120 Z2691 120),(R Z6896 u6 6),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z608,Z3642,Z608,Z608⟩,⟨Z1330,Z4536,Z1330,Z1330⟩,⟨Z2220,Z5511,Z2220,Z2220⟩,⟨(R u121 Z2937 121),(R (R Z7145 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z768,Z3883,Z768,Z768⟩,⟨Z1469,Z4690,Z1469,Z1469⟩,⟨(R u78 Z2362 78),Z5760,(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u121 Z3138 121),(R (R Z7372 u40 40) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3306,(R Z7618 u46 46),(R Z163 u8 8)⟩,⟨(R u91 Z977 91),Z4282,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,Z5255,Z1647,Z1647⟩,⟨(R Z2593 u98 98),(R (R (R Z6618 u40 40) u54 54) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z488,Z3515,(R Z7819 u46 46),Z488⟩,⟨Z1177,Z4426,Z1177,Z1177⟩,⟨(R u101 Z1995 101),(R Z5421 u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2790 120),(R Z6973 u6 6),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u78 Z645 78),Z3750,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u27 Z1369 27),Z4572,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2236,Z5566,Z2236,Z2236⟩,⟨(R u57 Z2953 57),(R (R Z7194 u40 40) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4076,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1504,(R Z4937 u86 86),Z1504,Z1504⟩,⟨Z2412,Z5788,Z2412,Z2412⟩,⟨Z3188,(R Z7417 u46 46),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3220,(R Z7468 u46 46),(R u65 Z23 65)⟩,⟨Z822,Z4120,Z822,Z822⟩,⟨(R Z1548 u86 86),Z5013,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2454,Z6014,Z2454,Z2454⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3353,(R (R Z7705 u40 40) u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨Z1025,(R Z4326 u86 86),Z1025,Z1025⟩,⟨Z1773,(R Z5320 u86 86),Z1773,Z1773⟩,⟨Z2647,Z6759,Z2647,Z2647⟩⟩,⟨⟨(R u91 Z550 91),Z3569,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,Z4472,Z1212,Z1212⟩,⟨Z2147,(R Z5457 u86 86),Z2147,Z2147⟩,⟨(R u120 Z2890 120),(R (R Z7025 u6 6) u46 46),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u78 Z711 78),Z3818,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u91 Z1393 91),Z4620,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2260,Z5633,Z2260,Z2260⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7265 u40 40) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3260,(R (R Z7531 u40 40) u104 104),(R u34 (R u1 Z45 1) 34)⟩,⟨Z901,Z4222,Z901,Z901⟩,⟨(R u91 Z1590 91),Z5202,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2483 u104 104),Z6306,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u72 Z390 72),Z3432,Z7780,(R u72 Z390 72)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4364 u86 86),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u34 Z1822 34),Z5366,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2676,Z6852,Z2676,Z2676⟩⟩,⟨⟨Z589,Z3602,Z589,Z589⟩,⟨(R u120 (R u72 Z1247 72) 120),Z4512,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2195,(R Z5488 u86 86),Z2195,Z2195⟩,⟨(R u57 Z2918 57),Z7098,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z728,Z3863,Z728,Z728⟩,⟨(R u91 Z1425 91),Z4662,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),Z5710,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3099,Z7323,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u120 Z3292 120),(R (R Z7580 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z933,Z4258,Z933,Z933⟩,⟨Z1627,Z5223,Z1627,Z1627⟩,⟨(R Z2563 u54 54),(R (R Z6570 u40 40) u104 104),(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),Z3471,(R (R (R Z7806 u40 40) u46 46) u104 104),(R u65 Z447 65)⟩,⟨Z1151,Z4398,Z1151,Z1151⟩,⟨(R Z1869 u104 104),Z5403,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u101 Z2729 101),(R Z6937 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z612,Z3658,Z612,Z612⟩,⟨Z1349,Z4548,Z1349,Z1349⟩,⟨Z2224,Z5526,Z2224,Z2224⟩,⟨(R u121 Z2941 121),(R (R (R Z7149 u40 40) u54 54) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z773,Z3887,Z773,Z773⟩,⟨Z1481,Z4702,Z1481,Z1481⟩,⟨(R u78 Z2371 78),Z5768,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 Z3149 121),(R (R Z7376 u40 40) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R u120 Z3310 120),(R (R Z7652 u40 40) u104 104),(R Z167 u8 8)⟩,⟨Z985,Z4290,Z985,Z985⟩,⟨Z1651,Z5275,Z1651,Z1651⟩,⟨Z2600,Z6637,Z2600,Z2600⟩⟩,⟨⟨Z495,Z3522,(R Z7835 u46 46),Z495⟩,⟨Z1187,Z4434,Z1187,Z1187⟩,⟨(R u101 Z1999 101),(R Z5428 u86 86),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R Z6979 u6 6) u54 54),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u78 Z651 78),Z3756,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u27 Z1376 27),Z4584,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2240,Z5575,Z2240,Z2240⟩,⟨(R u121 Z2973 121),Z7204,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z806 78),Z4084,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1511,Z4947,Z1511,Z1511⟩,⟨Z2418,Z5815,Z2418,Z2418⟩,⟨Z3195,Z7421,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3234,(R Z7477 u46 46),(R u65 Z28 65)⟩,⟨(R u65 Z859 65),Z4198,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z5020,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2461 u40 40) u46 46),(R (R (R Z6072 u6 6) u40 40) u104 104),(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3382,(R (R (R Z7709 u40 40) u54 54) u104 104),(R (R Z326 u5 5) u39 39)⟩,⟨Z1031,(R Z4334 u86 86),Z1031,Z1031⟩,⟨(R (R Z1791 u33 33) u39 39),Z5334,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2655,(R (R Z6785 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u91 Z558 91),Z3575,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4480,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2159,(R Z5463 u86 86),Z2159,Z2159⟩,⟨(R u120 Z2898 120),(R (R Z7031 u6 6) u54 54),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u78 Z715 78),Z3824,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u27 Z1397 27),Z4628,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2264,Z5642,Z2264,Z2264⟩,⟨Z3069,(R (R (R Z7269 u40 40) u54 54) u104 104),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3265,(R (R Z7541 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z908,Z4230,Z908,Z908⟩,⟨(R u91 Z1597 91),(R Z5209 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2488,(R (R Z6370 u40 40) u104 104),Z2488,Z2488⟩⟩,⟨⟨(R u72 Z400 72),Z3437,Z7787,(R u72 Z400 72)⟩,⟨Z1079,Z4372,Z1079,Z1079⟩,⟨(R u34 Z1832 34),Z5375,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u120 Z2680 120),(R (R Z6859 u40 40) u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z595,Z3616,Z595,Z595⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4520,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2203,(R Z5493 u86 86),Z2203,Z2203⟩,⟨(R u57 Z2929 57),(R (R Z7110 u40 40) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,⟨(R u91 Z1429 91),Z4670,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),Z5735,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3103,(R (R Z7335 u40 40) u104 104),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z3298 120),Z7604,(R u65 Z126 65)⟩,⟨(R u27 Z941 27),Z4266,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1631,Z5235,Z1631,Z1631⟩,⟨Z2580,(R (R Z6604 u40 40) u104 104),Z2580,Z2580⟩⟩,⟨⟨Z462,Z3491,(R (R Z7810 u40 40) u104 104),Z462⟩,⟨Z1160,Z4410,Z1160,Z1160⟩,⟨(R u101 Z1896 101),Z5409,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R (R (R Z6951 u6 6) u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z616,Z3716,Z616,Z616⟩,⟨Z1354,Z4556,Z1354,Z1354⟩,⟨Z2228,Z5540,Z2228,Z2228⟩,⟨(R u121 Z2945 121),(R (R Z7160 u46 46) u54 54),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z777,Z4060,Z777,Z777⟩,⟨Z1494,Z4722,Z1494,Z1494⟩,⟨Z2388,Z5774,Z2388,Z2388⟩,⟨(R (R Z3179 u46 46) u54 54),Z7399,(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨Z176,Z3321,(R (R (R Z7661 u40 40) u46 46) u104 104),Z176⟩,⟨Z1002,Z4302,Z1002,Z1002⟩,⟨Z1656,Z5285,Z1656,Z1656⟩,⟨Z2619,(R Z6717 u6 6),Z2619,Z2619⟩⟩,⟨⟨Z501,Z3536,Z501,Z501⟩,⟨Z1193,Z4444,Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R Z5432 u86 86),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2838 120),(R (R (R Z7001 u6 6) u40 40) u104 104),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R u78 Z698 78),Z3761,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1380 91),Z4592,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2245,Z5585,Z2245,Z2245⟩,⟨(R u121 Z2977 121),Z7210,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z810,Z4092,Z810,Z810⟩,⟨(R Z1521 u14 14),(R Z4953 u86 86),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2427,Z5850,Z2427,Z2427⟩,⟨Z3201,Z7429,Z3201,Z3201⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40321 ok40321)
