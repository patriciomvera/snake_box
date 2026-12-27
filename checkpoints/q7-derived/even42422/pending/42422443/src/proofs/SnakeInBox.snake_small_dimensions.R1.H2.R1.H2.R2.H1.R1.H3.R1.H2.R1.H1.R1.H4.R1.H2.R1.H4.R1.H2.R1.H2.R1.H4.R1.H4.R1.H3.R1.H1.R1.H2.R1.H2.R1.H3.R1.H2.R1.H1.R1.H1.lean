import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s41685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 15571058792) (lf 57349)) (node (lf 10805813401) (lf 1135001673426501676) (lf 10805813401) (lf 10805813401)) (node (lf 9224227823600260169882) (lf 837755299040804892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008066820260004) (lf 1035945569556414550) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1253513) (lf 3260743) (lf 8191075029336124031002) (lf 1253513)) (node (lf 57727112224777) (lf 1144019867797536832) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575583) (lf 86868935573534) (lf 12953575583) (lf 12953575583)) (node (lf 70926084202601) (lf 15570722920) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 990900781484392496) (lf 7822230220957683957892)) (node (lf 131404458762415) (lf 1135043458626453624) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1035920280788975656) (lf 5839167571) (lf 5839167571)) (node (lf 113643749955258445950943320) (lf 9445426594857286320136) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88521223397525) (lf 1144021518205829148) (lf 88521223397525) (lf 88521223397525)) (node (lf 6936804533563976614036) (lf 9150548914451132366872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967087323) (lf 837768494254080052) (lf 14967087323) (lf 14967087323)) (node (lf 141304358887615) (lf 90170691190816) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3227941) (lf 8559955861018387841038) (lf 1204363)) (node (lf 29140078370853) (lf 837768496066019380) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311917) (lf 9298113862040845713436) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266164902) (lf 1135032458745348196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171593) (lf 3277151) (lf 8191327230915257237530) (lf 1171593)) (node (lf 8560118009301034123400) (lf 1144030866671910996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96718788228421268288241712) (lf 9150359772062875484200) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 111830139851395718072385586) (lf 129754385825818) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619768329) (lf 864774700667502616) (lf 1153042464174506054) (lf 18143619768329)) (node (lf 26941189365801) (lf 6346391613663047041048) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771093) (lf 7822230229749414133804) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445854497302006923448) (lf 1062971566977695752) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 18144022454287) (lf 86870747643934) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564839) (lf 7084261378811794538524) (lf 1564839) (lf 1564839)) (node (lf 138553297944732) (lf 9150620987438333214772) (lf 138553297944732) (lf 138553297944732)) (node (lf 70927023808577) (lf 118758262374436) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 1062977064938569742) (lf 11074183301)) (node (lf 99517145063557) (lf 864793392365174842) (lf 99517145063557) (lf 99517145063557)) (node (lf 139100906021045) (lf 1116978477548830748) (lf 139100906021045) (lf 139100906021045)) (node (lf 13282196226605860028456) (lf 972875934930239496) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 14161207443) (lf 3309929) (lf 8191327234213792120864) (lf 14161207443)) (node (lf 837764100167843978) (lf 9329049696) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7121298999747529801888) (lf 837761896110571560) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9224480056518695862450) (lf 15839494195) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119307817394325) (lf 1135014318682636312) (lf 1071986468585324638) (lf 119307817394325)) (node (lf 106114751783085) (lf 9150341748868272947224) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 8412670155297269645356) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065756220) (lf 122055320911886) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 87421577519247) (lf 954855489308098600) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639529) (lf 756690506821730332) (lf 8120639529) (lf 8120639529)) (node (lf 139652943790294) (lf 1144016568390123578) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304359002305) (lf 140748897910826) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13356032135) (lf 3195197) (lf 990885386442326036) (lf 13356032135)) (node (lf 11342766243) (lf 1144021520219095098) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808194401697948) (lf 7895981169550786134046) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 138554371768492) (lf 12013830180) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 99516339626131) (lf 3252619) (lf 9445705833427346587684) (lf 99516339626131)) (node (lf 130304812884133) (lf 1144039659006836836) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430036103) (lf 9150539916047970631720) (lf 14430036103) (lf 14430036103)) (node (lf 16980549861) (lf 14765064200) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982634954770) (lf 954848892238331932) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1466515) (lf 9371729699350954491928) (lf 1466515) (lf 1466515)) (node (lf 53332287332377) (lf 810743596881182766) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664395965) (lf 15838904340) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 53328528793625) (lf 783720902490964012) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576050203) (lf 6641611578635998052380) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 1035933474928508992) (lf 15369789603) (lf 15369789603)) (node (lf 3383707) (lf 130854501072956) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 3162395) (lf 127558247841886) (lf 286727)) (node (lf 864779649745649816) (lf 810743599766863918) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738222026781) (lf 9297996768450533867548) (lf 35738222026781) (lf 35738222026781)) (node (lf 108203214782563847118798886) (lf 1144039658134208608) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 3424597) (lf 990885386844979226) (lf 1269899)) (node (lf 97318121824421) (lf 116561319559252) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325179) (lf 1035914783230836766) (lf 17114325179) (lf 17114325179)) (node (lf 1657395039200723048) (lf 15973376110) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5838675991) (lf 3506559) (lf 8781623053369664536624) (lf 5838675991)) (node (lf 105015105904783) (lf 1144052856904466556) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1134999473396514856) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445145505848) (lf 8781388844198808289288) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230805) (lf 783713205909569566) (lf 121506572230805) (lf 121506572230805)) (node (lf 9002857884217955877012) (lf 1134990677303361560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070931) (lf 7896071253637961613364) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099734106334) (lf 108862389141536) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3424553) (lf 9445426598155821203470) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 954870335466537012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 9150548916650155622428) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500755045) (lf 1144040757645934694) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1319049) (lf 3440993) (lf 8560289133987883630618) (lf 1319049)) (node (lf 32438747488291) (lf 1026938375871692886) (lf 32438747488291) (lf 32438747488291)) (node (lf 106115691421857) (lf 783718700582027304) (lf 106115691421857) (lf 106115691421857)) (node (lf 2007251) (lf 129754990010428) (lf 2007251) (lf 2007251))) (node (node (lf 31338296188937) (lf 963853892469833752) (lf 1153042465382465624) (lf 31338296188937)) (node (lf 62125695688745) (lf 7895918115857467949080) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834406036) (lf 9371756731943835041836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833403) (lf 9445777875628221857800) (lf 8523833403) (lf 8523833403))) (node (node (lf 17044242358287) (lf 1135014319085289502) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023591) (lf 711654510547943452) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 864793389479493690) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590897) (lf 15839035428) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 8559982885914686996500) (lf 1543577607)) (node (lf 125906229502117) (lf 963877535123947578) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 9372062967922403770396) (lf 106115557138605) (lf 106115557138605)) (node (lf 16712016103) (lf 129754385678344) (lf 16712016103) (lf 16712016103))) (node (node (lf 46730922074131) (lf 3309935) (lf 1062977066146529312) (lf 46730922074131)) (node (lf 33538393350187) (lf 138547794247776) (lf 33538393350187) (lf 33538393350187)) (node (lf 9445602264933327044768) (lf 9371783751342576058408) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121131093) (lf 129757271711838) (lf 8121131093) (lf 8121131093))) (node (node (lf 119309428072601) (lf 756690508633669660) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953460911) (lf 6641602569237720039448) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002144061571222) (lf 9371909854331165917228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224768189) (lf 140747018862606) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365592719) (lf 107213658783784) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622745) (lf 6420241642551826022428) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329689) (lf 9150539929242110165056) (lf 70925010329689) (lf 70925010329689)) (node (lf 1157564759124410560) (lf 14765391920) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1188963496369373188) (lf 3440961) (lf 990895282047123476) (lf 1188963496369373188)) (node (lf 11745419427) (lf 963877535526600768) (lf 11745419427) (lf 11745419427)) (node (lf 1564735) (lf 7084333437505344225310) (lf 1564735) (lf 1564735)) (node (lf 62129856897071) (lf 16577331248) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339658901) (lf 3449251) (lf 1153051257985826852) (lf 99516339658901)) (node (lf 1062952877763674276) (lf 1117019160754192486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1908935) (lf 963862686750916648) (lf 1908935) (lf 1908935)) (node (lf 16443547829) (lf 130851011411976) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073901723) (lf 85771235885084) (lf 120409073901723) (lf 120409073901723)) (node (lf 64325524299813) (lf 9297969744653746339864) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691900407449987481624) (lf 864786793483468846) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 9445872513900345000124) (lf 90170288537626) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53330676293661) (lf 837764098019508268) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178115550791936065562) (lf 783712104586002460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7047258149) (lf 9298276011418640646208) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 122059079008326) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3293467) (lf 15839592552) (lf 1138821)) (node (lf 11476967587) (lf 963865987097739310) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 864776896805077020) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777063) (lf 138546787516512) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 148437156880390) (lf 3408215) (lf 8191147086930162090010) (lf 148437156880390)) (node (lf 97318121808009) (lf 1035944475614822484) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581121) (lf 6420241649148895789096) (lf 1581121) (lf 1581121)) (node (lf 1657395039200673840) (lf 891811142040076302) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 1062971569662050352) (lf 14429659287)) (node (lf 131404458745999) (lf 6641530511643681980440) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852466261) (lf 9372080988917983051816) (lf 7852466261) (lf 7852466261)) (node (lf 136905641107641) (lf 8781415865796572561416) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121508719763613) (lf 878304192522305566) (lf 121508719763613) (lf 121508719763613)) (node (lf 1515699) (lf 1116976278525575192) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 9371810779537410097204) (lf 16846119067) (lf 16846119067)) (node (lf 9408965512754617893054) (lf 127554087092256) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 8560081961807954444302) (lf 1409359877)) (node (lf 95119098552483) (lf 1026927929504596020) (lf 95119098552483) (lf 95119098552483)) (node (lf 95509714830349899919622172) (lf 1116978477548699676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66527500754985) (lf 1144052852273938544) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3539297) (lf 990882088712699936) (lf 1204243)) (node (lf 1342104577746755618) (lf 1117010364661170262) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 141300197744801) (lf 7822230227550390878248) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023635) (lf 120960776036440) (lf 2023635) (lf 2023635))) (node (node (lf 84628054252196339615170568) (lf 1026904287253135384) (lf 1044957174105440350) (lf 84628054252196339615170568)) (node (lf 62126769446957) (lf 6346436649659320827928) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 9150422824656682041388) (lf 1761367) (lf 1761367)) (node (lf 17114816731) (lf 87970459942926) (lf 17114816731) (lf 17114816731))) (node (node (lf 52231030431771) (lf 878296496611885096) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362543157) (lf 6346436651858344083484) (lf 4362543157) (lf 4362543157)) (node (lf 1576312652513853470) (lf 954865383100809274) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70926889525313) (lf 103365502009386) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 8191075026037589147668) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 1026927929907249210) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472877) (lf 756691605259616286) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835899561) (lf 12013649934) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 3457393) (lf 990885387516067876) (lf 46732801187861)) (node (lf 103915728511147) (lf 1035953267949748324) (lf 103915728511147) (lf 103915728511147)) (node (lf 1859779) (lf 8412580081105698816040) (lf 1859779) (lf 1859779)) (node (lf 8389566517) (lf 84671522357256) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822186296669536392) (lf 783712106397941788) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953460905) (lf 774702705234247704) (lf 12953460905) (lf 12953460905)) (node (lf 1777753) (lf 1144008871808598060) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 93468420816916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627843104910) (lf 1035935127954047016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711688377) (lf 7822194192156302082076) (lf 16711688377) (lf 16711688377)) (node (lf 1585337444088922200) (lf 1035933474257371200) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3162371) (lf 130853695766576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188972293469052932) (lf 3178821) (lf 1044956069761974292) (lf 1188972293469052932)) (node (lf 15503515783) (lf 1026927930309902400) (lf 15503515783) (lf 15503515783)) (node (lf 8523358271) (lf 9150395795362336374814) (lf 8523358271) (lf 8523358271)) (node (lf 1648379043718676526) (lf 14496235571) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 117110136316053) (lf 3187075) (lf 1062952877561446442) (lf 117110136316053)) (node (lf 61026184060971) (lf 1144040762276560998) (lf 61026184060971) (lf 61026184060971)) (node (lf 15637995657) (lf 92366493712424) (lf 15637995657) (lf 15637995657)) (node (lf 974951) (lf 9445372551661757775880) (lf 974951) (lf 974951))) (node (node (lf 8043618172539944263818) (lf 1035935127148740636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93091568025198314593337364) (lf 7896071238244798824472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885015) (lf 1135002771931267118) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 108861986488346) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516225564) (lf 94567328907308) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 138001394393259) (lf 6862999529118679597084) (lf 138001394393259) (lf 138001394393259)) (node (lf 130307497681061) (lf 9150548947436481200212) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211535) (lf 140750776959046) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 17181802624) (lf 1138823)) (node (lf 15235113123) (lf 1116988374428614702) (lf 15235113123) (lf 15235113123)) (node (lf 35738221977645) (lf 9371810766343270563868) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407143297191) (lf 1144052852273938528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11745222791) (lf 3211609) (lf 9445579727140221845530) (lf 11745222791)) (node (lf 6789194545579406164104) (lf 1117009268907638868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 70922862567457) (lf 7822194198753371848744) (lf 70922862567457) (lf 70922862567457)) (node (lf 958547) (lf 120958292754452) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 774702708119928856) (lf 1062977068025577532) (lf 14429708439)) (node (lf 8781505959783715651726) (lf 702645111196188696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530389) (lf 783720900679024684) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812360920) (lf 9445705818034183798792) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990895282853224602) (lf 963877533244899358) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2023609) (lf 6198817663272125448220) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 963869282746941492) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841377) (lf 93469494558756) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 172037) (lf 3178801) (lf 1062958373240619022) (lf 172037)) (node (lf 125906229436579) (lf 1116991672963498036) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187741) (lf 9150611967044938924060) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642281) (lf 806229004821676040) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3408231) (lf 8191201133424225517600) (lf 10134659219)) (node (lf 102815948431523) (lf 1144031966183538774) (lf 102815948431523) (lf 102815948431523)) (node (lf 141300197728417) (lf 9150395800859894513704) (lf 141300197728417) (lf 141300197728417)) (node (lf 2056371) (lf 1112516665805701208) (lf 2056371) (lf 2056371))) (node (node (lf 119307280507029) (lf 107212585173016) (lf 1071984269427851368) (lf 119307280507029)) (node (lf 11216124835161333678124) (lf 7895963151853741735960) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122610110882003) (lf 9150449846254446313516) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072701) (lf 103363622961166) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282395) (lf 837761898996252712) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543145) (lf 7822176177757792567324) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612375) (lf 1035930176393625658) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926620958785) (lf 122057199960106) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 990882087907393556) (lf 10134610055)) (node (lf 8412526040113757855876) (lf 1116994971498381370) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971869) (lf 6641602572536254922782) (lf 139100905971869) (lf 139100905971869)) (node (lf 139104127590573) (lf 12013748250) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371656237060) (lf 3359091) (lf 1062952877158793252) (lf 83418980840616371656237060)) (node (lf 130304812884139) (lf 1117018061242564708) (lf 130304812884139) (lf 130304812884139)) (node (lf 179227241136199) (lf 9298023796645367906344) (lf 179227241136199) (lf 179227241136199)) (node (lf 16980582645) (lf 96766150443016) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 837755301926486044) (lf 32437673631771) (lf 32437673631771)) (node (lf 417811) (lf 6641611576436974796824) (lf 417811) (lf 417811)) (node (lf 66526963769431) (lf 1116987273641852972) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224653501) (lf 118757188632596) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18144022470681) (lf 1116999921246863400) (lf 18144022470681) (lf 18144022470681)) (node (lf 1531963) (lf 774704905331245084) (lf 1531963) (lf 1531963)) (node (lf 1585337444088872992) (lf 1144019866924875840) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3416479) (lf 14765490236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10268778631) (lf 3342661) (lf 1062977065341222932) (lf 10268778631)) (node (lf 57727112241189) (lf 1116998270033264704) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341871) (lf 864777996316704798) (lf 8523341871) (lf 8523341871)) (node (lf 16040902830) (lf 1802419) (lf 16040902830) (lf 16040902830))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 1044956071238369322) (lf 6641530511650192507012)) (node (lf 91277957943850287122169894) (lf 138551552344176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127557845958792) (lf 8486529186987256873000) (lf 127557845958792) (lf 127557845958792)) (node (lf 2023655) (lf 9445399573259522048008) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 1116999920441557020) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716973625493) (lf 954846690329395224) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368537) (lf 1116988373153480750) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 127553684439066) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 106113677910173) (lf 94567329038380) (lf 106113677910173) (lf 106113677910173)) (node (lf 7010609527555859234970) (lf 9150395794262824747036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 134706081079461) (lf 9371972926716181774420) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326223) (lf 15839461464) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 1933532) (lf 155653)) (node (lf 106113677893785) (lf 1135014320024813612) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 8412553052910864777244) (lf 1548349) (lf 1548349)) (node (lf 1099008067021611172) (lf 9150621006130030886998) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1384585) (lf 3293511) (lf 1062937483324686362) (lf 1384585)) (node (lf 57727649128457) (lf 1144021520621748288) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114341567) (lf 1116979577060327454) (lf 17114341567) (lf 17114341567)) (node (lf 62129856913457) (lf 16577790056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957885309060) (lf 3408255) (lf 990910677089189936) (lf 7822230220957885309060)) (node (lf 131403519221903) (lf 1144050654123114616) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 9150620980841263448104) (lf 14430150867) (lf 14430150867)) (node (lf 113643749955258445950943288) (lf 990879888078798856) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914654638235) (lf 756691608145297438) (lf 103914654638235) (lf 103914654638235)) (node (lf 9002857885867424759972) (lf 1026904284635856920) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 9150422829054728552500) (lf 14832853203) (lf 14832853203)) (node (lf 140204578824415) (lf 93469226123296) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335435) (lf 3309861) (lf 6493947546356924235790) (lf 1335435)) (node (lf 55528357437477) (lf 878304193998700596) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311901) (lf 9371900838335818137628) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870067985174806694) (lf 1144039658134306916) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1319055) (lf 3318163) (lf 999920073890840602) (lf 1319055)) (node (lf 8560118009301034107016) (lf 117657073090646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96718788228421268288241696) (lf 9297933724652820332584) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2023669) (lf 129754385907748) (lf 2023669) (lf 2023669))) (node (node (lf 18143619751945) (lf 878307490654584856) (lf 1062971571138445382) (lf 18143619751945)) (node (lf 35737416622125) (lf 6641539518842936737816) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206549) (lf 810742497369554988) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 8781650052977196253192) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165851) (lf 107212987826206) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564823) (lf 7822131141761518780444) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703452) (lf 1116991671688364084) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023743073) (lf 14765293604) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 90169886703749) (lf 3391797) (lf 5903651739295679725588) (lf 90169886703749)) (node (lf 125906229469349) (lf 878307492936286266) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399599773) (lf 1134992876326748188) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835916005) (lf 1112511162878771208) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161240211) (lf 3211631) (lf 999920074293493792) (lf 14161240211)) (node (lf 837765199679471754) (lf 13087146080) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9445602264933595545776) (lf 8486340035802906968104) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2007157) (lf 15839494323) (lf 2007157) (lf 2007157))) (node (node (lf 119307280490633) (lf 1144021517937393688) (lf 1071986469256413288) (lf 119307280490633)) (node (lf 11879702701) (lf 9297915701458217795608) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 9150539918246993887276) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711438235534524476) (lf 127552879132686) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 105014032031887) (lf 954870334661230632) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639513) (lf 9150341751067296202780) (lf 8120639513) (lf 8120639513)) (node (lf 122610177982622) (lf 9298276008120105762874) (lf 122610177982622) (lf 122610177982622)) (node (lf 141304358969537) (lf 103365904662576) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 8560054943508725055508) (lf 7305658333200028598407)) (node (lf 11745435815) (lf 954868683447631936) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808194401632412) (lf 774706003769131038) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 138554371768492) (lf 12013879338) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 117108525670547) (lf 3375481) (lf 1044956070835716132) (lf 117108525670547)) (node (lf 846773498580123812) (lf 1144039662764933220) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15503777927) (lf 9371900844932887904296) (lf 15503777927) (lf 15503777927)) (node (lf 16980549845) (lf 122054918258696) (lf 16980549845) (lf 16980549845))) (node (node (lf 1270046982769172498) (lf 954870333855924252) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1482805) (lf 810731502253277208) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 810743597954924590) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104127525053) (lf 130851816718356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53330676293663) (lf 878297596391964716) (lf 53330676293663) (lf 53330676293663)) (node (lf 67623924883483) (lf 6862972507520915324956) (lf 67623924883483) (lf 67623924883483)) (node (lf 15504007331) (lf 1116998268758130752) (lf 15504007331) (lf 15504007331)) (node (lf 3178761) (lf 140750105870396) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 15839510622) (lf 286739)) (node (lf 1335331) (lf 837765197531136046) (lf 1335331) (lf 1335331)) (node (lf 68723839311931) (lf 9371783744745506291740) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407277777123) (lf 126451354222688) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1400971) (lf 3490133) (lf 9445498662346929029146) (lf 1400971)) (node (lf 128104447402149) (lf 1026937272601968724) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819226783) (lf 9150620975343705309214) (lf 12819226783) (lf 12819226783)) (node (lf 13577380161132323209264) (lf 16577839214) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5838725143) (lf 3539327) (lf 999920075367235632) (lf 5838725143)) (node (lf 131404458746027) (lf 5829873772398985314328) (lf 131404458746027) (lf 131404458746027)) (node (lf 14698569875) (lf 1144006672785473576) (lf 14698569875) (lf 14698569875)) (node (lf 141303956283625) (lf 9445471630853560107016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730843) (lf 810734803673841694) (lf 121508719730843) (lf 121508719730843)) (node (lf 417831) (lf 1143997876692320280) (lf 417831) (lf 417831)) (node (lf 16846151899) (lf 864790090944610356) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099734106302) (lf 118757993938976) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3457321) (lf 7969714093854136991758) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 98965375418420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 9371909845535072895004) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273498665) (lf 9298276032309361573990) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1450121) (lf 3473761) (lf 1062971568185655322) (lf 1450121)) (node (lf 10994520702001000833058) (lf 1035945575126450262) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 141300197744829) (lf 783718701655769128) (lf 141300197744829) (lf 141300197744829)) (node (lf 2007219) (lf 135804451602502) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233353) (lf 963877532842246168) (lf 1062971572346404952) (lf 48930482233353)) (node (lf 62126769446959) (lf 711652310450946072) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098997070630109332) (lf 7084387488397454164012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114833147) (lf 9445804897225986129928) (lf 17114833147) (lf 17114833147))) (node (node (lf 52228882915351) (lf 1144001176099864606) (lf 52228882915351) (lf 52228882915351)) (node (lf 2023575) (lf 9150296715071022415900) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 864793390553235514) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590881) (lf 130852890460196) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 1062934184387100692) (lf 2617319431)) (node (lf 125905692565637) (lf 102263910301754) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557138589) (lf 9372080982320913285148) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904835915945) (lf 1112519958971924488) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 29139004497941) (lf 3342703) (lf 8781695102167609573408) (lf 29139004497941)) (node (lf 33538124898341) (lf 138551552344160) (lf 33538124898341) (lf 33538124898341)) (node (lf 9445602263833815416992) (lf 7822284270745919422504) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121131061) (lf 129757942800488) (lf 8121131061) (lf 8121131061))) (node (node (lf 6789122479188201341064) (lf 878294296783290396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 6862963498122637312024) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076770979996205891734) (lf 1026915279752134700) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067180253) (lf 84672327663636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7010483411371519295630) (lf 1026913083346157608) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16711622837) (lf 6641602571436743295004) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 963875879816708160) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304291885248) (lf 122057602613296) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 1188972292462395396) (lf 3473729) (lf 8560136008302017871892) (lf 1188972292462395396)) (node (lf 15503515811) (lf 105562445185088) (lf 15503515811) (lf 15503515811)) (node (lf 4362592315) (lf 783713204097630238) (lf 4362592315) (lf 4362592315)) (node (lf 69826572574767) (lf 12617932860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525703317) (lf 3473785) (lf 7969786166841337839658) (lf 117108525703317)) (node (lf 1062952877965025444) (lf 1117019164512288870) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1630345) (lf 9150548923247225389096) (lf 1630345) (lf 1630345)) (node (lf 16443416757) (lf 140746616209416) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073868947) (lf 107212853477404) (lf 120409073868947) (lf 120409073868947)) (node (lf 64324987297813) (lf 837753101091291160) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 1035923578652721198) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 93468823470106) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53330676293657) (lf 878304193461829676) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559979) (lf 9150368772665060474908) (lf 105016045559979) (lf 105016045559979)) (node (lf 13134604255219359170596) (lf 9372062987713613070400) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 130857453863016) (lf 1204357)) (node (lf 15235063971) (lf 95666840535086) (lf 15235063971) (lf 15235063971)) (node (lf 33539064438813) (lf 864776897878818844) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143526599) (lf 139646433362016) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 148437157003279) (lf 3424599) (lf 1062946279417839642) (lf 148437157003279)) (node (lf 128104984289445) (lf 116557561593940) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356162593) (lf 6641602578033813061672) (lf 35738356162593) (lf 35738356162593)) (node (lf 974965) (lf 129754385727502) (lf 974965) (lf 974965))) (node (node (lf 10671546515) (lf 711652313336627224) (lf 8781695110963702595632) (lf 10671546515)) (node (lf 7010555477762724118670) (lf 6862891440528599253016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385237) (lf 6641611587432091074604) (lf 5973385237) (lf 5973385237)) (node (lf 141303956185305) (lf 9445498652451324379144) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121508719730837) (lf 864777999202385950) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564857) (lf 1134990677303492632) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 954862083492184116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 15839002656) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 1062946278612533262) (lf 2483101701)) (node (lf 99517145063587) (lf 1035935128759353396) (lf 99517145063587) (lf 99517145063587)) (node (lf 95509714816837451367415836) (lf 1134992876326617116) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66528037642341) (lf 9372081032898448162936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 3391845) (lf 1062939682750627872) (lf 1812111379)) (node (lf 1342104577880973346) (lf 1117010368419266646) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 141300197728441) (lf 810740298346299432) (lf 141300197728441) (lf 141300197728441)) (node (lf 2023603) (lf 999917876545306712) (lf 2023603) (lf 2023603))) (node (node (lf 84628054252200188107210760) (lf 1026927927625547800) (lf 129757272047710) (lf 84628054252200188107210760)) (node (lf 62126769446953) (lf 6641584554839210524696) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775721031) (lf 7822284272944942678060) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114816699) (lf 90169483231246) (lf 17114816699) (lf 17114816699))) (node (node (lf 86441664369572614550798358) (lf 783718703467708456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3825639465) (lf 6420223628153316507676) (lf 3825639465) (lf 3825639465)) (node (lf 1576329145255452702) (lf 963872582355566650) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70926889394241) (lf 108863060230186) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134560903) (lf 3473719) (lf 1062937482922033172) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 1035935129162006586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472861) (lf 8486258965512056012830) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241449) (lf 16577052686) (lf 15638241449) (lf 15638241449))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 1062942981553995812) (lf 83418980732527781374738436)) (node (lf 130304007577771) (lf 1035953271707844708) (lf 130304007577771) (lf 130304007577771)) (node (lf 827477) (lf 8486367057400671240232) (lf 827477) (lf 827477)) (node (lf 7852564565) (lf 87970057289736) (lf 7852564565) (lf 7852564565))) (node (node (lf 7969822190145161576584) (lf 878297595318222876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 864788446912544936) (lf 774702706307989528) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332287348821) (lf 9371972904725949218860) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719069) (lf 96766955749396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627843072142) (lf 92368305782824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416524441) (lf 774704904257503260) (lf 12416524441) (lf 12416524441)) (node (lf 12987084341976450662432) (lf 105560633245760) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195139) (lf 140749300564016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10268778631) (lf 3195205) (lf 129757137240084) (lf 10268778631)) (node (lf 8486285992611741450374) (lf 1035935129564659776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228341807) (lf 7084387480700872769566) (lf 4228341807) (lf 4228341807)) (node (lf 1648386740367253550) (lf 14496981080) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 117108525670533) (lf 3219847) (lf 9445579735936314867754) (lf 117108525670533)) (node (lf 61026184060943) (lf 136348770959472) (lf 61026184060943) (lf 61026184060943)) (node (lf 1908953) (lf 1116985074618466344) (lf 1908953) (lf 1908953)) (node (lf 974935) (lf 6936642379230459625480) (lf 974935) (lf 974935))) (node (node (lf 8043618171440365453450) (lf 85771236016156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 93091568007182266614972436) (lf 864774697781821464) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564384921) (lf 1144009971320225838) (lf 14564384921) (lf 14564384921)) (node (lf 70927023726687) (lf 118757591285786) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756967207516225560) (lf 107213927219244) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 138001394393243) (lf 7084360458003596869660) (lf 138001394393243) (lf 138001394393243)) (node (lf 134706081112293) (lf 1026937269984690260) (lf 134706081112293) (lf 134706081112293)) (node (lf 3244303) (lf 14765719640) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 140753461313646) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1135002772938129454) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738221977629) (lf 954848889352650780) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266394310) (lf 1035953266137808996) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11745353871) (lf 3277145) (lf 8191246166121964421146) (lf 11745353871)) (node (lf 8560118009301034123428) (lf 1135023663659057236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35737953509409) (lf 774711501327269928) (lf 35737953509409) (lf 35737953509409)) (node (lf 958515) (lf 1044933529773604884) (lf 958515) (lf 958515))) (node (node (lf 14429642887) (lf 878296495538143256) (lf 9445705852119044259910) (lf 14429642887)) (node (lf 8781505959783715618958) (lf 702645112269930520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 9150368781461153497132) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445854497302812360888) (lf 1044956068956667912) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282651873428) (lf 86870747512862) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564851) (lf 6346391615862070296604) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 98963563479092) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841345) (lf 96768029491236) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 303109) (lf 3211569) (lf 8191327224318187470862) (lf 303109)) (node (lf 99517413531813) (lf 1135006071473012788) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472891) (lf 9298185919634883772444) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282196226605860044900) (lf 806234502379896840) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403094675) (lf 3424615) (lf 1062952876890357792) (lf 10403094675)) (node (lf 6862972516324592599178) (lf 125353654517856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 141300197695665) (lf 9297969753449839362088) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859795) (lf 129756869058648) (lf 1859795) (lf 1859795))) (node (node (lf 119307817394327) (lf 1116976279800709144) (lf 1153049062720667752) (lf 119307817394327)) (node (lf 11216124835161333678120) (lf 756688306724732952) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 119311441748119) (lf 9298023798844391161900) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711438235534573684) (lf 108861181181966) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 122606352326811) (lf 878304193193394216) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543129) (lf 756690505747988508) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 9150620990736868098106) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926084087873) (lf 127554758180906) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 8560027921910960783380) (lf 11208351879)) (node (lf 3154452519) (lf 1135009370007896122) (lf 3154452519) (lf 3154452519)) (node (lf 139100905906333) (lf 6862963501421172195358) (lf 139100905906333) (lf 139100905906333)) (node (lf 16913375460) (lf 16577151002) (lf 16913375460) (lf 16913375460))) (node (node (lf 86321931657363) (lf 3391859) (lf 1062958374717014052) (lf 86321931657363)) (node (lf 103915728511141) (lf 1117018065000661092) (lf 103915728511141) (lf 103915728511141)) (node (lf 179226167271430) (lf 9371810772940340330536) (lf 179226167271430) (lf 179226167271430)) (node (lf 16712114405) (lf 103363220307976) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404224882845128286226) (lf 878304192388087836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482931) (lf 783709904489005080) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 1135001672419770412) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224522429) (lf 14765162516) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 35736342749213) (lf 1134999474403246120) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638710399003) (lf 9150359765465805717532) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859683) (lf 1026926275673751616) (lf 1859683) (lf 1859683)) (node (lf 3449251) (lf 122058407919676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11342520453) (lf 3162439) (lf 9445804903823055896596) (lf 11342520453)) (node (lf 57727112241161) (lf 1116999922857476160) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341855) (lf 864777997390446622) (lf 8523341855) (lf 8523341855)) (node (lf 17047609518) (lf 2023644) (lf 17047609518) (lf 17047609518))) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 1071986465095663658) (lf 7822122132367603810436)) (node (lf 97318524510375) (lf 139647305891952) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794243) (lf 1026913081534218280) (lf 1794243) (lf 1794243)) (node (lf 2023639) (lf 6936669400828223897608) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477275) (lf 1134992877333479452) (lf 33537319477275) (lf 33537319477275)) (node (lf 103915996881045) (lf 954846691403137048) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762026649) (lf 9298276001523035996206) (lf 136903762026649) (lf 136903762026649)) (node (lf 141304358985967) (lf 15838953498) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10805829785) (lf 107213927350316) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029098) (lf 9297969746852769595420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099008067021611234) (lf 1144030862041284692) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3178773) (lf 130856380121176) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 15973711982) (lf 286725)) (node (lf 12953329821) (lf 1144008872681259052) (lf 12953329821) (lf 12953329821)) (node (lf 35738222026805) (lf 837755300114546716) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 1117010363386036310) (lf 1892455) (lf 1892455))) (node (node (lf 11342651529) (lf 3342663) (lf 990882088310046746) (lf 11342651529)) (node (lf 89464347826477860678582308) (lf 963886881576763476) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12819325103) (lf 1134993975838244894) (lf 12819325103) (lf 12819325103)) (node (lf 70926084202545) (lf 1933491) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1237015) (lf 3441023) (lf 8191327243009885143088) (lf 1237015)) (node (lf 96218744414351) (lf 1144050657881211000) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698586323) (lf 9298194933431208296488) (lf 14698586323) (lf 14698586323)) (node (lf 113643749955258445950812216) (lf 990882087102087176) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506840682651) (lf 878294296917508126) (lf 121506840682651) (lf 121506840682651)) (node (lf 9002857885867424759956) (lf 83570400690200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 9297996781644673400884) (lf 16846135515) (lf 16846135515)) (node (lf 140204578824383) (lf 96767761055776) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597579) (lf 3375401) (lf 7969687072256372719630) (lf 1597579)) (node (lf 55528894308389) (lf 864790093830291508) (lf 55528894308389) (lf 55528894308389)) (node (lf 33538661785629) (lf 963856088607408156) (lf 33538661785629) (lf 33538661785629)) (node (lf 1908841) (lf 1117019159479058534) (lf 1908841) (lf 1908841))) (node (node (lf 1450127) (lf 3342687) (lf 1044956070164627482) (lf 1450127)) (node (lf 1400875) (lf 117660831187030) (lf 1400875) (lf 1400875)) (node (lf 96718788228421268288176160) (lf 9371720700947792756776) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2056437) (lf 120958896988220) (lf 2056437) (lf 2056437))) (node (node (lf 48930482233365) (lf 954846693215076376) (lf 999920078051590232) (lf 48930482233365)) (node (lf 62125695688749) (lf 6862900447727854010392) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854716114) (lf 810742498443296812) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8523849851) (lf 9445732839631948070920) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636831121423) (lf 1116979578335592478) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023615) (lf 7895918118056491204636) (lf 2023615) (lf 2023615)) (node (lf 138553297895580) (lf 1135006070466281524) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023743041) (lf 122056797306916) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1105927) (lf 3424565) (lf 6936669407425293664276) (lf 1105927)) (node (lf 125905424130181) (lf 954865384912748602) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100906021037) (lf 1144000075715706908) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257893) (lf 1044933528968298504) (lf 15638257893) (lf 15638257893))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 1044956070567280672) (lf 7748434236364146507923)) (node (lf 1417261) (lf 136348770959456) (lf 1417261) (lf 1417261)) (node (lf 9445602264933595545760) (lf 837761897184313384) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8389599349) (lf 1112516666208354398) (lf 8389599349) (lf 8389599349))) (node (node (lf 119309428007061) (lf 711654512359882780) (lf 1153052362329292910) (lf 119309428007061)) (node (lf 106114751783081) (lf 9371702677753190219800) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976533143) (lf 9371900847131911159852) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224768237) (lf 15838855182) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606218076303) (lf 963877533915988008) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526453) (lf 9297915703657241051164) (lf 12953526453) (lf 12953526453)) (node (lf 139652943790238) (lf 954868680561950784) (lf 139652943790238) (lf 139652943790238)) (node (lf 141304224751809) (lf 108863462883376) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122313) (lf 3375425) (lf 990888684977258516) (lf 1122313)) (node (lf 11342766215) (lf 954870336271843392) (lf 11342766215) (lf 11342766215)) (node (lf 9298010295745849426076) (lf 9371720695450234617886) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1957999) (lf 16577282090) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3408249) (lf 1071977668599988260) (lf 117110136283283)) (node (lf 1062946280693907620) (lf 126453166243942) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1035945575395639430) (lf 963862685677174824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980549813) (lf 127552476479496) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073885339) (lf 963856091493089308) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 810731503327019032) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769369) (lf 7084387489496965791790) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345131228) (lf 140747421515796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342732825) (lf 810742500255236140) (lf 35736342732825) (lf 35736342732825)) (node (lf 94905178124558541550665770) (lf 7084333436405832597532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1035953273856082082) (lf 1135012667536048192) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211529) (lf 118760544075846) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1161947396767268868) (lf 3244315) (lf 130856782774366) (lf 1161947396767268868)) (node (lf 2885984291) (lf 864786795295408174) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 7822284264148849655836) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608643271) (lf 1117019159478976608) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1171471) (lf 3539285) (lf 7969786158045244817434) (lf 1171471)) (node (lf 128104984289447) (lf 1026937276360065108) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325167) (lf 1116979577060458526) (lf 17114325167) (lf 17114325167)) (node (lf 1657395039200722992) (lf 17181335680) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 10268893331) (lf 3309953) (lf 1044956071641022512) (lf 10268893331)) (node (lf 131403384971407) (lf 6198808653873847435288) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 9298275998224501112872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956283609) (lf 7305676339897124077576) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 103914654638229) (lf 878300893987373086) (lf 103914654638229) (lf 103914654638229)) (node (lf 516119) (lf 1035911484695953432) (lf 516119) (lf 516119)) (node (lf 14967070875) (lf 864790092018352180) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099733975230) (lf 14765260832) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 7969786151448175050766) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 107214464090164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95507501207548606221221916) (lf 1026906483659112476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 66528037642343) (lf 1135043453861691504) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1450145) (lf 3490145) (lf 1062977065743876122) (lf 1450145)) (node (lf 1342097980676988962) (lf 117657073221718) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 106115691323553) (lf 6862999535715749363752) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056439) (lf 129755661099078) (lf 2056439) (lf 2056439))) (node (node (lf 48932092911641) (lf 83572212629528) (lf 1062977069904625752) (lf 48932092911641)) (node (lf 35737416605737) (lf 711652311524687896) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364884) (lf 7822257251347178405932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599003) (lf 81373390077966) (lf 16980599003) (lf 16980599003))) (node (node (lf 34636696870927) (lf 1144021518340046878) (lf 34636696870927) (lf 34636696870927)) (node (lf 9076653869361316282518) (lf 9297870667660967264284) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 9150449853951027707962) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 140748495257636) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 6051252713483388846100) (lf 4764803079)) (node (lf 125906229436549) (lf 107214866743354) (lf 125906229436549) (lf 125906229436549)) (node (lf 139101174472885) (lf 6420223629252828135454) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257833) (lf 1153019920025387016) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190542357) (lf 3408241) (lf 6494019616045590200356) (lf 46731190542357)) (node (lf 33538393350181) (lf 139647305891936) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630403) (lf 7896071247040891846696) (lf 1630403) (lf 1630403)) (node (lf 8389566565) (lf 78074452492296) (lf 8389566565) (lf 8389566565))) (node (node (lf 7969714099905612644488) (lf 774704907143184412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11879686313) (lf 7084324427007554584600) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061472918) (lf 94565516967980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067180221) (lf 87970862596116) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191075032088930599054) (lf 1026927928699289640) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526441) (lf 6862963500321660567580) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 963875880890449984) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304291852480) (lf 127555160834096) (lf 141304291852480) (lf 141304291852480)))) (node (node (node (lf 9740061028098481635332) (lf 3522881) (lf 1062952876085051412) (lf 9740061028098481635332)) (node (lf 11745419399) (lf 107215269396544) (lf 11745419399) (lf 11745419399)) (node (lf 4362592303) (lf 7084360459103108497438) (lf 4362592303) (lf 4362592303)) (node (lf 69826438291503) (lf 13289021510) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190661) (lf 3506553) (lf 990888686453653546) (lf 99516071190661)) (node (lf 1433647) (lf 1135033559263707238) (lf 1433647) (lf 1433647)) (node (lf 15638143175) (lf 1026913080728879144) (lf 15638143175) (lf 15638143175)) (node (lf 991351) (lf 6272532570977943535624) (lf 991351) (lf 991351))) (node (node (lf 6862900449933387776138) (lf 1026906486276390940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 93089501971846011145191444) (lf 9150422813661565763608) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 136903762043093) (lf 95665028595758) (lf 136903762043093) (lf 136903762043093)) (node (lf 9335178535360133824700) (lf 96767358402586) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625612834976808796184) (lf 864785695783780396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105016045559963) (lf 9297942725255005323292) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307766132963) (lf 9372081002112122585152) (lf 130307766132963) (lf 130307766132963)) (node (lf 3326217) (lf 15839313990) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 140753058660456) (lf 1335429)) (node (lf 11476983971) (lf 1026916381881040942) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860077) (lf 9150449837458353291292) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407143526567) (lf 1135043453861691488) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1215997190170861574) (lf 3490135) (lf 7969840201240773361690) (lf 1215997190170861574)) (node (lf 128105521160357) (lf 116561319690324) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738221944865) (lf 6862963506918730334248) (lf 35738221944865) (lf 35738221944865)) (node (lf 1007733) (lf 846758101792555028) (lf 1007733) (lf 1007733))) (node (node (lf 14429642899) (lf 756688309610414104) (lf 1062958376327626812) (lf 14429642899)) (node (lf 8781505959783715651750) (lf 7084252369413516525592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 7084333445201925619756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956185273) (lf 990888684171952136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 846764701413228692) (lf 954849991749959710) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1515687) (lf 1143997876692451352) (lf 1515687) (lf 1515687)) (node (lf 139103053766869) (lf 8412670159695316156468) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841401) (lf 130852622024736) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 73733) (lf 3326251) (lf 8191201123528620867598) (lf 73733)) (node (lf 99517413499043) (lf 98965375549492) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187765) (lf 1144000075715575836) (lf 106115557187765) (lf 106115557187765)) (node (lf 62129454227497) (lf 12013600776) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812127763) (lf 3457381) (lf 8191120068630932701216) (lf 1812127763)) (node (lf 96218878664867) (lf 1135024763170685014) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115557105825) (lf 8412526037910170271784) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056419) (lf 1112511168247480408) (lf 2056419) (lf 2056419))) (node (node (lf 88520954929301) (lf 1035935126880305176) (lf 1153043565162528862) (lf 88520954929301)) (node (lf 11215908654132681343016) (lf 7084306412609045069848) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038939215151126) (lf 864785692898099244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 93468018163726) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357615255) (lf 810740301231980584) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932668993566) (lf 102262098362426) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70926621089889) (lf 118758665027626) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 6936714443421567451156) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 102263910432826) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103915996946589) (lf 756691606333358110) (lf 103915996946589) (lf 103915996946589)) (node (lf 16712016041) (lf 12013699092) (lf 16712016041) (lf 16712016041))) (node (node (lf 83418980840616371656237074) (lf 3506545) (lf 990888686051000356) (lf 83418980840616371656237074)) (node (lf 103915460059301) (lf 125353654616164) (lf 103915460059301) (lf 103915460059301)) (node (lf 178127595274244) (lf 864783494948585512) (lf 178127595274244) (lf 178127595274244)) (node (lf 7852564533) (lf 90169080578056) (lf 7852564533) (lf 7852564533))) (node (node (lf 7969822190145161560200) (lf 810733704162213916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 434227) (lf 9150359763266782461976) (lf 434227) (lf 434227)) (node (lf 66526426882133) (lf 1035922479812231212) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719037) (lf 103364025614356) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140077751713934) (lf 107213658914856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711622825) (lf 8412490002516081475612) (lf 16711622825) (lf 16711622825)) (node (lf 1585337444088922144) (lf 1116998268757999680) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 108864268189756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122439) (lf 3260741) (lf 8560289130689348747284) (lf 1122439)) (node (lf 1384489) (lf 105562445316160) (lf 1384489) (lf 1384489)) (node (lf 4228341791) (lf 837756398552432670) (lf 4228341791) (lf 4228341791)) (node (lf 140203773452463) (lf 14496489560) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 3375485) (lf 990900781081739306) (lf 117110136348821)) (node (lf 25841409253391) (lf 136352529055856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777801) (lf 1134999473396383784) (lf 1777801) (lf 1777801)) (node (lf 2040055) (lf 990873291008933896) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 107212853608476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916265447589) (lf 864774698855563288) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762043033) (lf 8486529190285791756334) (lf 136903762043033) (lf 136903762043033)) (node (lf 115457138711704186634747966) (lf 14765211674) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756967207516209176) (lf 1026915282369413164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 105015911211163) (lf 810733701276532764) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132901) (lf 116555749523540) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 122060286967896) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 5682263785514463297550) (lf 1335431)) (node (lf 1351717) (lf 1135014320159031342) (lf 1351717) (lf 1351717)) (node (lf 68723839311925) (lf 8412670146501176623132) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076870068535266394278) (lf 9150621013826612281444) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 783713206178758790) (lf 3211615) (lf 1062958374045925402) (lf 783713206178758790)) (node (lf 8560081976655523119240) (lf 1135023667417153620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 70922862469153) (lf 8412490009113151242280) (lf 70922862469153) (lf 70922862469153)) (node (lf 1007715) (lf 129754385776660) (lf 1007715) (lf 1007715))) (node (node (lf 7895918115861830975622) (lf 783709907374686232) (lf 999920076843630662) (lf 7895918115861830975622)) (node (lf 8781505959233624260750) (lf 9150287705672744402968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 6862999537914772619308) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445854497302812229816) (lf 129757137141768) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282853224596) (lf 107212987695134) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1466535) (lf 6641539521041959993372) (lf 1466535) (lf 1466535)) (node (lf 138553297944788) (lf 1116991671688233012) (lf 138553297944788) (lf 138553297944788)) (node (lf 70927023808625) (lf 103365099356196) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 9445705821332718682126) (lf 10000343173)) (node (lf 95119098552453) (lf 1135014320561684532) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399665325) (lf 1035913683719208988) (lf 103916399665325) (lf 103916399665325)) (node (lf 13282160193960349040680) (lf 806237800914829320) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14161191059) (lf 3178857) (lf 1062958374448578592) (lf 14161191059)) (node (lf 783720904639398026) (lf 125357412614240) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 141300197695649) (lf 9371756729744811786280) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859763) (lf 135805525491800) (lf 1859763) (lf 1859763))) (node (node (lf 88520954912905) (lf 1116999920173121560) (lf 130857723199598) (lf 88520954912905)) (node (lf 11216124835161333661736) (lf 8486258962213521129496) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122610110881991) (lf 9371810775139363586092) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020102025499227619388) (lf 118756785979406) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 122606352326807) (lf 864783496760524840) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120705081) (lf 8412471988117571960860) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 1116994970223247418) (lf 140202699612319) (lf 140202699612319)) (node (lf 116061638501487749844697152) (lf 15839084586) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 1062939681945321492) (lf 13355835527)) (node (lf 6912548903) (lf 1135014320964337722) (lf 6912548903) (lf 6912548903)) (node (lf 7084401006900703232156) (lf 7084324430306089467934) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906668716) (lf 12013797408) (lf 15906668716) (lf 15906668716))) (node (node (lf 99516071190675) (lf 3424627) (lf 990910676283883556) (lf 99516071190675)) (node (lf 130304007577765) (lf 1135032459752079460) (lf 130304007577765) (lf 130304007577765)) (node (lf 179227241013254) (lf 7896161319033439420456) (lf 179227241013254) (lf 179227241013254)) (node (lf 16712114389) (lf 108860778528776) (lf 16712114389) (lf 16712114389))) (node (node (lf 1270031589472165906) (lf 864776899690758172) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1532083) (lf 783709905562746904) (lf 1532083) (lf 1532083)) (node (lf 66526426882073) (lf 1144008871808729132) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664527069) (lf 122055723565076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53328528793629) (lf 1135014319756378152) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064422427) (lf 9297933718055750565916) (lf 33539064422427) (lf 33539064422427)) (node (lf 6913040483) (lf 9150611986836148224064) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 127555966140476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122437) (lf 3211591) (lf 6936696432321592819738) (lf 1122437)) (node (lf 26940786647049) (lf 1135012668542779456) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575611) (lf 9150449838557864919070) (lf 12953575611) (lf 12953575611)) (node (lf 139654017630382) (lf 14899634270) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230220957885309074) (lf 3539325) (lf 7969840213335401267248) (lf 7822230220957885309074)) (node (lf 131403519221931) (lf 139651063988336) (lf 131403519221931) (lf 131403519221931)) (node (lf 1794187) (lf 9150611973642008690728) (lf 1794187) (lf 1794187)) (node (lf 2039929) (lf 990876589543866376) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 1135014318951071772) (lf 33537051025429) (lf 33537051025429)) (node (lf 134702859460773) (lf 9150539907251877609496) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711884953) (lf 7084387492795500675124) (lf 16711884953) (lf 16711884953)) (node (lf 141304358985951) (lf 130852219371546) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677910169) (lf 1116987274916986924) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227824150620029082) (lf 7084387479601361141788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1062977070778040484) (lf 117655261151318) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195157) (lf 140751984918616) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3490073) (lf 17181671552) (lf 155655)) (node (lf 12953329817) (lf 1144021519279570988) (lf 12953329817) (lf 12953329817)) (node (lf 35738222026797) (lf 9150422815860589019164) (lf 35738222026797) (lf 35738222026797)) (node (lf 61029942616135) (lf 125351842578528) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1171595) (lf 3391829) (lf 9445471640749164757018) (lf 1171595)) (node (lf 89464347826477860678582280) (lf 116557561462868) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819325087) (lf 1144001175227203614) (lf 12819325087) (lf 12819325087)) (node (lf 70926084153393) (lf 2023660) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 2080579607) (lf 3473791) (lf 8560262124484747264048) (lf 2080579607)) (node (lf 131403384971431) (lf 1144052853146370172) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698602707) (lf 1116985074618597416) (lf 14698602707) (lf 14698602707)) (node (lf 113643491687329514818043960) (lf 1062939681140015112) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914386186389) (lf 774706006654812190) (lf 103914386186389) (lf 103914386186389)) (node (lf 9002839869819446395028) (lf 1116976278525444120) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 7822284277342989189172) (lf 14832853147) (lf 14832853147)) (node (lf 140203773386943) (lf 103364830920736) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3408169) (lf 990876589946519566) (lf 1335443)) (node (lf 55528894341157) (lf 878307492533633076) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 963856089681149980) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243941) (lf 1135033558256975974) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879587977) (lf 3375457) (lf 129757137289242) (lf 11879587977)) (node (lf 32438747504683) (lf 1026938372113596502) (lf 32438747504683) (lf 32438747504683)) (node (lf 96718788228421268019740704) (lf 7084333443002902364200) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2007267) (lf 1044938479656304700) (lf 2007267) (lf 2007267))) (node (node (lf 48929945329673) (lf 954870333587488792) (lf 129757137797208) (lf 48929945329673)) (node (lf 35737416622121) (lf 7084261376612771282968) (lf 35737416622121) (lf 35737416622121)) (node (lf 990910679573217428) (lf 9150395803058917769260) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389615675) (lf 8781695088973470040072) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165839) (lf 1134993976845107230) (lf 52229017165839) (lf 52229017165839)) (node (lf 1368215) (lf 711654509474201628) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 1144013269855240244) (lf 1826911) (lf 1826911)) (node (lf 70927023611969) (lf 127554355527716) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 990876590349172756) (lf 1006706695)) (node (lf 99517413499013) (lf 954870335869190202) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100906021021) (lf 9298275991627431346204) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108608659625) (lf 1112516660436992008) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1220629) (lf 3285391) (lf 1062971568588308512) (lf 1220629)) (node (lf 26941055131685) (lf 136352529055840) (lf 26941055131685) (lf 26941055131685)) (node (lf 9445602264933595480224) (lf 9150422822457658785832) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121131109) (lf 129757271015475) (lf 8121131109) (lf 8121131109))) (node (node (lf 119307817394313) (lf 878288799225069596) (lf 119307817394313) (lf 119307817394313)) (node (lf 11879702697) (lf 6420241640352802766872) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 963864884700430380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224768221) (lf 130851414065166) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218043535) (lf 92368305651752) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416622761) (lf 9371702679952213475356) (lf 12416622761) (lf 12416622761)) (node (lf 139652943757470) (lf 954868681635692608) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304291885304) (lf 118759067680816) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 1062946279015186452) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 963875882702389312) (lf 15503532199) (lf 15503532199)) (node (lf 9298023808193998979228) (lf 6862972508620426952734) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69826572574823) (lf 12013928496) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321931657349) (lf 3424633) (lf 8781650068370359042084) (lf 86321931657349)) (node (lf 1062952877965025450) (lf 126456924340326) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1777863) (lf 8486466136592473571368) (lf 1777863) (lf 1777863)) (node (lf 16443547861) (lf 15838806024) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008776339) (lf 963877533110681628) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 9150395792063801491480) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438565912) (lf 864786792409727022) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445872513900345131196) (lf 87971265249306) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528777241) (lf 878300894926897196) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550665754) (lf 8412499009715336232988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1144019866925006912) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 14765572166) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 140752387571806) (lf 1106053)) (node (lf 11208532131) (lf 954858787842981934) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 7896071240443822080028) (lf 33539064504349) (lf 33539064504349)) (node (lf 131407277777095) (lf 136347495825504) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 148436083138566) (lf 3359063) (lf 990888685379911706) (lf 148436083138566)) (node (lf 101716705222821) (lf 1035944471856726100) (lf 101716705222821) (lf 101716705222821)) (node (lf 17114325151) (lf 9298275992726942973982) (lf 17114325151) (lf 17114325151)) (node (lf 13577380161132323209264) (lf 17181892736) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10671562903) (lf 702645114081869848) (lf 1071977669405294640) (lf 10671562903)) (node (lf 131403384938639) (lf 6346382606463792283672) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 9372062974519473537064) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 8560054936911655288840) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506840682645) (lf 837756401438113822) (lf 121506840682645) (lf 121506840682645)) (node (lf 93696104730989123072213014) (lf 9150620972045170425880) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 9150449850652492824628) (lf 14698569883) (lf 14698569883)) (node (lf 9445881518900173848766) (lf 122056528871456) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1089541) (lf 3195179) (lf 8191147080333092323342) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1026919680415924276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95509714830349899919687724) (lf 85769423945756) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 62129454243881) (lf 1144050653250650224) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 96767761825928) (lf 3514795) (lf 7969732118148251156512) (lf 96767761825928)) (node (lf 1342104577880981547) (lf 117660831318102) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 141300197744817) (lf 7084360464600666636328) (lf 141300197744817) (lf 141300197744817)) (node (lf 2023651) (lf 1153030368271532102) (lf 2023651) (lf 2023651))) (node (node (lf 84628054252200188107210772) (lf 107212585041944) (lf 9445804941206451241048) (lf 84628054252200188107210772)) (node (lf 62125695672361) (lf 9150296712871999160344) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269854716052) (lf 837764095133827116) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16980598971) (lf 84671925010446) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915343) (lf 774711504212951080) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 7896161328929044070458) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889525345) (lf 96768432144426) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 990879888884105236) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 1026922978950807610) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557073053) (lf 7084306415907579953182) (lf 106115557073053) (lf 106115557073053)) (node (lf 16712016101) (lf 1153057303420731400) (lf 16712016101) (lf 16712016101))) (node (node (lf 46732801155093) (lf 3441009) (lf 6936741473815424745508) (lf 46732801155093)) (node (lf 97318390292645) (lf 139651063988320) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 864783493874843688) (lf 1728707) (lf 1728707)) (node (lf 8389566549) (lf 81372987424776) (lf 8389566549) (lf 8389566549))) (node (node (lf 7969822190145161576596) (lf 878296495806578716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953460909) (lf 7822194189957278826520) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 1116987273641721900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 90169885884436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191210140627843104918) (lf 1035920282600914984) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526425) (lf 7084324429206577840156) (lf 12953526425) (lf 12953526425)) (node (lf 70925010280481) (lf 1026926274868412480) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304157634752) (lf 15839133744) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1188972293469052934) (lf 3547567) (lf 990910675210141716) (lf 1188972293469052934)) (node (lf 15503581351) (lf 1026926277485690944) (lf 15503581351) (lf 15503581351)) (node (lf 4362592287) (lf 810734800788160542) (lf 4362592287) (lf 4362592287)) (node (lf 1648386740367253606) (lf 16577511494) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 117108257235077) (lf 3539321) (lf 8560081977201117233194) (lf 117108257235077)) (node (lf 26941189349391) (lf 1135033563021803622) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564253833) (lf 1035920280117837864) (lf 14564253833) (lf 14564253833)) (node (lf 1040503) (lf 1062927586511929352) (lf 1040503) (lf 1040503))) (node (node (lf 8043492070650799079562) (lf 1026927927893983260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 93091568025198314593337380) (lf 7822284261949826400280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441764505) (lf 1116988373153349678) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445872510601273245884) (lf 103364428267546) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10625756950164884652056) (lf 878307491996762156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399583387) (lf 9371729701549977747484) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108474425509) (lf 963886874932985940) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162383) (lf 130855172161606) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 15973843054) (lf 1597573)) (node (lf 15235080355) (lf 95666840666158) (lf 15235080355) (lf 15235080355)) (node (lf 68723570860061) (lf 9298023790048298139676) (lf 68723570860061) (lf 68723570860061)) (node (lf 127008828350631) (lf 1144050653250650208) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10671480967) (lf 3178841) (lf 990895282449776666) (lf 10671480967)) (node (lf 128105521225897) (lf 1117009265149542484) (lf 128105521225897) (lf 128105521225897)) (node (lf 70922862567473) (lf 7084324435803647606824) (lf 70922862567473) (lf 70922862567473)) (node (lf 958563) (lf 972875935735545876) (lf 958563) (lf 958563))) (node (node (lf 10671546503) (lf 878294296514854936) (lf 1044956072446328892) (lf 10671546503)) (node (lf 8781442908838841073806) (lf 7822122132363240767512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237843) (lf 783720899605282860) (lf 121510599237843) (lf 121510599237843)) (node (lf 141303956054201) (lf 1062952875279745032) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990879889489084564) (lf 963857191004717086) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1515671) (lf 9298275989428408090648) (lf 1515671) (lf 1515671)) (node (lf 121510733455517) (lf 9150539922645040398388) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023841393) (lf 140748226822176) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 9445579720543152078862) (lf 2483200005)) (node (lf 125905692565667) (lf 107214464221236) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187757) (lf 1026906484464451612) (lf 106115557187757) (lf 106115557187757)) (node (lf 66527500738601) (lf 16577003528) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570256915) (lf 3359079) (lf 1062946279820492832) (lf 5570256915)) (node (lf 102816082665643) (lf 1135024766928781398) (lf 102816082665643) (lf 102816082665643)) (node (lf 141300197728433) (lf 810740299420041256) (lf 141300197728433) (lf 141300197728433)) (node (lf 2056403) (lf 1044953872819093592) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 83572212760600) (lf 129757943136360) (lf 84122774184073)) (node (lf 11216124826914795126824) (lf 7822176175558769311768) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511405016791359471638) (lf 864785693971841068) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144052860663316666) (lf 96766553096206) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 88521357615247) (lf 878300894658461736) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639541) (lf 7084306414808068325404) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145188270110) (lf 1135009369001033786) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 70926621089857) (lf 14765342762) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 7969732111551181389844) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 107214866874426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 9150341752166807830558) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117020816129425576) (lf 9933086740) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980840614172431630340) (lf 3539313) (lf 990895283120865316) (lf 83418980840614172431630340)) (node (lf 130303739125925) (lf 125357412712548) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 9150449844055423057960) (lf 1630279) (lf 1630279)) (node (lf 7852433461) (lf 93467615510536) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 878300893853155356) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 9371720692151699734552) (lf 483379) (lf 483379)) (node (lf 48934106603545) (lf 9150620983040286703660) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224653533) (lf 108861583835156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1318945) (lf 1116985075893731368) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 8486276978811053899804) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450662432) (lf 1135012667535917120) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3318163) (lf 118759872987196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 1062971567783002132) (lf 92919001325703)) (node (lf 26940786663461) (lf 107215269527616) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341883) (lf 7822284265248361283614) (lf 8523341883) (lf 8523341883)) (node (lf 17047609574) (lf 16577658968) (lf 17047609574) (lf 17047609574))) (node (node (lf 117110136283269) (lf 3391869) (lf 999920074964582442) (lf 117110136283269)) (node (lf 61026049810447) (lf 138547794247792) (lf 61026049810447) (lf 61026049810447)) (node (lf 1908873) (lf 1144006672785342504) (lf 1908873) (lf 1908873)) (node (lf 2089207) (lf 1062930885046861832) (lf 2089207) (lf 2089207))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 7896161310237346398232) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711885013) (lf 1035923579323858990) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 122056126218266) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805829789) (lf 1026927928967725100) (lf 10805829789) (lf 10805829789)) (node (lf 138001260044443) (lf 810733702350274588) (lf 138001260044443) (lf 138001260044443)) (node (lf 134705812644005) (lf 1117009263874277460) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293455) (lf 127557845188696) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 5903624714399380570126) (lf 1597575)) (node (lf 55528088969251) (lf 1144009972192886830) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221912093) (lf 9150539909450900865052) (lf 35738221912093) (lf 35738221912093)) (node (lf 9076843046387410583718) (lf 1117018059967430756) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879440521) (lf 3244383) (lf 990910675612794906) (lf 11879440521)) (node (lf 8560118005452542083208) (lf 1144030862913814612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 96716463925156082222497824) (lf 774711502401011752) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1007699) (lf 846761400327438362) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 878300893584719896) (lf 129757137649734) (lf 1253401)) (node (lf 1450033) (lf 6198817661073102192664) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 7084360466799689891884) (lf 121510599237781) (lf 121510599237781)) (node (lf 9187586568371679461560) (lf 1153042460013756424) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302559) (lf 1026907585788018718) (lf 1302559) (lf 1302559)) (node (lf 1466519) (lf 6862900449926877265948) (lf 1466519) (lf 1466519)) (node (lf 121510666338460) (lf 1135006070466150452) (lf 121510666338460) (lf 121510666338460)) (node (lf 70927023808609) (lf 108862657576996) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3309873) (lf 9445732842930482954254) (lf 11074084997)) (node (lf 125905692598437) (lf 1144021519816441908) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665309) (lf 9150620974244193681436) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282196226605860044840) (lf 846775145363636232) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10403111059) (lf 3211625) (lf 990910676015448096) (lf 10403111059)) (node (lf 837765199746654346) (lf 126456924258400) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 141300197630113) (lf 7896044225443127574568) (lf 141300197630113) (lf 141300197630113)) (node (lf 1728691) (lf 1153057308789440600) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349909) (lf 1134990678310223896) (lf 1062977070307278942) (lf 101715631349909)) (node (lf 97318524526761) (lf 756688307798474776) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881943) (lf 954857685445673004) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020102025499227619388) (lf 14765113358) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 122608365609119) (lf 878307491728326696) (lf 122608365609119) (lf 122608365609119)) (node (lf 3825541145) (lf 8486258964412544385052) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 1135009369001164858) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002361) (lf 130853293113386) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355901063) (lf 3178813) (lf 6936741465019331723284) (lf 13355901063)) (node (lf 6912598055) (lf 1144016569262653498) (lf 6912598055) (lf 6912598055)) (node (lf 9298023808194401697964) (lf 7822194193255813709854) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16913375404) (lf 16577200160) (lf 16913375404) (lf 16913375404))) (node (node (lf 117108257235091) (lf 3539315) (lf 1062968270321811492) (lf 117108257235091)) (node (lf 130304812916909) (lf 1135032463510175844) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503909063) (lf 954855486422417448) (lf 15503909063) (lf 15503909063)) (node (lf 16712114357) (lf 118756383326216) (lf 16712114357) (lf 16712114357))) (node (node (lf 1270046982769180699) (lf 878307490923020316) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1466531) (lf 9150368770466037219352) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 9372062976718496792620) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664527037) (lf 127553281785876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342749209) (lf 1144021519011135528) (lf 35736342749209) (lf 35736342749209)) (node (lf 67624059232283) (lf 9371720694350722990108) (lf 67624059232283) (lf 67624059232283)) (node (lf 15504023779) (lf 9371972915721065496640) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 15839232060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342651529) (lf 3227975) (lf 7969714100451206758426) (lf 11342651529)) (node (lf 57727649128485) (lf 1135014321366990912) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575599) (lf 9298023791147809767454) (lf 12953575599) (lf 12953575599)) (node (lf 139654017630382) (lf 16577708126) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 1062952877964099632) (lf 7822230218758660702340)) (node (lf 131403519221927) (lf 1135043454868357240) (lf 131403519221927) (lf 131403519221927)) (node (lf 14631321738) (lf 9371972902526925963304) (lf 14631321738) (lf 14631321738)) (node (lf 70926621024345) (lf 1062934183581794312) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 33537319477269) (lf 1144000076588236828) (lf 33537319477269) (lf 33537319477269)) (node (lf 134702322458773) (lf 963853889584152600) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117012018962530456) (lf 837768493180338228) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 141304358887647) (lf 140747824168986) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12953329823) (lf 1116999921515298860) (lf 12953329823) (lf 12953329823)) (node (lf 9224218816401005428890) (lf 7822257242551085383708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099005867797004452) (lf 1117010363385905238) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277077) (lf 14899970142) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p41685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc42d484770b8245d483a453781160224200872f0e6629f43cc8a8087c714c4012802109fa1434008836301fe0e5c1c983910de648240848537150e140436b80cf07c61ad44038a4b0e5e479c564879b1599201e36b83b306aa1bcc044808708d610148ba83712042412442087e1111e457c2d381af03aa266a1f1c3b306aa022c04484010d82292c2ed846b080a45d41b89063209221041f187e111b21a8229bc109072e0e541c9839107661bcc298808b011207ac3dd87a7151e14dc2008a9303d6042437986d7019e04bc40388010f1a1f842d3888f22bd14de08486f30d6a2a7c30f8501019e135c097853723b22002547c7a7004a008427e850d07662a3c35a8a9f0dae033c57691e724152a7e909872b153d2bb63d981eb07660d5436b80cf025e201c400872b0fc22bb452d884d04ba4882547c0250f4e008427e850d0766022c044802308021b042f28a8f0b861e3490d4a8f8f660d8c044808703962a3c52d921308d6101436b80cf03ee45d4230906a951f13f4547876903ee167a547ca450eca19640fb845c948b13f45224a0f955a14c4012857707ae0f4490283b30dea13cc00c855120b6139490f8a0f241129160c8859e941f0e541c9839107660d54379808b011204248f78a87141e2a3c90987a702662a7c400872b0fc210044268a45244311ac1c7521f94c624848f7c5010dae033c084813110061f644438514a0b715dc1eb871107a248141d9836306aa2ab42798023002215448f7825520b6298c4908a6f0dae033c084822502620dcc90ed2171005416e010801106c603fc904810920b5486e54f86d7019e201a82dd21b150e2b0455d80cf0c6a089482d521b87660d540f587bb02662a4c56a88030dae033c11287d910860dca8f7c0230022177c2ff85fb049e19648f98af723de29d290cc5df0c3d485e47c8842a42b1ccc3c64a8f872e0e4c044808703ae077c0e58994941f097412d8a8f141e188433a8a930f4a2a7a8bac3b306aa0a0413d917506e5483e3f0884d071d2ab627986f5155a1c6c1e88571241d20a64748828916f240445b521395361ecc5314aad8ae22ab2908c0cf20b12ab636c8ab515461ebc556520f94ce2a8c3dd8aaca41b1eec51a520b8f661e9c403872f160d297e56687a51581201e1aa87a703d6297c0978405100e0dc43ee8848a41324b43dd8936a40b13cc4eb920513a545e6280917922bd481e40288e910d148164e386f50f761ebc4de89db07a2480e36c871a91a3234c468520189061cac8fb878ca3ff1eec3d18a80a3fb114c0cc51fb8d720eb28fcc72b0d8147de27e8089010e009401180190022170c08681fd039547d630883aca3e747cc3dd87af14f947ce53587b1159147c653c87bb158947be3d98ac0a3db1f7440351eb95fe473452c51e98b7e07528f3c35d0dee1ccc36051e587361b028f1d1e30446088451751e393ea08944f251e186b60e0a1c3c35b070d477e045802300220954129845705cd477657f8b030f3629e21f2c35707c9476e3d38a74a3b3240444743198e561e2a18bc31707420c628ebc08b04220af28eac3d323a52d565aa855f169d474e08881508fff231c3ff51d18a0614aa8e7c58702dd1dbe1ae83fb0d5a0eb21c0c35b07011dae3b786a50ed547361ae872f07fd472e37d81110a0615228e4c6f50db62e028e3c35d07f14716371876c9383271c4eb855f1381469e2369173894e0e3c8b988648c071bd48d345fd8df209ac2f1861c89971a9435b852882ab17f43538602829b05541cb814c898f132c1c984c699af336c667879f19ad470e3ab87cf0b3a0f548e0c6dd0e3d46fe6ec8e130f6e385a8dec3d302a60e9c14f51bb87260e8414f51b99bc638b43cd8e2ea36f1b9c2fd51b587a60a82460c3cf03fa054a25dc4bb095e0eb23ebc7d7118146ce1e88720a36333cc37a8b3b235233ca8d7c6f5235b0f54390452f96062b143d38a788a4f149c354852ea3571a9435b8524906f234c41b42a384ce188214ec29d072a0a8a5c0c3d50e3d0436087810d0b8613f40164b7f96fe2df45c08553170d46a61eb8720a34f0f5c38f4cdd99ba33ac679855319c1337666e8ce50aaa337a66ec5590abe33725bfcb7716fe15545bc4b778ab2157c5bb51a584de177c30e51a38db61c628d0c1190b7e123c2a486b70f19467e478882ca33b0bf433c519b83424666027808ea32f1414360519584d609a433c519380660a0403548338fae20ca8c8c02b004613fa411c8a31045463e2c486c0905f23cc417518d808e02428c5c04f23130bcc0485165a2ca20ba8c3c58d09fd461601d827d23070134035518185e20ab28bfc6d90e3945f601d827f0bd208aa8bdc3cf099145e6350889122ef23e446d487b91e221ea8bac38f108245ce480884ca2e3013c048516f85ba19728b6c8f10fdd45ae3f1916991e220228b3c80b22cb23cc3f8482191c220828b1c6cf0e7d22b645788aca2c311ac1ab82a7080e0f928afc5010a69457606d80e70059456e37c826707594566244873307f9455e1e7820702a5389637b867504de188a681d1571c4a18d468151578c4e18ac683515584ce18728a9c573052d4546133864d09be187a8a7c34d05d50a5e0888548851b0a5c14683aca29b017c272514b8762101425051498bba18228a3c331064635e2118c231047a00b2380c6ed0e01) (ReplayFast.packedGroup 6 0x25a452580cb081e3d524f2c089011647340ca808706b60e141c98397078a072c838892d12d2292c535899b03ca10240ac907c93b710942068958936b0f8c2cd876313b624544e389490f72079c4de844d240226d24edc9db21c62794515892d13e225a4065845114d6079482949e587821e7c3dc91ef08a2253448c89e5240b079c900c0cb1e9947be2018089010e28944f68a81124225741aa86cb088a032c0f38a4106e2410c42181590fb2264c401848f0396041409750e3889a115c868c9ed0f7227c24edc9db089a42d6838908194d61edc56050718f6a41ae3dc8a7493b70b1420180230022093c4ed905f94564114312863702aa2aea4edc7b5146a088482286250c6e05544b6893103ce032c82643e3880613f42d08807089e0f8c4ed844b07c1276e4e387ab13b50f8682f83e12089417e51587ab147541161e086ed06aa1b2c1108aff8e0e0dbc46cd21711c9201e4038ac90f5a29aa403c7ab0f7229f21f1c9f10f5628021f0c63904f32bdc3d58ac083a3022490283e3100e28e41aa83b311b2074413c83e1158a411428f859b032a2bfc20186d10f6629e4227843913fa2964110872706de21143ed88fb0e814116562893b147213f404480230042004454b80ff0b3a033c0ca845308b629e44fe824f03d608848264ef58a3e16721f0c8d907c213f42bc859c87c348141f18807147223640e8827907660d5404480870b362b1454b86d707c2100c229844708b629e42978a5913fa11ac110832d06de210c3ec8867093e078c4d28e95821e123c0e543e187c623640e88ac5240a201c51c8279011602240ca91cd028a29641f0840514f2131424187dd95e61e8c58143e187c602240e89205100e28e446c8279032a031c2cd8a970dae0ecc1aa85510fb909e61008ac5127609e40678a970b360f8213ccac504f20f8657f87b3040a29e213cc93b0322075c1d98355011602242a8859b239a2a5c2bf8a590dae42044d28107025e200c3ec884306e20dcc206821d044a27f456c865905d1074646c920507c6201c51c83b309e613f42a889771dea07440eb859f0b4242d449d80cb04f241c442187d9100604bc084856b156109e651c80cb07660d5404580890aa2473452c840f20d63a5482f904507c215ac5588109025e200440187e10fb22134421838f04f20db285ac8d9100e3bd485a81d09deb0084008851f020107461f189770112021c77a8ac503ce07740f4893b134a29e40878481039507360e683a303a13bd61f18807147225dc7a680d101962a5c2bc893a91b30f8c0448ef511b2065c4bb90859eb641267c680892091416e37b920091b3031c8f78ef5240a0f8c4038a3907660d54279808b0112008c01080110aa215e42b5893b01f22ac40cc86f30212100c82d8453089e10e457f89fd049e2964368822106e2210c3ec88030262438c86888d9210947be77a920507c6201c51c83b314722a5c36b835501120084008855123de065c0cc80c701fe100c3eec57306e22ac442485010fba222c28a51ef952e28e4010801112ee04040688f5aa3d71ad43b24ef59dea42d61f1820720b53bd61f19205100e154477a8977040a416a840c1f921013bd649d81d714720ecc0bb80cb1dea41c442187d9100604bc0848107156226940ff90818a5e223e247888ea0e3100c1d9835506da0dc411086d113fa2bfc228905a9deb25dc51c808b01123bd4214840f23d53bd64bb8a390042004449d8aad81f2032c7aa480787c6022477a897720e2201c556819a900f41c41f18ef512ee201c1ad84fd15da06442ce86e5070a0f1482d507187c63bd44bb880701d224ec8388193031e13f404580890b3a473452c905b20eb2b1427e808b01120f14262848309022c0c2e289a50b5a078485c908107ba42d2838c3e31dea25dc838818d040a41d28f4c6e50ed141d65628a790a5e1ecc57f86e50e561da2838c089155a0662831c7df10d93bd6403920509e613f40448021002205dc77a80fb028605042cf8f751f1a4004770817b05023f641bd8fa29deb05dc40384fd0b3e022477a90619f1a3d6c824c1791ee93bd627a83e3100e2a5c90284f320023bd449d8573209207f482dd1f115e541265588ac509fa26942e185ab1ffd3bd60668ef5050602b48324aed89fa0224576502189fa167a576c197032a11642ce4aad8896116453c8a9f95fe1ec45794a9b8bbe17ea547c8e91009283e23e83f8900f0f8c4038af2911f0224043811923d1201e56286eb06b61ebc3d191f115fe2c0c1e2844d0e560e1428f876887c713cc1f1853714561bd4403871b07a2483451248078db228ec3d78a348e231bd436d9219072a1c6a29bc6f50dbe0f2c38d43e380460d8c00884f30dea0f8c38d86db04aa1b7436c92050a6e1c4454d87af15251c4627992050dea0f8c38d86db0db21b7401183630022095429b871115ba1ebc56a471189fa16742be822506c6008400880ff242224fc3d789368a6f13f42ce801106c600845438abb044a15f407f921112590f8e90283b306c62ab437985310dea13cc27e8089010e0084008855107220e4c1cb83d10e220f5c2bb80ff141e0f8c5318a6b12421b5c06781090a6e29044038a81151e1cac3c685a70b86457c0e5888f03ae1f84400812e951f298c36b84fd011602242ce9071208e418446cc3e122e9201e379853109fa)) (q (ReplayFast.packedGroup 6 0xf8433c848d04c60d1c189427984f207441e684530fba1b8485a853d15e625cc277849e8a7b07441e687dd0dc242d413c8453219e13bc24f8b0289df1b842268453079a022c043802100221bdc39584830f1a0c6486c867904ce191c2ef92190a7a13bc82d85fb054203e43b184b52109436613183450625433e4b487b512ed42d637a86510e351f7613c81d109e61144008844d0046095c1e687dd06a20a6a840c6f524051f761d083a904c6099c33c8319093e480c3ee4b0396061e8c562507583fe170a838c0cb025d41ae0a3820895ff0f4c03f814a95f7145c3604acd89021322522c263062528e637683b715fd28d6010801113b7050407c43e18e561e2c8f2872b09fa407c522878a87071adc3b4427983a209e41ad83c70dca0e0c121823b070a022404591cd09fa19743b587670a3e1cac2cf849f01d2063c1f0880514b241d449d43e18caa14da13cc1d104f21bd41ea86d90caa1c6a19fc48d0cf109e60e88805079a276c19f8ac50f4609e4581433f93b6074440283cd067e008c008849f146a120c261834b04ae0f824edc1d1100a0f3419f802300222bcc24f848309860d2c1f089db04ad20164028ac120d62bca402d1f1159a1ed453543e1867e022404591cd03a220144ed8a35158a1e8c1f08b02946b1b840e884fd093e2b343da86f70e5629ac51a876893b71ce40e884fd15822bcc3cf87b9093e276c53a86f70e5628d62cf83cd09061e2c26184c5068a080c33c857f04ce191c26f9218900b41c451c87b50f7228d453a83cd100a130a51cc65d14b228e456c8afb13f928d6838808b159a1ed451a8a5515aa29d44fc8227068a103486782a7142d41c632e8a4b14562aec4f88afb844e103486c4acd8f6e1ee4560452f959a14ba52fc7e114be29aa3f0d1ff23b62bea19fc6e301160744043802500461f84838872b0ed21d9c28b833f07c32bcc1f091f0867f1bdc1ea871b0c9619442f2865d0d820e6c1ce878b0cf20cfc18950718aee1f763ee8ac48fc342d424f81d107c30f3413cc48306a2130a0e8c1d10fc21ee43cf87b504f20f8453a908115f51f8613c83e103a241c43f090818ae6416a838d08103a12b368388acc944b0e1c224825284f309e40e8484b891228923efc7df10950dc61aa8370a03f1bdc3958788a03b407c7ae8089010e069c0d1901c910f23e444351fd8b464122871c95d0f6e25ca098c9b50261435e1ee898ea1a30d6c22683c50dca0e12828c08923f9410e0448021002203ec07f84590331407e0448087203e41440d79042a0bf24044715059a40e04ba415c8d310554156045808706922bde264839506252896045808913cb0d74399840087c70f1426143e183a20f841f189e504f227c43f0872b210211443b587690dca0d3c87149e583a21ed43cf89d315f6074413c89e503a21ed41f183e10112008c008872b13f21144902876b144a1da40cd8a550cb21b944b9825515aa28d4207822521ad2bb60688159208d2b3654087b915990f8e0e883e320a9298e43488e791d2239a522c48f0a72170a1f1c1d107c609e613c87a90f6a2b221f1c55103a20f841f18403058a008c0088453089a093c5228011004203e4576904514c618e44b94aed94561ed451a4a638442411431c9059019624da522c1d1138e1ed44e943e3858a0f8c3da87ab0f3e276a51dc6750639289601080110e561da437186e501fd276e57d8af70ed61cac32e884d8dc21da21f1c84d040a481452583e3138d21369028a4b138e02240cc83e392d2104c560879d0f5218e45668ac9208a1cac8f48a2a87c3074427e802100220f842cf83e30326063c07f90b5078a1314402c483093f127c3f0cacd0f3a2b0224fc7b50f3e2bea1f1c1d107c213f42ce859f01120f8c24f8195040a42d224fc45308b643421f1c1d10dfa0f842bf84fd0b3a167c04480230022154416283e3032a2bb420184530ec6093c838849f0f72289453189bd12422a0411080cf111e41343edc1e11325127e16280230022093c2a88a3a87c713f42cf83e3040a41c21f1c08909fa16740458a45239a075c2cf86ed07c6271c543892d159a292c1e086c9111e0d5c4cd810708ea276c535832d080e127c43288690fc21f6c426880511ce0e3c099827b0e0d276e27e82050b3d26d68f688ec87c71ed43dc820514e90e261ad838887c307442a8851f0a3a26d41f083e30ec6276c82f50718f3e1e84535505f83a2415684089e5a0e207424edc40303a2008c008844d08a212d412789db13e21ed44fc49db83a23f3c4f289da9477417c4e349e5865e1ed44e349db8aa2274c4ed90451469276e312863702aa2b521f0c9e5216a41f490290550f6a1eac3cf89d3058a008c008824f07c248044ed8f9c87c328ec1f0520581160224507c35d141d276e04580890b3647344ed920512a928ee045808914762c1c2068483238e296a902c413144148061108a34a0ab0b140118011049e271c4968a4b14560884206905507c2032c2cd896893cb27944f89081011641f41a782e721c62b243d48ac0a3df20ac46988ea93cb13f43da87ab0f3e41c483e89e502ee16848f7834f13f147be57d872b0ece27e4871c08b00460044171865904a941f61ad83c5070927964b9859b15ed26d627e808b011226d40ca85a1239a279483e87b5146a24dc9028972a0fb02240ca8a2b125a) (q (ReplayFast.packedGroup 6 0x16340b7522f8df61bdc2e0522b873a1af430e52298fae21da910c36304a9485607d844b01fd203e463880ea413084417551f384220b0a8f8c77f0b8947963a487550d81477625884bd075947061b0835f005920fe451883ea34f09748a4517f87a6054a889c1150a91442637b848924291e3637b878ca20f0f5415051058e4a1bbc3cb866b0ee943be1ad80e907920e12583c08901160fe61ae83f88a5306440c68528950306bc7e54a7da3ba2c1c53e879515012c1e3d087ad160d0bd617a91a6a1d7023c03487ef8fde2a7e47887e2900f48a44038a9ea0bf0e5c1c981d487f3121c1fc50319f9205dc816c4fd0b41408e24184c28fc31f8427e82050b423f22489c91313112b26045808714bd2ad60358a2b91c21f9a390c6f50e41265e4cb8959082a25324cbc417085627a249fc31304de19da3f0c7e11f09244e4c382a7131d1f8604481d7010e265c3f0893f039a408c4cd80af2472441448a89a11226020c0f38983128a114c82884c70b361f144ca89a50ac218e4883493f810e02bc91c910509d6269c37b84830f8224fc18c49a789fa17148ff85c0927f13f437b84830efe13248488af7072e0e542e186790a961aec30f47e183ae2ad449f92391456265c24887e103ae13f491989a723fe43ac2e04ab58fc2022c04383171436075c49f9239205928ae3f081d70112021c0e68a2a927f1f8456481d7132e245449f81e10ab6269c8ff8ab4932f1f844cb903114fa2b2458387a70f963f4a47fd05f11fd40c60eb9239132e075c818922d21de3f4c3e6899703ae40c491684fd0112021c0e685c10df61b6438f9105810e43f627b80aea1df1e4c2978279219b1bd48bf508d8112022c0439208932f265c3ed908d132e1bdc3f081d70112022c04381cd245a223c91c877f015e0c5c87787bf21fa44145358a0d219a29e287ec08b010e0c5c496892921fa2472882c08b010e0c5c0f58a131546441481650efa3ca29f2846c6f703ae021c7e99031245a201491c80af09ee1c82818c9970fb528ae81189a693570f5c8bf47e18fc2265e0eb8915810e020405747e183ae022c04391f10fc2265c44787db145642343e189ab062e02bc27b808321de078448e893b126e40c448a50ef8116021c18b8913134a2624866c565205926ae3f08997111e1f6c84687c3145647c40eb80870efe408c4d08913134a02bc27b80830aca26ac883508d94561f844cb888f0fb6120c8f881d71fa613243d585cf07a248cc4d24a2b8fc2265c44787db0906212c0eb80230022022c4968a4b1336408c0ec8969211a1dfc2638af71455423604380af1096292c24180230022022c18b908d098e28ae264844f08960f3412789f1244228ac4e38221219942360458087062e284c3e18ac1158a13dc04189c7206318e4877903105ee444a4cbc7e123e21ce40eb80890116021c4cb848f03960e9c189908d125a2a8c509910914d643ac84887c3205a157456251098116021c3f08997091e075c04481cb074e0c4c8468a13154624b491681cd0dee47c439c80af220a40b43bf922b1fa544162ae8557158a4424543508d8116021c3f08997091e075c04481cb074e0c4c91681cd0dee47c439c908d123a24a488287b31fa602bc3bf902d0ab2154c49d8925221313dc8e051058116021c247808903960e9c189891d124243ac84887c321fb40b42ac893aa11b265c3f091f10e72075c0f581e7211a43ac81685cf0aca156c7e98ab10f86299a816c08b010e40b2875c089010e07343bf8fd3212247cc53a508d8116021c247808903960e9c189922d12a2283491784c0932f1f8442591f109fa022404585c30fb6408c4cd8913132e263c0f3855b128a43ac84683dd246243f24d5c63913051f868f881d709fa022404387e10b82073481189971336244c4d5855b0b5244123f0c7e1247647c439c81d709fa021c37d91ff0b8a02bc3e384f709d60f4438f86a90a8d40b6875902d05ee44228ffc089010e120408c81ca8fc31ce43e58fd323e61f828f8c1d724711f6e3ed8a6b23e224b23edc7db23fe24823edc1eb0fb548ee0eb84fd1fa642442e2902313361e644d55239810e48de27a80aea3ef13f48fb84830b810436012802300220064088810ca46b196c17252338112021c81681a121192bde045808708fe2bda918c739245f113c32f8fce87cf0d5c1f3522d8112021c906c3970726072a848c089010e4832817c46b08e2263c42589aa9203240447f50238112021c8119091034240ba811c089010e068c0d39022a45712448f98ac0a453201c53c52278dea0f5438d5225835e0572911c3a30991488650982a713e11f863f08ac0a43f0814263521b8fe221ce4798872a427223c4b25211891a0c4a82ac47f20a9483624084c9072e072a8d6c6552359482e08c85030a9548262458313074e072a903c04f09ba023c901c87f11c21fca900c08f000e0572436c86d10de23f2422c8e91089215e4808856a3ff078c48951f183be07ac4cd51e5959207ac49f51db84c60c4c1c9829aa1b3122c18950cf8112021c7c78f67035e3cc282dc08b011211048e64b0384ce187a52fc47f21b1210e371852c8fbb0e8c0a547d98fb2210c1b8453d8bda1b02277c8d906e1127e37a83d524050f8622d819884f309e452f81d104f220141ea86f50db21c6c3258025004642d42f2808b010e) (ReplayFast.packedGroup 6 0x4d3610c85fea697093c12985f907094d263ab865ea68f13749a2c2ed0c0a19e29a1c83f066d4d0629984daa5cf0834973533f804203ea99ed2bb09fd4cee04393318bea4cc299cc30d05854cde05e850ca5934b241c253358a62136a999c4dd0207480c8b840fd8206004c07e5331a4124ca2997c5850b0e4a5a991c5f90be24c8a996c74b0d814cae2c786c091730c3496b48a39172228c2f553298cb64c9e3ae92ad8e964aec95686c0a64b181426e5323a57616842cf874b15f54c860d7808ea63f002426e531d8ea21b0298dc7570cb54c663988790a62f1cac3c8531583ee0272989c4890e661e4229ec5f30a794c462ef861ca61f0bbc8b8530d8f7e1da2985c5030a914c2610c82c0a60f17d432e530584220b02981c485252d4c062d888a111014bfe3718768a5fb21ec3f152fb8efe17021fec73507f94be6089811700594bde8b6808e901f203c3fa808ea5eb02cc0ae52f3837205cc45785a0a5e31b9c29652ef841a0ab2976c7e310f6136a975c047231148261099208a5d3060496c52e785ee0ab2972c20f00594b8e3bf87caa5a7010496952e18166058296fc60709b94b7626e92db8ce2232444152d9817605ba90dd21b012949d63078678a4d3011c0475253826a04fc1d652098bde469e30585e4871f23441c7515f80ba02728a5c01d058545261619209057d2dde0d79225000e023a51cc02701f124368b6809091f3022c02b84cd259923de3658a3891e7022c93448f1811613fa474c6f1234d23861638fce91bf15945bb48dd8de24522304c6f10c1114d6379853491b71bcc8af47058dda1c12384c6ed0e111c0e37687028e0f1bb438347778dde1dda3bcc6ef0ef11dd6377877487d30d5c1f4436d86aa0db21b7c35506dd0dce1aa837291a711ac8a548af86ba494a444c08b24e9214647488508fa723a43e9486391d2222241ac86310691fe643187f8801b23cc006481f91e6207a44ac8af1129222e457888a916b234c45a48c791f2236a459c8f911ed228e47c88b290b323e442c489b9146243243fc8c71135214e470887e8fa323c43e846a191be1a82428c8dd0d410e3e429838e8fa721441c7400d8fa600323eac7d500191f463e8800ca4bf022404381cc93571bd44d551ad8dea46b2882c47922092c0e37c8b02a227142488943198dee0c6285ac3d521691c463218710a4331be490c51cf8112473a8d0c6f7234146a637a91a8a3471bd48d151b38dea46ca5c0c6f51701469637c91a485471be41514171811205c20b6c08902d905ce044817282eb02240ba42c181160b0215dc08b0575139626684e4813b021c04e514d899a45323c4c6f70f1110061ae840087ff0d741ff47918dee1e423c5c6f70f150fee1ae83fa857f022c15f42bd81160af20b7c08902dd1436267850c8e3f1bd438f471b8dea1c6a38cc6f50e311e3e37b878e818b0d84062471d8dea1c721c2c35b0709187e37c861e8c471be4311461b8df2186a8aac6f922a9187637c861c8c431be431045e589a2179210dc35f0435454637d9150a2a71bec8a942978df60a5a2a3c6fb0a8d153e37d854e8a931bec2a4454d8df61532915c08b24bd1ace359922a84f31e4c13c502f88de40ba0e8c79303a1472e2b791caa5af0b5c8eb51c98ca24722450c8c711414b5616791d6a5a70eb409f837901f14b4643987e4a59f1dcc71752bb8b0a4aea966c03f042200b2464c8a311914b2e3b98672a5930104129405380a601541d642c381160b0a963c5810b854b16018812700d14b0e03487ed90c61fb28bbc04d2539213e1c786a122ee213a12cc2950759094612c801504a14b061e283cf01f14afe2828592a57b07041d652bb8b061b028acd159250a4a848e352b990662042437c2ed066921561c7886f10a949563e592550f99202e479880aa50b0c3433d481ba50a206a95bc02701fd4ad628d86c0a5671b643b352b185060002957c23f05394ab626784fea463022491852ab86ba4562954c5810b3d4a9e398878ca54b343467a879f1a214a8e18483aca5431e04188867aa52b120494a81d287fb0d7424383fca53f13041cb81cea53b04ac034529b9f1a05ec7ba49e3936227bc19389e2a5330f746d4454b8df6140c2b5854aa52f0d741fe5295872e1302949c6fb0a95202640480d311e21fea45dc8e911754a260079288a523147c2cf528f8506460a8f9c08705d60b9c18691f291b7236c350528d821e122c0e5528b803a094a944c01d049d49a61869268902722bc40952878aba303a942c8c70fd14a0e1419281825600023fec5cb025607ba3f3c0d30fca01c647987fc80df23843f3800180e20004037527f8746130293ec33d24f71f9c470883ca4f3123c3c648c1821e2302905c6fb2415224e4748892a4ef084412a527589a213fa939c219005949c60f6926f901223c440a526d8b021682935c49503e149a6161801d0139499e12a8379075949961738bcea4c7063c2cf5261805213fa92fc219058549761cb83990a95496e3c385c4a4b31dfc33d5257928e07fc4af52558db21db2929c72f07f5494627f924f89a21b02926c5cb025607d2925c211049d2a7e1ee843090c323cc430482d953e20b2924c3cf0981491e1e684c2a48b231c40d5243905a23c441c52418e261f3291fc58123e148f62c085c4a4770c348eb5233811202ec8e752318176)))) (q (q (ReplayFast.packedGroup 6 0x2fdc61e86ed0782159408393f904ba4ef2682c2990cb647842c386250bfe1af41d681051a0a0fa474f8efb196e310484ac63118793bee644863119193a7e6de86311b7132de0ac8f6f082e103c6d243e99a1231545e08cb7198a1c9c368841702b20fa2682c5a50b06161c74f851f09ce3bec912942d212a056468250959ee23d2c7688f6d009a00c4035927b06693bee31c862f191630fc6d08b8f1b7605640658f4a9d3f14ac06387410c7218bc6458c3f1b4238ac6dd815908ea10a43688e9f22ea3bea3a0d225285a1d04682cbbf0c5a2f0a3a0c1591a0a343465c87270da2105c1f4c74107d223d642b88f49a0b18b46828cef167a105c2b29094a85b315c3168c52a44b331c3168cc2a2233db479b8f530166444288ccf5f1ef23f747a192252011419e37c86f70ced3a86023806a9d27082488c913f09b2161c2c284b927ea12c425e85810f8e19e437b8307285a50a41608ea120ce179495d836106b63a4c849c04101f1419e104913f0cf20bb425e84b10f8e1bdc75082c50b4a160c2f3824b049250cc95d83ad2412453483380b901f1419e2c08587041212e425f90330b4a143c24880a91ef641047b0803909aa21dc438883f22da0cd481c828322e23bba819d09320ce02cc81951119f963d4c9128fc2a067424c833911121fe4894819543386c203e427d84fd23821af403a852b236e13b4a174ea1841212e425f82ea9d273a4c750542f89f613f41cf8063238150b689f87c70dee16942c3858509724fd425f85830b0213ec27e942d285e444c2a4839f02364aec10c82c10bca00b4a18c24b02a950be2b585a4a85b15ac2c185810a920e7c95d821924120bac160513f8f8619da88cc209097a13642d285870b0a12e49fa86f91bee37c4754c6490aee1c7a74ec0b322cd3a4e1ad8e931d523b2474e9079835e05f45d68b9d08222e7a820d079227e44648209411816648960be9167a6ae37fe8b392249bef0b0c915835f257537c633a87c689b308243ab85950ea61f143e086770cf61be417684d90afe504430992bb1d762dfe5bf88df1bdf37bc2ad85571bed37be6f885611bfd237e2b188df0aba37baa15c64524313ab674991711d5950a627d84fd004e007400a811d280d4f1602080fd01f60d6c9e254278c164aeaa08c2090f8a165425c87570ea61f0433b867b05da13642bf942709b215fc302858128521be42c385810c164aec1ad80fd1ce639b473e8e511cd6395472c853302fa5042a14cff7285240242998feaa84f02a431284f8a2473f2c2998fc689b31be430285830b0214c4a13839f2576184c7f684d91e8940e6891909d26ae40e2a14cf431fd6136608184d8a84f137c2a754258df6161c2c0811903aa0ff4a11c39b091648ac95d5421833e170aa0fc04f09b950760b482c2a83705cc9ed816ea8331dcc2d951cf830a473aa0bc533282b013c26d54138b1a06ec2e15411835e2e92979d2f302dd0dde1bb80f8a81f009c160540d809a136aa05c78f0f120e4c352871c900319542bb8b808d331b1c380453582120ed409788011006476490b85350d320dc2a04c58d02e1501e01691c104d20eb22b7c5030ade4a4aa02c72d09fd500e1eb857502a5500623c8774a7ff003c00e8256a7fb0bc415753fb8f9a1f2c36c8b80a7f31b2c38353f78e520f9a9fac47d252d1a6e392877484f71b242b1812f136a1c12099c6ed0e0a1c24099869b04f6483a9f9c46f09454fc622c90eea7df1b9487753ed820e158c9f5c0cf025d298e3d683bd0e0a298c25153e98e561e329f3c58109fd203e027880ea7cb181c3eb53e387fa0b0a3ebc63d0fae220a9f0c72f05814f7e24787908243048444853dd9056211a9d6d3ad25b14f6e24388aea7b31d5c3e753d78e06298c25053d580624d8a0a4c58702e504ee0a4813b07594bde97b87e2a7a706040dd92d8a4431bd432b40d7a442035a9e8c20d00194f3e3ab859ca79b083411553cb866e024c9e4d16d10714f1e2c681d2a463071491853b98dd24ee29e2c0b907594f0e004806aa7834ae40b053bf8b1613fa9dec85511dd4eee3fc9374a77309248f0538182564e029dbc2f301254ed61db8702a7670bdc8b853b18fe2202c0ae53af816600e49b987fb22d205729c6c0b327191cce39984890f154eb62438172a757067c93453a98062011c9b187e322da4de29d3c1a124d14e969bf8092a703011c9c053a38e9649429d0c3c907094e7e187831107594e7610882d704a54a8e18292a2a737071c0e483ac8a1314249495399864e326a9cbc189017605ca976d177009a14cc97653958b0216729c9c5410a194e4611c802ca71f0e4c0e7538d8346057295ec05900b60eb20e1c1c32579224628085350a2a221c448538b89121ccc1fd480f901e05729c4c01d04a94e1e0a2813907594e168b28092a707133427f5381834e172c9ba81ef26ff49143fa537d8fc645b49ba53738a264dca9bdc06107594de60d0808ea6ef02cc0695375834e023a9b9c12501a54dc629c850ca6df08441678252a6db0bdc04951878112461a9b5c2190bc94da61409182a6cf04ac9b2c04700d14d8e0918068a6c30af41608263090a0c6a9afc2ef01214d7636f935b87961c729a9c53326a54d6617d82bca6af06bc049535581f21bac07d53538c0e1362967c6ff259d4d4607c80fb0dd647829a7c6e90711) (q (ReplayFast.packedGroup 6 0xd6405980b7016a202c40f8f551caa395c7a7815f257608bc11583db07be176c1d9836904ee213a647c5ed257531c637d86f50afe2dfc73b4c3d80f606440c7824105720bb42c3823d02ee16045b84c0f808e013c76e4b719e8a3d848058e9d1ef5233e79780b31e591d0608a802c8d430d7c10c92ba89b3084401f825487d341f41c2838f87961f3a15cc0f71bed09062c3858500f606442cc92ab27ea1f2a11ec30d262a0074161835d22b101ee051807a820b184c27240f78df21bdc33f407b8b0e16041c7905f020a01ec11e83fd09721d6c23386a10b4a090407b829b8dd60e1a11ec07b020a16042c3838f20be0b0415f835f0422085410c82fd06160a6c0ea83ab25761d4c38583e8822f3f7c1668fa880f704142c08587071e045c03d84d916e101ee2c08587071e041408b905f002a08f4161830705fa01ec14c4117a0be13ec27e83fd090e0ae416a82d103aa0e9c08b8113053201ec0164105871e161c2c084fb09fa04144678741090e0ae497c81d48e83233c082838f16e21d4c3a085a496e3161c2c084fb09fa31c40ea83ab022e044c6fb82b50059233e082838f0b0e160435083fd05820afc1af8219061607541d592bb09b31d4c26c85a48d43161c2c084fb09fa12e43ad846708c616941ad86eb090e07541d58117022649cc95d41058b02161c1c7905f002a1a840ea810505820ff425c875b08ce169407b86eb070e09345b84105802a0e3c2c3810505a20bf49f14105919e0e3c2c08587002a1a840ea905f020a12e43ad85a516e30eac1cf87cf0dba3aa49b592ba820b233c082838f0b02161c00a86a103aa04641d5839f07fa0b0c98d867505d645349b5803f25761d4c2d286dd0a3a2dbe32b84f8919f0e3c2c08587002a1a840ea83ab073e417c12588a92576177c46785ed0cf20bf415b82eb09721d6c23085a501ee0e1a467c581071e161c00a86a103aa0eac1cf88a925760464467824b28621d5c2d280a909f2147c02141058b020e3c2c380150d4207541d5839f020a22a495d85df0ced22a63a984298dce1692082c38f0b02161c00a86a103aa0eac1d3839f020a417c33d867726360bb417e88a90b2a1d6c3a992bb0c160bac9e28428968b3de488c80b31ebd22a60ff87ca8d43122c24382c2820b16042c3838f09f613f43128c3d0b4a1d5c3ad875307fa509463881d5073e0eac08b8113257637dc2ed821905da0bf401682c128624dac33a86252862417c0ea83a7191e0eac08281d70f26199465b87c50e3e154403e82eb043a4f141238b6f16e21a842ec88a9114e21144498901168a11c466f87750e5244446d98333197d2d166078cff199232f45e38b450da6102406783b106e1303e6078e23066640ca607c3b90c6a1b4c6e08c451b4e10241b746a18d42384c704863519ed1a863778c0f19da33046728b3b19662eec369835708121ca428083b501960dc43ef86a0981f303c81983331c0d303e23886ef0c6a1b4c6da8c2f170a366c20480cd22ea3bca5b8cc0f16e2374c6e78635199d2dc62ec88a9151e224c66f8b70981f377c6f3863519b52dc65b88c0f199a36846c44cdf8b52236a5b7cd0519c6337c2ec8d0d115230345b78d8719962a3c6d0c3bf20e1337e66f86351be534362ec8cb91a19338e6fc863519c5343623887750ef21ca42d48dae9a0b36c46fa8dfb1b8e176423887290eea32e648088a6996f07fc3e64c8f847a0a6a638c3a5284530f61c786250e8230f42ca85810b0e1f3c2bb87cf0f961c7c3c0839703a930f60ff838e96db013c04a48cf8c2645323a0c595071e136636e83e983fe1f3a1c7c4d90b4a0e3c373865b0dba08242c3858509724fd425f87c707d219d48a443e9919e08242c3858509724fd425e84b1097e13641c786a30b4a147429186e70dba1bac32d874104220b04162867905da12442c083e90cae09d419a84e9107245b481c91711e890fa646782090b0e161425c93f5097a12c425f84d9071e1a8c2d2851d0a461b9c36e86eb0cb61d0433c830705da0a942c0842916da0a841f482831e423c5c7778eff20f23bda5b6c03f010649da467c2090b0e12e425f84d9071e1694291867905da160488847418cf20c1c17682090b0e16149fa82a50b06160417582c12852151c275829909d210a41f48fcf050609fc78343e98e820fa2214d04121590e3e26c85a50412161c2c284b927ea12fc25884bd09220a940eb8e930cbe0b5c8338df7060e02a41c78ea9227d0e3e14c82ed20ce478432f82c50b0e1e4c3328df11a0a30f41c783e90d12233c46688e7116610a45b48cad19761c9c20b86c50e792da636593b48853343465c8cc70da210a45b3c7270e790e3e5b4838f172e2cbc5b68b6708522dae0ac8f6e871f0e3c0658b6a871f0efc6d18da118e2360c34486f104ba11d40838357071d2dae1df83550e8638b47158c8f1b861a24378825d08ea041c1c747438da210a41b887430fbe23f25b4c3c116d61c2438186c50d96367c2b28b6896d723ac47688d1115a1a2474f8cb716d64ef46da4e9f965a4ef46404c3da4f630f45d48b991d3e2eaa93dcc05176a301c74fc6891d3e239c4674c3d987a1a2446788cd11aa239c45988ad24f63a7c5dd8b0d277b15942ec527b97f2311c20892258e4e3bee368873c9d3f0f0438186c50d962fea61ec47506ae0fa46208b1b185e) (ReplayFast.packedGroup 6 0x3f7c2cc817703123e4c24c85cf0b9a3fe480584f51dce00d42738fed09ea3b9c0268f7b1f2613cc8088bf90fc61fa443d924525be405c69181ed033e06842e185c51e8a15cc95580a523e6131c5a68d4b028d348e08f93350afd2fe6026806900d64da408f827518e23ea25adc04d00d1012e025920e910f1d743b08fdf0db21d843a986e10dc61d743728b7706ca16645fc86c316b6221c69184c71b1637546e28dcf076a158c6978373043a360c1758d349a5f1a9c3618849242e222c4728bf527f2372c31b8629199e45446e84d238db21d8437086e30eba1b945bb83650ea616645fc88870d862d6c18f8d2319620d341a18d8b1baa37146e78ccf1ace0ed42b18d2e9a471b643b086e10dc61d743728b7706ca1d4c2cc8bf9110e1b0c5ad86a51a463d840c48d4b1f520b2c7de8d7d1b060d249fa82ba9b07362c1138dce9afb009c00a80fe9a97010495b82569a470c7c69a8d231a9e34fc6a5834906a20ed42b18d17193634be12d8637044a33fe1428b83a3de1c1a5adcb83170e2d8c5ad8b730f6e2e125adc3b7243e32c41a48351063e2d445ad8b3b0442096c31b8da097f32fe40c48f6098fb02947a24c2d8422095a613c2e724ee0baa5fcc11f1fbe05dc4438f9303ea20548b68bf9015602947bd8ee7274e3d125fcc4c714da362c6ea8dd30f3a37649558da9081a34d447882e6910f12647c9436596ee1b943ae86e30ea61d846ca859f0b02161c7ef86e50dc61b643528365110e2fe46138c2d1b1632c49fa8d23082635fa616c7b71b35309e35286c30d52106c2078425184e37146d483fd252e442463c83a307263764040915302a6372c2a88cfe984f32c49fa8d2e97f3367420d84251baa32c46a748878dca1b64352888717f2309c6c787bb1b45309e65893f51a4e104c6c14bf98836103c2128bf919624fd46984bf99b5a0ff48848c7d1bd607742d690c6910f1b9435287b90f3e1ed4443840f17f2379c8848daa97f3338c9fa84831b81221e4438ce30906369a443cd9127d244242478d7d18da05640ee908286cb1b9436c888d06ca2fe43da8bf686cb30b437186e10db20d9444387bb0f723102443c6d90dc2221c35286c3184e305465893f517b610346034c27876e1ed41b98c27242e23949fc4c2d8b9e17248634c278c6e304c263835117810d961b2888798721ed461b436586ca1b0c35482250bd2089c61687b522a6221c2ac8c26985b2f6c5e18cb1069a3054606c4991b0d221e3dc87b50e0e23944438c2717ea30346588bd097eb140428a488d8dca1b8c37086d90d861aa46188c2d18362fd41db9153184a15542808515111a221c3ef88e506e617a49fc4daf8906338a6d0c28527ba0dca6cac0fd0b3e414c83684990b02161c83b904b0b9a05ec0d18c11174e12040e78d89872e13126c3c497216d343685d849d21fd341602392c499ff16bc676c10b1121338e1e784c4999304449494cc187460e4c0a94cbf809a4d0265dd26102e532de00793888fbb0f3c3ee84c4996723641b94cb1869e131a656c17302de121c1fd4c71808203fc61ec02704a92dde3ae875320312dc60d79268968b064c07e40ef8ac61b2438240df81de037c0164b338aa215245bf4055841e13ec27e803f00aa00b220fc41f084a104c6be423d847a213c5e58405179d213e11e8409081e347a26cc2dd0cbd0ae602392f700d508f65e68d1d083634aa0a3c1171f9d02de8918fc480f7051c3ad87530eae02dc11e807b0b0e160483380a3040e1f343c092ab05720bb418392531ec23f7c5b8817d1ef50da6955867a853703c414d435989721f3a0a3c07b047a081c3e7413da55619fa05bc6ab06ba0ae4186835f05821af41ce823d00f602dc1ed80a909d2081ca1787cf04961d5c30040b78d560d7415c830d05fa0d7c160839d07220e7c1ad836100f613ec27e931b028e02dc8da8299168a08c205bc583016e04f20a3d31b06ba1aac15c830d05da0e441cf835b00f6047c1ac84d924ee00bc020815109ce39240a380690fc645b47564147808e0134748413d828e04f41b482ea86b301ec11e835f06ba0b0435582b905fa4c6c10387cf0eb60baa11ec07b09f613f437a83d7047a1a841ac818f027a050409a871f0bb6169407780df005a213c5998b4589d2018a599c30d254237dc1ae83ac909f184418386788bb71efc1f4c6490ced0c2e183830b07590f7e3ad85a486b30d642be807a87b717ec16b85fe86b308f42c1835906d306443ad852b0b490d6611e807b07ae1c7c37a864f070a1a841ac92bb06c20d741cf82b90582054417e80b726360baa1acc60b26d508f603d87530dba08042d240b784f601dc26c407b8b0e160403d8177032216640c7823d016e02b410287cf0f961b6c955865b22920bb45b8427b89f613f496642419f523d847ef8367048109de8b4916d16ed09067d490111ff2144c2f48d9481930f0c067827a816f161c03d8191047a165c12082b905fa31c43508c3d05820b5c16285990cb6179c2cb8191031e31c41f482ed02ee02a410287cf0c9e0a742c3858122222d1413b835906d203247ae80b71e950da62c385811f4a02dc7b440c984fe0d9c06443598b0e16047ed80b71edd03266578cbb166632b4658840b01923f6c8b38f6e84ef3ce47968f3306ce09fc6578cbb081632b205bd357035e459c3f8800b0006))) (q (ReplayFast.packedGroup 6 0x3bce044808b08060f7481989591292212c7b791c7160e0efc4bf895d090a25143cd8951034206a481549f1885e43fc0448f7301163ed482d904b12b20f747eb442fa1fe02247b980871e7a022c7da836322221ce482d89f1092211347eb83dd085e27a442f916d233e0d3c7798fc693e344440448f7301163ed44f8840302f60f747f990e320b643fc4f48f8b01163ff43ab80ad05cd27c687f8fd708ae27c44f690bd1ffa49ce3ad8ff2a22313f48885247a70a4b9a888c5a11fe543fe7fc90ff058a197c3b18ff2a1ff43fc16280891ee6022c7da8fd705960f747d08ff9260e3fdc32f865d0dca416c888907724e6295287fcff9248e0b1432f92771fae3c8422c844d21fe3ff293bc2c501163ed47fc865f20b61b9432e80891ee60b2c1ee8fa114aa4c1c1218ff720ee49ce4dc863914b1491e0458fb5248e3e2c9398fd705924982939d2471f16022c7da837b1f420b1c930c0ad1f8d491e16280891ee605ec7f98fd71dee3fe28ffc74b0c7d298e3628a62a3e712349f451d3929218e44bb51758112021c0e684fd23fe1f042e0515983d625a28a8c75b0b4145361d3831ca10713f4044819521060662891c7290eed44660d390a0a22b1bac8e85111878e1ba41218386a1ff25744b987b726ba25da871c79326ba2012099c27503ae244c0118011123225341df820503ee27c44f6902f130e42f408384a710d221944738a8f026604bc4fe80c707961b7c83b83870c9e094a86dc44905cd431e39485ad0eed430636f9076a17b1e4c3d987b9140227f4372935aa17712042625059a0b2129a85bc089010e07dc0e650ad83ae497c3ed508381ea167283cc3cb0709132e07a859b0996471283bc3cb0e3d41c617b868aa0db07ac4f8505387961b7c8f0504b88b2115c4a6504188aa10fc4f4503ba1c625da81cc78d0ced40ce04583c704760ba48f086e90dca196a815c2ef05e9408e37580f520f93dbe21a92049e431d6432f48259202209278bc67b1ff5244e48984fd01d203c42cf8ff29e0f12148e34eef9dde40ac0d1903a9ddf06bc0d090c092270f24044808b010e3d647da8f3d1ee63bbc783814f029a3e2c1d183a7021e05e40d08945087e115448980ab06253c1e77783c909fa3c1c0bb8ff30b4243443ad90cd100a3ff2783c20101123dcc0438f3d079213f405481fb23a625142e18efe9ddf02247b9808b1f6a3d641e483851fae1a941ee817d07fe25640ca8eef03353bfe0d78ff49def1d8c32f40a7814e0542779c2ef26be024c004815905553bbe07484fd079206441c293ef0dd61672756c4cd099e332274fc7bf21993a4e1e887c320453a468c5804f24064b7a452c7f91149395e22784c69c5708348c04e238ec21b0215dc3ad25460fac15d404b824e0002024c049009538262d0859f09fe1d843a7851b249d37ee9e483368ce71dcc3394df98d8213449f34dcb8c0e0bc46e54df787a60a626f9c17925e90e061e483808ce719cc0484df187ba0ac26efc04f25bd3776007928a8ce71fdc46486729ba3181c26e866f910623243374dcf80664da26e5d2db09b9372601f936e9b8b186c31086b5245622241d0858d252d232e3388835906a232a6e1c5df0c35370697e806c9b6701348c192fd25bd36c60d093a503e102fe05f81b502dd36b61bd824e9b4f063425c84668c7f17e42f886c08c771bf429b863f0c7609d42f382509b430edc1b94d9d88f61de26ccc4510ed5365e0d382b89b2b0fbc15f4cbb811216441f98cba9b270b5c9824d91809e45b443d93470121363ea0b804f277622126c4c87b22da013ca0a808f0a62508226ec04d09b9361e10882ba9b0717d43314d4b81861432695c7590cc534362c093ce98fb16044784c0d876a4faa46dc10b11b52dee1db870480bf017c9bd4b77981a34323eec7dd1bc61e8c6f547dd8f3e1ed46f344db838a05d2269c3dd1a5509063ae824106cb02ac7734241815a09043ae8ff90db21b8c3ae836516f63e4c0bf812316ee126463e81f500ca031c37087530ec2136c2bf87dd09a531f640c8a2b27aa011c63e44d38932352c3da8ddd09a637226a5cddb09a6371a26dcc7d0a6200e402393630fc621ec26d8bf989ce3fb25bec1fb0b852dee3ae87611fbd13c60408201029909061b28b770dca1d7437187530ec21b641208fdf09e2144c263921f040e2fe46a58b7d0f6a2dea6a5c5651b2e032c60f4bf99b262de40658c1a89e3144c7e784971b8a37243da8dc684831d84371875d16ee0d94289824106a23f7c278888d815a3e4a120c7610dc61d745bb8365048202b47ef85131f2613c624c85cf1b8909063b086e10dc61d7437283650aa20d3c12884f1018e0902278c6e10dca0d3c12886d90ec21d4c371875d16ee0d942898551018e1aa432b860509e22fe46978b7f2526151c1d1888c9a5f081c040814c89e313c426f8b7f040e1f72691c5810b812fe688a90db015a0d9c85e85cf1b2522362a8858118fa013c26e88850ff2023c0cf859f0b8608146c49292910f0d4492343658eba0d944438b770dca1b8c7b080fd02823fe444685c92552402a446c75d06ca221c37186e51ec203f40a08ff90ec23f7c103813525521b9437186d90d5215244468bf9083636746c985551b312fe66ea8dc50aaa372a443c18f1ec10d965bb86e50eba1b8c37087530ec21b641b288871ec2) (q (ReplayFast.packedGroup 6 0x48963688370a3fb0c7c1a684a10772272a84bc4910fb2022c3e5845b05d2484c216859b02664fbc54585611261200e3c98ae1141a242c831890310b2124484b896d15761f2c22d8802a12f075c2358409212d1f663c9808901162b5432d865d0eb247343ab8a4f0fb22b6487187bf14de2b8455d846b2426075c401896d08122834481890b10b2418c84bd3f7094605641dd899f03f624c2506c72908d6022c0438a0d0eea28543328343062d200e0eb808901164734527872908d608040fb8931133e0eec2d687771216418c25384a30666101485e89cb047628ba3ecc0890116196c3ac91cd149e1d5c8fe8a6f077a484c0eb909712da08040fb819b157624c44cf80c70aca041c099812f145e200c20286cb0fb1425e90980890812425c0ac899f03f62aec49885651fad484e044819912da10247ec51fd8112022c32d8759239a293c3ab865d069e1f0455d8ae1214206644d3917512da267c48a929b0b5a24c40f090b8a1432b8455d84fd0112081c10281ff126225b44cf85c50aca05642d690a0a3ab21b439e51c9a0c6128a8acc0890116471c1ff83930d4a1c7a8a8c865120228343ba8a150cca0c5a888c6cb06dd43fe1e290f18dca4782871c7c507a2433285ec405145e1b948298ad9080a1024517896d02660e249f780f5216f24c42b18a8aa09748b4825506d883a293c17a8adca097043c0a950418dfe4042815ca2f011627d4153840d1f613c5e56e841521e13c1e07481949dff13f404480c7032a0e144b686e50dd647f2779ca4f080628bc9128adc8e4321a44328845105224041b8828722461b2c31287930e422b6273ac10f039539c6044808725192a3e2af8ad8950306448a84a7d8aca28863658b7a943f05644b64a1b8db21c62506c66b0f4a1ca4a004a0b8112022c7688ed707ba3b6a504c08901163c1a4d0c159035e293c425844515c2268456e4a058e4e0f9a4f8c48d0f1d26863cd89898e4a1dda4c1c485080125fe48c8ad90dbe2e0248cc5590abe15945538a8b126203c404291d49227121433d44338112021c79b8a811ed910be0118011085a0b6c12b442d80460044045825704aa0d3417342f58112022c22291cc855f10b47e382f50f7e10bc7fd867b05da0aba217c2f5085a3f1c0438f3d01163ed417b842f055f49cc0448f7301163ed40998fd7055e0f745208a2108320d0c4f4442f810e3cf40458fb505ee02247b98ff90eb23f5c15783dd14150bd617a865f1ff10bd6217842d1f8e02247b980871e7a022c7da81331ff20b7c7eb83dd05ea06a417b884b1e2d10be3e5813301163ed40448f7305da0bd47eb842d109610bc22f42f587ba0bd2217c3431f8d10b60448f73010e3cf40458fb502660bbc2168fd724e61f2c099808b1f6a02247b980871e7a0bbc2168fd724e60c7c2178317091a1dfc1898ff5074e098c0d781d51326260c19989a0885f022c7da80871e7a0bbc5068a17066626cc8e4865b1ff110b618f80890116021c20183dd05ea47343df8a0b1482295418b83330cee26e432593fa85eb100c044808b0352471c2428a0d1412107450d41a983522902157c0891ee6021c79e84fd0116212c8e38b070b8a12147fa81af131106a6510841d14b504ce044808b010e0d8c7da8f3d1ee643fc21781770266100c1ee81a905de06b442f842d0866124424b84950e723ff47c587cf07961b7c1c2818f1fe506a60458fb501123dcc09983dd1f8e06a47fe935d055e0bd4425905b14f90bd65208a590f72292a157c08b1f6a02247b9813307ba43fc7b7834f13d106a67e3808b1f6a02247b9813307ba100c217817721fe021c79e8363035210b442f81ad05da0bdc7fd867b1096290425f87c1210506b68cf82ae83531e4c7e3808b1f6a02247b9813307ba100c87f80871e7a39c473a89130352246417a834308da06b44bf49198266100c0458fb501123dcc1ee80871e7a068448c834312ff282c58389889233022c7da80891ee604cc1ee842f010e3cf417682f71ff619ec425877f216e263a17ac1330806244c73a8e7101163ed40438f3d01123dcc87f83dd0f2606a47e3842f1f160d0c17a82f71ff619ec0fb884b0efe3bfc4c742f5923a0bd41dd890b20c6129a17ac0890116282c42583ff160e287c3918989035e1dda0d4c089011624644f483bb238e2c1c242898713c206840d482f4826710bc0bb90ff1fae1154825844b208228044f6846b12fe3e2c531818d13fa0f2c36f871f070e27c47e38293026626ba4f8c91321fe10bc7eb84551232112c4f683bb12fe410423581772096280453189fd0dbe0f2c38e87930946219448080891ee63e2c0c68f590166021c79e808b1f6a0c7c17789e1062e199434d8a050efe459c7fa497f922643fc2178fd708aa2464225906d13d910be87f80891ee6021c79e808b1f6a39c473a8913085e253448789f112f63bcc7eb844912ba456421790ff129a39d4738808b1f6a021c79e80891ee6244c48789f112f63bcc7eb844912ba10f44ac846b0776298c4bb83cb0dbe1c743c984a310ca24045478fc705de254418b86650d3625cc4bf8333091a29144a44a8f922610bc48790ff129a39d4738808b1f6a021c79e80891ee627c44bd8ef31fae11244ae83bb087a25642358a6312ee1b7c1e5871d0f26128c4348a8f1f160b6c1c380c7025e1f2c10481092425) (ReplayFast.packedGroup 6 0x4d743e944cb8806029c024846d145e4d748198ad9085f10bc4e5446d880a41b2217cad508430ccc3db8fd2814f01241a78a6f014e2b7417a8a4f0842100c2028409217a28bc4b682dd02664d7437293f1099642dc56c4421869e29bc1a18a15069a272c1dc8ad5063e0124210846d15b218e43db842e88db10840538add069e29bc1a689cb07722b541a18a15063e012436c87190c4a10bc21ec7bb157510be236808b010e1284879903710d60bdc468868a8843029c56e834f14de0d0c50a846d15aa0d344e5831f00920044010845708b628bc4b6842f15b226ac210893101f22b8433d80cb0f4a19ac83d442f877218e436587b727ad108602486d9219a1c641c983190c9219e2053c34f14de0d0c50a846d069a272c1dc8ad5063e012404587390f62196c05384a110d2219443388e7120222cc966910515b22b849ae884b085e3bcc17440a78e72196c1a78a6f069a272c1dc8ad5068628540248403081610745278a2f10964d745708ad9220a2094946404981161e4c3ec8049149e212c57080a705ea2b7414d831f069a0d3c1a189cb14de285456a87c90772096c2389105120a242c414906323fa100c1749159043a1894142429b90962b8417a8add0e4a022c17382e5080610dc21e821d14de28bc1d886d106de1f7c47e873c814f01245278089011627d40539205239a28245378add142a10841918fc30092293c053920514de27d45048a150646022404591cd15ba1084583902f10962b843c9829b145e0ec42508ad510ca2404882429b8092293c044808b014e0ffc35291c70726008c008852904a64782053c049149e212c57087d90f26022c043840305360c7c25b8a6f08e2029c82d8add0a52272c1dc84a110ca240434d86650d26121456a831d0cce09bc56846938fb20a6c25b83530a530124527884b15c21f641a38ad50cf628543359016814f0124527884b15c21f6414d84b714de11c418f84030f2602240458a2f076212844348865108a2404154834715aa2854882866b15ba500439784470eb61a54200896d06e20e8c1c980cb2092031c053893085530c7c537884b15c211c43c98a2f0762128443488450112022c4e591e306de1b4456e872f080212141a9429b93ea3f3c14d89f51f9e022c043828714de297c1b5428786622b5205ac485062501263ec804914de02d41c789f5050e113425b82a90fc10a1e3ec804914de02d41c789f500460044045828706a20d241298a1521fe0a9c78b42878fb2012453780b5071e27d40118011050e051a1c7c08b069e436a05ac04914de1f6427e80230022022c0108087016a0d3c17382e5097211442278255015e25b403f80f90b42421205ac04914de1f644fa80b5096e3f3c154c2a906d72854157c32515a90aa6564829b93960cbc56a40b58046004412b89f5028e40ac1a48a14809302d402489f5080e12441ec808915760a6c154899f055e08044b6845d16d50abe1ec8491009227d420380b515760a6c154846b145e0ec43c981d7094621a4473884512620824157837106da1b0c36586d723c62b64545880113950abe5178793019e2a2c1c791e306d6272c29482af16f62b62294c56515b2118e36e8800871f008c00882571f3a3e8422f87550a52156c2818aa6855328bc008802103f607dc498896d08ba2ab214dc0b5145e01244fa87d90f263e4c0f181eb133e24c41d8840708d60224043925f245a169c738904b021e2854032807f029e072c19189cb018e123c469825b0e422b8205ac04913ea101c235849107b21e4c044808702660aa405a89cb07720cb4250886510ce215c48088b315760a6c4cf838f24be169c8918ae1111e123c55381cb0ab60434498438f86b6008c0fd81f7126215942b0855b15b22a2c55386f507961b7c8298ea90a06118c2f291e485372aec203846b09221a4c14d896d04020e3c49890530fa7159456c429b833e2aec0bb815904124fdc1f383c915c21c9c14d8add15161efc54746939576078c20380891f0e0e3c4b681591ecd0e3e20384910f26116456e872722c62a2c37580f5071e0e1a154c0490022008c143c253016b04cc55d891912fe195456c404995aa1f640458803212e2914434882900920ba4173821d085a0c7c1a68343139628541dc825b251a0a1456c8625218101263ec8803212e2914432885708d621a442288e710524adc56e872707ca0f9c43388b306ae0f643c99277063e0d341a189cb142a0ee412d82a9259a2b648b18a8b0dba012431290771df628ba024c829058a0a1414380330e7e1a4c36887d3009208bc05a88230fa94b3636286390e0549de045927705c94ade3c9808b0f7e2b641de928d08ae28bc3658b6906de18e410e89cb069a0b92946c08b05d20b9c10e831f069a0d0c4e58a150c724a2e12d8284a12f100c205840508122b74517896d0f7e04cc9f78abb15b240c62b28930948b11ac1ec879300460044045808723fa0b9c172909720621154517825511a60cac50a848d1489425e045879323fa0b941738457212e28bc93dc1d70762128a93bc21d24e6115c3df8a2f15b20ec48885273843a2b748188455145e0ec4368836ea06312444b6903108c20ccc11d89caa12f021c93980ae900711ac24887d90f26022c0438ae1141a242c8318803212e25b420491fd015e0b943e592738106477a84bd0971575))))) (q (q (q (ReplayFast.packedGroup 6 0x39c44cf436b9576051c4258a4f08d6102c39380a70f26012417c893103d6128c43388b322c615dc54542f98afa01220a3c1470e721f2c053414785f2051c50a42f988fe0d24157c08b010e24fc18b414795c21c9439c80a70f26022c176847915aa19ec32d866b220a240c48388b3106e051c15787e1064a27d41c782e7145e100c77d42af814e022c1a584b713ea481452782a721f5051e05389cb0652096c3f082f9096e481452782a70995029e02480a704f22b74157814715c10abe02480a704f2074404580871096293c1578a5f079a120c50a836b0fc2132427e80890116021c10281ff12da267c2d08159204e0bbc844436b8092029c0e88351055f0124053827915ba29bc3d88ad4828f1e5c56a40a789fa022404380a7055e3f4c1b58403028e2854177902907ba293c4258b0715c2267c55d85c50b5a40fa0a3c08b028e27d4157836b08060b8c7e980230022021c2118a6f14be11fc1f182548847100c2368a2f2066108c4e5436b810e3d241b5842d055e3f4c05382ef142a2bdc8468a6f133e076c7cb436b885a3f8c1578fd3014e051c4fa808b12da115422d8e57145e2b7453783b10da210f41778a15211a267c1b5836f043a48d21b5c443149e11ac22a8a2f0762210490b885710ce10bc1b593f2887b021c7a4442d810e3d240eb8fe3055e3f4c053814713ea02241778a15085a267c2948abb087a29bc8178f7f009215440d785d7114e22c4480906313424fcc4b683b108aa28ba21ec2af1fa6051c4fa808900460044045808714be10f410284491396293c4b6825504fa05648434529855e3f4c05382ef142a10b44cf8049055e3f4c0458087014e0bbc50a83170cca075c2a880890d1606bc29489cb04c60c4c2468ae11b3a242445685d715751a2e0548f008a530abc29480a91e4914a60458087062e19940eb80490aa213f455d85c50bae19d44558ad515a223443178688885b022c04390d904c6272c0ff8a6f08470ccc56a436b83ae068434942af828e27d41b582db1fc6051c4fa836b05b60c7c02485510112022c157823b139610b452782f51ede471c1ff8b0715ba29bc1c984690d4a267c21183b9070a25b406380e91262041c0ef9058885b029c04483dd1efd0dae18f814713ea022c216840305d214a4537846d145e414c56c836b068628521b5c403028e27d481989cb0782029c02485510112021c56a865b06d60bd43848a4f11d60f744689071205114a60a384cb869e27d221ec437240910be221845b149e281456e442d828e27d47f182df20311086084812e86d7189431c853715b10abe0118011145e0954236834b14dd0a6e42b8840828f0b1414d40a781163f02024c0a70092051c14dc65d2031051e56a814715b21ed455d4147814e0124011801126ba095c56a865d028e2b7487190cd14de0f544e591e3087a43a20a3c0a70cba2b540a3804905360abc4e58351068e192c5378a1515a219e43d8866922890abe14d8625014e27d456a804926ba28bc36884270cba008c0088257028e0c7c1d991e306de43a442387b1105629bc142834904b6285214dc0a715aa1974011801100924d7412b91af2366272c53791e30f6243a20a3c0a70cba029c0118011010e0a6c537836b15b2051c12b82530266020c21080ae828f0dac56c829b14de029c4fa80490112022c0a382af02663dbc1e2844d0896293c56e896d0842424457b84c9133e28542418159054e2b843ca908a8843081c8188aba855f0dac56c829b14de029c0248011004228bc1578a1515ee2b24103820513962aec49880f912da478c2b280cb20ad0abe7e780a7055e27d21b5c29b14de029c4fa80490046004487183d126ba1f8438e82570d4a051c1b5808901162bdc23f82050802119214dc0a713ea0a1c7e740a78092022c04380a70a5229bc3458ad9085a2b743d68fd3085e0a6c527846b0eaa285418b86650996241434d8ae1091a2b54189842104c6272a265c0a70116132c2948a6f0d162b642168add0f5a10bc17382e5053621149398ad48eab0cac56a442f8cb610b62948a6f0d162b641de80a70092022c04382f5149e10bc21682e308ae2b5451787b70d963f4c1958a1504c6476c1898625091a1c0c57088e30e432404506442d8092029c2948a6f0d162b6421782f5149e11ac1de84cb0112021c10e823b145e444490b8867085a0b8456a87b71fa640dc84c84a30656075c0d08720885b132c3458ad90a5229bc1de821d0092029c217823b145e444490b886705ea293c235842d08b625b456a87b71fa6128c19581d703b61c8650a8693a11a267a345c52914de029c02480230022022c010808726ba28bc3458693219a26ac22d839507260f54498896d01f20c4c4e582550196285417283270ec64192349c049014e4d7401180110116196c17291ad04a91a2e9ae80230022022c17382e304aa0f54866865a8a53029c024808b0d1614a456c90e307a21c7436e86930cb60b9a349ca8b145e13f40448011004210dc2278a4f12da04042d180d1210a411c0ff8159133d14a6024852908a2113c56e84fd157616843d590068a531a2c05380490046004404582e31962481412a8a4f0a52221a345c0a700924d747b783c508922b6452784c3196214a624190a08997029c0248403099629bc658921f240a081c4b68a4f157624c42078a2f0266) (q (ReplayFast.packedGroup 6 0x6e60dc838f25a52a3e37f85689517005c015824e86eb0dd41284a6f817605d2531c6e923c1293e35286b50bfd29163ac93e894771be49104a2f8e561f043b44a1f8582364c9a64a158ec606449364a0d8c0e282634087731c5128161bd8250909f0bdc923441f883e213a4fac3b527d9272e01c9372934300d494e499f82f24eba1dec3b7077925fe2a98cde91bf047c46f496d873a50ba49fc2dd260d23de1aa88f687d70b641f543e589020f9209dc553027524c623b912292331b2c6d0490b8dba3aa2474c3b727f1236e088940291a711dc9fb48b18b124dc2447c62b11d121ae0e4848d013921a6225902290cf113487f48658dca4fc22b7c1110add218e37d911290b71b6c85a4859a592094241bc10f03a520a63ab85a0904b161c0c285a087db1d8c1f6481d85da4b5a401c3ef281e05b2400c14506ed1f860c081b9077611f410447d985c2197219fc33f0ced1f5604593be8fa701046d64755831248ca3a4c81d233e0ac21f6c5870316168a0c1c18307da06e40b643eb87d60afa390c8e710b51a6e41088308d270374016468b808e4dd2294c8890d81132e267924e894b011c9be929c894705e49c6447982f24dda236c6dd0e3110f66c887e280cf019c217c009045510b6410883c87fb16349e9416982d20ff2211c27d008e00cc03587e322da4d7a20bc5030a8d0f960fe8ce287c7111415b8485115d0ef688888d916d10eee05d816c871f133403092e486d70bf496a42f98d9a2d9a154c6d506e10a1e04481d5a5363f6209dc5ab11b503be37580f12741029e1e087028093022404580a70f2604ec56e81d508064734527804913ea101c206841314de28bc4b687c50552408c9f78ad9120a2a2c49888e7078603ba024c1d5080604ec56e80a70f2601242a8828714de1f1456a8ad90552241447382af139640cc5108a2e855f0f0431c870885530224045813b15ba075420191cd149e029c1b584bf055d0a1e09d8add03aa100c044808b239a293c2028a2f081225b49f78931157607ac1dd903313960a1c5708477014e1e4c56a8333094e1c8443242878112022c09d8add03aa100c8e68a4f014e1e4c3e087bf14de2aec56c8ad50812101c235840507c60ef44b689f5145e23bc9f7903320c624c44e581eb0666129a0eac13b15ba029c3c980490aa2022c043838f14de0be40ea8ae110961efc5278ad915aa0a1c1de886910ca239c42b87050e121a5436586390c5a28bc4e58ad108ae099c4fa9161142a123451d41d587ca029c09d8add05f21d643a4838f14de012404480230022022c3b881d5149e0bd482d844708020aa412b896d090e267c0ed8f9320d649048dd41d5871e29bc23880a705f21e4c044808b010e0a1c39488651202448c3ba85a70cca105c50a8423133e122c8a681d4884716b455d44178e52029c3c9838f14de11c417c828710ca2404211877487cb029c17c838f14de1e4c0458087082e293c235828710ca215c480842d15c21ca41f287750cca0c5c50a82f705e23cda216c2f9071e29bc20b8a4f050e219442b886911ce211423580a702762b743ac87930092154404580870f7e2b6456a83bd0e0a1c2493b86950c7218b44fa83e513962b4415382672422285217cc38f14de04ec56e80a70f260124044808b239a293c235842d05f22b843df83e324722b6447781d7077a472217cc42d071e29bc044808b02762b748e68a4f08d6029c3c980870e522b54217915105f110be56a842d071e29bc044808b02762b748e68a4f08d6029c3c98331066627d44e582e7141a40cc3ab890b145e484c831927a885b0e3c5378089011604ec56e91cd149e11ac0538793010e0c7c17c886910ca239c4808abb07c62b8439491230eea169c2d685a9133e2a9c08c81d509162854211c66b15a90f8e09d8add014e1e4c02485510f7e1cac56c8ad5077a1c1438486c30d961b2431c8a2f1516272c1e383852066147c32e91c4871f04ec56e80a7010e1f0455d8ae1071e293c23b83e3084612fc1b59175134e240c4cf88590b5a4fdc81a81a12171108e053813b15ba1f04570838f149e11dc02482af120621649fb923903fe081450f899e87c7029c02484b7097248e21c7c089011610ec8e642af814e04ec56e87c115c22b543c9836b08ee1ca42588775055e19ac50a428788d62aec09d8add014e1e4c1f1838f09460ec45178457050e27d21c7c13b15ba07a41c7896d142a116c19189f4882f04ec56e80a70112022c17a91cd0e5e10044fa8759090a3f3c1918a1487c704ec56e80a70f2611ac46984a5145e2aec22c81e912d90be6044808b02762b748e68a4f014e1e4c23584a1077a0eec56c82f912610dae09d8add014e1e4c3e0917515762b844cf814788ee431a09dc0a70f2601242a881470dee0dac53784830f862b6456a86c5082e0f8c47d88e710c61c143808b7b075e0f0c1e086250c5a28bc49889cb15a20d6c13380850af215cc8da813b15162a9c25b8eff17e9105e39c8147014e0dac537865b1096293c0458403082a104420b89f5145e25b417384bf21050f8e0a380a706d629bc3e18ad90d8a212c52787270f261cfa1b5c1471096293c0248551081611ac55d83e312620eec0f58a6306d62b621f1cabb028e212c527846b081601242a88089010e0be456c8a6303ae078c74a899e871f075c0f581e31262) (ReplayFast.packedGroup 6 0x2c52751ce4904fa3a8a6c0c41d08163602117c20d006e08baa1dc15301f150e60cf835d06c2394472c81a702ea163473e543786be0d7416982c086070c0c33c5435982e10445fe5433831650baa18c07500fa4702a17c58715b950b607d83c9020150a60b4915ea0b717cc99e41ef902a07ba1f9c0bb07e6416a95bc50f256d509608c8548991f17cc64742a38546370c2fe8252a587021c96153a38c0e2c1c340866f8ee619ba51cca390fa54b0e2c0922f0b02147c28c93950eba4e8a94ec033253921e69618878a28b0f248a254238b1a07142e1542185963b5a9f0d3e10b49503e1658df08faf17a430382810fae2c1aa03c58d038a05baa01c033050236ca98fc00b0565370602682811b824b7a142c3c105090e263728388918b19c446188c5105e214c98f82ac9be7202c6f95401a6e60b7483845b58ee6172429985b4a7f720bc97753f98dfe383a465c8cb25dd4fde00492dea7e7279c11289f6a77b1adc3b3411182221532117c367045d4ae62e585b18a66068c2d8817b113a227c4058853277a0572732d2b902b5396e72d8e590759380e7328e630759339e6738e010c72380a9f8cfb305963f52850cfdd02f63e421c1c6a90705413e850904ea7df043c0e753ed8bfe1ba43738d7ca7d71d8c9464e238eb64a323a7c74f1c454f8e11288f6a3f71ab48fd53e18b0e06529edc51b017a03ea9ebc18d0ec6497a9e9c6e70a4a4f2635d85fea78f011c9ea53c38a1e4e320dcc18f037111569e38172851f115407f4289851e0a241d653bf8a3e0f7a9dec00726814eeea03826d07594ed629d850ca75f4f8455653a5a70613e29d0c5630ac2353a9cbc0bb030205ca9c8c027002a35f410081009be308346f8538d8b02498a9c4c0bb030203e29c2d2fd09b94df60d79418a6f733c467b87a5199d4dc6241867a85ff0bfc9b8522d86c248b29bbc18725b14dce1ad835f049d4dc618083ac8cd345c4334941ea6df0a049e652678082246400e805924cd40ae3aa8ea927b640aa8e4c35b23914da63f69364a6c70bf433d52e980820dec97487d3004e084c8db8100a6b712dc1a952f786ba0d7c1614e4783024bda67fc3c119fd372635b876485230a446e44e459c8e39141d6534780be151427253358ac61c1a875c04721d543fe1bd90fea657009c00a8100a62b0d6c1ae845ca60f05040c7851f2246497a97bc0bb25a543fe87f87d2a5eb16046c441b98b0e02fc0dc52e985b628120dcc18f008202242c392e9017606e2972c4df16fd4b6e37a86f70f994b5636e857b0c054b3655d8174a5931fcc4299416a56f1bf42b45279899a4e0c33d93e70b0a49e294dc59d15f7147457d528d8b0e062c2d0502786f6409a815c18920553aae6d68eaaa4f74aac47950578b96415a06bc00b0416035a93bc3d91d5149ce1ee81aca4e3098c8834e298b1a38a2937c1930b4949ae1f78ea8a4630624918512da25a17a486f43df83260f7a811c1852045497e28f85a4a49f063c2d252478282063c2d2820910ce03f291dc451041148e61418db2a46b1344109802ca467173424e81f2a45b0d6c07f5221861a0272909c637186d48461378620a3fb161c0ba4cb98dc218022e9c7771972174a8f1c1910b49476e3b885b6a3930f141d651bb817a14928bac58124b5458e1ee93fca2c34e2c2e251598cea195a8a8c37901f904f61868211027a48ea8a6c7c1063106de0db91cea28b03bc1c286e50b49448e87880fca227068c0f650b582f642d4937903ea223068c93884a2a20b1b9c29241ed82f607b287fc027212543ee2819292a1e7144c23c50e98bd233ea458c4830f1d146628c88b0968b147c5a2413d85aa04f416150db8a6250326fcc7470ea637e2863d36b0d8115b62ce856d0f8d42f630c84e4a16f05ec85ac3dd15ed428628990be916302f445850998e26195a114d3c30451425e10985e4a11b1254846509182f607d2846c2f105920ce2845c67509c9228e2ee88a30c1119fe37b86f9061a19fa843c45504a942160d1899ea107120422784c0a0f71dfc3e65077872a0c5248cc35b06be095246cc8d912313dbe3038f6ea0e30d6c1af86ab0d7a17ec12a506d807a04dc05c80faa0d70e840e750658a461b0282dc18702e5416610882c2a0af14cc2d85049865a0c8c6544f1784224122089c1131e2d412616a87d2a07f068c81850378326167a81ac119261540ce013824e954f0b545534b4586f62d12818c17b24d540be188915e85171dfc94240678246128c408880d104628ac033425985160962815c5870b45202609184a302f202cc40445b1834616c26b2c49507ba3592814c7731bcd409e05d81872125408e2c3817094df163453745f78bee1b027b7c2f10ce13c9624084c09e2f121c0b381ce9e03127419e4eff9de6167c3b092ba9df73bcc3a992ba9de716842d2851d25753aa62c3939683e312640f84e9980a2017427c4e95849a4e42738c19d14de0662714c1c5013a006c0ba4dad8df21bec02e84e49b4315b46cec5030a49337e74c85131d6130b63b1866296f70b4c32e4b6b8b7e15fa29fc059038e14fc05c813902392d9e16f8ef6960f013496f4af78346057a570c35b06ba119256ec36106ba05ca56cc19f0ee216ca56ac21115592b46373852a959302ec0c3804106f6040255dc59126552ab6160930305792a9e020837b1859))) (q (ReplayFast.packedGroup 6 0x2b1454b855302262ac2457c9770c6e252214fc3c923c21a8c45791c9079218944fb8085053d27de1c0848307924784353905314c6189417d861f0c3a13349b184e30bc61a4a457c3c907020374076886720a6298c02988af04ca027c17d445588aa05b246dcc3b180610545ea409f84d6027a457c3510cb60d3c356876f14a227dc56f84151fbd1dbe31b863313a91ab64ec8af50c6a2b6a17dccf91a06387c67e8e1c85230f240b3405388fa0f240298167840e130204fc2710d25014e23e80530792478435191c90d4a0fec10a82fb069e0af2029c47d240a0f241ad820719c613041488c2502d252cc457938b07f61ab48fd8167003e014c3b7809e8d8b0a1436291ee8edf1f1c46d85c082cf30ac90283c908fa52cc1fd91fb040e13041488c25238e059c352838501da0e3c1ad86ad05121ad49c588af0ede09cc1e4835b19c619ec30d94bf0f8d47be8f78700a97f1304144864321df0d3c42c4c2b879211f4103834909810a461e490ef01d21a94374814b05220fea612cc2b079211f43b7920529660fec8e386a5184a0e12a59cc2b079211f410384c10ede0b3c9ac4c2b879211f410384c123f60fec167834923ad30961d4837f06b64b6427d87350b1e309434994b30d820924138936a984b13ec34994b304da475a5d7cbaf185630942d78c34985716b42d58c2a975f2e9c5d285a9175d044e26f9292813f11f43b781fd03a6044c260805b013e00b4020814a8edf083c108876ea0ff3a54531469381da1a4a132c26520fd4b466c487e284ef4b4426a41ef834209dc0f7548393424bd43f153338a3e4e3288cc08b05ae364c108865d0cbe17e42f893af0e5e132c360858f09fd44360279332a1ab1c648d186d90cb536160d393b6847708ec6c244218aba108283fc261005940962f0802c9e3746dc35d852a8e07177c2ff440f8d8e18cc38142a9881e032c1544f1584c60c6a782c08709fd3bbe3ab85a490773bbc83f9119204908a6019883b107a207c51582289be31cd4556483390664354a418f04906720cc886827d1e3520ce13f82811e29204685b8811106637c2a5ec4cd09f1086e2f0821a9b3f367c2028dd6a6df1aec35a8592a19300cc9b750b3a1664322a5dc5cf0b9a4492854c6bb0d4e149267ec62f19f9386e0d381a1215133e667c8e1b19f618a46804e1b8c6e18c470d54b98dfa339c3188ce899f318e4316863319f142ce2f490b2a96f189ca5ac6670d1d241e335868f8eea1a3c46889068bc709ac2f1821aa967471c1fd8591295d4596177935f058e4592a42c1af0571372e3418dcaa7df19ec33b826f0c3d4c5e66093eea2e702cc0be80d29c3314749ca48f586220272436c7b10816128443682f88e7b1c9c39e88f507cd36161e390f08d3318cc34c4d498de20ee412e9172988b123498b442b8f4a3862212c42b081a109c2128c08885731145f8842b1b09311620a841317f52da65f783291889278636584ef16d126ce4f08d4913660c944e94d49865e0c8450b49e193f226bc19489e09a8f35246a38c630b5e35426a4cd4918c216a46324d498b5616b46a451b9a48e46e4a428de6a96309f4a41c2831f4d491e3b89482a107147c9234def83f2420a404c0311011200e16c880291bf237c6f74e2b858e38aaa4fc5f1293d4eb605d93aca8c71b5ca315175837e45d292fc18f24bd368636e8da08a130b746c14115822a1422704c1931c1152be04484fea3874b6c8e1463b8c4a18ea337cb070c0e19baa56c035247152ae6b689f11c2501be3f9828300dd52a60d0899e9b8300cc6e054a7824651eaa52c5ab1fb5528e027877f266719ec33b82ed0c0a4ccaa50c03304fa01aa82dc5ed20b5527e10986130bc9527612480fea8971a0ca25549b8cee0cfc9535499887a4612a4bc49d1fc552568d592fe9e031a1c780549385060ae26f9cdf30fe14c1616a9304a92345c4a47d20328294c060d79300a10f421c129548d891a1e2aa45c6e123d61802a44c5131eb5521ea4291b91c6752147195483a90e46e4a429482a90f1e743d287971bd138ce3d88e32a90b1edc3d087ad1c61520e3ca879f1bad52063ce87a51a7151fe808947d8bd23ea26fdcdfb012151ee0d390eaa5fb013465f92fd258951e628f94778b0e06242cf43f38b220fcaa3ad2bb279d51ce7389408a39f163404493829bf3293c32d4339907e0ce21dec411077915b60dd91ce8a73160497d877f0a7237e42b65471838a1712a37c5810ec651b60c985a0a11716e4845546b8b7a19eaa34c7632729519e13585e30c3d4c062999301282942e60cf85310b8e16ac85c546581023302a31c3b5019e0dcaa30c6bf0d56149220fcc4518821e7c617423d847a107ca308bf1080e2fcaa30c419081a2ff2a2ed45d28c237543d28e16a8c31e8c3dd8deaa8bf34e43dd8d4ea8bb1edc3da879d1bb1516e020837b04ad51661d3839502a1482e2c092fb241648fa3fec1a30ff9515e36e871ca8ab147c07e5165a2ca4bbaa29c6ab0d7e0d6c1b080f90202050429254518ec6478aa27c35f06b6010412a542f830a50baa26c75905c5512e8c082f12487490c19b544986be0d7499c54399ca20684a1c4845908a2412a23c2e108bd51163c887c6a887011c9af4e03873a0e6c1c8839f1c060b24735544185b250fe1af835d058150f6a1e81e103b23042a1ecb7303ba) (q (ReplayFast.packedGroup 6 0x1ddc48288e70d320abc6018243176922be89487ab0f323122347c66b06521a3a44ac8ad0ba109ae600826b18651dbe7ef8fcf05923ef234bc0ef0d2e080c43284550edd224e10384c68d471c0447f89308d2f014c148848107920eec1c286df21a218265728079097f081c3e384c689774ee432f43e582ee0a44240807900a603bc10384c707ca0eec0ea85a50eae12be4578fde86ff01cc06ec37f01ba03b41ad8693246a13ec7568c3a87cb01e410384c715ca43441e483850dbe1f1a148c07905210d1603c83c908fe059a14fc481039d0a361e480dd068909ae20a8bd2813f1e7c625407980f207f2030c061217901e61e4807923c21a8c353835b013e219c25f8ef3053e400204fc3e500f2219c82987c70ae615441e491e10d460d6c25d84af0d4a298c4a884bf19120a7c18f805301de0a3484c8ae904d618443c891f7013e25bc4bc86971296196c161822305d2253a1f2c95100f2219c82984bf19120f9430485730282338c241841f175e171c80746f38f56310a256c7a914a107f6040915680f3020403c855122ad04ee5ff8c070abe3002099c9610abe25a203cc95101ba12fc0298079028230ac03c84f3069203bc18f829f191212fc10e813b12a201e409983510d2e15cc37e89490d26083c5728143975e171c80441338692254403c814302660e8405284e700c504ce14f8c89097e014c612895100f2050406e81fd112a13cc7c88fdd18a6016c5174079827608744a880dd01da12fc644829f063e03bc09984ad0472090c34b802d00f2455a34bc94b12c6224c3648ae919fe09744b844ad826604ec4a880ed097e322414f80ef07920d6c46386f312061a5c256946492070a4c0428233297a1a4a379c0791bba054c25686f2918f04cc37e821d01ba03b418f83c906960d0411a8891112600b403c8153118e12b48e448c781ba03b41c7809f16dd224e4a9894b1706258a09dc13b0c13081c304489194763ae2379c2931d720a2234bcc8d1cee4722304c3c90102054a09dc951097e322414f805301de0f242b981410afa30c46148c1f180e22445728c490b5204ec34b86d318724ee41218bdb17861bcc67191c90f261be44988c41187e2414333825d11761822379cc31185231242d48c07090211fc2e38c2517d60a9c7dc413b897e32242be8c310ae630a44488ae5189216a40778c1f018e04ec2408ced175504ee6448053097e15f4603889115ca31243948c310ae630a42d4835701de307c28086f312f225dc0a080dd0792338c8e487930df224c461f8903120a231c44985dd027630e45d5907f112b025c4cb48919912014c25f857d180e25e44bb80ef183e15cc6148c310282037406383a1041e338c349879300b6265c5d5810b027616ac44a8909126231243e08c470d9e22424a8c3c90102081c0a5494992c225dc4a48b8312a112fe04083c9156107f602981fd01ba03a466144558b0e16720fec3c908aa0f241c286df0d4a1aa48688c8900a612b40fe8203097e408ca04878d22a62ebc20f913499130a7c0bb8c89194245148004ca1994205dc02980dd19870eec0fe8c2a9943322414f8207177d32361078252991713ec2cf4c89810213cc8ab4c5784b633fa5c1c25b050a0f043648b82945f3d0c7bc8a2f1f75314e74191c88c6f18dc7ec4c2197a22ffc20a8c20985702944cb4c25859e361a5dfd0a11ef12a6e37a86f70f8d1b1654d8415180e2f8c3628bb495372ec45e48bdb0d8b096c362441f883e29443d787971869294662387b51865280688b8a01218928be1ee81a1173d28060bd90a4853f189414f89cf8afa430214fc3c9040e0a7c22ac08102950a7e4e78349069e081c1a8829f0c4a014c06e80e9140228bc4eb80a5184a11540ea4a2f86fe03b454d8253041e28bc2fe4a0186b60f240778053053e0d444e780e906fe3aa450086f90b4a167c27e84fb0e5a027c25d876694030d3c10389d70102054c2d285730b3e1cb42c08767095e1f040e78a01177e30ac3178cc7194233ac62b8a5119e530ae6ac8dbd191a383c5288e04977f339c6458d571b7629447064a01940218e43188d55191252e46dc8a511c152806500862d193e33c4a5c8cc514a23152500ccc318a605647bd49cf869e081c1a8829f01de0f245df80dd01d228040408153014a139c2d289cf0eae338a5dfc38521a21ba43314a0186a20a7c02983c901da0374074837f1401296e30c8a2f95ca19ea500c34f0692081c312808102a602942738997077628040ea89d70cf60a8a4ebc9d7145e2efc3168bc0945f18e484a49d7978631043178c3e939f18941d0865d00c648644e789d6940328bc32f4997890230aa209c9971402296c209897a9877143439b86c095cb1bdc24191c8939f2b944e7862d13a6275474a49cf93a2273c83f4ae58c7218c45738ae520fd2ba623f86f904de47224ebcae9187618bc4eb89d91d2930ee5798af51d292ba65748aeb1d2930ae22a81ca984b120425683bb03a92ac610180e9029529460ee841321711dbe074819c8d5b179c3b786ac93ef06748fe8194915f3dec0bd8f928c6f3d6c0be8f7487031e5467b4345870a1aa4062429f8792298c829829f06a20bea14fc0ef10ce0a7c1c080e909fa168c1e48a630092478435386a920a618941ad8287068a456c9b89154850f03a407788af050e050409989c10c6e) (ReplayFast.packedGroup 6 0x1d645e8c2d90cbd2f162c0920b0b392ee62c7863e97070b84a2d49e1876e27825b7cb250cbd2da63a2875109952c963a6875f09952ba613e803311c521761d083930541204e8eb83471e2d11d62f493cc87cf16eca1241b388ea0f9c0d9881310b902162b08084956312040e94a5b8b022a02528d3af0cbd28ee0ff809b015d28be5b881af01664ec24e7c9071d4105260c5814887e30fc49824969817a25a24cbc54109c925a6020819306f6146c08049519016057a4a7c58909fd231e2f988c70cbd2536283863e9293252460a8c190f3e30424a4c94918921e9c61849498f421ee461a49319b260844556872f0cbd242628982770095232e30382f11195231617888c4920f1fbc04848fd8bce4c6a473d2431c55238e0238ea10fde462246dc04d087a01aa463c74d0d8102160f08799010922be2b280cb025e26d451048a3891a1cac9f493e70ed122563df93e891270f4438d41658e6a05949fa47df89064a9a3a0c6d1083a0dba39fc57708d915ee36e83d70af61c72392c45923d11c863e0844d09851c1e36f9078870f1b7c1e583868237046c3a0469f8ac2041c0f08c0c8a2b1b3c1b888490fbe222c47e85150d3e1cfa380d01f0cbd1bce16493fc8d8f03ec07f837b03311b160568e668d2f399c056839f0d8a1b1c1c881531d0a39cc3808e551cce1bcc72e812b1cf250dc7318e5d073a0e6c1c8839f06ba3aa472d80a516ce50e40e586971cd51c063628e350d8e00e47338e73024e39740528e51287243aa363ce67015a397473384f30de600d41af835b1d023a140528e5128720ae487582750502048c7308e5505ba1b1a379c6c51c691b1e020824e8d8b02ac73344db86ba0d842c684da8d471dfc92a46998aee1f3a34bc3dd16491a3e1ce8391054241c2335c6bd073a187c33c4609a48e521c6f645d3896a1ae4355835d06b6117c22e81910ec915d624e8cd68ae71dcc2e68c86897f1e543cc8d6e895b0bcc6fd447b893a325a209d4b1073a0e6c1c8839f1c8a09fc71d40dd8b7e123c08c878d0d6e153a029c05301ba112422683e58cbe400a1c2c5b9254d0dfe3908706868b133c2d0852c85230a4461884ad185d0a461488c470f5e3102148c7b50de50a3639b84ca850f197c0aa42858cbe1802135c47f0692132212fcfa31f920b1c7db42438dd2180211cc4830f1908ce24187c30991080e398918e82cf45b43fd414f89fa13ec01641478b0e160c062414389fa168a06ec20700a6112c22685a501e20f242bc814e813f3b647e682811f3501e6289909e80a70f2403c80530742059a042c7250b5a11ec2e9407792b6258c4c0896b12f21b2412f405380ee18944e78609068a0a441f28697040601dc1e490f121a201e404f808513ae18942408ae500a607f40a0857301ba131c2e386bb09a21ad43ab859309fe0a1c02440858c4a02148da4053868a0f9434b828d040601dc1e490f121a201e404f80ed0c4a2b9402989d723be0374915923505ce377206ec67b0c39027e312824313ae48642ef8a5b0c3901de34b820307ca0a442408469074a0d14572807900a603bc1e4835b00ee1b9487890d10286037434a809f04661e4c8ee81471872090c347414781de08e434a8699013e0f243648ba3184630740a38243010224145dc815311ce0f042a887088473306c3648c3082871f140a140dd80f201dc1e4869704060f94148848108d20e941a28ae500a60d6c06e82330f26477411c8baf010215cc0a94239879243c410e808102a6154438088e3120213cc150828517c6302c602866b0ef108ce03c889281bb01e406e8793112503761f282910d2e080c5728c4900a6301c394834517d601dc23480dd120e310206ecc0717d603745ed832518810376624872904761a3a04fc6c70da6307a03bc07915ca12fc1e480770d2e080c1f2829109020e94572807900a603bc1ad86df20a60e1411a814323ba027c0a98073122a037204fc5a50e2615d42e38baf226101de34b820300f201dc07785a51f9101de029834507ca1a5c101809f0466242403b83250471097e2af879f0d4508e66218415180901de04f80ef00a60f9434b820300f22b941a2823318421b4c148848108d22e6c03b889517a62f745ef87950b5a157c46342338bce198c7ef4143898e050438e4077a0a608741e486df070a03bc4a68bdd17a22f7c4a78bc90d9e25245d882330d2601dc150864b17ae2f64333825f1145027e34b820307ca0d1403c809f1f860f240a18be717aa0c9461b414394c63f7c2fa8fdc813f1a5c10183e505222b9402980ef0792236c61086e9070a050c258924f028209ac9ae88950abe22bc04f91288287014c1e48a630dd20e14121823907ca1a5c1018413052212041d28ae500f2131c362837f0e2615d40a1437f81de0f24374838514c608e41bf49038c9e4302362c079098e0874077805307ca1a5c1018c2108260a441d2834515ca0f2448186c50aa20dfe1bf8152912b301c623841517b51b1648486c5188e2f1444a8bdc8d8b1e4c3628931176225261948bd8926310541908bb492132f8c5f684151791240e36486cf188d23fe4808930918f2f745ef8bdb131223fc380420384063c1a44ac32118ad20ae44a88ec8d1f31245f58c410d1e2f0a142c70111c623ac480882b12622fbc5e38b6904b60a1234ccb9f181604ec6038c050b5a)))) (q (q (ReplayFast.packedGroup 6 0x35a45f18f79049a2ee47f585f10bf24aec7fb86590eae1d8c3a590151fba132c31f851b24c63e442e785b12012253c63e8a3897c717c42fc92bb28ee062428d91ff0b412ee62fa8e830be217e47408d69099a4cf42fa84eb010e35a474185f10bf23a0495d84cd11e22ee451cc0211ad217d4740865f1dee38f451c4bb985ba19642d0818f015d28e67dd80891ef23f741ee865f0eae473480a8a5514b21ed4525494d8b3a03d42d0472d81fa46ec07c427180820dec170818d147109362fa82711f2213d47728035049a021c04484fd1e863de40d082b9200209d428f93cf03a24052126c5f51d063a042f885f9049a4ab4800424d8bea0932269c5f10bf217d41ed865e849b3a0c74085f10bf2093480042718bea17e42f88e83008240040a0851f031e2f8a126d2bb1de9030e1b080c30c7d09162a491cf2525052e020814b0e5a1d641268245040a0672122c14b1cf61cb412687c50cb217d40a58e630022005c27f894d1b861d143ac8271008209142f8863f1772141431b89d709a6139c6978e6a849b19642fa814b1cc6004400b84ff0e5a1d64126804125b62ee488c819b239a396a396c14b0bea1964731872d1cf6380a396c14b1cf61b8432c85f50296398c13880411c7e3934396894d0ed23ffc70f80ad014a41840cb81cd175d393600b801109fd38fe32c85f51cc6005c0088bb909fd380e00b80111c052ee63968bb89c733e347ec817f1eb5387613792190ced380e4a794050c7d370e0a58d698bea4002674cd0b0b5233a26a8c7c51125353e2c5863e89a7187c1378dc2863b387471c8d510f3a353a0a5c041007e005c00880130be217d432c86e109a638f418e84ff129a4aec2ca83ab073236b427c857f0146052a18ece0300261b8432c85f50022005c01f8041049a134c71e87570ec609c400a800f0be213fc4a692bb0b0e165437c83ab07320e941d49067275e139418e84f90afe052c05682071f8635a47e94a099cfe39bc3038a091d1d38e63d187b51abd38766ac8d5d0f3e35326b4d45d1c3a3cdc7d78fd105ee35a420c8d629c07004400b8eb91c0538361418d969c070c7c00986e10cb217d40088017007e134c71e87570ec600542f893af1c7247341d28e0d1c0538f63a587570be217d437086f50e7e435431f92bb0ae2143271cc7630e964a5c32c831f0dc217d40088017007e134c3ab85f11c06130c1cc8e0da5764e9490f93229c071d8c32c8011002e09343ab8271048a380c7f1945d1c1a38741968de31ba61e7c6f34e1d9ab234dc3dc8d4c9c1b517466bce1d19ad380e11e859909fd134e3ab876306ba0e441cd943f1d721a5c18f8e0d1c06130c71f8e4d1c7a38e424b84d29d73161c27f42718bea19641388e63807e1a5c7068e3484e31cac37b824d0082091400b80110be217d432c86e10c7e253c13884ff129a163c2828e63254e1f7c95d833f22120e841c987692856420422e80411d72065a70fc03f0bea401c77090011c3e3f2275cc20109ce39ae5bf8ff29c3f1a1c70f4e638eb21d5c3e0819b2556396e11e8fd884e31cac37b8041002638ec80f93df0f224c4c3ac87570f824b34138819b0c6e08f44eb8fdc9c771efc84083930631387e32c82450506327c12685f10bea1b847068e1f08a633541918e1d1956123471d4e1f802e004470f8cd51126341c7228d0b090638ee71d93e89c8b1e7c6784e3b802e004437b820309fd387e64f84910646117465584851c3a13fc9f4858923cd38762488d0b0f4e4dea706c065063e0e441ce943f05423a041418e0d1c063bdc73c4e0d993e1a1c74693491cf1253637d872d1299381626890249bf71e1c33d428f81fe0a3c8294dbd8bfe0b742fd427187421e0430e405780ae09c430f4dbb997e4da44424db9861a32324c4c65b05d5237690690ba917701fc8bf438b8bba22ec428838b11b925fe39586d90f7e1d9a1c6c5a9120247644c4838d12fd369e2cd92fe9aaf12040fc84c09913033c64449f583b227d26a1c20724911db6397876c96ab2d542b085651a8535563738f1a9a071634a384cff8a0a1492364c6c9266933f637391d099f31b44110836f27ba331a676c7b10666128211dc45704750d2e1e6834b098133ae1e284490981339e23f845106821302663c32125151b561dc85dd044a1b541b78847116a17aa662c109241d017e02f84e499871b744494ca18042004407c4c8da57a0272644c3b5244906ce0ac81b28d3f244492b895712fa258c1da869f019e48749124c8781a2033448f41dd82b207747b34c579296255c112896e936b156c29a48e9840e45ea0d9c107036504be47489b5025d314e3658565019613be27788e898970f1422484c298934834792426f8cee09bc33d45298faa14a2623d4670c3e13440164c3fa41a1c7a61dc51b0a464942036c04d024e01b261bc7450cb530ce3ab84d8985700ec9e648ff91fe229a614c03b08e923867de88e11f512f2e2088bca984b17142a74c23a0ce132c95d8f0498432f5c7824c1f8eb20dec1708da6983b0b846164b8386f64cac5c14c1b86f60b8423347ad9c1e38443d68dd29833302c4144c0d89724b8a605cc8f263530167798eff0a2e1d3a601c7630a1e478a5ffc2d91ded2fb6444874e97cf0b644788bd718590dc6068837097c748b495d93db265a168a147c28f01f52f5e27e905a97ab) (q (ReplayFast.packedGroup 6 0x1cac3b2412f9586268c49c8af5152a28dc08383b70abe033c09750238f3e2bd2792c4fb0dba0d122bdc06d002e00a42bd80f8944f00ac00b86e1144d3c7e23f937093cf02ac2be814c8af704042bd88088d5b1ab44f3437d89a200ac00b81550bf60df41274f1b80560b6416041b3933a25ac52681b3125d3c6623f83149e0f20240364eff93fe1ed44f94a31a7e608841118a3094ff29fc77cc06d1de729dc3d78a6c9d7312244f24e6389a2197c32d82e11b85396e37185248aab15545524e4d8056005c2fa82549c7f2bf43d38ac29c0713cc866447988f2380c57a4e3d891e0c623ffc7ff14ed2dbe575863315a51f463e88b6f15e9387e313862b13a9380e3dc8ac28e831bdc39584ca87630ec43a04dc38db617fa6b4c85b049d32b63da8ace96df18c44ea4b6da1022a6638d86db0cb529ee1c886ab0e35276630392dc901320245638acb0f522b0a404c80915f21ed458048098f5e1eac57a47ff94f61ed453644798f761edc563406d80da13440128e8d1d1e406432f9327200d07b61e6826a80db401c27d81ed09a2133c7478e8d0e9e276422187ff1ffa167457d87370a1e064c7b2818b1efe13347f8806d1f2e11e427a8eea88f300e4091880908f2403c3fd878310f6406c5838b6e8fff07b44ec818b1efe064c7b280b302ee13347f8806d1f2e267c4e581a10ffe40647a487e905be0b840508fd31f5a461477549d983da13442678e8f1d1a1d3c437c4fb0b4119a629e865a869b45b443d866883db07b4055834c8fa318b431789d8869b07b4775834d014a3d221a6c86f069a2a64026803500da3e5c3e88b6d0fc64d9c9b2806b1ffa077c8cc87f310a6507c3178b6f89e640525b6d16d10f63644334901a90df0d3c0f6434d9532013401a806d1f2e07b427d834d014a26fc7a4886f09e63ff497689a125a2403a437c1ed0fa2134480a86350c7229c453d86db1b7907b63e88a991fc60b1403684d1099a3f4c2638f97092a2db40578eeb006a07b427990150d060a0c947901b137e1fac581883f10de19e20f6c04d006a01b47cb84fb099e13347fe812b25da2684491900f0fd23324a1192450b863dfc0cf81ec96db01b47cb8495010213d427b8a6d12463ff42b28a7b21aa40623e8c06d0fa23f4c0528cb1015629dc7cb8f491dd600d456181e303d643aa3e8c06d0fa23e5a54cc4cd1fe1289e372825493df289c2088a4293cf2b5c4e6863915b5236e46d89ef081a289a46dc407080a279a20ac8db13ce28f420a8a2291b7236c4f5842714b9236e2068411140521d648b81eb13911f4618f806d1fc6131c24a8a7681a70b7c5b7406d81a601b22ecc28311c50f0653f8a3d080a2972036c3c11ffa144c03690071eca063c64543c18fa200d426680a900da075c54484f90c4a21d488d8b6d15320f0405180ad207a3f4c47188db225d0f061e0870911da22b42ec4b6d8056005c8d6935d0c9e270c5148255151a089487048758152133403684f90056005c60491ad26ba193c4e18a2904aa2a341128fac8fa31334054806d0056005c78c87d1181213e48d6935d0c9e270c5148255151a089478547d181523c640368f1f0a26322c0c78ef880db01b4069c7d101a501b60368ffc8fa313cc0548875099a1f447f88eeb202a48e480d4875806a3baa3e8c0a9099a028c7a48ff11dd6405401a821f8506236a069c0ad1fa501b62a8806d200e2db47478e8d09f6134401285a10a464ab480c406d81523bac01a84cd1fe201342a8850f0056005c2678177200e06140c78f7f1eca14ac059812701a61b9c37587fb0ffe1f4443a87e909aa01b413a821f04aa3eb2604ca8915322f8e26784cd0aca15644938cc915092ee637085fa96db13ec26785270a561b8c2d04a39a5463232123c235048e00b2098c10907861574098870491f30e5c91143f7a86a101420e8c0887b70e7c1c88150849b02242c39382836f1aa49de41ad8bea02541708ef7200102562fa90010b6217d47418e810be217e495d81ad011206141ed80c3049a06dc2b680951e8640243f9885327064c8c7f594171fed0f6e3a585a0849b030c6564095830a17d474185f10bf23a0495d8d9325ae0fdc17680c302de06dc0cf8f4316da02547f5804711f23b920d6c5f51d0617c42fc8e8125763f741268f5f0bce3de40be8a39035a1d2c5dc8f5f07b600e426a43db8a1e16720d6c5f51fba3de451c8e830be217e474092bb0b62132c1ed8fbb07fe2f8c2fa824d1ebe3a0c2f885f91d024aec01c85e7058a0b7432c8fcd0b3a028c2878f4305de06b443884d497c713fc4f480ad05923f325dcc87122d24b821edc5f10bf217d410883db155928e61ec83dd1b263eea2d8c5f50b6209342f885f920021d2c7ee8f5f1f2205fc7418e81255a44640448fbb1ef206541ff83dd12b116c62fa9001049a17d474185f10bf23a0495d85a1032a02242ce850f1ebe3e4401c85e7270613647f58fcd09a63eec2d88f43261e1fc443cc87309a916c601c80a11dca0134091887909a909362fa8e831d0217c42fc824d1fee35a495d8bb91fd62f8c7bc85b10b42064c0c78fdd1f2228e495c9008947316c42fa8e830bf23a046b485f12576167428d84d90c7e16840c7819317c6093451c877d09a648f41fc873694733e447ee8fcd092a3fdc80a91a3098e173c4038a6d09fd16c62fa8e811d06) (ReplayFast.packedGroup 6 0x7fc511899c94871b84268802b002e17ec2ff87590cb24d2a511c6f50db2132a46dc4511961106646d8a430832288a77fc6e309f601b43b584790b3e090490f49fb9dfe27ea65cc4d11971456e00b845b184d314e514906e8837106c4ab84091445106e20d840512b50ed61da8c52a2ab1bdc27d802908b6066c0ce81f7040a281c0ba847906ba2da4036514d8db21efc53d8740a28b27244e285ab13090ba61748343058530de2fa8c369977418465d8e3892bf252c4af833312e940f61d2839b16d114b6102852ca0470e6c6a84f25935a01b2656c391073640f2582c2ff1f4d26b68118b05195a2bf24cec4790f9a01b24ccc999159e3c944d64999a28a26742d48998a28b16b42d78aa493d7134426789eaa25f32c432e876a9bef01fc6fb5129899e44121a2c4fb0dce0d1288dc6e10e8144463899036a07b1a5c18f84c8927b1344266893c93d70d6c37286c0883310644f54eada2223022503c72b0db24c323ffc551196642ec2ab447194d2154c532440794c2101c503446b88e211ac530447988f21ffa71fce3f207915562a8892718123ab42aa5111958e154c55945558abe1552850c4d1099e479485086c0a1e7293452485a914c1438653485a91505431677989dea17b005c014896301f618da85dc4cf1cb5276e00b8029258114b600b84cf005214b44ed8524a1730e641d284c0a14313ec014872f0e8e05cc0ea5023a0461e8c3ce8ac6a047408c5614daf8f8236ba84ac0eb0dc6425284cc6e30e814256267859b0a5941ce26884cf0fa21ab437c90370dc247e2656c79d195940de26884cd15b6186a779cef30b5a2612783c3a9073a2da2779c5a70b5241cc4e24d698b4e16a48398aaa97c7169c2d685a9135241cc55b46eb899e1bac29244bb8976196a510c6cb14412dbe080906086fb113c1be4af59ad2252a1bec65f06f928de57c8a37083a29da575cef313b91f463e889d115ce18e457543c193de0f021c3c3870fa2274256dc017004a007c01484cd04de311c33b49ef9e0e27ba542c6f50dee1f22314ca8515ea2a14573862915ad2a165b786270c5a2b6a328c651206d24f6133864d0c3d24be1cb83a70541249e60489270ac6158456349278aa224bc5f1893c8aaf2a144958557124d2a1654285570ab62a22542caa50ac22a1282ed09520ba2a942b28ab2a12b24bc49e8559125532ce27d84cf099a151c94981190b8928861db8cb3144141ce26784cd0232153a6abc4fb005205d46ab8172a0bb15742ad8ac68aaf155c2a9892ea0b70c5c2428d9294ff1ba42ff4223844629fa548c86f212a2c22519c6270bd224d45488a33019e417281bc4d11b861b6c11f865f0bf52646235886c931b2644208898c9e4b16ac55c4f07883a102c5114ef9874e0e540a94ced877211ac2058cec894311ac20584a09de726dc20e89be9c672b5c3178ad29b8713446e14387870e1f4431c8ae69ad325e431c8974844308741104a2d873e28b26a8c4832131180636d8600981315446044be38abe2f8a5adc03516b50e363cc838c8daf0b248b143718dae0dc24a7c4cf129d28ee1a48a3a8e43120c3904cfd85be3c82101c6f7040510861e1842085530ed415449b5892226d267cc7a51c6532262c09036934704944d14c878ad633f2364c3c30d9108ce1e8823297eb1b646a84165887205921f3c50707cd2db6241914c90df1ce443740678062019a518c05b24cd28b61cb9346936b491ca4349b18bc24fb20dcd42f0371268e01c90f2911705e4888486f80da034c404457b82e641821c3c4d1099a18943e8861f15d50bfe51889cd136e089c4d841b3876633e2069c1b30af60f440369095214208cc18f869709061bd427d84cf099a034c2be91b319921c7432486a504721e2c2e18679021e0bfa069c57b07a21a7c0d9806d212a428424184c50056005c01480d310de14dc22584490caa193c07d8253070d21be51687af146d1a7e2bb945681a70d8c0d9857b07a201b484a90a104661bd424184c5063e1a5c069840309f6005c014859d01fe1a7c544892f019e41ca34fc363002e00a407f86d10f5e2a5449c8c89019e1584424906f111615c45fa8aae8af7088c77c44a9835e3d9a0d9c22300da3bcc783909509f6133c26681b307460e6c241848108fa42642548acf14c226b42e286df0a9e28fc55c841129490f9606789b4836702b478383d1098613ec01581b30af60b0421c85a107c915ee036857b0cbe23846b4844b10de0f922bdc9f30f5e27ea0d9c0ad1e0e0f4426184fb089e312c2d0857b1e4a06cc1e8806d16da1a7c3d7897520b641ca34fc96b190e41ca0d9c0ad1e0e0f44261844f189615ec79284fb0b4210dc03690952142100c0eb822309e607fc474871d0d4a08e42d3869f149a1c9c0d9469f805213ec0b987af0d3e28dc52b8a9515da268a850cafd0f5e2b3a84fc4fb002e00a407f859d0335426627d83a508fa0a3284ac06d212a1e5c3cc8ac2a12b2be43d18acaa0ff479c52e5079916e223a838c4cf0dd614b2643ca2d01a22a22514cc871452032c493505b952a034451b4e3f9c7e416a81ece3f14d9088e0368223207938fe71f87bb0f4a2b3a6b4c02b002e35a412b505b95061e8c53b42438caa0952111c7b30f622b0a110c4d10442088c51e824315bd40f657c87bb1595180626885fb0c02194454550258db2))) (q (ReplayFast.packedGroup 6 0xe7427d8017004a007c01493a5080e311c040862920ba3ada03bc2e9071604bc27d84d1099e00943e08cb30b820f9403b9037274a101c31480a10102020c055900920ba22444cc8eb723ca4a5203bc38b05d21f046598077083204bc7fc4419a0ba42542aa8eac80ef0e2c27b862507ca0ba43e08cb300ee106482e81fd073e0eac850441987ca13ec17487c1196617047fa89990902230420c87470eb6458c73b84ca8833005c01490bb01f64344629407789f632cc2e0898112d625e44b385a90ab23acc75a84cb0e5e1d1c85d807687cb0e2c27d82e90f8232cc2e0820703fe41744cc8ff485d30e2c27d84cf099a01b423c89ad0e5608e417484f307ca1d041cf8cad252641d21f2c41907160ba4279806d08f226b4241812f0dc61d846458887040a289c6d788db124e0f9220cc38b05d213cc03689ad0dee1cac4f58479025e00ac00b80290ed636643b290bb08a610ec4fd82c10dc2040412b8d2f11c2249c1a883e592a63e82174c38b00da26b437b872b13d611e4097802b002e101c174876b1b321d9421d89fb0582095c35588e106a241cc1f2440789a22ee2174c38b00da11e44d6812f09a2133c17491e708763bfa174c38b00da26b437b872b13d611e409784d10056005c26782e908a21d3c4fd82c104ae32b42e988e085d301b44d686f70e5627ac23c84830ece221c35586e3144e41cc64582e907cb254c7d3438b99721b641c587bf229a1d041c88e0287170f941c591690db21bd409784d1002e133c3ad91e507220e6c1ce86970bf60c7c20389b70e3e246427b8649156219dc051831b25ee0b9447089e2880f0c7c1ce83910f2613ec00b85510e2615c42be84f5206e2b6c15085c10d1e256c20989d513be43142eb438ba2d21b64097897f10ea1e4c2fd84190aa21c4c2bb85710afa40dc7ef838b159e2a0c57e8a6115722bc44a1846b080a101c0f58357021228fc11d89df08130ccc6a4438b95b640dc377841b081229345448abd154a2afc23b87290a021b4c3138667071624143ba440989f617042eb899921e616a48708715155224ac20481eb0cce189c4b381f72195175e8a0866714e624d40f58a5311fe175a20dc6ef1586295c56b8a9512722abc57383570e521b4c2ee81090b5245e220cc8750f26106c097897f0db213ec65985c1122e495439189b708321ffc7e18fdb12b64384862886506662bf24adcac314da0ccc4e448659de643842d48333155d1ffe8b486d9136e42ec6598ff30ffe180c31286490cee21944ad896f1446199c887847108120ccc4dd447188e229b2511ca83081229824b7ca770812295a4adca730812294a432c98112be256c4ba896f12e1106636c89b7122e42ec097897f196617ec20d9169083221942ab8ff8936f19545c04419825e456c20c8fde922f1b6409788750bf61d1c51183910e3e195437a89eb083645a43354875825e01b44bf917a8cd700ac00b8255184e0bfc20c8f9c8837106c33586fba19a13cc840466b825e0c7c34b8a23083619ac39180ad12fe45a436c84fb0f261d1c37d871f1966189432485c110ea3e3448b8ac3149a2afc4b7c4772969245e7ff88bb8b963fca43accb3159e2a8455c85531fe51bee09786d90bf60c7c34b8a230e8e02b44bf916909f613cc2b8857d206e2b6c2e086fb1ce2400445d887515e2189c57148bb958629dc49c81eb1f2521d680587150cce401238acd69157d1bee3c98a230e4645a436c86f5214226044ad897512de25c423b94b68cd71a7c3a385772175106e055841b09f6009438a87172749106e097897f07cb38fc036412f87ca1cac097914d14460e442798e9e825f106c03683e50e561bdc4f584fb09a20094014847909062db411c866b2132446c9938b25225e221c0eb80ad040a081c0ff86ad0986276c0b7812f0c6e25ac3da89788cd713ec26784cd06ba0e7c1c8839d0d2e32b418f80a303fe130c2e18f1b25260c4c279866a88370f9439586f713d6134426787c10f7e1d5c3a887591e0e2da48f386970df613cc85d88750832196448b88bb19be455420d8a6491770e7c00b8029245a040410088ba922f1a5c18f84d1099a393432b8e2525ee0b8a43ac75707ca1bdc3ac8ea516d11bee00b8025003e00a42668c470df6020c76246fb802e00a400f8025099a311c18f839105421f4475384190cb2246420989bb137e10144db43e5802e45fc3a287511e0e1bec37a87c522d2288c4f583910d2e0c7c56e871f09ea15dc2b8857d220e48b45218919082627244dd89c5137e26dc4e18917218a101443a83e495bb45fc3a286fb14461a5c18f86f513d645a47838759207a1d5c01584f309ee1954324864f1c9a19dc32e8ab101460b8c18d82c295630e441cf81530ffe3ac237dd17f0eb240f43ab84fb099e267437d84f309ee32cc85d85c115ba2da41d5915716662ac475a4adda176005c1cf916322ae081456e945319be42f237dd17f133a3c1c3ac90370df62da41c891891d8b1f4474046fba06e267427d86fb07560e6491791890fa23b14558c99903fe42e40528ab0a313020c1a882a0a2ff01b44d6806d22f738fc65cd0e309e62fd22fdc4d10c9e17ea174ccb900560ba48ad516986ba1cbc5114953843a32e443382fe929725d44a5832912a5458e1c88697063e1302792c4cb0e8e3c9256ec4fb00522b740b9816f0e5e) (q (ReplayFast.packedGroup 6 0x11cc42a41318e120abc31689dd127a2bba069c01f00a602dc2bc89410ad62adc56588eb11da47b40698a3d10d241c44be80c703ce1082069c8d1003e1bf402980b70ad62adc2bc8941021215444048af915960d8c365815912fa08140b789dd0c72088406980c7144204c413e86908443007c32f84f306f905be00f8acb0dfa202402980b70af225042b58ab7021205644be82050aa201b43e3848315f224f40418351079a2bbc31684c1080623dc10e84f3053905661e181e7115d02de00f86fd10122be402980c9147a1b2c1db80b70a4e44a4063865b15be103c31988e513c2485c2018373043a089411389dd229e280a05bc01f00a62b2c37e8809019228f426784cd016e2adc2a38cc90b4e25042b2882b14f902de02986fd09f6007c2d08acb1012032451e83b70d962be426685590e0a23b445685d10b4e16ac4d4815913ba020c1a883cd147602dc6f78a1d064a280a0acc01f00a6032451e83b70dfa2024365870511d6234457c86391fee13dc51d8a1d06521a42067c4cf099a16fc2a340c989f621a42d086ea80ef28a448880cf12ad014e02980c9003e13cc03b84fb0b3a3fca09cc94b2205034e227819c810b167489340538192189404286f7003e00ac00b80290f8621bc0ac831f06a20d241a784070d2e277415e8a1d14060884069816f07161f4c02981010872434c1538a5c80a74d7409c80528717007c04286f7019218943e1886f02b20c7c34b80d302de12d44f3416f896a0d3c501840706a227741108349143a2a7427d894107160efc6638827242e518c51e86df0896132c2d18cbb12f9034e069843482b31f0c4378a9d090613ec26884cf005208cc74988e9040a07fc8f1838b159625044be816f13521584066906f208e1c3c0ac907e886b120c1e887c309890df654581551609041ea3e90008193032400f84fb0b3a400a069c20509f600a40ff816f2556005c10380fb0f861c1c06984348193021400f84070192398c74940c9803e13ec203837d0cbe196c102802903fe05bc00b820701f616740eb8491101201b425c84bd277218dc92b8911020e032221ac4fb005205bc2ce8a9d12fa29744d48aed1479101e1a7865e86fb0214241801f06fa020c1e6829d0cbe0b84260437d810a08cc241801f09f6196c32f859d200233ac27d84d1002e00a426687d10c3e0e54260837d086e04042bd8af4819325e448889630192255a174c39724fd0a36731812f8c9e196a042c01f09f6167454887c70dea04bc04282e9080e1c4c27a870d2222398c2fd846906b610d41464469803e398c54884b70dea13ec015801708d2441c14e839d04ae132c21b873688d30e2c00f84fb0056005c12a84691f4e0bfc227843718ae1cdc5148e9b099511a6015801704aa106c5198e1f15cd106e71989cc880f021400f8a910f8e13ec2ce812f05d20f440158017004a32cc2ab840721821c7c9d290371cc61b6c0418255225a2b5c4e68ad30c5e4002203c01f025e0ba41c583d10dea2a4401580170c9e19543858a250716101c00f84fb0056005c12a90dd05fe315c21b8a290e6e3a5c26544078056005c843844b089e0bfc86e438b802e00a490a42e98dea2a4427d801700521334040857d029a07f427c839f0e16132c39b843508720402042c01f09f616740978a910f8e133c2668085010215f46648cc1118213e42e089991a86193c1a786612015021600f84fb0b3a04bc54887c7010a06741e8802b002e00a491680ff0dbe12ec82985fb1aa213041a890ee810b007c27d859d025e2a443e383d10056005c01480fb0e0e021424084c106a20d3c32f860104ae0bfc7d440858052005c07d84fb0b3a04bc174808512c50ba627d859d1c7104be54884fb002e00a410384b9040a07fc07d816f0c6e42f4042c947122225ac4c0808512f9007e0158017005204bc1c5801f09e6101c20d835b0dca1d044ce90d1078a1134433847904a60d3c17484691a86130410280fa88d313ec26784cd074612040298c250afd0ba61c5841b0dca0d6c3a0899d10ce04bc174801f09e6101c00b802b08f2094c1a7844d078a434481b85550f2621a42b5851f238a1db43918d5708d613046738a0108d2252c4ba8971296a2602235c4fb0b8211aa23cc41b07161b941ad8741133a11341e282e9003e13cc09784070aaa13d427d85d306a215ac42e85c1098211ae0ff89992011106e1c5801f09ea0ba4279812f08d6106c296899d08f24262296c6e3080e00ac00b87c106a20f3414e885d23121a3c12b83a908a23c94296834a8837007c1c5846b0dc613cc09784070aaa00ac00b82551f4e0bfc20d87410bae2672235c38b05d2007c279812f080e155427a802b002e11ac2e982551f4e0bfc2ebc451069e309a2e9c7c109e613ec2688017099e13341a883cd053a24bc42e82a10d1e0ea48f28d43098215fc0ff8c248aab1344266862916061ab223cc391073a1a5c18f82a088ef13cc800446b87160ba44ce801f09e6106c3a087532001106e00f84f3025e3b2a20ccabd14e22a340f5904e87cb247c48d82271265007e00f812f0dc60e2c7fc8077899e13342aa8c09124e2b1c2a98cc91565007e1c5812f09f6133c2668077133a1d041cf83912526007c27b83e520ba047c0a980a303f6170c2668e351ca239b473e80351b750f960978eba803f133c266839f2526) (ReplayFast.packedGroup 6 0x14c11180170f9e118c27d859d0caa09d4036865b099a44dc88f8f1d006a36ca012c34724e1005e036801f00a6088c26884cf099a00ac03b870b0e2600a43e591e7004a3324064808508e20ee405b8017155e2adc55489911491005e05b801f00a6088c01580770e162a1400b806d0cb600a40128081012a132c39184cd0e26133c66480c9010a11c426887cb23ce18943c980cf0d22233446b88b320c6034c2a985110e762b2a069ca9d19da291a067ca950aa62b0a05bc053099a00ac00f822300ee1c4c26780251992032404284710052256c19980b70aa62aba012c053003e088c3e58029005601dc389870b00da196c5428017099e133427b8085012a132c012877d0a8e155a04ac69712323a8a042c02b003e014c11180770e2601b432d84fb1d760214012c4d1003e014c111802b00ee1c2c26787cb23ce1c4c036865b150a13ec01285250a56253470480951fbd00a600f89dd00da27343668029130a014c4df802b044601dc389870b0cb61e4c27d84d1099e1f2c32491e7019e27444dd89c50de217741ab872708163f7c17c88fb10a214044e1852528da14aa014c02b003e014c11180770e261c2c036865b150a13ec26884cf004a13340cf80290f96479c069854701d604244ee89bb228a270c2058ec90a4a14ac7048fde81d703ac06980290056007c029822300ee1c4c036865b14ca29b406485ab1246156c895410981d6034c00f805300da196c084895b0b56402a084c3b901d6042c06984d1003e014c111802b00ee1c2c26787cb23ce192454287930d2e132c391810906ae04e4205813109421b348ea413188de01b400f805304461e4c55e813115a504e6237801f00a6088c3c98aef159604c60f18d48821311bc085806d003e196c02982230f26293452981e30b563b1c6a440eb8056007c029822300ee1c4c26784cd01a6151c268870b0f96479c0368aaf14d22adc4e28aa914920ccc23783b910d9034e029801f04461f2c0cf802b00ee1c4c3858a8509f6133c26685c30efa4a4c1cf84ca8053034c287819f0056007c029822300ee1c4c385806d0cb62a143c984fb09a2133c01484cd0f96167432491e702ea3b0c76090a709961df42a39133155e29a44e28aab0356068c0d8840881a7143c0cf85310056007c029822300ee1c4c036865b09f613342ce85c3224e447c2999132819300ac00f8053044601dc389870b09f6133c292852b01d61682015c02b003e014c1118a8500da134426687cf0f961c3406980c90c3e186c1ce877b0995034e00f8053044600ac27d86990b3a01b432d91368193106c70f8ae70c6a2742015c06d003e196c029822309f613440158017099e00949d28077015643043e5825501921b748f385250a5616840c9866a819301dc860802509f64e9404080a900da007c32d8017005203fca3f801f09f616740368053083224ca036c06d0c9e01da05bca950666299204ac053003e0f02036c01f00a6088c0368dc30f9d01b60368077803e014c3e7822280db02542be801f00a6088c38685fb00da13ec2ce84d1002e133c01484d90cbe1f2c3288e630492479c07f8077213e06740fb817480ef00a400b80ff00a613ec0b990bd0c6e01dc4af8f52812b01b400f8053044613ec00b84cf004a00a426693a50b3a1f3c05480a1010202ac04186db0bf61c7c14690c109a60e5c1ca839301fe4a4c189819d1c72155c09c406d899e1b9c036852b0a4a13448db801f00a6088c27d8025099a13644a68a850f9e1f2c73191c3274a1c7c8f380a1012a0e441ca84cb24321dec05b89ef146e2bac3178aee816f13347e18f391faa3a447f0406d803e014c34c822280a701b44378053003e02dc3e384830192034c43481310cb6042427980170056095c2aa837d01060d4414e413180a6034c43482050192007c036886f016e1f1c24184d1099a1b9c098834f02b213cc227834b098217fc1ca85b124320e1a0acc053019213440ac41318dce134401580170cbe0a148db8653049d034e02980c90af2007c26880170052034c373834501f2276c09884bb02b313cc8db413189a211241bd828481a7007c32d80b7019213cc2aa90108193007c02980d30dce032427d85a10cb6400a064c01f00a6034c373865b019201b443780b70f8e120c015810902620d441a4935b057a3f7c9c584148263005c015810904ae081409884b308720b047d48ff911c20bfc4ff89f301060a642b28ef907c904c600b802b04ae13346a184c105d20f342a582ff20ba437a084c205002e0d3c227834b184d034e00f8053019201b443780b70f8e120c37b84fb09a2133c26691e70a4a14ac75485a103260814075916309961df42a3905d1fae3e2c7fa8f73082a068c1a7929f131902de036886f00a6007c27d802b099e1bd436e83d10f8615dc81185250a5616840c98189040a458c26084cb06920d3c39b82bd238d01b6029801f09f600ac00b8acb00da2c0436e83d115f21a7c2bb890b08c61f0c38f80c915de27746598b090b8219dc3278a3d04aa2f8c3338adf044a439a036c6fd0dda014c00f84fb09a2133c01484cd15f2202403687c70dee120c05b85510ad615e455b89410786042409888ef01a6168428f851d040a21a48f38a3d14ba0d540b789dd0c7208841a7844f22c613044fb8afb072a1df43bd8623252a2bbc04d825d143a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eda4b1cbb306662f92489d38b1226471a3d6c7ad12c638543db8dd692c71ec43d787a91ba9257e3dd87a31bd9102e3cb87af1bb10fde1fb8bf117f6102c5f9495b950e2b142b1892c897f35c425f8d7287034a941c08cf292af123c05b49539fa63f8c1648fc08c6729543198a58883b10746cf8db6883b254c20e84111b51254e6bf840b1b15252e1378947862619ea202cd811b4a10146df49438f9e1dec98e4941921e25dc2ae89648917123c245867a927b1b8c8fc4939a3a625ca212c42517ba2f2c5e649358dc636723e8d45d237e383c3d08dd28c6b18d43e84933985e30c43ce8c348c6b18d431c92128c6b310431a8c388c132c2c5d1856317550d4e9238609237233e43d48dea86030c0433d848306a524ae1638c2a924f011c4e7434585920d121fdc73507f5248e9c5891307f5247e1ca8613101106fe0df87870b8d1d263a48cce9237123c9f4474999ea1e6c67b4475859600ec106847507ba1d2248cc4df122f0cfc81c4911a2120eea216c42d06692046165881092170f7463a4815902e2054405916d240124164a283f912b123fe9f88f9e91f74a4c2e348f78db61c7a478c2cd05963eba477c07b05c500ae0158ee491db293c462c7610f1a38720c2c1851189168e20b85470b06168a475c75918190dd6170837491cf161c21048cd85da486a462c58725e507c62e681f09183182c40448b38f6a3052457c36106b60e7c1c8943a91531b9c9e4852a91470e6c8b144a9834e12a2448c8a90b0614aa19cc04f06711f7e3ef867a84474cec11148758842161498d85f10bf2308a08dc11b0a9921be2fa874185c21d04013945a90db06fc92d44b58aa612d219cd2c92641095e19c935e845308a412b486987260c4a42eca4f10b9219e2a38507077d219622d923a90bb4dbc2c986a90bfd00ae015827f1da9215605e80bb0b2521460408b7e906b022405d802c9057187c40448278b12431a40ec62f283d202633c833f0625088620382210ed11ffe40f8c2884af1a1c12b47d58d0e327a070c2130082021c518923504aa10e407080e50af11f465e08bbd0c662f0a3bac3130cf11db61c8839d05424dca3b0c3a124320cfa3a3cf351e6e0b2479c42db85b64ba23a0c37b031a424a39dc19f03421d547bd47379d9e32fc7ae4729822a2dfa393c96915920fcc83247238b0618fa38acf4b035e3d72387cd890e171f8c94747098f064432382c81d1f7d1bce28e8661090a1d7418d8f15072a2162378d1710cae1fcc302885309b91bbe17682f725ae3eda375c01318791b7e13a81d08dbb141c2a346d385b23652366c3ff04f24e52356c3dd13d11a8e91f825d033e14c4a4791988d27161c03b41bb942a06140dd45d78a3e51dc2eb4691a6922d9c7f1468f891e23d2335c585077d112e0c88c0483a7112c0e94651a4f64a122b6c7e325890ce63fb82ef067106ee2b681bb281204549c585c68c530c2c16146278fc62d6a259c495059212ca30dcef714a118068cd81a11be517ee9a187ea8bbb154c3514037806e4f421a5c04f0695175e999908320be4c1a2e9c0330b63068414082b88af345449e2456ba4e61f8a05fc0bf1c8d0c861908d668aaf0d243e6455585c228122a9c58b077d11e61708d2a81af001406b42ff82463d62111c2ff0842419c1118c8f08f1152e5bd8c8f00ed14b67b687551ea514a67be87551ec5147616c8c2c8a23503c797450189963f4c24c8fc289ff0bc47158835259513ee3ae8e1889a720bc36b44d1878612d2267c04f22c9133624a909080070d9c00144cb892a525a25dc30d057912de1948d14896b419c8c783be896705ec54f44a185a6197a23cc7630cb511c69108ad925090e1e027838688df0b7c3a6865e848f101c2c94017802e091a235c01717cd11a600b85288897005c97c411b802e046a224c0171145099600b82648873005c3494421802e3c1220dc0172861106600b8e94882b005c99e40df802e037a207c01718f9102600b91c0880f005ca0243ff802e4f9a1f2c017295d0f0e00b87d48783005c8c343bf802e13fa1dcc01722b908c600b8230805b005c01643b787b20f747548f6687170b846c1438785ee4b721bec2c911890dce36b86f324ee3d9a1b1d2d71f050d5e16592e68447005c782822317ae1974353860b0bca1a84171434b9bfe4c821a2c2ef02c50aae905859e82c70f740d793570fe2202c417816300160aaa192cdf105810ac673282b086071cd41ff42ff8606419c305822285f305f4517422f859608ba157c4830f824fa2146c77f1c390a169cd8c8c84bb160497d4257892e0cf2111c017010e308499442218d52164a0d8c745263906ae178827d058e239a0b9c675188905be0c083ba82b3100c11e8aad07fd04e622b90f08263099c32392188217042c6278c69065231ea085c10b189a0cac62a410b864e0ccc63540d9a87a078c0ef81db1631035604485912705000e06c800301a904260c485870176506c2d040eb859e0942069c017230e4422067c01727ce4422064c017091a4eea05bc017254e13fa04ac1cf19190216793827f1e1101de00b88f080db0b54168805380ca00aea58809e805316f49534025857a475c9a6401f820215e407c4017802e020c00b801f00a6088c49e87cf0caa009433c8029003e014c11180170f9e118c27d859d00da196c89e4029803e) (ReplayFast.packedGroup 6 0x4baa01cc0391e7a3cdc7968ecd0d06049c018828300021f94439851309aa3d142f385e91e66307455087471e6a0bc4025403980723b7c7ac8aab1f8d00e62ec842b00723b3a215c5d90d060bcc3328aab1dce2b8c7718a811dd617243b9842a950338d471b8757104a2164a288a8109fa2a42571c68305e619942078317142e0ffa452c5c9114917665718f52807300e42ec4ae39db2011c96280310a261f943f1887322da3f3c26a80910bd20bb417b8ae31f3524363f182f712192bae17b82cb27f52b9e34092ce95c74b5c7d74adf81523b9a56ece17158a27c254acecf1da202cc76d8aa1152a3b5c1ee93c10dad190613f85e90c8248a426a4adb9c7a170256ccddf26a63d0255bc681070d21e62f488788cdf3ee43378fc09517160491e85c1037a43ec9498a8b036e4e52528c5f508f10b466d68e6e83130b7410882d1081e0624528432186422ada21fc43f13a2093a1b1c2ed05ee0d8a56bcf83081e3e3a4fbc75913ed2b4e2878d0d1eca144c7fe422f8bd208ba393c0890e4d2b3e7cf8fc51fd62ae47d94a899f3e3cec7d98a891ee11a6e5658f3a845f0d5c34d822e95973f547cf83571f652ae613f8ab8958f17f49ac931095873cbc17b8f6a957f0724184915e8a53403499085288fcf00c43f38000956f2adc68b4abd88a20b9a552c58d077d21665528ee28a3b084416b851d0cc21d7442c4ab9841a0b1ca254ab7a73234d2555c28315552ace26f85c09563422c1df4aaf87ce08224ffc08b13fd288e511934a955700c44714aa99fb20b347d14aa59d9e3b6c7688a951d392a866c992d700ee121499742b18dae3eda003c3dd034225443f893790012001c1584a9f8fe2202c417815ba63e056a54ec75709412a56768817d1d9d2a461df85830a561a9c3739328951b1dfc33b4475850211d2064c6f7019103d607a85268bef3de47af83f5808220d2192c21105ae364c03b846b064a0fd499743f187e22a9c4b485f6951706449544a898342213a001c17f00052a1e37191d0950b0e9c8354a83895249a253ecf451a0a3d8253bc6a723d5060e0c1925294e70bdc965421984320af2538c2d3057d29b639a83be94d31634a394a658aee1c34a3a4a3b94763d924ecc2f3009e2762530c2ef05e63efa0b0c17702c129769aa8cff01f50e3e0308863071d2296452935694af26341df4a53a0823fe2526d3e90fa129266ac87b90f560c7469b8b6d1ab5291e3b58d5a948743043e744058f961f3c95590c1080928fe26f867686d30da48a44a3d8eae276c4144a3ba8223dfa51bca27288920de2d08b190eb605fc7e144a5806a12920e9c18b0b0e074a393c0bb246a1c9a0c4c1890ea9074e3aa93ad106e409a0c4c587011201040c493ad03a528ce2e5903e946305ec2e58815206128be1d3854900c128a61cf839d00c61022513c7cf09061f1a512c45302d9288e1ca831a817f4eb405f402ba96200aa50ec7cf02e61f322fdc1231115012e14185fb0095280e4318a0302010d663ad8358940b4f949a947ef8fde4b122b3c12b0b96159a501d1cb01f1280633c848b23e90ade15b867893ff0adca1483be93f7148c20a49f7889e1f3a03dc07b00ed1e7e3cf8cd517ea341a215c7931c2622c480f842a88831b94220442b8e361eb2205c40b0856375a4f9c1a70d164dfc0f8447f84d611fc83b49f18f121cc41df49ef898e14046e949eb9f6638ac7cf49e79c2622c46e949e38f12407c6fc49dfa62627c415f499996e22296452937c8fbb2d544cc45af9c2632042d78dfc844308841df47a19ab21e8469b47d1a8ba1f443ee87b90f4e38ba3eec7dd0fa125f636c897c93bb063c10393da88831cbc22087688e8305043a049db8b0a160c31f865a93ab0b5c32f49d1a0b63c520b8cabb02e10f961fd83e5238d1c6e3c7878907261a9438d49cd862237ea482c08b120927263418f6e8e4f50cc393493185ae24c2042d4b10109204e1638812933b468c4ce495f8f5e257a205c7b1081524f637b893c8cff0f348c44427a89219fa0d9c427036527162c49392938717b48d340cf9096033a390c3c50e41265e2f89096918f147c93746d58bda231a315c62b0da91b1e02086c6919748446e248138d06232a33fc67f1b7111aea20846a85a30b4440949438bea1f6214ac6a9252509469ae90cd052a0942190d0490642333a0a7c14f0a19183e37590928a873f547e282c91f6513b628586c084b31d8405b8e1c80bf183c33b872b067e419c2fa949f00be13b4516877f04b2195c9ae86d9196e265c360405f8c1e0cfc33b90670bea49d4a4f93e9112a1f048ac8943052a09642a1805e937f08142d0494d8b3a253488a49bb8116021c7e082ef1e9126b67b9817d1eb126a67bf817d1ec9252e78f894a933b14dc8d7825093332d449d08d3e826704cc4bb49759c1e25d470849919ba635341968cf0931b16246a74375879a0dd24b3c7af12cd00e601a80391d9d261695287990f56343a4c0c53708bd22ce4c088b318821ee460948b38f7622ca4c0cc31185e1edc608497d8a6e489c128479b9c2638443cd8dd292f30a0c493490f92ee25842b1890e8027004c81949758f2a384a4b8cbdf17b61e7c5e9496f8dd605b2202c4051b5636342088de492d72c549438c1492cf1ed43dd8de892cb122c817496392c6304c5e0832717d1258e4b1832b0652)) (q (ReplayFast.packedGroup 6 0x51ec9b390eb1fd21f8c0cf81a122da21ec1a68f7722e24ecc26e87551f7219b40a68a9d05a61c045ca44ad8256103c256803326ce43ac3f287e3034220bc97a8f7127d62b2a2a5ced51dba152c6c78ee28a97103c76b93b30fe220bc1ab8b671db5142654e8ed686c73d141b185088a5b24dc4f88b948a133fe428481bb1dce04ac019947b201506ee0dd8f9e8a1314241b1c4e91ff23b9c7d4803302564d9c87587e510e61ceca3f836309a914267fc8c0f0b0212b42848d891fd914263f1929d1dcd12b66078ed529063e7a138c039015613dc1388f371e6613ac7a1827f0d063cf479d88131e6a17a4502840f1e8109c61388ff71f8e3e84341827f1ff212b4269c4eb1fc912b602784ad058a0b341dbcef71fad09c613884d309d609c41db86831f3e2b3c13f808319e2103c2e58fe889a713ac7f543b789d63f121b1c5131ec109c61498fa71f9a462c12987f1201220bc2c0827085633a447e742939b1e3a440258fcb081e3eba138c0771c563eea0ddcd8f1f49059e2898f5c812706844d181670125058654f809280df4bac095806e8097377c90193b2807300e427481611fe63e3479f80391fce012c80180ad1f9202a477092eb15d21fc43f982531f4620bc5158fff0bea01041fe8f75006a2d6c471811f04ea09c49ce82b11fb1012e0b08ff31f1a3cfc7ad81bb1dc2012c0568fc884a3522426a41bb82c202a47c641618072058479884f71f2602bc2748f8909ee3b4c0dd83630bea142414982dd0eae094437841bb89d23e247c08e5d1cbe152c7c193b30fe220bc1ab81b996ce3e1a0c4c2f305ee3eba0c2c59f1db1058601c8665030a063c0b08e511e7a394c0c48f411e8a30647a487730b9202b479b86851c262b044f841899ca639440c786650b0202b42078f37062e3cd41788f4518323d241df8685142d058601c8185031e031c05481b9015a06ec26983b705e605840c484e90cca3fa47378e6d18323fc434287730b9252aa0b0d2eb0fee23240c78e731cee3fd40b08c19008217d401a8ffd11c61a145398275273a3ed20c4d2eb0fe6214ca068a2b031e094c73e8e7f031230642fa803516b6403c471811f0ab6157434282750c1e4d7470743b7876e3f2a269c0ad018e402c1db84e91fda094c7fc43b79f8e0edc2748fc4876f32fc19c88850a5a1fe49d541bb807206140c786650b024e34936851b037620a427482b325260e8c0de831924790ace56d85c2837700e40c2818f24da02a40dc80ad1f9e0acc7f681bb09a50ace274803883774bac3f9885314560bcc2c08665281a14c45ad840f0b8617042ad855d062e38f43df8d6e83733b7c0568ed9076e0ff4768840f1dae0acc8c587f11dce20bc50a86d71db5061605481851e7a3cb476681b91e824bf40dd41b9837206ee2748f3a8373160409380310cca013496287e50fc601c443d940d0a62170ca0985c103ee3cbc954926d0a1e38f48b98a5b1e71061605681b9037617642b680ad037206ec2ec8fc725d61fcc4298f590062238c13a816105e63fd473b8e73283e18147fc85f5183a195c7eb87072822446437581851ee51766274859f25d6012c3f98f5710a61cda2cfcfc51ea64bf47e541bb815a06ec7e384d30adb13a47f244d3a5d61fcc42987f1105e1604a068ff90a62285403b94131fae3ed436b8f7283771604056859f142a01dc27481bb0ada4bac02587f11eaa3d442698f4a8b3f02b4274856d00963d822b6c0471f8a3d4c97a856c83733b7c76c81b9076f3b8c12982b389d23b72129d2c9231506e676c85811dce285403b84e91dae06ec54a8edd099e3b520c4cfcb15d23e920b0cfc715d23e8201cc0391f1a00e40548f3f20023b8405687ef1f9100e601c8f911e6206e476981610fde3e120b0cf311f223e2c0dc8ed3008e397472f80351f2617647a688a51f0201041b182dd0312024477b8f830fe21fcc7c38109101620bc4398a2b076e3d9c03582b304ea002c10582530bce17e42f884d52576143c0b0859e914b011c8c982810fc60ae48b6819f01221d5417b8a8315ad17660238513258a1f943f1887322da135404885e906c63e020dccf311f2202ac7c28e9109d63e2201cc039015a17647a18fcd1d0602a4772804725d62ba43f887f31f4e20bc5158041006a238c0348275023e13e40dc8f79202206b4138939d1fba1b5c7dd45d9815a063c33280a90bb2266434188a51ca23cf47298ecd05063d145408a3d1e921bfc5558f410b921dcc56e91af2366286c38d87489503063c7668f45006a0a0c3418665053a3ccc55c8f35081e01dc7a0858515023d242e48cf095031d5c7778a370a1e1bf432048a581521fbc1798683031e3b7c71b8e3515be2a0476a81b91da228f477586ff114a2aac7714a8185e61a0c13f8ab9007617a476b840f00ee3b8c2c38ed126ae06bc3f893cb10e60b3426a8c031db5266605680a90bb2063c34b8fc71e6e39a476c8fcf150206e47b68a3d1fa61a0437f899915574e342368a9195e60ffa540ced9006a011c063809f1f360ae403585e9033e1f942968873035e13549e18fca93333f2c2e489988bb317645408ecd295a3cea540ce911dba1fbe141803511c5176679b8fc51db2377ca0188851f361fe48b893b305da3ebc96b8fce807302b4054803888570f74768403980723d0c7e68f5f1fee3b94025c0470fde) (q (ReplayFast.packedGroup 6 0x363c76e4707a4da25a43a747018e121d9a378cedd1ee24ea47ab46eb8aa61b1e2c38089187651da2f7c50f0d8d10fe6c992d7042210fc2f746d781164e0a36ac08d015d19062e585cf22690ace29882b283a7074c084407980f2411a307c58f0b2218fc32e45f78b1a45845374289811a0a22136c0411b264b5c108848513a20c6c78b826d106a24c22f7c2d71b264b5c1089361090a288a2ecc08b07862a9428845b581160b5ca1f9119129e0eda1f8c3f10bde2a9a07bc0f71401167e01d86408adb1bd4532456783ae27ba158d437056114b61a4847e848b46a4122451185ae2b52268c31f0edd12b60448904842b08549ac4489874628b2234c58f1a950fb680e8089219e05e47bb8087034e3cba1dbc6d50cb9038635780e086fb022c26840bf830202fa1b1c4070ec90d5e2a88b7f022a03fa1a6c2ed124d0cee80f87890e621672167cb7b05a62b1a158c08b16f60f0c4a7853c854714f432e42938aa2091439480fa85131544001427180ca02ba122c53708da03f20f7c2d30c35056e24a82cd066903ae14180b30fcd01be01a90ea8073172c0f740038072000c79f8ff302b603ac377806f048a09c2037c00320023cfc0ad80eb1fe600e41448fc91d223f9c275806f1dc10a263778ff301563b84122c047120e26820adc0031e7e3fcc01c8fa302b63f2480182451ffe36143f9885315d2505c77084eb1fcd091679f8fc91f4609148008ae904e313dc770424585e63e8c13f8e910d063f9c8e78f7503424edc9e587f7058a2aa441f833b093a3c84803415b80063e8c7f98f3f0072056c7ff84a502c302ac770415b9fe600ec0558ee1025643ac0d083c11ee903ae0019002800f363c7f340038072075c0018007015e03ac49f815b1e863cf407582dd26923d244ce85cf0d024fe20adc00703ae02bc075893f02b603ac16e80070cca30cc38081611ffa3fdc7fa86810b9a1dcc709416185ba05840238245094a26844868fb8848b2ffc55041619dc63b943328701133a2b9c775415b81d60b74003840f02b6058449f84f882b73b7c7da804705ee02443f887f3101620bc51593c71eb23bdc7eb81091ee606841ee817b02b505862c0840f05ba0584023812b006a268487587e3033e06848b685c3012215142a08245158505862078ed705ee058476794a9239e3b420b0ced71dee042476d8ed103420f740bd816081d703ac7a242538b9e2a3a075c00703ae02bc7fc80eb000e09c40ddc047037645b4345900a81d7094c2748271025603ac01a873b21d503ae003825304e2011c2c08665037645b49348091033e50e417682f7247a170c2a285411f7a160491782cf1b0e11a439984890ea60a249ca894d1aaa03aa138c0071dcd094e7fc800704a609c476e84a51fd109c66c7900a84a7001c60781bb25ea3fb20ddc7e313423b9a06bcff125da403a049c11b16fd00fe5088a130ab62472003c4f7015600fc0038f371e8a13ac7a18f3d0d06199479d860701263d0456c8533110623244e48f350116084416b811b05463802049c6070d06103c79a89c906fa230c79c80710ec64fac9368f2f0326268c79640078156001c7e384eb1fee3a447f2400789d6001a006c1a70699001e05581d70cca001c0068fc51fd63fa41798683034e172c6408d6d039a1a4c18b400d801a3a44049400d85263f32003c00d015600fc3328581081e0c5c0418075000e3f147f582f30d06285c1df4007881e0a4c97a8fcd035a3eec41c87fb231630743f88fdd105e0b24003908d23023de4342820b02122b4c2fb812501ad003627580ab001a4042049c253201100361588fec800700e40eb8271015e0d8c0498f3d1e663b340018f3b09d2024c1b18f3d1e663b34095803303ae3d0c140800d0bd2242479681bb153a2d9c79a8f39021211d479741bb9e823ccc7668f4305023cf43328f490d021bfc3b9852d237a46a4683400d9d9a0a04019840f1e6a00042f487e5103e21cc61484d50596143ca348f388007000c7a08533197e220443f88a10ace415c2878f2f07da144c796902b0eaa2a740cf85b51e91000e095804d0066103c79a9177041a1f94038882f001a000c5b38f3902121442001cf2d119e144c9f580031e71024e1b180931f4206ec1ab84e91fed0d5e76f803305020d5c6cb8ff486af011c2078fb505ee273a0ddcedf1f423f940dd8ff50d16069c3f8882f095a3ed44278357058a0eda256c68b0fea22840d38a9d1ffa1734a0c41bb881e3ed49d987f1105e0d5c5b38fd681270d8c0dd84e901250d360d08f768127024c095834d095a00cca3d90eb0ada067c0d087551eed15b6019812b28f64d9c8048f5d0fca144c43c44ad894a3e921a6c12b008e103c1a6803326ce43ac3f287e3033e0684439916d01220bdc5618fbb0eaa17a47a8851309a90d360238f99121a2682049c363037613a477281bb1daa024c77181a703ae12b42b68ecf0b3e2a741a6459f9dca3b8c3328eeb0d021bfc3b9852d198246a43c78e2e8adb17a401d899f0a263b4426a858710e201dc8b6936d1dad12b676a80931dc6069c08f81251d9e12b476b884f058a50842a5cef71db512b61698b7b17fe128403b89b10b0e4eba049c40f1dae13a417b8ee5069a3b3c049822f1da24fac76d434d9dae2d9c0848edb1da20b2c003c17b000d06ee2a584ad037600cc09581d70cca) (ReplayFast.packedGroup 6 0x69427580810106050c30486351c35069604682eb039a41840cb8551029a1b3a02bc0730cb6015c27b807880af01cc32d865f0aa201f402a808d05d607342939061032e435414881a50ca602bc125823709d6020402b8092834b197c16f81a480ab02343de80af00e6015432e85510f7a05341a08879011a0bac0e6807d0a4e41840cb834f068619ec50380d90c1101563de807900a91b3e0068608899717d432c934f04790d0602a887900fa01cc175808d0cbe196c2fa934f0f7a02bc2508913068101e62a8814d05d601f4830819700f10d061759061032e0d3c1fb84cb1fb501e604682eb039a1544293864f0c1206840d390a280ab21e404682eb039a01f42a8852720c2065c039805506821b3c1df8961128a068403c46cf8e8a4dbc2c9850709d64fbc50388508683023417581cd20c2065c2a8814d001a18245858ba321c61584394405590f21e4c04682eb039a01f42a8852720c2065c039865f0cb60694329824b13aa17c411b805700aa02ba02bc2eb0aa2149c8308197068101561df84eb1c3a1d843bd85930a1600b402a80570ee9069632d84d909424d3c42e8913077e25644bd8961128a255436781a1034a104439e4879811a01cc67e80af0f7b01f4003465385d601f42a8852720c2065c42e83bf068352244b041439c3a1d849f4407d8aa201f40a6807305d602340a1858107fe02bc5b3819507da4aa438385c3241a237434f880512823f8c180c17b1efd050e03e808d015e154403982eb00fa1ef40ca83ed028613a4046814d127e010c43c874b0eba2204180865d215a08e41a0867a860301cc3a586590ca6191418090389103419c1df8a29284e526a43cc07d00e6050c49f804305d61ef40ca84e9011a196c8168835a0ce0efc5148c8e828701f404680af0aa201f40a184f890531364476865a828701cc2a882eb00fa1ef40ca83ed21aa05340a1874b0eba10a40088023106a08e433d83411052197241ac55100fa05348564829847241f433d867703da184c12785fe88530efca4d859525c9050e175807300fa1ef40ca85510cbe196c214801902861b9c8e881051b7910a6039865b05d601f43de865f0aa206541f683bf2936184c2148dbc8f7b02345b380ae8ea708e44a5407d80e60bac2a8808d015601f427b83ff122a051c0ca884524da0fb43838a1b0a02250453581e71241051e3b18ef7272a196c17088a880fb02ac03982eb0aa202340e6807d032a13ac1f684c70a02051c1df84f70bbb15442c185470b0a4354268865b0b2a2142268c4d11c390fb698d87570bb9051e4ae83ed132501f6039855109d613dc77b82e10ec6196c5278e1d0ec21e3403a808100fa177422789f7215a1b6c38f83bf0bfe0e5c0a345dd8b4222442d244d18f1a526c1d09218894b0a2477484a520190bae04483bf0b0e0f041758fff094a3b82265d3811dc10bae04483bf0b0e0f04003c4eb000d094e144900483a70a248068d8f1fdd06ee08f81eb0e5101ce03982da824b0a24a548f7c822f131c1748c490efe171c2e28507022619da039c1bb011a094c0dd831f011a02bc0e987bd024a06ec18f8551011a00f43a98073098e1dfc04083c1033231242e285c7022a2972039c75303a61ef409281bb063e15442ee84cb00e6045c17588351a7220a4829803d017613dc8d4846d01fd01ce2a885dd078206640ea84d100e613dc12244d1863e134493240738aa201cc08a808112d520d60408b4d0aca34d22eec77f0f96177492a80812356410a3a9c1d30f7a04940dd831f0aa202342c087fb09ee01dc26882e7108a1d4c2658834908b131c624923e906b27b41ff4753978a48fc83d8753187d20a60cc81d5179d094e18f84eb015d074e0e9806504a5074e0e981bb063e1ef4175811720161ef4092808d20061fec0e685cb034e318a3fdc693021109ee6c78fd483a73b9c80184eb03a606ec3de8fdf0d261fec13d900a83a713ac3de81bb063e13441739003024a02340e9808d039a06ec3de8fdf092a0c7c2a887fb0342317404082e91642318c2a6855b18c109ee0d08a3080e7010403b8a5d00e609ea409c26f21b11ef61299003024a06ec0c9873709d61ef23fdd0ab1b1e42723dec5511ef63fb46c7919b20161fdc27b926d0556226c8088739203212742e7868714a61ef2003c0071ffd04462a3811127b51f9e7bb8d8f1ee11cee1b688450ef104de01e813720da4d546ce42ab8b020aaa394cb2b18f207945d34707a5522a1c9364147828e3812092d003024a094e0dd831f0da904967b084f70e0e40442758513024a3fb435192f52032225c129470783760c7c04680af201613ac6c78fec83773f3c0dd82db8512405a0ddc69720061f9c05581bb0b0248bc37582db09d2303c38381a11da2520c7b8470780de3b9a245c1930e0d0b6e80187e70e76400c0dd858100ee1a5c3f3922f0dd602ac2a884f905b6244c046811909163f7c7bd90191f7a173c485448ba00606ec2c080770d2e1f9c91786eb0156154427c82db1226023408c88dd1fbe3dec80c8fbd0932173c94c42db8b0248bc0c98c8924da146c3a793830c26008c33c85e5068e0b6c0aa41bb815606ea12ec00d0e5201be095806e8233097491f81190916072a3f3c7551ec252a47bd47678b9e1eb23aac737200506ee0dd8ee68e6f02242c383be8dd7022437547299dc6)))) (q (q (ReplayFast.packedGroup 6 0x54c03e410d81de00e4003855109f2043409bc5b9147d043603980070aa213e404682eb007201e486a80ef0b12160427e80af20ce015408686e10a4a2dfc6608e75026e19e424484e505da054c00d800f285a05dc80385cf1eea06846d88c810f6e320a09bc4fd034a138c020840913190436030855121aa197c26c84a1069e0d0c16f93d304361d9c33c8913033207547f18b7f09c610e41fb40ef80e6001c04680af0aa20bac01c807900aa0efc07786590dc204dc27485ed0c8a193c33c9055100a0434803412d8b8639d4496893b0ab224a2086c073077e02342a882eb007201e433c9055100a19dc4258783067e001c057906700aa1a4409680dd069204340a983c904b904b609685c2826f154403980070072023405783bf05d601e486a84f9026e0cbc26f8545069207f4149432f826e02342a8807305d600e403c8055000e02bc07784f904f61e0c42690d50dc219641df8019232204142ff87d306a20a4e402900684f72acc33b413780e6001c2a884f9011a0bac01c807921aa015405780ef0dc219641df801900ee419c5b3874b122604543c381372342137c2a2834903fa054c40283c91fc609760e5824f83423dfa0e5c98b131e10344c341378b860414096c1cb1cea0e7c95a8b7e822b19dc26f8d2281df0efc00880210cbe13641a186790bbe19142ff84f90dd21b9c26f80ff2096170a03ac125033100e600382eb04ba13a4003807300aa0bac2a8808d007202bc096811500ea03bc32e865b069e0d0c3a585990cf64e0c3c68cc1215903be08a855101de1d2c2cd859923224e0c0108011026e03fc85683c51e3e131209bc659198203a43c6867b0cee0d1c12781a481df154408a90d50cbe13641a18a4f0cf619e43c6861309be33046de852316fd01d608a906700ea197432d916f06861d2c3ae867b0cf21e34309839b0726330499491e1194101d608a90d5026e022c27e90211226168432c8075215a2014077823d1fc504de08a9067077e526c3098137264e069402088ae826f197c2d285231b7904b604682eb039a00340ea8199174e045e2e58ffe822b1d5c98d9349069e0d0c3e786790db6184c6de40759e3e131467183c5194100e604682eb039a001c03980af16ce33f40068039270619044cd403980e61544003808d015e33f486a82df0cbe19742378b6700aa0bac42e949b0b262154020837b09be141408080ff11be05dc2298cc10f1a1f447bf80392269001e27b8006807b26f453a832f13d9001e046855100e60bac003807900ea015401e90d5025a07540cc84eb0156020408b8501052625ac87d8115026d04b6039808d0aa20bac003807921aa01d4275827b024a38743b080ab010204b41ab87db20a2395c32f435781021e0c8338551129e0efc20d863f27a601f2096c5510b7e04b48548b7e84f701cc175805500ea001c046855100f213ac01e808301020a4c13d93d30cba196c3af84570e5909ee17090fe825b4fbc0e58029074e01dc41541258cba116c32d4111828623b4058c2e10cbd001e003807580e601541758551011a01d403c80ab07fe13dc86a891528de2114280892114d6159453c407589ee01cc02a808d05d607340558075032613ac3f381a101621774263850113260efa058c07305d6015403a8193011a073405584eb0fce00f42a887570cbe4c6c02b876101024aac05887c319d613041ab83950b2e50ac072c077101102c604087570cbe06840c98177015600f483387cf0fb643041df841b0b2e276c07f8d7d05c602c4161880f05da459c7f440758aa2015401e82eb00e602340e6807509d6044407281a1024a2e9c5d2855b01022c2a092c17b04f63f6a072c2eb024901d601e9067018e15443b18ef717fe13ac32d85a305c204940d085a10b4a13dc03a808109fa16142ee8761081226c44fd802d0f2610042ef80e508c244fc3048653025a079c642874318dd194e5948b2b0ab22cba304cba7175615645d2412589d61f9a02ac2eb00aa0a240928f6285634a4c5bf41a58dc21c0a03ec5b916fd0156175807d20c2065c0398551011a015403c81a509ee05341588609219a438c90681bb81b22c2c0dd8ba08c13197c32d86430cf20d0c05742b18aa20234039807d05d6065c830852700aa01e40d284f7029a02bc1588b7f0692191432e88db0686036433d85bf0c110d2633b86790b7216fc1a487db077d0ac603981a50cb617d432f808d00fa0bac0cb90610aa2015403c906705620b7c148891319624d3c2abc3f71fc508861be8312834b02342a8807305d6015403c807d0a4e43540d2814d16fe02bc27c84df09c219dc33c85bf06921f6c55841a5844201cc046855105d6015403c90d500fa41840cb81a50cba236c04188b30c6a44ea110c073011a1544175805500f2435403e9061032e197c32d81a5029a02bc2a8852716fe0d0c27c84df0cf106962a8852709d6020470e8b7f0b7204cc1df4079a4b21dfc33b807909ee19242ab80ae80f31dfc02b87590ea219dc92c906700f202bc27c83470686184c26f865d0bfe4bec0a59401131901e63bf84eb01564fbc08b86bb0f9a1c7c1cb920d11f5015e33b865b0f961f1c32283d111ed015603e85510a4e01cc175808d00aa015c0d284f7029a02bc03c865d11b60b7c85682208683091c1df41a580e6154403e808d05d60734830819721aa) (q (ReplayFast.packedGroup 6 0x143220cc677067e29121dec1fd05c21974003808d077e526c283850b09c600b420c82110ea60ef422e841d84022dfa1ded109130619ea09dc21d0cbe196c26c89d505c217d42fc85f10496092411b823f23460ef409d43f795760d740b6413b827613e21dec0890336244c31b897b12e625644bb895512721ea41de413b877e06a42c887350e62066c31b894b06a6155a099c5510a4e02b405483f7241230dc2fa89430cba196c16b87510bb604ec09983be8277419c204819b1246419c2a884090c6e164c09d850716fe51641038809143a193420e43f7815202b42a8852720ce13e4a4f83f70eb21294276c2d7287e4462252c7510e8a1d6405480ad0aa213142529383026702240cd863702651296833840903361292262c7510f7e1c7c33d826f10d112964919067081218dc2c9813b0a0e01845bf8809040e46d450e841d92c60dde1bb8fc28813154455d858f073e0f6c59943f7a93e1544293865f0cb6275402b82e10bf2092c124823727161dec0d48089033618dc4bd895912aa2584208851320d106a683383bf071e2024271802d081213b202fc1fd000e154404680ad015206a41fc805f00860fdc274841d0eba1d2c440808b05c619743228916883b197c32d82e3011620d21fbc55107f202a405684f921aa0fdc3ae846f011601dc20e84898c26526a237c2e30cba06942ff88090d7628ba1fbc55121aa02a427c83f9015a197c1fb82e3040201dca4d859725c9017e2a8800703fa0fe40548737015a0234498846f0402017c27485f50cb61d2c2cd8599094a4644008824316fe15341d183a70f1a251a02fc1fd000e11bc10080a90aa213e486a805f0e96166c48c8b7e80bf07f42a890d5000e02a427c846f040a017c39b83f9094e201c24444a78cbe196c1259067077e276ca4d84e3081111be02f81fd0e6e154400383f9126202a4056808d07ee1d2c3a9846f0bea1294008802304862014244c4891fc512968338551077e4cc4a4d85830b2a0e7c1ed8649166511be04681fd0e6e154400383f9126202b41fb874b0ea6017c05484f921aa527c2378fe3083a12264dd8a3b201d10768338551083a4c9a237c55121aa13e40c28805083b0f6c21443f78b42196c1fb85a480bf001c0fe80a9015a419c2a886c51fa6017c1028185266217d4008802308372014121d35d0485061683390d5083620144ed83be80bf001c0fe80ad0e6e02a42a883f912623f4c3629067011a10143a587530836017c0c2441ba0ce13e486a949f100a4c9a202c9db0b410fe6a2887630322168432d83f78b062b420d4c00703fa02a439b80ad20ce075c1448551011a0fb498d8757269201ec0c88205040207dc02b891305c61f3c3bd87810bea17e4124823f0e3e13e41c88395075e276c31f8313279e4e0c281803f03520bbc7d8840506560ca44de41a98f263f0c20281a9083a1a3423988d711aa418c45684a70baa299c2d5899287e743dc844930121e90dde84783dd21d90c0e18183be86af1dfc8f8881324b10d463548dc886930a0ca42432f854e0aae91f81f705550a9e3bf811484bb33c48d78e0e83fb07f4023825d054e0cbc1a48fa91fda52843f192f520050d268018035000e15440468e851fda528c97a8a8b0fc64a3c53e9011271a063c904851b127a49b2197c1fd054e097419743478ff60fcc363432f9fda402c65f9003110a1fe412742eb9fd23f547d983451ee10a9e00380ad1f9d09760fe84e9006a011c808812d1f9e0a0c03587e322da400c127900b0b0201dc9af8fbc849f2dc4a218f7b0d263ef210dc63712c507f677381d38152001a096c0ad000d03be0c6837680df0bbc01a89788073022430783be800f00e40038f8c80730a2400380391f29015608f850f0ac2256a01cc00700de154404687371ece00e4077805500f20ffc20784e9015e3e5c7c18f890e122d9c49f89231f0e3e041ee82cb149629544f487bb021b0d3c520405581de001c39b8f6709d20152077c0390e6e001c0378551011a3e44077807907fe103c86a8f97100a03740578f830dfe41541a780cf13fa28641538a5881df001c7c8873700de3b4c01a8f8f095203bca498f8481df001c0378ed30e6e3d9c01c8f8f0952015404681cd1f2200d472e8e5f16ce3e1c15c82811f021364550949f239a3e0c86b932681bb269c297406f89ee00e439b80070aa202347c8806f01560ffc03c8f8521aa3e5c039c6ff0d0e2bca037c0070e6e3d9c2758055800e3e3c19c8f8880733e4c003c2eb000e00e402a81a1051201bc774405585123df201cc00704a600e4055800700e6103c175858100aa51bc14480dd0b8a4aac04683171efa3f447df8fe1034229841ee8c6681bb001c0468073081e0154a37828905d631241fc808d062e3df47e88fbf1fc229846b24039800e129400384eb03a5001e01c80dd0b0201cc077865b0cba001c1758551011a01e4057807511b60d0c16f867b03aa16f42dc8a071166093c30440dd80e603bc32d865d0072001c02a82eb0aa202341df8021002201e405788db22de0d0c16f867b0cf21e1c3c1812d09d219244028f7f0342043406e87db133626942b7855f132904b62a883bf00f2004401084f921aa137c086c5c3025a483473a88df1b4e4d42077c0730072001c833855101de16042c4858b021a17cc322864f0a7a149433b839f0722) (ReplayFast.packedGroup 6 0x197c03d835905c601042f882370351091e80085e91f45088680a85e91f59045678f906702a2293c9e9823904de19dc2ef811483371b8c67f418585c60e0c045824700ed054602085f90e5a0dec124865f109a46ac99f8406816b419c33d826f0cee184c0d285ff0cbe1aac374830b016a1184171414f86a6401a08ac57914fe03f202fc1fd000e1544046805f015a02a408a811b0c92193c546865b219a1b641c8839510124dac1be411ba1aa13e43bf80570cee1d4426286130e3e0e441be411583fa001c02f80a9078202b41448551011a045408d814f040208140a885270336250c09286450cee01f403b83bf100a3f4c7d68fc108463baa0a8c20503ee080431280ad0b4e075c2a883ff081e0fe4963880512a6054432d859b12b6175445588d10d1224dc2b08a9282a317d464382e30fb9053e0468551000e07f402f8115023613a4056814f1e3e07fc10381510a4e2dfc0c286112856197432d845109860e0c92e418596fe14c4274867905da52447f341518e0e4b1a0a7c08d0aa2001c0fe805f022a046c27480a9078202b40a7865d0cb6061429381510c6e401c4a182d90ebe1f444028043056e28a4a2c88c1096905462a8800703fa017c046811502360614293814f01520f0405688b31fa608843c182b728b20544128864d1bee14444044251a2b2258a0a8c0a928b2250c0a88df712c508860468551000e07f402f8115023613a48869120830b0f042a883ff07f21c1c40292c71fc607ec4d48940829f02a405685510be617b432286770cf20cfc0a78527056e0f6ca2c8220829f191433b83ff07f2033c936880509963f8a08dc4e9015202b4833877f20f62a3402b894b0c161d442da807706fa010c4b6411583fa017c1e08185023609440fe811b0cb619742a881850a4e001c02f80a909f204541e0814f040e114403e8637121e4e0a15bc551041246845bf414f83fa046c32e8185000e017c054855109f20adc1e080ad20020b7c31b900705c21bfc7e4829d1066053a08dc551030a149c02f8007015213e408a82b702360804102807d05264e0a08dc551030a149c02f800703fa02a427c81150f06023405690670236081c03e8b7f27061b5c2a084df0cf2202452f839d138218fc419411b830a017c00381fd0152154427c81150f060adc08d884d0cb24c542938787015a419c8038805077e01f41c2898d28b246d41dec83319b9046e00381fd015202b432f92af030a001c0fe805f0152154427c82b70782400416f8637200e0b8437f811a85bf22cc803418580be001c0fe80a90aa213e408a8783015a419c04683ff081e0fe401081850cba196c171875d293e0b7c0fb859b258e271426f86c1073a202216fc551000e103c1ff81150f0e023415b80ad0e0e4b1c03081ff03f60c4c40282de830b154400381fd07f2017c20783ff015213e415b80ad030a08040fb8205258e20146438953272a19643ee418583fa017c1ff801100321544003840f015213e408a8787011a0adc056926d0e0e1d7432c92c7020a01842ff876d03fe07ec189818505bf00fc4dd8fd2822b154433b811509be149c5bf81fb0b8d0ade2a882a70efe149c06a42b58c92193c33b833f112a196a128c12503350396a4d80e482a3196c32e80a905be054210dc91b0411054616c90d906260e8c1c9815110c9074e2838b7e82e715443e6820712962dfc36e807681ab19dc3e684df040e2dfa049d06700ae19dc3ac8659034a052c3b69119098a252c3e6405f81aa017c2a8809302e613a400380a90a4e3f9c88693e907460e4c2a690cd02a22dfa06ac05f03fa05cc27480d50cb6179c7f38d9110e209420b9c09301aa017c0fe855121aa04b40e9829d200220cc7e4900702d71bfc0a7c6871a0d046e2a885271f465224770828119c1024e06a855100be149c0fe9067000e02b40548043029e13a47e4811b0eb21d442ed816b0cba0b8c7f3808b00ee44340b986790cae098c15a8df7012505ce157864d0c1605cc204819b043505ae0fe9067011a19642f686450cee0abc0b580770812066c95584cb1fb105ae2a8825f101251643ee411b89d202b42a8865f0cb6191432786790f9e12e410382e316fe022c15a811a829f035400381fd0152010c056855100be149c833808d053a400441984f9056e1d643a2875108de01dc0b5865d077a1efc38f867b0cee0e4415a861309be138c360850b029d0ef666e84df05f505ae03b808b0cb206942ff885d143e19dc0b58a071c0a138466e42b780be001c0fe80a9015a03542a884f910660a74293808d0cbe196c2f3813b05c601dc42e858f056e1b6c2ff871f0c260e5c33c854905da041402280910fe221cc128cfa30076094215bc55119ba1f3c43184df07ce081415b816c8277196c05484f9015a2f5425c87cf0db617fc48f871e81ab017c0fe80d509d224fc2fa865d05ae3f247f38fb7261e1fcc42994171ffd04ce50383e881ab017c046800703fa04cc0e985510276435480083bd015a0e0c29384f9145e035432e82d71012137c20e8383094a18dc31a892f236a2cca252c089080e47a44918b7f236a07ec4b740d5a0ce023442686b9080e03543959119033618dc4a5903b200d0ef60fe805f0aa2149c04680070266074c86a813b0e9a0b8432e81430296419c3af85f1015a1db4360803908320ef426f802109fa))) (q (ReplayFast.packedGroup 6 0x13f4045805f0aa2023432f865b0bea19141718677067e03940c6878d074e168435b91ab046e2cca030c1fd000e012400b84e909fa017c2a880610eae01ba02ac95b00aa2a5c2b2892480ab01542af893a816b0abc4a5406f81123f9c7ba83391ffd018632f865b0f9e26fc16f4017800e07f402480a9077e1544274806f015a02d4064819b0dba2dfc100805f080e21540fd949b0c8a197404681350c22018c00b80d502da018483385930d7e494c0c282d90c9a337410390070fa2123407685c91ffd03b61f982ef1ada0ccc6b340619fa601842e4910a81ab0f8c884867a819307f40038551077e012427486dd00de02d40cd8b7f040e017c09f81350402101c42a80ad20ce02340b987590ea21e0406a85930d7e494c30891950cf20324185804101da0b8c0ac8fd881ab07ec100906703960fdc8ca89c2816b07f42a883bf09d21b7483380070eae1654a4d8b7f0c16081c993839b27d21f448868eae80df15440fe83bf0092017c003865f0cb617d4056864529361f3c16f84b911dd0186880910b2602423a024c05f03fa419c0038551011a012405484f900de008400884fd04f61e0c3bf80b501aa01840c7801880c31b8c43694611b3a4bfc2e1806103f606f407783ac803313f413d8019015a146c0788ca106b61c8449e82090b7e0412078ca1509fa09ec425877f0046004404580ad040e07ec0788805258e3f8c26f823d0cf2202432c82e304c6095206ac0b50aa202a427c84fd04f61dfc3c180110042498c06a82010e4a03fa06ac4fd24c603ea05ac551015213f4056865f0cb602d437380d5031e07dc6ce85c281ab196c37380a909f209ec3bf926d27a636745be8150816b13f4008808b0042498c0c1818d04025274171406f8aa202a427c80ad20ce0efc1ff806f033602d41008137037e018492991b528a601040df80d480df253c2a880a909f20ffc1df865b00de080488280b580fa28fc5bf406f8aa2197c1ff865b05be0efc833806f27a602a405692af016a092407e8f1f189502d62a880a909f202b48338135027e081c05a8787070a03560308cdd24a6104c362406f8082514c4c6404980be001c2a88115029e03d406a806f00920634100949502c5012603780f501aa012404581fd0cba053c08a8007015a017c2a8808d01f646ac97f875305c2201411040fb8022008411b80fa807f0c4c01f83071f91058e0448011011600840fe865d058a154400380a909f22dfc07f84df047619e417d82ed214a43e488b8163226101be0fe8007015203d432e80ad01aa022c08a875905ea0124044814f200218cc1bb8ee100de3eda06ac1fd01ea19740a781150aa2001c05484f900be02341df80d52936137c0cd8b7f0402053c02f811503fa101c1df885501ea19742a8808d000e035405484f92936138c00b84df015a0a741de401780820b8400b94950201035620383bf0aa202a427c80ad0eb21d440d4846f19fe03540c0820103a60d0206ac7510eb2101c1df885520ce154406a87810f82092409a813f02724cac149834125561afc31442938b1e28bc0e542498aa22abc5bf41cb83f6494c35e83f683530efc8338041293e0b5c0d4835f046a465c9c840f5829e04540fe8551000e02a427c80ad00be023432c86e101ea072c04582930492069420c846e8527022c2a8818d04020814a4a87dd100a254a124c55102a208de10382928397196483383bf080e526c42a884d034a0634020837b0eda00e495f810081eb045437081fd0cb2053c2a88007015213e4056805f20ce023404987590f0208dc0458011109611bc3b68249126a01841899253007e0a5c0fb80f503960c1e1778fb683973f0c21981ca852f00443b6802125a624bc4d98fc88493045437081fd011a154400380ad0eb202a427c805f029e08dc045846f0be21d14833865900221db436084fd266e137c33c880904c609244e04251807a0ccc19689f8849306b47e482831dc108de2a880ad0152024c3e087810e8a1d64370865909f2419c1df823710ba069423781810cf20c1ca1f8a1f24a605a41044237877e1b8432c80a9015a419c2a880410be20e3c3b680390d82494c95f81d2829f04540fe8551000e02a427c80ad00be419c046818f0eae1d8c3ae874b029e197411b808b20421d4c171851b100a527c74686c0846f1d2c3ae8757015202b48338551077e10a42c18595293604fc51782970c260a843608cdd0d8a513c209414f8e961d743b18757015213e405690670cb2053c03b83bf24c611bc008851b0eda18fa0a7c5832936177c0d286c100821db208ac1fd0aa2001c05484f9015a017c046865f0cb6094416f81150302080410282930aa20efca4d885d26de137c02085f9046e0b5c5bf91ab035104562a8865f0cb6094416f814f040e04520a7c5510cbe196c12882df0526053a0c1c01100424abc4e08101049220ca0a7c55104a2196c1df82b720ce197c32d855104a20efc05484f905be526c30c85df09be060c0568b7f026a04fc0fd93b92656053c42e89110169053e1df949b0cb6177c30c865f20ce01042fc82d728a606a41d68785029d060e2a882e1149e4f4c42e85ff10aa2dfc355818285bf1f3c25c84bd040a081c9dc8ca101fa0efc15bc6e719fd094632d80a909f202b40c7924f0b42148c27e82512936129c3814251831e16842c284fd0cb6) (q (ReplayFast.packedGroup 6 0x103c50a80f7022a04ce7b88feb1f66150c7ea828305de15ac750411589e600d46c894a30e1e1f8c80a86df1d4103de2738035008e3f146c894a30fc63f4c36f806a81df019404680af09ce0f040778f8d00ca048c03786f081df0f0404683ff16ce04640ca926d04f23e5c9d48f7e80c303bc0038f5900c203bc7ad406181de00fc01a80070e6e3d7407b80ad00c21c54a498f5281ef00fc032873701de00d40468a8309521fcc15c8853015e02340248737039a139c0038b671eaa06547a68f4b00c23d5c0bd881d175103c616e860e81df00fc02480ef022a03c4003873707f203da08ac0ef007e001c08a90bf000e4494096c035294d045602480c90e6e001c5b380f79fae001c7fa82f91ee503be01f8035009203bc05684e709e603dc07dcfe7006a36443f18fc9251e400207bc73701ee3fa47e28feb06923dc207bcd910fc63a8407b8fcb251e402207bc73700ca03ec7b6809f01ee0be49a482e11f8503ee94794b11ef206b417c8c1d1fb903de13a873700ca3db47e9809f05f207447e18259183903be07b80ef1f1903de01f80ef024601bc01a84e7294e4472077c03f006a012439b84e701de3d9c032808d1f1e02bc17c81b881df529c9e393a9087a426a01fc03f01dd03d632e81a50cbd03be0038f5909ea3b3a01fc049007e03d405480ad0782001c76f8ed909ce03bc2798edd22ea0ffc2078a151dca1c24351840114163bac3438a5481eb00fc024803701df02a47704037800e1cdc0548ed11dbe3b8c05981af09ce3b74607808f06961fc40be8edb17fe3bdc1708ed7006e3b5201fc0ef007e03c402483c1000e02341ff8edf00f213dc0558ffd21aa051c422880481df03bc01f80071dbe001c26940ef807e03bc078c0071fe503be003808d0e6e20ec8cc87f110163fd47c584a31ee500fe024803f09ce13d476e84f5078203bc78186011df903be1e0808d07fe02bc7688ed316ce05e40d08195141612b201fc03f09ce13d476e40ed9052050c8b7403f811a00fc0b09236807f1cdc27a8ee31da600fc76840d5a5a24f1a064c0650da901267b080c901aa012400380ed1ff200d480184e7015a40447f68fcf25ea1c2a076c0d50092001c7fc8f93278e1f8c80192f517f103567b080c90092035401a9011201602b47e780e585063a843f1916d049e400a06ac0352016529c7c940c9800e13cc7fc40938c0a1372037cd910c4d01867ac84f31ebd017e7ac84e71ead01567f484e71fe90126773800709ea3fe201fc0b302f20d2a01ec2c51851005e0c7858701764fac9794007800e01240238017051200d4096803d018e40147d58fd104fa108c7508fbf0fc6103c8b693ab0a5100f60968049000e00fc01e801705123eac7b18fef1fa2108c7df92fd00a900fe00b8252807b01242748035008e005c1448fab1ec6404c28991930bd209da003c049007a005c0038289011a40147458e89015a3f4402f8f63031e09b451e83171f7e298403084e9080a3fbc98787f310a600fca0a85810565018680d85512026091434386ff1af1017e01e8047002e0a2496287e322da510c382809080ab103c8064049800e005c14480a91dd100fe00b82891fde505c806403d802e0b6a017c6b50e564fba00bc1fd000e15440468017005e022c01e86d9015a00fc32485db10120e5438e403f898a435201ec02f0022022c010801700be07f40038551011a196c36d80ad0c9e240c38f8603194203fc1ca8393031e368401f402f802e017c0fe80070aa202341df803d0db202b4054802f07fe046c67f81330bb606349ae89ab01f900be0fe8551000e017c00b83bf011a00f420380a9015a1b6483382b521aa1c7c30187bf098a1d643ab83910cf6024c88c8cff10aa0bb432e828f005e20cc4938ee0807b0efc32f865b0db600f467f80ad0152193c48190d50236024c30184f901fa1dec0d4818110b900f632d86db0cbe0efc0568581249e161405482b509f211b40d4813b11dd005e02f81fd20ce001c2a8808d0092005c05684e900c200840458011004613f41ab89c310da01bc064805523561b8ca308d9d25fe170c0c681ff03f606f44028ca101de3f4c22b83ad01ee098c01e8251135e0cc44e9405580aa080407d40c989fa063c9c680d50a360d6c1cf929316fa3282037c08d000e018427e81fd002e02b4024808b06ae154432f865b0bea17cc1718a1500de36742e181ff100e401a037c00700c2022c0fe8017015a197c024865b0bea0b8c50a808d09fa0d5c11b805480c307f40038017009213a402f8551077e0ffc030806f03360324100820500fa1f448868ff0819315440fe83bf002e0ffc037819b000e017c03085530192081c07e844d23d103262a881fd077e005c1ff806f0336001c02f8061129e154c02484e920ce092409a813f199206fc0648769109a1aac1d686110cf2098c32b40c983fa005c4a785530092419c0649315054503260fe806f0ebe01244a18007002e0efc2a883ff0336092402f813f02724cac4e18e79096901be0fe8017129e154c1ff804920ce196c73c853c80c30ffc1df906711d61dfc83d805704de12f42588205040e066c2bc9122802f001c0fe804900be419c04680170116008c27489c3015a018403780b5100a032480380d5831e1d743a592b5204103261cd8eaf27d24432037c06103fa001c0568049002e) (ReplayFast.packedGroup 6 0x1fcc3408035119228ac338806b0c0a09d44cb81d10829040e3f7804b1f8903de00380f71f423e8c279840f1f4e3e640038fa1002e3eac273804b1f3d03de0038fa11f4a005c7d581031f02045405584e71daa3e7c34587f310a62c1c07b4115800e3e840788103815a3e6c0038fa101523b5427980171f561fbc7d340fb8ee617346ec40f789e63e9a07ac27d02b503c627a86d481cb40540258ff081933b5c3f78fba817f139c7e240bb8d0a40a205ac0171ff5027e29d846880df040c583406184321b02027d3b300961fc45758fa6809316349bb85f6807f1d8c46340218d0219ca004cef91bed00161418009000a512a004c2f10d060a0c19b944b107a002455a401984fa00cc5158821085e528200bc08d007e013c02480070042005c03084e9015202b408d8ff3031e4e34936801907fd005e01080071fe6013c0038021007e0124054801709d2001c9308edf1fea3dcc7fb8283006a5212030c00700423fe2024c049000e00847fc83c1013d01260308021009201bc0038f8b1dbe3fd47fb80351c1901be275804e8093001c0108fc7000e00840378ff91f163b7c7fa80490d1501be0558fc680c313a4027c03f009e001c0108ff9016a3f947398e7700c236443f180a91dbe00d40379499251e047c7d08ff710de446205ac00700423fcc003803f009e00847f28fb500c24c3c3f9885314560c7c7fc8e731cee02340c780a91dbe13e4886941f006a108c7508c190c0a3e8413a88090cf201042fa826904864562030c04f000e008493040178d2650bc1a380171d79013e030804f0042001c7fc809f9fe60084003808d00f23ff47c58f73034200fca3783ff081e3f5c4898fb507ba12644c788dd148101861e0804f809e00840038ff51f163f947e38ff91fe6069c8cc87f1103e008400387371ee601847da8bff1fae2a840bd8fa106965264166800b1dbe13dc8be8ff680c3001c01087371ee60d147eb8ef705c2133c7d0404f8042001c7fa8f8b1fca3fe40278021000e4dd4024c7f110163fcc39b8b671ee63f5c0bd90b715ee3ed41ec82fd14e100be4c6865c8043139c024803f004200bc99980a9181e13cc07b8ee08093139c017802120ce0124279803f266602a4030809f1dc200d405483fd2666176477080b502663f1205ad067266614640a08d910e12528c3f18ea104ea02d431f81ad05061b1205ac65b25fe47a4638409f808206341bd874128a628d452b4061807e00840179333200500be0178049004202a401f84f30056023427380610bae027a030c03f004202a4024802f09e60184273802b27ae027e77080351d421f8c6c88fe680c300bc024802101523f3c7738fa9008e528427387e31b223fb2017c4f3007e012401080a900c2419c273809f017e02d42768141011a3b8401a802f05d602ec6c8870b201100be0208089145200ba05dc03505d636443f1928f1fba3de41a28fba805f419c020818101761f84017938926aa0f94307837927722aec0b782350bca18540da8e46816b139c04687fb154202d488682ea817f419c0468e671f8a44648868fc9016b05040c7851f24be3bbc05a821a813f1d0460f811080c302a48058fcf1dce404401a80e4805700ac04f4049815a0082017d067017e4e5c9c5826e8043023427a80af0092008427a83c109ce13cc01f8519063e1a5c607802f01ea1dfc0308035019203c407bcfe7087a03da078c51f0d9903267cb8f7f1f5a16c480a406189ea13cc7728edd1daa3bac6c8803b0bd221c426a850f0d9a3b82017c4d9005e0452024c061011a09c40244061a006008401f808d0b02147c27387371dea322408c8fed04821c02010c06100ca023405780f100c20324279803500423e3c7c884a905720a047c084d922de3e342738c3302850086064806109e603c401f800d00423ffc8048035000e0154273806f0572047c14080fb1f4a13f4619825922dd0086030868b0fe628ac078800d063e1a5c06484f3006a011c01f812901ee136409a8021017a0d0209ac68b0fe221cc01a916f0bce51ec26a811f0bdd04a634587f5114202340e6803f018e001c28f8b6728f6047c09480fb0b06161408a80f50ee24aac2d985b703d61734298857f20a610d4a2a8c6d18ee31cc2cc8c7f0822145208ad0670c7e45ba07dc4e70a3e4f3c77a83bf028642b41a7865c81e30184032808d015e032404483bf0e6e01842799067063e1a5c0788f8d1ffe011c34587f3145603da07ac67b0cee0d0c07a40f7a002464c7d140ef8c162aea064cf9300c203bc064900b0eaa13cc34587f314561fc440580471ef640447ef90b723263ef41b58fa881df00fc03090031f26064c9df87372522003493487f310a6139ca4d860509ba3fb2030c04909ea3b8c0308edb1dc23b4c0d3808d0e6e139c91b8ed1181e05ec9ba88150fe207c44058eeb216e1422030c08d1dc22d9c91b4049811a0d9491b403f800e0124030803f1eb2139c279803501de02b47a98f5f043e3d5a077c03507823d6c00383ff00be3d347a594a303423d9436f82b880930124030803f000e03bc07b8ff3000e01241e08f73015a3f1c8ba83ff081e285419791c71f6a3f5c7fe82ef135a0b241ee9273092e2954525885f0f5e10c207bc049007e018407783c1000e3dcc9d48f8a81df13cc27380ef015a03ec05684e709e60f0401a858107fe))))) (q (q (q (ReplayFast.packedGroup 6 0x18c09984e909d604d4056829d018603540728281049a139c09b8757269201ec02b82e30f0227941ac81910972430423041378182039406490d502d504d607884e7000504ce27484eb015e018c07284eb01aa0a04273810d018204ac09a80c902661bfc2e791ad237a2e1a09ac00301e20434060812b00021f94405808f049a2d9c03c8a9d020603e404690b7016904ce273806301ca13ac06a8281021a030409580c90dfe173c8d8412d809230b42fc84148253021c1ff411b9c560bc48cf883901e9001e0038746822b001c796410d800e3cc2081c0071e5d03e60038f3881ef001c79d40f1800e3d1a072c0071e8503560038ecc8193001c7a440c3800e3cda060c0071e7902fe0038e52816b001c79a408f800e3d12046c0071e8102260038eec80c7001c7994061800e3bc202fc0071ca1015613f86830679013e34284fe809734e469985631699011e52581e3021900de00c883c8067006c00780f88043199424e87730b9a279a00bc0071e7d00360038ee101423cfa003c007001a3fe4279800d002e405c80880211f9e1a0c01989d91fd900ce006800709ce3fe2010c00d000e3fe45fc800d2022005c80b80210156500c773400d801a00dc0558ee1008e005c802802109e6400427394031fcd00360238017006e02ac273800d28f2161c0198ee91fde3d8c0568f9501aa005c7748f95025a4032019c037015a011c279800d01122a94023800d28f200dc27380ab0042001c0258f891fd23b7402f8033294d012e023800d27d651e401b80ab002e00840258edb1dca3b3c771822f1dae0b3c1698a9d13be2834775404ba8063e44804812d1ebd003601b80470156005c01084f3001a02b4025400d806e2d9c056800c80973ba47be90130ba63e52006c04709e600dc05584e70042087402a800d081e01840258fdd009e3eea030c08d11fe2a22025c0210096500c76b40559da63e24a018f90801b303c00b821d011a003404787f10fe620bc42980b500aa2a749a4869b058a377c4278fba80ab08744f1800d011e1fcc515808d039a01542b991932029015604681cd1da63b8c775800d0ae5011e003808d00c500de003808d00c613cc02a80bf27d603c450a80a9002e008410e802b006e3ba47be900d0066521201bc0f100aa02fc05493d7142a011c01b8ece808f018402340bf808e03c40548017017e008202ac04701e202a400b802100aa02fe8028ae91dc1015627980550042087404680f10bae011c054801700560a740608fe11dd23d8c7be82cd05f240342078a61017d0306023802105e62ba407880a90042087414e802b00aa02342eb8047002e3b6c16680bf081e216202ac021043a023407885d7008e02a400b88250eae0e24279802b053a01540308edb1dca3b3c16685e906ce324c32c8cb480c32ba401040559fc23ba47b1901b20260b341b38228808f13cc0608fcb004203c40548ed90066011c00b8fd11f92399c7348fcd0186112ca2893eb0d761a9c35a80550a1e3db42f48faf035e135416c88cd00c1030e07880a90042087414e802b01823f2c76c8fc9002e3f4404685d71f863d4c1b382f91eda20943ab901f07123f4c3b98cbc817f0c5c05f40c19f92005c7e880f10152008410e808d09e62854207802b053a3f0c0c4831711e202fe1718c90816b3fa46ef9008813f3ee47b584a31ea1008601080f6812303049da406f8e96197a010c00700423fe4048802100de3f3c1b28021002e405c0038ff92006139c7f6809f2016160402580771f79027e0108017202e001c7fc806f1f9e139c7f68ddf110a1fe4345888c80df00840038ff900de0246279901080df001c7fc84e71fda005c74890168043001c046802100c7000c05a40218042018c7e48477002e40143f784f51dc1018e0108017200a1bbc0318161002e4014273806f1fcd018e23b802189ea0082024c5f11839008602480211db2018c00b808d09ce022c76e8ed7013e4c6c0d686830121027e010808d002e01240458ed709ce3b740318ed91dd61a1404884f31dc9024630383868093018c010808d05ba02ac27384f3269238dc76e80491dca3bac3038ab71dad018e00b802109ea3ba2010c017004202447e884f300c5024616e9349002e008480d8e8b1d122d9c7f082dd0cba197c2f885f926461d2c13c86c102ee253c80689f3015a3e52024c2dd04221974250821503de1d2c0a5804880c7005c0109013006a0a0c03182d7069a475a031c01720260a0c53089268043005c0468021035a018c04884f3263606b460e866305ba027a048c08d002e00840d680630eae1d8c04884f3013f011c7e68fbb202a3f7434284970592095a048c021035a45ba031c2d723ae364c1088b7b0de500860328017011a0084031808b85ae50fc8eb8d93090a0c6c1d489d1072a147499182110c362754a3c814b087d018e00b840f1b264c4c10882d70c4a02345bd8a9d094208542738ac70c361d2c0a58a09009317c416b943f0422022c0618afb0c7e00b404f806280431894032808d004203247d78c3309ce3ecc3038b07110a1fe40488581015a3e0c8c680d5240e4e9c7a8819f00922b0a048cfb31f821a04337402180421fbc02ac04b017d008604882f705ba012c9a484e7008e001c02a80211fe1024617b8625008e160427d922f09ce040c18f82dd0d2e4d2404880e50fee) (q (ReplayFast.packedGroup 6 0x2b477580170b9e3b7a00bced31dd612743428665063e374c2b38bff0a5a005c76b40ad953613a433284f30cb617cc32787cf015a0e7c35f83910d723904451929302a628dca37852b16fd02b62f985ed015700ec20a40a987821d7c07784188127310c6f28e571ab5023e79081110cb902360468003010e0ffc73c408d8006028c00180a106be0234001839d072213cc740803b0d2e0c7c35e83610542023c74284e70c3e4fbc33c8099005a02a43df82af012502a635e86ab0cb6197c12585fe81271af435582fb0f9e052c2ff408f9d0238d4141839d07220c7c15086b907361e3453d84c91d1a1a1c66b408d8d2e13cc744839d07220c7c00180a105421afc1cf84e70a9e0e6c35c879106ba023418a8e7d011e024c67484131b263b2c1418e4881271a0c740408f87360c7c1ce808d062a0e4400180a105421acc35c879106ba023c04986830826364c765408f87361ae43c8808d0d7e0e7c00184e70a9e39f404d85ae811b1acc001831f07361ae43c8839d07220284150808f012602341948d730cce35aa049ccf119de199c67b408f9cfa000c05086bf073e139c2a7839b0d721e44740839d07220c7c150868319d20a0c71a408d9c16384c3368d6c8117127426480ba810732545078c968103123405b407993061004243809c80e71a04031cd0b1a0e1e54684405f905a38aa02bc68719e1011ea58899119360cc4667403b810e000a018ccdb0f323362011c04d006a125493e806a802f0bc46b640118dc60d8a003d2f11086196a001c017000e03c400184f5008e22f404780310076001c07880030022039406a84e7004603dc61982dd0c0e032434093a31ba218ec046877101ba0ffa023c00701e2000c00880e510f6011c06a84e7160e03da023c00701e213d40014031811e02a406a80ad0047030c00380f100060044072803b09ce022c07b8dcb0169001e00880e5004603dc01880d5006a015c05680c3251e1f8c43d80930022039401d80470182008c01880f701aa015c05680c3011e00d494787e3017e1cdc081805f132e19e422582ed01f224c405a800724e5015e0118031002200ec0578057011e30cc0764057806200ec02380c1015e015c064808f07fe09e426c405787820462023c0310022008c2a884f8806302ac061802301ee00c4023808d0a66004407285510076017c05f80a9021a172c031805700e637f4343808f01921d5c4ed8aa3077d01ce2a3854d0d520e5c38f40638062011c04680a9021a172c01180f70a661544040808300c637f45c284170ac637d2031c0310022039401180f7008e023429985510c72271c4338ce480af00c4023808d015204342e580ab01860044072803b00be02fc7078687011e03243ab89db158a0efa023c0470156030a023c031011e008c00883ff008e0a3498d40478aa2004407280c900f601ca018c4f50181008e031801101ca139c0608023022a049c03c80c90dfe015c04685c9006200ec2898569113221cc26a808f0bce45bc02340798046045400880e50076139c27580c101aa00c4093851300f204d406180af256220943f2810300e221cc8b984d5011e03e42f38478826b01e401d84d9011d01e63ab808e80af0a9c27380c10022039406486ff00f6015c06186871521015e00880e50dfe02b408685cf00f1008e00880e500be02fc01184e70dd6030427580d500ae02b4086811901921bfc2e7807900f71cfc50d939480f32b141ff40578182004407280c300ae032404786870dfe0ffc86a8af28047008c031c4eb01a9008e01184e70181008e011804700af019401d805f017e02bc0c78a3d011d011e2a880c300220394141808d01921a1c2e486ff04b9008e046803b06d602b405a810d0e6e139c08181cd0182068c2e5802301f2244c485402396ce023a008c03b008e00ec279800301e2482402b827500be02fc04793310bea250c32d87570e961d74008802304aa032436090fd26ba20144ee907c80af015c06a80a9015643f202bc03b00be02fc01a84e909e603dc0608003009a03c402b806b0fc621ec65f808d0b020aac8ba80c9011e4cc450a85f52322018c00888870835018e279800301e2030427480f7007600d4026805700d61f8c43d8cbf011a160403b80b522ea017c05f9331142a0f0407c91c702060f744dc4057807643f4023c93f011d00ee03c803b0156035201dc08f00f204d400180f1002e030403d810d00c600ec02b80f716ce1cdc07c8103257205ec04683ff081e02d4489917705960f743f289e9008e254209ac07900ae03dc031813501e2005c27980ab01ca03546e787e310f6023c5b384dd0e6e03e43028103233a11d405a413580f202ac27980d500ae03dc031940301c901ee056807980ae03dc03180c300f204d409b80d504fa04e406084f301ca373c2f487e50fc6207c43d8017125602d403b807b081e1374302949a8273023c09a805701ee04dc06a804d00f2030c03194a10fc6005c43d8737197e040c046840f07fe285405a82e3000e244c35680f8826f02a403c413581e2000c02b80f701e201e406180630152035409984f301c904ce34187d680f301e487e80e480f30434061805700c618942f4827f002e48dc060800301e2023c39b81030266023403c84f9010604da099c05701ee018c82b92b9113a03e440f8bff125602d202bc017011e) (ReplayFast.packedGroup 6 0x38a400142898a7e000a140d15f000509fe435800284f70aec0014279814a395a138c0a516ed09b601d840684bb00ec99442579172000a12ad2a10005094e942800284a323cc001409d813a000a04cc0990005016e02d800280b30164001424f814a3f3a126c0a51cd1092e01d83b88493029418a4245814a3db2121c311000509061828002846f0c3c0014235861a000a118c0a5098108be05284c6845302942644221807608c210fc0a505cd086e05282e28433029417242158612000a107c0a505410826052829881430284001405180a2000a103c0a5053908160528f9a805b00ec01641c5838a000a0e4c1c9000507060e08002838f071c0014097812e000a04dc09b000508060528fca83ff02947d741fd814a3f420fdc0a51ea507de0528fc483df02947c241d3814a3f1a0e8c0a51f99017602e800283970a0c0e541cd814a3f4c141901483974f94583414f814a053a0dfd2fd1e99004601d8010837b406c7f88dcb1f8103b66668ccb01da336a0ddcb411676156459c41b9814a3f220dac8bb1f1906be0528395074213220d4c0a50cba513432d4127824e04fc7c54185830a000a0d3c6b527dd068632e84510cb50656001946b013906460528fcb20123ee48068ab91f49063e154829b11a50636001941d013904b601d82e10259062601d82d7025a2a820c2d36f0841025604a8002830700ec29c4181872e4e3a0bec03b0cd61e42041c0030b1a07143998083063105d63d6896702ea1ecc3d58de282eb259c6f287b91c5905ce205879a82df0f4c1ea857e82d7058c5c88b3f0c622e320b1c163167a18b45a041638c5e18e45c7416180061644210415988762892075cf8b1ee604fc0758fc682a30b944708bb082673e047ca8f9102663e220a7cf8505063e420a3c00301ee0f040cb90610aa2028400b814d024e15442939489162d049e09581271e990506a118002827f04ac17f41379fe240547d68dc1203504a6094800282331d8c1c541159d32000a081c0030142005a06fc0f71f25028e01d80d507fe028a052c0a500050366032831f05ca055414e94b121663272051c00301463e3a06ac0f71f19030e0618002817706ec06c872903ce07a459340ad86560c9c64f408b85ce291a044c4bb088a4ce2043c6a125460b0a041c175003621aa00bc0171dcd013e5368400802f0354052804f1dae04dc16b943f002e2f549a48e7b2231005e06a813725ae0c2476c8115002e020c0818ed3010e0e647278e4b0116390a043c0d5010e04dc6c98a6d05ae50fc210800d01be2a8200bc1370106013c9898d930112005c3988420802f020c02781372626364c0448f1127be1e4405283a1072612342418ed9002e0a848af8f0f1e1a188434186071aee37841938d008107013c05d4057838a340c9c58a68809f003408c81031da63b64041804f093a3baa027ced9020602b477482f1002e020c02b82a5009e04fc164854a827f34dc23f8d188107020c76a8e350eae2a6c09dc9db02731084001413781063b5209ac119002d020e06a8083014a005a08ac11501a9020e77080d5022a3ba408c8ed901063b9476d8ab917fe3b5a08cc0a501a9020e0418002822b02940564083843a3b940418ee3014a3b64056829d00560b347748683022a3b742738edf01463b4c2e58cf0822b1a0c2f486070c7a22fc45e881f10f64fdc8be40838106029476c40bb801a103c76b4083843a0c7c14e80f71da61254772827f059a100c006840f0e6e3b5c171842b010502be26381991821015e02b8f290d063caa027c04f01ee02bc094800c810b378c72b8c4080af1a143438f26809f02b400b8ed90176013c775805702063b4a02bc49d00ae3c8c79385cd00c31a1c6e94057893a1a146f28a7513e2379c3cc8dd2809f02b400b804f00c23ca4795805701463b4a02bced903ae131c16c82e11e262ae4785404f815a005c76c81031da6131c16c82e1053a013c0428f231e4e173402b404f9dc63b5c0278ed48207028c06a40bb81aa02b476c80a311b63bac769901f093a3ba405d8ee28193021c2738258815b3b8400b8ee501aa028c7698421010e02b404690671db2139c1ff88e71dc63b440d1810326361d5c9a488751c3a4abc015810d046604542d28efb0a3e177c06489d6822b4d24473808707fe27dc17180c1032904363ab87cf0afa15b42ef86790136314462781eb163d040e7718ee51da60964775865d0cb6127434385cd11b6374a056c0ad00760ffc77040ad81ee02b405784211da6419c00b8edf1c6a3b8c2e58ee126924c6c473887509f23a649578ed10056068c62883e7262e04146728b3b2576157436d8cf2815b3b6400b8ed321aa3b7c7728ee31dd6172c34393f8802f13cc76c8ee10006028c7698e351c6e3b7c1118ee9015a1d5c77585cf002d03e6942830d17aa0b641f580290976007491040f78146000a078c6bf011a4a4a077c6d90ec903b62d4838d114e1742072cb3b01da13cc0728b410f6a2cfa072c0e51686438c59f87bb166903b60768b3f0f6a1eec5a08bf5166903b65a180e58f5e2cfa06fc723183900c601887b30f4e344206ec087125e0a748da8aff00b6083c06f40c99da205e476740c3861a0da2060c8e7010e0c3445c92850ca2255c955848f039e4c6c161810f136102fe942858d0b7a194205ac94f0cd102b60068ed309e6))) (q (ReplayFast.packedGroup 6 0x3ed42358ff880ab074c7fd80551ffa1a1401b810303563e8408c8ff880ab00dc7fd810303a61d6c2748fe500aa3ed47fc838b1f42017e02f918480ab00dc5ff8ff8806f3fec0528ffd006e02ac02a8ff68157046c08180050155046e7eb81d3059202ae7fc8aa11f6901560528ffd1ff63fe401b85f5263500de07b8f8b03a63f5c24a81031ce639dc7d082cd02363ed401b8ff71ff2302c03b40378bd200dc02a40a5814a1e4c0948316814b03dc3c9822f03a63fec7c58fd7092a03ec0948ff480431cdc01080f71f15008627481031fee3dcc2878e731cee029429180ab027204a42ca8ff5034604a47fa81390d6a13a40818ff703a639cc73b89db0cb6197c7d085e70bbe0b140bf8019004219dc298889f23b500867fa81d31ff61a0c0108ffd0b3e1bf451b40a583ae3dcc7ac81790149019603284f882a701940a9404380ca010a0a6c06502990826032820e840f0194104405180ca081a00bc051002d0a0e029834a826704cc00541bd837a00aa057c1d5015d00863c980208073196401c40f981ee03e2056c323015902a6054813884e7023494d424d85360a0202bc0f700ad0016002802a848b03dc534407fa50600aa001c07f0005002603f8008845b4ac4015422b83e236ca102c1f1230508063df90248107020c80f419b8b2a066a0ffcdcb005504d602d8272823b016408e40a1814204d20fec235057d07ee11a9058820b017408241f7838a50220f8c283005505fe02e84e482f706bc16f827a82bf0bfc21b83148213120c1e6822880f7005440040699006026c369402b8372057c07b81ef025601a4312806500f62064515824f000200ac00582930d2e1cdc096817b055501ee07b81ef02be01ec10085cb02561544312800b05261a5c08482a90dfe07c4340824f03fa435409c87370616526c12280b70c26068c17389b503e5042607b81ef02be01ec10085cb025601a40bb855100ca04240a681fb02f20c6c2c38244821303dc0f7815f00f608042e5812b00d205dc2a8862500160a4c02e86970212388c1ef875b048a0c4c0d186b503e612440bf8079148611820bfcbd5049d042600582930d2e0aac0bd8587021251dc444831280f703dc0f7806902ee49b403d875b055605fc0bd82a503f501ee034817724da09b4954858102be03dc0f7812b0aa21894005829300ca1a5c154807b0b9e1bfc5c382dd029901a612781b902be0d8c09585510c4a03dc00582930d2e07dc15486ff03e21a040fe90d5027204a4a4d830b0c2602dc173841f00d209e432f41f780160a4c34b875703ee276c15941f78eae057c1b1812b0c4a00d40328205005617a400087e50fd221cc92284d50a1e343422a82010ffa09120f8c5510552173c70791a9170905ee0bd824483130104393415f83a60576273800a80d31f241a982a8807f0b6432e400b837207dc1b18357006a1a5c026800b0fca205c43e89a100d201ac08f81fb03a6147c01f82010b023224150939521b617044bf857e807f51e4122804d00ca1a5c0d184f303a200ac96f8b4503fa0aac0bd81f105520c24127400b86ae07ec1b1835906ca0914126881f101600d4032869725da068c0e9824f09e600fc0e882ab216e05ec0ff815d02be06240058205005617a4115840d04590d9601a9479054a080497681d286c703dc0f7435786ae06e41acc12904010d5e0fb80f7009a07bc0dc93d50fca202c251873704890d3e0c9875b24d9038612a9259051a1dfc11b80e127dd0d367f3834d01ee3e221a6ce6d05a208741a6834f1fca028400b827d25023fb43f287e90e6e088c41792451ee23fbc4f5840f08d63fa45198fd4869f13cc1a6ce6d1fd60d340509479002e3dc495887e91fda491401f82a11faa3fa424a9112869b028427c41cb8d06072a14ec29d0b8d00c6018874886973e9c6d98faa826f04dc0918f6481e30e7c07840f9a79e1d5c9f040eb81f204e2052c0a501d50546052815081bb02943b7403b8076255a001c003014a03721a4c03b14d9013e01d804e868f029455e4009814a0022042c0a50109021e0438002810300ec0404093814a024a057c0a5015d0436086800280f301e4001408b814a022a064c0c900050a2e145800280af015c00140bf817e000a05ac03b016903e607c80028113022400140c18182000a1a2c03b0aa50d0ea03800280a70294029434180760d8a12cc03b04b10cfe0528acc860700ec1814339957e000a168c2d100050cde4ff8002865f029478c431f80762ac2061c0a501850c6e0528836862f00ec4f84315a672000a189c03b13f50c460528952861f2734001430d8d1e000a185c9650005038607080028447088c001430990ea000a183c651000504f609e8002860b029428042ff8976000a17ec47100050be601d84b4816f00ec05b4285850a000a17bc0a51bed0ba605282e885eb340c00142f39472000a177c42700050bae910800285cf00ec99342e5814a350a171c0a513110b7e05288f885bb00ec61d42db814a2382169cc8d00050b3e05288e8859700ec4a742bb8076112215cc4db000508ce052823280570294015425f814a097a132c03b04c90ad601d8438856700ec9c142ab814a3f0a154c0a51fa50a9e47a8002854b48c400142a1a586000a14ed39b00050a6e01d927885334e7c00142979d56000a149cdad0005070e0e18002851f) (q (ReplayFast.packedGroup 6 0x4a432d931b0f1204a407b84f3014204e439b822f0a8e002c2cc87d1201e3f8c7cb830102d32ebc04d896282c74dac84b821a829f0f5c0a94133811a0e9c11b8094823f03dc078c0a306c63e3c08f8f89009a03c47ca8f931f1a04cc2798021268221f4442882f0fda053ca508f80829f3e247c780211cbe0d8c19281191f063e1c1b981be82673e547c483631f2204cc0ff81cb1f06179c16b8c2d154103c67c9811f1f12013472f80a31f1e00d404681631f0603c40108f8d2682088c442814f1f21058e026836304ae08d47c08679294218149c240f181e2028c08f8f89006a0d8c046862503e2058c10287e5103e05a46148f8106123e320b4c2c50592023c7c341638272028c08f8f89006a526c30284dd110a053e3f68204823f139c051811f1f0613a47c88f93029e04e472f808d1f1a058c98d848904b9058e7c987371ece04e42c185851cbe00d41b185e70c7e3e04163820d21920064411883108ea0ab43f588771f0e0bb411684d5049a049c28783de829f047c7c18f951f1a0d8c2748f911f26397c0468ab9000a3e04164812d1f0d047e27484e706c63e4408f8f950d06053c7c9807700ba028c7c78163013a08541208169234a05fc2838549072e082462a8cf10b5a06d40be8d0a82d33e440a78e5f011a00fc88c8f8100a243a20b1c07707ce05fc2fe809b02930af416182d9066d047e7c8814f1f2601dc02e80a31f1e00d41b182eb04ae03ac0b48f811f0e0c542f482cd0416139c8be80190042208c44f87eb10ee0bf4000856109a900be01781388147169c05140f189e63e42046c0f71cba047c15c8e79011a0e4407b839f0206054c0a4816309d203c4963819f1cb2029c4cf8e5528de3a120b1c6ab07221c7c032816303e23a020b1c39d0722082409581bb167e137c0b18e8082930234739411f811a0e4407b81030d56047c38f84e91cba39cc01a8e7d25da39b208fc08d1cf203dc081811f07220e7c0a986970d721aac1cd835f0d7e0d741ad836103121244118875b029228dc0e783151ce62ccc29581930066424c570809d058a0864176931b0bce398413e8019107a0cd20c4c08d1cf203dc081811f07220e7c0a986bf0f9e1d5c0c48b331d750626046819b0271047e1c886b90d560e6c3c6871d04521f4474640fb84da03ba027c04f2005037e1e6820881bb17343b980fb0a5a35ca027c04f023e0082027c0df049e040c2a8804f203204a480585cb1d0e075c06e82db006a04ac9768fed00ba07e47bd8189029a2e1434381f483f304a4805803525da3fb4095804f2032068c9198819145601fc0fac4e92021013e094900b01ba0b6c162875b1c463dec8428f6106f6064c23384650956013a08fc1292016093c06e84f30e6e40447bd80f71f26040c01a811f20324efc2738f611fda128c8b58204823f037416d81a3093a17ec7b08b45023e08b440d923283a713cc01041c7869201e20d5c1e102462e744f08baa831b0cc40f1832318d5046e0018020822f05d43e782a881eb192c13383d50411035666a87b31a11019e0fc8278801b19e42ef94670c3e016c0c640038206000c7ff803525da0032001c1d7020600d408b8551037204ac06a8e7b1ffe400497681f1045a3f9c80187e50fd2017440f924500063dd403387fd034605dc0f992330922401c3ac8bd51f6e306c7d1825f1851000e0eb8103200208b43f492450fd620fc3f28873103e400c73c80031fb212540f981f5033e05dc04e92d907760bb424280f507f601a688c8fa28007040c80081f1006a061c0348fb700061354495850f15923e8a001c1870bce091c5c190270006155206ac5510206149ca44814d16f102ae5a98b4d06662cc2053c3c10013040c09480d50012019e010812b03723dd47ec84cd006a2064515807f22ee4004006c4e91fcd00260108129001203540a380c701ee06640ea85cf0372401c006847d04620f341e280a507a2019a006d2ab069249543e587cd26061d444db8962801303dc094819903aa0024010800d162604ac7c6400d804204a407b819903aa00240528bfd001a054c0e38b9f1f1a078c600400d81ee06640ea83d707a60f246038bb517e207c47c68147018e03dc006879313c212540dc40a585d20152006c22f060a2ff2004c12901ee0034004822f1eea3f6480283dd05163eda033c1b902562c745868b110d9609f40f888d9014d002608180f703320754010800903723f647c6849502562c52004c0f7001a06640ea83d903723dd47ec900507ba3edc11a81fb0012258a006c0f7033207541ec802103723dd40068fd91f1a0f7409584951f6e019c58a90031b263e8c004827d176d019e01080f71f1a003409581b91cf639e4174822f00aa2c6c341900320020f0c05a84e9059604e40cd87c5056101561e78152809307141224037872a0e4c12440219fe6074c7398e7701ee040c7c580371ff2088c39b812900423dcc7fa8fd7092a17ec7ac80c11f6a204485a8fa10b9a0c247fe40218206074c0248fa104fa00dc07b8f8b1ce639dc11187370ec604a47fb8f7300ca197c7fa85e900420b142d2806703263d62024ce731cee04b47fc40379ff2029408180351ff601547fb822b1fca00dc7398e7700421d8c02482e10b3a4aec2fc8660814b040c7fd80551fee074c34180371f4206ac7fc8bff1f69015673b803700aa) (ReplayFast.packedGroup 6 0x280c0828064813f0004808407f811a1604917848a807b000401e405f869a3e7a004c009009b058c0008fed0206008401a800125da00f6094900a8013040c0048025805613a40e840098002013c094800909d20092004c05d038e0a4c004808d01ee0dec4b4804108ba11943a78a030eb604140434025820600040aa94b128fe014464e4009800203dc257810301ee0004027800901e200840958b0f014a00945e78b9b03c62f4a004c009072a0e641cb83030002013c04680f70206060401e804d045e0f141e88793006603f404e930b06260cbc082813900ca165431280f100be2c3c21281ab17a5017e02f8b4b164207745a8405f83b2079c631404d807a03dc0c081030176047a01ec3930606000417283c9047a3f7a012c10f02a5000607b8025007a040c07884e7001604a42798763118e4fac0268bff006a01fc10e827d0142017c09b8123263600042f387e51016207c495809e8143002c078865f0cb61d8483382c50bce00644068831013e4bbc176867924320e54099407f81ee009401e810301e204a427984e70ec6231c9f5808d00fe197c32d80b905c201440298f691e9e3e94091888b03461244086407f807a040c27984e700fe0a0c7cf407f807a040c273804d004a2ffc1708c1d035a4d240de405f9ebe3d5c7a881ff1ec500f607b8025004200f4711810301e204ac03f811909d200d402f8f9f1ed22d6c97687e51f4a01c4a3789a31e9d017e0128bff004200f408180f701e201fc04681bb09d2002c0958e2304fa00043f28071105e21cc02f83ed02ee02847158f511ed602cc4e540a19efa268c7b1407f807a03dc012810301e21d8c54d8021011a00d40508c1d13b606b42f3859d00fe143c13b40a1807a040c07b80f1004204ac028805300021f94439805f07da028407b803d020603c4010812b00021f94439805f029a2cec2e58d0d02ce2cda050c5970271017e0818035004a0f7c28788fd09a900f60128021009a03dc0468bff1f2e3a3c7e081030256017c0e6901500021f9440f812d1dee00f47d6405f809a00945ff8fc10552023408c81bb09d23eb480d805f1fe101be5b98b8506662cea026c0f7004a1d8c3c9810301e20134010812b0b9e01bc9ae80a102e6033c230819309e22dcc5c487b117090286037804d0f2602848d9406f81ee009408180f1009a00842e7812b0f261d8c03782df00aa01ce5c48b850f522e1a037c0250ec605d2026c0250ec6196c3c98129004a1d8c27384f301720c5c081808d009a1bd42bb86db10b61674449803113b6014a026c793025200943b184e709e602e418b80f7020603c40468bff02ea06bc33f80c105c217c40d6806f009a07c40398e8a8183064402985cd070102e6088865a814300943b1812e810f0b7c296829f0139009609480250142021c0608a990206058c0eb8087045e02840128175039a02e427390151fe200d4115901b04b2196a05cc0a10206019408a8087004a058c0eb822f02ea3a3c80780c1060a023405c809d007603b433d817f0bfa052406240b9810202e2076d03507ce167205cc09b031202e2060c399011a009406080c58272031432f40c18206021c1c980b7072e058c18281d7045e028401289d50cb61cdc02881cf0182468c39f855109ce15c400594b10062333c0768cd8818301441a98117201e52c405ccccf19b616b46274087811a058c0eb8025010e1f1c51393d902fa08c439b865f06120604183821a810f040c0128a9b014202340b181d70276196c0b486db00ee17fc2c185df033e1c7c2bb85710afa3bbc07c80c102ca021c91580b9013604720b2d31302ca1f2a0cfc3970e2e15240bf806482772a6c046813a82d3196c10d828681430284012812e82c703dc0788102818b276c10d404d93b64a6a012c04d004a04a408184e701ee1d5c078830502c603142e68fe882c70134012810309ce002c09484f30eae1d2c18280c50b9a3f6c80480350d0e07c41158023201a0b1409c84d10cb9031602680250206139c005875701ee08bc2798dd30d0e04e439b8599177e3042026c0250252040c27384f30eae40547f88035040a013411587e3203621ec09c9325293500963ae875701ee08bc01280c501421f4408a82bb013a04a448d40c58eae023437a8a1b0c9206d41734025811a1d743ab8139004a196406286f521aa19240b192ba818b009432c87570272160480785990b2a161c2c182a9020603dc117808d0eba028408a806505264aec0b1861709be184c19d816900a20824110839707260f4c2bc80c482d305a45df81f119ba0082012c1390b32161c2c185810eae3f8c08180f7045e02343ae874b0cba06fc050819f022a0194012809d00f20a4c0c0823d0c7e298a0dfc64f21a9067e3ae875705761f443ab875d057606fc0cf8ffc837f1d743ab874b06223a3c03b86a10b0e2ab20cfc757201e04e404d85830b2a351c8a987dc8313098c10440d780b6005c9ff8ddd078e0822050c08d037602843ab8a270f8e04a40be40a181ee08bc27480a109e606240ba8021014e3e5c01a80d68313062404681b5037606fc0cf839905cd06fe0c4808d036a0e9417341bba0ce088a0dac5ed02c619720cfc0f7045e1d2c3c587d1014213cc046812905ce04e41d586b11d7e16540a98b3283131be43228189011a09720c4c6450c9a1aec35a860d0c16)))) (q (q (ReplayFast.packedGroup 6 0x369465b862b022219d471340d581aa33c2088c30d00520272059c0ff003202ca07fc05501ee1e4c78f80a08033000408180ff00aa03dc081808d0dea1e4c343810d0cbe196c09c82c50bce043c388949b0cf20d144c682ed016a3e9ca588019107a0cd424e80f0821f13a427390d4821b000480140ff801600ac06bc4e9200102e664d8c9f0f5e328a02ac0d7074202e43c980f70a5a120c2408281013a0414007801b02060e4c1d1808d0dea1a7c279805526ba1c7407f86a925260a7401e810f021a2e22087c0f7024e040a086cb850f2e2e2a082c10300161e4c44985370db632dca5880f91a1634243cc8cf081f3040c00586870d0a404a05cc0d7072603dc081879301f202e418b848f091a09fc34f82810036003c00580dd0d0e1a14279901281f3000406b839301ee040c3c980b3062e123c246827f0d3e0a0400d800f00160374279857d0ae214dc07f8141032e03b6830896281bb00041d1935d029e03fc06cc1470041035e07b87930142033e05280c3816602e64af8172814b02dc1a2878a81430f44114409f83de3e0c1638f80812300040dc4081930a0e02038c0011cb500f600094bb2186172485f4031860a047a009c00102ee15ea004d4810f41001602e80f50e2232da000c129006200243c98317000203dc046807100121e4c0028013045e00f446d843b00da4c24602406d87320e94114403d800200142798013007a03dc0048793035e19fc16f822f01420204038812902064a34031829f00da024201ec0090f2632e466185a480270014279800101ee0284040812900121e4c08187d1013e02ca000c0f70142020400487930002004c11787d1016609b4959401381ee0234038812900121e4c0c5803d00260b7c2298279053e024600280f70142020404681290012040c279867f012225d40528062812301c400487930dea0f440bd826b003a0272009c0130142020400487d10dea0244059c0b902e61ecc3d38e3081230234038859917d9004e07b808d00e204a40048793000a000435886b70d76160c28b8091016606dc229818b08b2116c01e80c30a1a009c13d816f002602840408009000a040c27989912962342c062c7a719a9030e00480050ae21f42060cd0b19e21e9c3cf40b982e6379c3cc8de4816709cc002407180e20286000824e80e300243c9812900620c5c000810301ee03c424e80711f7a402c17880dc810300c4004800500021a1434384f3228501c60008031202d0136229822e806300243c980310252017a018c00509e603dc004879302060004027807109ce002c0188081034e0c7409480a117ea127c02688c512f902860028001009e002418e873709e61e4c29b84e7034e4fbc33d86a71306224c22f4081806201c400284f300121e4c39b8eb9010204a405b8f1f130205d2040c12904da00c4081800509ce002c27980f700121e4c040803b016e08e404e83a107260824026825901ad0136000804f0012040ca58847b01b100c600284e700e213cc04680090f26040c000821900621bdc026845b08ae30140948143212e020401d80b70c2a02741c98209196d013600284e709e600243c98103009a05d42bb8537272a1674040803b0b0a1344a4d809d01ea32da026c0090f26113c78f926d016d00c600280a1025213cc07b80090f26040c02682790fa200c41ea80f5031219f2026c103000a01c4463928d000203dc00485a50aee107c02680f080630024081803102e602960f890090b9a03c2050c07102520004081800509e603dc004879308b60d1c3e8809f8afa420439b8181017603c2038c001043e00243c980f7045e013c0388d351a6e1ed43d787a328be34ec4bf8d3c80e3002400082708013040c004811e809b3d840bc8f7a801300142738001009a01c480c800100123fb400090110002040c01a822b202d00260008103011a00d40028f611d0e40447f68183040a00243f2880b09461cdc7bd4071809a040c000808d006a0014a3c8071277e3f7c7438f7b20223fb41158205202e1f94061880b03063ef485b900a80e3000480c404d89e600160818005004b00940054005809a13a40b181030042027c0028177000201c47ef8495014e4044004822d10364932038c04d09d2058c0818021013e00140008193031601c43f2822d202101c60388f6113463dea04fc10302c604ac010405f80fe094a01ec3a707520e541d082410129001609480f7020603c4010809f000a02842e58008800b00f409480f7020603c4010812b006a0014046800100ca02cc081800b05a20fc402f40a1800a00f404f926b020603dc09480f1004213a40048103025600047bd824f2022068c11687e9248a21fc91981f3203212443ad83df256e1f3a04fc10301ee04a407880210002028439b80a50012027c2e58c11049e12547ef40b3a5da402a050c12901ee040c0788021025600242e58b190e6e027e00084ae807b1cdc07b803d020501fe01d910904a1001639b80f70206001401ec00101e20084094900b1ec200048428f7a80130004805400581ee040c00080090432087c0788021006a001408186af05a201fc9768e7e800b040c01a800509d2008407b810301e2000401e92ed1fd90016010810301ee03c4095800100120864020821f06f6013c046809f005607c411687eb1f7a20fc0028f01202e40641ef834f0626) (q (ReplayFast.packedGroup 6 0x20400080f7000a1e4c4b8801116dd020600080050f2603bc2c585c480ff000403380050f2603ec03ec0450fa1019e002808d01ee1e4c16583b72102018c02e806b00ce01ce19f826b0139019e00287932102011400b806680d70004015900080cf52c42ba80a280c7011400b800b01f252c46838e451a1501160008017000a1e4c37b901f0e560c6471e808316da1ccc13f80f7291a0e6c02e801b001e002c02286bb0d4e48ac3b28139003e0edc1908e3b01f252c45248cd5031a027a00fc00108ae116c4b19061003e066c080404580021bdc0028793203e03dc18c839b04fe0174005800f00361caca468b6d0106005c022845708b601241a8893d020203b2024c75f05961b02022c793000a0c641d0901f04fe017431186f707460e6c1c9801d00162db400b827b00321d7c1018138803300040028793291608040b1804f093a325c32b94b0802f00143c98019203e0c6413f83a10726081c00b40198206014400c86550fa100a636c87d080331e4c1e680f7035e081c081400581ee001400c83cd0f2606bc1178229020600c4103838b00521e4c00c806d035e08bc00283cd05be32b4248833f0206081c06a81ed0502002c13a804f067a20f404e8a2b008a00d403540298f2600640d7822f000a0f3419f8103040e08a401881ed0502002c08486850716405c326867c8033040c01480f7003203c2014c0050f2600a40ba403b862e09fc052402989ce46b200cc00101ee040c01480050f26002c24e803b02ea03d48d684630caa045c2be85710186154402880310032489c0a080a50b4e1b0c09e8eb908c2065c06380491b8e2dd40908dcc8093000434391368077040c01480050f2605d442d866305c21954028403187420e4c1044029800200a43c9810301ee06640ea80311822305c3d78c1280670e841c982068053000401482f50f26034c0244029818600143c9810302ea195400cc3d5244e082435283a10f19001607b8019000a05d200cc001000a040c014808103e211dc01d8019005217142c480050102171c04881030f260b7c117806702264a4c33b828109d214b478b94b080531e4c24182df035e2b94048803b0032040c11780a500520154031809d006613cc33c942b0cb632dc0278219296202e2019c03b0f2608bc24180a50032018c04e8029059e0b7c0d78ae50206019c019844f0cbe058c02780210256173c5a8406780020362031c01900761e4c24180a500aa0b3c00280990cea04e42dc806309e64564033807d0041019e00082b680c7024400c8103000a1e4c032857f00ce197c13c829100c603c2033c00100760f043c9822f003200a40488103195a00140b1804f00c60a44227819701c603cc05c8521005a52c410982f880c70004800868703e205ac0ec8c5480ab017418f82808077019c00c810d007601543c988b1020608bc0028bd10a5a0a0403980f92962018a039c793045e02c408640678032043401d80550f2622c4117800517a214b42798081007a25d419484be80ab040c3c9822f00160a045e8852c807700043c9810d0272197c3ef82ed0cb6179c11782e1058a00640148491020603c408d815d00023edc7d1827d085a30aa014c2eb003a057a00cc1030f260cfc1e78005003207c4014803b0f260cfc1e2809b092201543d787ab1af2368c0d98d5902c6079c04240558f260cfc1e2809b00aa35ec7168329011501563c9822f080612443da85651b4a0ed4822809280771e4c19f83cf0052026c01d8d7103e23844194800b06c613a4273812b1fed00ee000809b007635bc7078329037100ee3d489750f521bb43c9833f078a0f3c0f88029075e120404d822f0806366c6b683550366096c6a68067086e0a446da80cb016e11cc91285bf108233146fe402980e600a45cb87b5172500a63d787ab172100663c98481000a02040148138800b1e4c07b8019007600141e880a104d611f48a5809c800b1e4c00c800500aa00ec061910904a2502a01dc0f700aa1e4c03b803b018501de1e8833e80ab001400c80f70f26015403f80c303921e4c014807680ff1e4c07b8019000a040c03f80cf014a1e4c07b8055046a0f0412882eb05de4aac00e83d7057a110c05d80a2819f1e4c07b8019000a0154061407f87260854a2b809d0036003c06e405585be0f4411980a1067e1c742e383390529001607b879300aa00141e88233067e15c42e340058002033c00c807f05d6007417f805904a208d4081805509ce002c07b808d0dea1e4c33c830f0e220bcc1eb83cb000a0b8c1f7844312c600cc83040cf80aa00643c980c30e660f0c052948d229609fa03fc055039201fc3c980ce80ff015404d80970032065403b405580321e4c02a807f04a6006202ac79301ee0154050878f0185035610882d504f5015627980190f26035412984e700a90356884848f04a21c6a02ac0c3003208541c980f70f260cfc082809c8033015407f801901aa193c06b405580aa04e206bc001020602ce0f890008117000408180d70015015602a865b009e03fc05980190cca1e4c06a81170116379469b8d8d1bb6086410f86d1044a0ecc65b840302220dbc33a884120f23782045c65b009e19943c9808b0f6635347038d9b043208941d88cb71082044445b8675111e382a045c0010cb6013c6ad808b0432100c08a41178a6e13cc9ae41159c42) (ReplayFast.packedGroup 6 0x13422d8459032e011c063938701ca005c24e87bb013e327a00bccaf189e33340f0853480272eec5e087bb0f6a2edc1198bc2801f000400786f7000e03dc0468011020600143c980170272044400d805900b6007c52283930026116c0128196803f19e43af8139008602341e082030bbe182c32e81a100a2007a00bc001001e001c07b8103000a1e4c1008017021200cc9f488b30002111c1478196802f00440138005001e001c07b8103002e13cc229845108760afc0a68163009e04fc5874027800e0044081800500a252c400b845308a210ec0fe8150801f003c1278001000a1e4c0078351011a020449e872b0eca1b9401386c30402031c00380110206100c00b80510c4a22cc22d8447030e07f4027803f0092081c1d78163093a347c69c804b09dd0126000804f000a1e4c1a8808d010224f410080f700b60e9c1d0809d039e2dac3ee8020807f039c17b80db04c9009e002879308a6120c16780fc802f258c22d844703fa013c03b400f800e03dc0468011020600143c981390cf20444075805d0036003c02c805b0016005c026845b024a04c403b801d8002097a00bc0131002066ca1640138dee0eb4103848312c5001e07b808d0022040c002879302ee005c46d8445002604e43a6875f20ce007428280710d8200fc003867902220574305801b001e025c028816d003d001e0008011000a005c0098139003a141403880070ebe419c046874d0d8200fc32c81770f2647cc33a82890bca0a64013807a807f0004081867702ba182c028803e803b0004008801320ce005c00286590ebe111422b879301ee236c0468103002a007433d826f0486012483080a900a201ac01fc05320021a1c01f404982ee0234002879301fa4e1c4d587d0803b000409c8177000a1e4c08891f30cea0f0410190612656179200ac00102ee03dc00d800f012e05b45b740138002001400b844508ae05dc07b808d00221e4c1a880810432022411a8253004e007400a893d0222040400940178002005c07b808d002200143c9804906a2020402781fd07de094c3978441127a018a024c0010022005c075825e802f00443c9801700ce012400480450cba043c3888676809300040338017011a004408180050f261bdc3958765027219740248025083221748f9864709d2002c03bc07700f234dc0568d1880f30ccc25b4077993e32441958c968093000432e8139000a1cac37b81030b1216f402a853d0016014402440678002005c0bb80f70022040c00287930d4a1b8c37286d90ebe117403183ef001244241a18163038a006c0dc809d046e19d405d82f7003100260048d3d1abe1edc6ae4063800205dc830932b0112019c03c4017800205dc07b8005089a005c8308063008a1b8c07e83cf00e6019e00d800f0201018e00080f7002e41843c9806d000a11340bb808d0022040c09c865d0e9a3c7c167822901fa0f34282853d00d6012602987d52001011600087930682001200bc79301ee01b4002843b02ee023400881f7004a020400b86d900ee05c200bc001000a0044046879301ee01b421d817703ee009400b8340804b197405481a50831005e0008793000a522c21d817703ee0abc0ab80f7035e01b4226808d0206100c36186e3002e070c1d783cd079e00946af8d451aa634a45ab8ca50ac607c49f14025804a01145a78d2d031e3502022c3711082485c42b88e511a62d2c64a8d3103e21b22012cb49192634746908d270ac607c41bf88d2802f001421d817703ee0abc0ab844d01ee004408184030f260eec0ac802500360274153807303da0b3c1d7804500922d246498c591a4207640668016809301245a78c9918be0764065801680930dc4420884910ae47b44698c5b169627d4698404598ca35146948b57194a03440ec801784fa4132008c1030002005c02280f70022012427484f3001600f4031827d023642c2031c00519e24dec67b8cb90f3a33ca024c00100d652c401f86870d0a44e201fc0c1000900460008045002e00143c980f700fa004401f948b009213a40008081072a00143c9862301f6195a024c001007e02043c9800529160d4400b804501ee01f400883950c3a012400580f92962041c67d4049800200143c984e7143601c43e882fb08a611341e78ff701fa051a01fc04501ee01f4008808d000a1e4c3a6875f007e196409c85890d820a8c2f085df00920174273817f0e321f442dd843b013a0b0401b4049800a00fc32c8017008a03dc03e874d011a04e42c482a300d652c400880f900c6342c1e880c5008d00fe002875f0e9a005c02280f700fa00441ca879300ce0f2c1e883d7007e1c6403594b109ce188407c80850092116c4b18b3f26f6079c08f4085811a026c01b88270b89012600094b1023e12746538cdb19a232bc6698c970cda089c872403f802e011407b807d0022019c1e883cb000a13cc01f803709d2002c32482f500920c84051807f8002173c7f9404980021d3404680f708b601244b185e521524cac830406780ce197203ec7930dea01b43e84011800a1e4c37d801080cf1e4c07b8067000900463c980f7000a0044033c8db00f900460228011003a019c03f87d100e703dc3c9807281030004002879314ed01fe00080050f2603ea008c08d01ee0114002879300ce01fc229844d08760cfc135817b03ee0274027801b001e))) (q (ReplayFast.packedGroup 6 0x78c04d8b2c8027124400787170f9e00240a281630206139c00584950aa2031c008802d078e07ac5b280291721003e00080090206139c005849125b602340b181d7001e005400f80270f9a490407a80310412014402d83a704c20fd404a85a7004a004c191857d005607ac0f28d4d07c230ba015c16303ae00ac5c281e9163500ae000824b0332116c5a9401382c635b40f481eb0025009610e81630926125424d80c706620cac01781e903d600cc012802b04962d1a012c32b043a058c24984950936031c11d823f006e0db4012824b16b100de0028841108e240445a87790eee1a0c333869d0d2a17ac6ba403397de092c5b0402f800a35cc68b8d6b0476199c39d8d60804f002400a801f001e058c08184e7001612542a880c70f7e009c0178331065600cc6b78d17005208ec6b040338012040c2a880c702c607ac00c8d1b168e00a40748d12805f002406385510206009c0b18495005a07ac00c802f0646451c5ae802901d2358a017c0c71ab22d4c01480e91a4900b60b184951c1e35b401483231b3608ec6a6402782c6009c11d802b005a07a46b683231a9900b65f4832317b100ae0b1833106562f240f48d16804f058c24a8027065600940148d6f03d22faa012c02502c5009e0b180270052366c0f48bf6804f009c0b14029800a27845108625043a0142013cc4103d2383a012cd6103d22f8200fc10309e6062200ac00f0206139c005849125b600543e68011091a005c04d816303d2078c0128009011a007c04c824b04d24e1a012c09b17520ccc5cc401182c6040c273800b092a1244008401988b6008a00ac00f02c6040c273800b092a124400c8011802a07a44b1802308b601dc1968010804700047ec401982c6040c273800b0922008c00c81df0afa01ba011c09b0206139c005857d003f058c0f581e30045003e08184e7001612443e78713001e062424887cb091a1f3c38992db001202340b1849b092a005c0f481e303d6026404d801f00472cb41998b1e803f00142a880c7270e4b5413482b504962e8c5ce85151759005e00b801980320ccc00dc09b1901006604d8c50802f002404681630922077c0ed806f270e016c134824b17760ccc617400f89221f3c38987cb09ce058c081800b001e123c018810b03c6005600a8333065632a200acd6d064e33c2009cbe904962d72007c00f011a124496d82d302c6040c3e7870d0e261f2c00481d700260824028805b04c201041fa802d150a02f43be86c1132e0432009c00f09221f3c38687cb25b6002404680130a321df414286c1042e04d2009c00f09221f2c09c86792631003e000808d09224b6c16984e70f9e1c4c009800f074e07040c2861e802712443e585bd0271003e007849125b602341d682d302c61f3c38687cb03ae02540b0869927be11a430a86c080230c8c1988caa801f12442b887ce80130024279800101b2058c000811a80130004800800102c6040c003802b092a00240918f5a8013043411687e50002207c0f880351fb22f547db80010eb23c8432d82c505c2179c9e68fa2800f000480380058f26001c08180f701e208bc182800901220014312868703e2014466a40058002001407b810301e2003c2e781d3200100160008009000a001c3c9876b04da213409c865d043602fc02f400f8002001c3c980f7020603c41828005001e020c057400f80021e4c00380f7045e001413680290ed1002600080f7020603c4004811b08ee000407b810301e200247ff85cd0372001c3c98305045e0182004c0010372001c7ec80f7020603c400287930ed617640538fb709e6139c16490011fce1a1c0f88022800f000480180f7000a0024226800705c2003c00880090f2606bc656806d000e001421d8d93089a0b843a685f50c7e004c08182cb0072021c06f9288802717d401780c8802300040048793195a01b4002843b089a114c003874d21c6004431f801302723c7c2828507059e39aa009c00521c61e4c656806d1b262db409c82cb0072141401e8087002a24ca007c37527fe01ca004c0071286002400382e1000a1e4c04680f7027200440a5800f0dea216c29b908100722634944924b006e060404e400f801e1f42008c7d9000d003e081808d000a1e4c37b901f063200ec0188ddd131a04e2004c00705c200143c981390cba0234833898d0192023c4ce830b1499001e002801102060234003800f002604e43a6875f0cf619dc04c8243002e002422b845b0032182c0288053178e2f043d28bb68033094c33b85e304de419c08180050f261b04282850b005a010c07e938713562522004c017001e0044009867704a6001432e81a50c86007400440178022003c0098677000a068432281a48027003c0088007000a094c10c804f0026114c0228bd917be1b643ce8bda80270004129804f0f26001407d8008801f00040088007012203dc08180050f26003c11a86750026522c1008219009e058c24e801700a252c40a8804d0031005e07b879309e6456403f81ed1a69004e0008011000e02440078793000a47cc04d86f701ee023408181390ebe16241018017076e270c27988db08ae116c0cd88b326563a7c32a83d7028e004c05d827d215d005e0008011000e024400780f70f2600148f981390136015412183850782169c11b82350dee0234081840300a2014c03285510026) (q (ReplayFast.packedGroup 5 0x40f8800500361974162800f006a08143f587e3107e21ec008934509b9001600d80350012169c00081f1021a000c27384f3001a001c00782050fca0054002801d0ffd001e0038003021a13cc2738e1d0ef604e483380090b4e003401080130b1e003c01a8009000203dc07882050fca00540118019101642da006c13904ae08d400680268013002400b8003000e13cc273828d0035002600080f701e20434001800709ce002c0148009003e196c0098739006a003c00b80150046081401687e500322184259401f801204340d48006801300c400081f10006043400384f301ee2f5432d84ed003e0094028863519720022014c0310006043400384f309ce00a400b8519005d00a601880f701e204340018007003606a400b825509e6139c07b83c10efe4964070802b04de026c33f8029017500c6000800309e61be41cc83a90dea082417d401b8002000c273800f003600d41154001800613cc000402f97aa196c145802f11964daa001c003021900be04681b080030004800402d8002015a015c00100e900a60469386804f000442e4025800238e2010c08d0c7d00260048bb6803f00040ce401b8002401200cc0011ee9005e0008ffe802b00047db401180120cd2007c0011fcd00160008fa28007047c002808d0002000c26b80211cf6401c01a92ed1ffe0d1405380650eb202d2001c0011fce001400084e900d6003c1768021200e047c001801524b22f5480282f11f6d003e0008005200e03dc0788011001e0082008c0010165003e004800100d60a5c94087eb107e0cd4162800f1e423f62007c0090002023419a840302b60b240348fb68013000400480170022040c003800f092200640328a512005006602e80190219004600081030036002c2488011002e058c09580071f463f9c0018b5b20061f945ea8759105e3edc9718e2b2009006e00080110206005c003816303723e8c13e84e92502400c12387e517aa207c7db825f185500661bd87591836061c5ea81c7288d005e0078163002b0004053811a80270b8479040118042003e0008005200e00240818551018e058c24884e70016125400781450e2e1f3c009832b002a00441e3801703d635bc0148d60802f2d7c0148b58802b002408184e70016004c19983310922003c38b87cf028a058c24a92db0aa2031c00a801703d2078c00f801b161a0064055401b878e00a400d401f81362cba00dc09b1645005e00a8009028a0e4c0b18495020615440638017170e0f1c0148b62802b0e4c0b184950012040c2a880c703d6077c00b83c70136320c0148c6e80270024007814502c6004c00a81eb03be006a00ac163170a) (ReplayFast.packedGroup 0 0x206043400184e70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41685 : (runProg 6 (evenMask 217) (s41685,get4 s41685 0) p41685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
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
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h98 h103 h104 h112 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u100 := (R (R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112) u120 120)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s41685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R (R (R Z7023 u6 6) u46 46) u70 70),(R u1 Z3 1)⟩,⟨(R u72 Z814 72),Z4362,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1499,(R Z5131 u112 112),Z1499,Z1499⟩,⟨(R Z2592 u98 98),(R Z5828 u120 120),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3647,Z7302,(R u100 (R u72 Z185 72) 100)⟩,⟨Z1005,Z4550,Z1005,Z1005⟩,⟨(R u91 Z1585 91),(R (R Z5294 u112 112) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2864,(R (R Z6086 u6 6) u70 70),Z2864,Z2864⟩⟩,⟨⟨Z510,Z3881,(R Z7654 u46 46),Z510⟩,⟨Z1183,Z4724,Z1183,Z1183⟩,⟨(R u57 Z2067 57),(R Z5408 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3073,Z6778,Z3073,Z3073⟩⟩,⟨⟨Z698,Z4188,Z698,Z698⟩,⟨Z1354,Z5033,Z1354,Z1354⟩,⟨(R u101 Z2304 101),(R Z5594 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3246,(R (R Z6932 u6 6) u70 70),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7049,(R u65 Z28 65)⟩,⟨Z894,Z4422,Z894,Z894⟩,⟨Z1515,Z5163,Z1515,Z1515⟩,⟨Z2645,(R Z5858 u120 120),Z2645,Z2645⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3754,Z7378,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1040,Z4620,Z1040,Z1040⟩,⟨Z1628,Z5324,Z1628,Z1628⟩,⟨(R u57 Z2929 57),(R Z6282 u54 54),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z570,Z4078,(R Z7786 u46 46),Z570⟩,⟨Z1202,Z4922,Z1202,Z1202⟩,⟨Z2159,Z5434,Z2159,Z2159⟩,⟨Z3103,(R Z6875 u54 54),Z3103,Z3103⟩⟩,⟨⟨Z726,(R Z4238 u120 120),Z726,Z726⟩,⟨(R u91 Z1387 91),Z5062,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z5644,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3271,(R (R Z6952 u6 6) u70 70),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R Z7167 u54 54),(R u65 Z69 65)⟩,⟨Z923,Z4470,Z923,Z923⟩,⟨Z1533,(R Z5187 u120 120),Z1533,Z1533⟩,⟨(R Z2673 u36 36),Z6002,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,Z7469,(R u65 Z447 65)⟩,⟨(R Z1093 u117 117),(R (R Z4658 u112 112) u120 120),(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨Z1653,(R Z5356 u112 112),Z1653,Z1653⟩,⟨(R u121 Z2945 121),(R (R Z6661 u46 46) u54 54),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z604,Z4116,(R Z7846 u54 54),Z604⟩,⟨Z1229,Z4949,Z1229,Z1229⟩,⟨Z2207,Z5475,Z2207,Z2207⟩,⟨(R (R Z3183 u46 46) u54 54),(R (R Z6896 u6 6) u70 70),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨Z761,Z4278,Z761,Z761⟩,⟨(R u27 Z1403 27),(R Z5084 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2429 u103 103) u112 112),(R Z5704 u120 120),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3294,(R (R Z6970 u6 6) u70 70),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3599,(R Z7221 u46 46),(R u65 Z130 65)⟩,⟨(R u91 Z964 91),Z4512,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1549,Z5214,Z1549,Z1549⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z6046 u6 6) u70 70),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z491,Z3854,Z7551,Z491⟩,⟨Z1139,Z4690,Z1139,Z1139⟩,⟨(R u100 Z1800 100),Z5387,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u121 Z2977 121),(R (R (R Z6725 u6 6) u46 46) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4154,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4978,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2236,(R Z5514 u112 112),Z2236,Z2236⟩,⟨Z3203,(R (R (R Z6914 u6 6) u54 54) u70 70),Z3203,Z3203⟩⟩,⟨⟨Z784,Z4314,Z784,Z784⟩,⟨Z1461,Z5102,Z1461,Z1461⟩,⟨(R u121 Z2523 121),(R Z5743 u120 120),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3341,(R (R Z6990 u6 6) u70 70),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R (R Z7027 u6 6) u70 70),(R u1 Z10 1)⟩,⟨(R Z826 u112 112),Z4370,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1503,Z5136,Z1503,Z1503⟩,⟨Z2616,(R Z5842 u112 112),Z2616,Z2616⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3710,(R Z7326 u46 46),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1016,(R Z4596 u112 112),Z1016,Z1016⟩,⟨(R u91 Z1592 91),(R Z5303 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z6094 u6 6) u70 70),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u27 Z522 27),Z3885,Z7671,(R u27 Z522 27)⟩,⟨Z1188,Z4732,Z1188,Z1188⟩,⟨(R u121 Z2106 121),(R Z5413 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3077,Z6804,Z3077,Z3077⟩⟩,⟨⟨Z704,Z4198,Z704,Z704⟩,⟨Z1358,(R Z5040 u112 112),Z1358,Z1358⟩,⟨(R u101 Z2313 101),Z5600,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3258,(R (R Z6937 u6 6) u70 70),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,Z7067,(R u65 Z32 65)⟩,⟨Z904,Z4436,Z904,Z904⟩,⟨Z1519,Z5169,Z1519,Z1519⟩,⟨Z2649,(R Z5865 u120 120),Z2649,Z2649⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3760,Z7388,(R u104 (R u72 Z397 72) 104)⟩,⟨Z1053,Z4628,Z1053,Z1053⟩,⟨Z1635,(R Z5333 u112 112),Z1635,Z1635⟩,⟨(R u121 Z2933 121),(R Z6522 u54 54),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z582,Z4090,(R Z7822 u46 46),Z582⟩,⟨Z1208,Z4929,Z1208,Z1208⟩,⟨Z2166,Z5442,Z2166,Z2166⟩,⟨(R u57 Z3118 57),Z6880,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z735,Z4248,Z735,Z735⟩,⟨(R u91 Z1391 91),(R Z5069 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,(R Z5656 u112 112),Z2388,Z2388⟩,⟨Z3275,(R (R (R Z6956 u6 6) u54 54) u70 70),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,Z7184,(R u1 Z90 1)⟩,⟨Z927,Z4484,Z927,Z927⟩,⟨Z1537,Z5191,Z1537,Z1537⟩,⟨(R u100 Z2681 100),(R Z6018 u54 54),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z463,Z3824,(R Z7483 u54 54),Z463⟩,⟨Z1097,(R Z4666 u112 112),Z1097,Z1097⟩,⟨Z1657,Z5362,Z1657,Z1657⟩,⟨(R u57 Z2949 57),(R Z6678 u54 54),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z610,Z4126,Z610,Z610⟩,⟨(R u72 Z1235 72),Z4953,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2219,Z5487,Z2219,Z2219⟩,⟨Z3188,(R (R Z6900 u6 6) u70 70),Z3188,Z3188⟩⟩,⟨⟨Z770,(R Z4288 u112 112),Z770,Z770⟩,⟨(R u91 Z1423 91),Z5088,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2441,Z5722,Z2441,Z2441⟩,⟨(R Z3312 u120 120),(R (R (R Z6976 u6 6) u46 46) u70 70),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3616,(R Z7242 u46 46),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z973 91),Z4524,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨Z2813,(R (R Z6056 u6 6) u70 70),Z2813,Z2813⟩⟩,⟨⟨Z497,Z3861,(R Z7565 u54 54),Z497⟩,⟨(R Z1146 u70 70),Z4698,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5393 u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u121 Z2981 121),(R (R Z6729 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z660,(R Z4162 u112 112),Z660,Z660⟩,⟨Z1325,Z4989,Z1325,Z1325⟩,⟨(R Z2249 u36 36),(R Z5538 u120 120),(R Z2249 u36 36),(R Z2249 u36 36)⟩,⟨Z3207,(R (R Z6918 u6 6) u70 70),Z3207,Z3207⟩⟩,⟨⟨Z793,Z4322,Z793,Z793⟩,⟨Z1472,(R Z5111 u120 120),Z1472,Z1472⟩,⟨(R u34 Z2557 34),Z5750,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3355,(R (R Z7004 u6 6) u70 70),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3447,(R (R (R Z7031 u6 6) u54 54) u70 70),(R u65 Z20 65)⟩,⟨(R u65 Z862 65),Z4390,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1507,(R Z5141 u112 112),Z1507,Z1507⟩,⟨Z2627,(R (R Z5848 u112 112) u120 120),Z2627,Z2627⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3718,Z7338,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1027,Z4604,Z1027,Z1027⟩,⟨Z1606,Z5313,Z1606,Z1606⟩,⟨(R (R Z2885 u40 40) u54 54),Z6134,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R u91 Z548 91),Z4052,(R Z7679 u54 54),(R u91 Z548 91)⟩,⟨Z1194,Z4908,Z1194,Z1194⟩,⟨(R u34 Z2131 34),Z5417,(R u34 Z2131 34),(R u34 Z2131 34)⟩,⟨Z3094,Z6816,Z3094,Z3094⟩⟩,⟨⟨Z713,Z4208,Z713,Z713⟩,⟨(R u91 Z1378 91),(R Z5051 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z5607,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3263,(R (R Z6942 u6 6) u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,Z7114,(R u1 Z37 1)⟩,⟨Z910,Z4448,Z910,Z910⟩,⟨Z1524,(R Z5175 u112 112),Z1524,Z1524⟩,⟨Z2656,(R Z5871 u120 120),Z2656,Z2656⟩⟩,⟨⟨Z406,Z3764,(R Z7405 u46 46),Z406⟩,⟨(R (R Z1067 u5 5) u53 53),Z4638,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1642,Z5343,Z1642,Z1642⟩,⟨(R u121 Z2937 121),(R Z6630 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z589,Z4098,(R Z7833 u46 46),Z589⟩,⟨Z1216,Z4937,Z1216,Z1216⟩,⟨Z2170,Z5451,Z2170,Z2170⟩,⟨(R u121 Z3143 121),(R (R Z6886 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z740,Z4256,Z740,Z740⟩,⟨(R u27 Z1395 27),Z5073,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z5676 u120 120),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3279,(R (R Z6960 u6 6) u70 70),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7197,(R u65 Z115 65)⟩,⟨Z931,Z4492,Z931,Z931⟩,⟨Z1541,(R Z5201 u112 112),Z1541,Z1541⟩,⟨Z2688,(R (R Z6030 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨Z478,Z3829,(R Z7495 u46 46),Z478⟩,⟨Z1123,Z4674,Z1123,Z1123⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5367,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2953 57),(R (R Z6715 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z615,Z4134,Z615,Z615⟩,⟨(R u72 Z1244 72),(R Z4959 u112 112),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2223,(R Z5493 u112 112),Z2223,Z2223⟩,⟨Z3195,(R (R Z6904 u6 6) u70 70),Z3195,Z3195⟩⟩,⟨⟨Z774,Z4296,Z774,Z774⟩,⟨(R u91 Z1427 91),Z5093,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2456 u40 40) u46 46),(R Z5733 u112 112),(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,⟨Z3317,(R (R Z6980 u6 6) u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3632,(R Z7279 u46 46),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z982 91),Z4532,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1560 27),Z5244,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z6073 u6 6) u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z501,Z3866,(R Z7585 u54 54),Z501⟩,⟨Z1152,Z4708,Z1152,Z1152⟩,⟨(R u100 Z1854 100),(R (R Z5399 u112 112) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6747,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z668,Z4172,Z668,Z668⟩,⟨Z1330,Z5004,Z1330,Z1330⟩,⟨(R u100 Z2257 100),(R Z5570 u112 112),(R u100 Z2257 100),(R u100 Z2257 100)⟩,⟨Z3211,(R (R Z6923 u6 6) u70 70),Z3211,Z3211⟩⟩,⟨⟨(R Z801 u8 8),(R Z4342 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1482,Z5115,Z1482,Z1482⟩,⟨Z2574,Z5793,Z2574,Z2574⟩,⟨Z3384,(R (R Z7008 u6 6) u70 70),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R (R (R Z7035 u6 6) u54 54) u70 70),(R u65 Z24 65)⟩,⟨(R u65 Z875 65),Z4410,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1511,Z5147,Z1511,Z1511⟩,⟨Z2639,(R Z5852 u112 112),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z332 72),Z3726,Z7352,(R u72 Z332 72)⟩,⟨Z1036,Z4612,Z1036,Z1036⟩,⟨Z1622,Z5318,Z1622,Z1622⟩,⟨(R u57 Z2917 57),(R Z6210 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4062,(R Z7727 u54 54),(R u91 Z557 91)⟩,⟨Z1198,(R Z4914 u112 112),Z1198,Z1198⟩,⟨Z2147,(R Z5427 u120 120),Z2147,Z2147⟩,⟨Z3099,Z6868,Z3099,Z3099⟩⟩,⟨⟨(R Z721 u70 70),Z4224,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1382 91),Z5057,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,(R Z5625 u112 112),Z2365,Z2365⟩,⟨Z3267,(R (R Z6946 u6 6) u70 70),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3545,(R Z7142 u54 54),(R u34 (R u1 Z44 1) 34)⟩,⟨Z918,Z4458,Z918,Z918⟩,⟨Z1529,Z5180,Z1529,Z1529⟩,⟨Z2665,Z5966,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z434 65),Z3786,Z7439,(R u65 Z434 65)⟩,⟨Z1073,Z4648,Z1073,Z1073⟩,⟨Z1648,Z5349,Z1648,Z1648⟩,⟨(R u121 Z2941 121),Z6640,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z595,(R Z4108 u120 120),(R Z7838 u46 46),Z595⟩,⟨(R Z1225 u8 8),Z4944,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2197,Z5461,Z2197,Z2197⟩,⟨Z3158,(R (R Z6890 u6 6) u70 70),Z3158,Z3158⟩⟩,⟨⟨Z753,Z4266,Z753,Z753⟩,⟨(R u27 Z1399 27),Z5079,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2420,(R Z5698 u120 120),Z2420,Z2420⟩,⟨Z3283,(R (R Z6966 u6 6) u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R Z7209 u46 46),(R u65 Z125 65)⟩,⟨Z935,Z4502,Z935,Z935⟩,⟨Z1545,Z5209,Z1545,Z1545⟩,⟨Z2797,(R (R Z6038 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z485,Z3833,(R Z7519 u54 54),Z485⟩,⟨Z1130,Z4682,Z1130,Z1130⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z5371,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2973 121),(R (R Z6719 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,Z4142,Z621,Z621⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4966,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2229,(R Z5503 u120 120),Z2229,Z2229⟩,⟨Z3199,(R (R Z6910 u6 6) u70 70),Z3199,Z3199⟩⟩,⟨⟨Z778,Z4304,Z778,Z778⟩,⟨Z1447,(R Z5098 u120 120),Z1447,Z1447⟩,⟨(R (R Z2461 u40 40) u46 46),(R Z5737 u112 112),(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3331,(R (R (R Z6986 u6 6) u46 46) u70 70),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3641,(R Z7287 u54 54),(R u100 Z176 100)⟩,⟨Z993,Z4542,Z993,Z993⟩,⟨(R u27 Z1571 27),(R Z5261 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z6078 u6 6) u46 46) u70 70),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z506,Z3875,(R Z7619 u46 46),Z506⟩,⟨Z1170,(R Z4716 u120 120),Z1170,Z1170⟩,⟨(R u100 (R Z1868 u98 98) 100),Z5403,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6763,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z672,Z4180,Z672,Z672⟩,⟨Z1347,(R Z5022 u112 112),Z1347,Z1347⟩,⟨(R u100 Z2264 100),(R Z5581 u120 120),(R u100 Z2264 100),(R u100 Z2264 100)⟩,⟨Z3236,(R (R Z6928 u6 6) u70 70),Z3236,Z3236⟩⟩,⟨⟨Z806,(R Z4354 u120 120),Z806,Z806⟩,⟨Z1494,Z5124,Z1494,Z1494⟩,⟨Z2585,Z5806,Z2585,Z2585⟩,⟨Z3390,(R (R (R Z7019 u6 6) u54 54) u70 70),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R (R (R (R Z7024 u6 6) u46 46) u54 54) u70 70),(R u1 Z5 1)⟩,⟨Z815,Z4364,Z815,Z815⟩,⟨Z1500,Z5132,Z1500,Z1500⟩,⟨(R Z2593 u98 98),Z5829,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3649,(R Z7304 u54 54),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1008,Z4552,Z1008,Z1008⟩,⟨(R u91 Z1586 91),(R Z5295 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2866,(R (R Z6088 u6 6) u70 70),Z2866,Z2866⟩⟩,⟨⟨Z511,Z3882,(R Z7667 u46 46),Z511⟩,⟨Z1184,Z4726,Z1184,Z1184⟩,⟨(R u121 Z2093 121),Z5409,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3074,(R Z6787 u46 46),Z3074,Z3074⟩⟩,⟨⟨Z700,Z4190,Z700,Z700⟩,⟨Z1355,(R Z5036 u112 112),Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z5595,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3251,(R (R Z6933 u6 6) u70 70),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7056,(R u65 Z29 65)⟩,⟨Z896,Z4424,Z896,Z896⟩,⟨Z1516,Z5164,Z1516,Z1516⟩,⟨Z2646,(R Z5859 u120 120),Z2646,Z2646⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3756,(R Z7383 u46 46),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1041,(R Z4622 u112 112),Z1041,Z1041⟩,⟨Z1629,Z5325,Z1629,Z1629⟩,⟨(R u121 Z2930 121),(R Z6390 u54 54),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z576,Z4080,(R Z7788 u54 54),Z576⟩,⟨Z1203,Z4924,Z1203,Z1203⟩,⟨Z2162,(R Z5436 u112 112),Z2162,Z2162⟩,⟨Z3105,Z6876,Z3105,Z3105⟩⟩,⟨⟨Z728,(R Z4240 u120 120),Z728,Z728⟩,⟨(R u91 Z1388 91),Z5064,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u102 102),(R Z5647 u120 120),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3272,(R (R (R Z6953 u6 6) u46 46) u70 70),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3564,Z7173,(R (R Z87 u70 70) u98 98)⟩,⟨Z924,Z4472,Z924,Z924⟩,⟨Z1534,(R Z5188 u120 120),Z1534,Z1534⟩,⟨Z2675,Z6012,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z450 65),Z3820,(R Z7474 u46 46),(R u65 Z450 65)⟩,⟨(R Z1094 u117 117),(R (R Z4660 u112 112) u120 120),(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z1654,Z5358,Z1654,Z1654⟩,⟨Z2946,(R (R Z6662 u46 46) u54 54),Z2946,Z2946⟩⟩,⟨⟨Z606,Z4120,(R Z7849 u54 54),Z606⟩,⟨(R u72 Z1230 72),Z4950,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2211,Z5478,Z2211,Z2211⟩,⟨(R (R Z3184 u46 46) u54 54),(R (R Z6897 u6 6) u70 70),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨Z764,Z4280,Z764,Z764⟩,⟨(R u27 Z1404 27),Z5085,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2430 u103 103) u112 112),Z5705,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3297,(R (R Z6971 u6 6) u70 70),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z7223,Z139⟩,⟨(R u91 Z967 91),Z4518,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1550,(R Z5215 u112 112),Z1550,Z1550⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6050 u6 6) u70 70),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z492,Z3858,(R Z7553 u46 46),Z492⟩,⟨(R Z1142 u70 70),Z4692,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u100 Z1801 100),Z5389,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u121 Z2978 121),(R (R Z6726 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4156,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1307,(R Z4984 u112 112),Z1307,Z1307⟩,⟨Z2239,(R Z5517 u120 120),Z2239,Z2239⟩,⟨Z3204,(R (R Z6915 u6 6) u70 70),Z3204,Z3204⟩⟩,⟨⟨Z787,Z4316,Z787,Z787⟩,⟨Z1467,Z5103,Z1467,Z1467⟩,⟨(R u121 Z2529 121),(R Z5747 u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3351,(R (R Z6991 u6 6) u70 70),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R (R (R Z7028 u6 6) u54 54) u70 70),(R u1 Z15 1)⟩,⟨Z830,Z4374,Z830,Z830⟩,⟨Z1504,Z5137,Z1504,Z1504⟩,⟨Z2621,(R (R Z5843 u112 112) u120 120),Z2621,Z2621⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3713,Z7331,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1019,Z4598,Z1019,Z1019⟩,⟨(R u91 Z1596 91),Z5304,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2881 u54 54),(R (R Z6096 u6 6) u70 70),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u27 Z531 27),Z3886,(R Z7673 u46 46),(R u27 Z531 27)⟩,⟨Z1189,Z4904,Z1189,Z1189⟩,⟨(R u121 Z2109 121),(R Z5414 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3089,Z6805,Z3089,Z3089⟩⟩,⟨⟨Z707,Z4202,Z707,Z707⟩,⟨(R u27 Z1368 27),(R Z5041 u112 112),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2316 101),(R Z5601 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3259,(R (R Z6939 u6 6) u70 70),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,Z7075,(R u65 Z33 65)⟩,⟨Z906,(R Z4442 u112 112),Z906,Z906⟩,⟨Z1520,Z5171,Z1520,Z1520⟩,⟨Z2651,Z5866,Z2651,Z2651⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3761,(R Z7389 u54 54),(R u104 (R u72 Z398 72) 104)⟩,⟨(R Z1063 u5 5),Z4632,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1636,(R Z5336 u120 120),Z1636,Z1636⟩,⟨(R u121 Z2934 121),(R Z6580 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z583,Z4092,(R Z7824 u54 54),Z583⟩,⟨Z1210,(R Z4930 u112 112),Z1210,Z1210⟩,⟨(R Z2167 u98 98),Z5443,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z3132 121),Z6883,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z737,Z4250,Z737,Z737⟩,⟨(R u91 Z1392 91),Z5070,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,(R Z5659 u120 120),Z2389,Z2389⟩,⟨Z3276,(R (R Z6957 u6 6) u70 70),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,(R Z7185 u54 54),(R u1 Z91 1)⟩,⟨Z928,(R Z4486 u112 112),Z928,Z928⟩,⟨Z1538,Z5192,Z1538,Z1538⟩,⟨Z2682,Z6024,Z2682,Z2682⟩⟩,⟨⟨Z471,Z3825,Z7484,Z471⟩,⟨Z1100,(R Z4668 u112 112),Z1100,Z1100⟩,⟨Z1658,Z5364,Z1658,Z1658⟩,⟨(R u57 Z2950 57),(R Z6690 u54 54),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z612,Z4128,Z612,Z612⟩,⟨Z1238,Z4954,Z1238,Z1238⟩,⟨Z2220,(R Z5488 u112 112),Z2220,Z2220⟩,⟨Z3192,(R (R Z6901 u6 6) u70 70),Z3192,Z3192⟩⟩,⟨⟨Z771,Z4290,Z771,Z771⟩,⟨(R u91 Z1424 91),Z5089,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2442,(R Z5725 u112 112),Z2442,Z2442⟩,⟨(R (R Z3314 u112 112) u120 120),(R (R Z6977 u6 6) u70 70),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3617,Z7244,(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z977 91),(R Z4526 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1554 27),(R Z5231 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2815,(R (R Z6058 u6 6) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z498,Z3862,Z7571,Z498⟩,⟨(R Z1147 u70 70),Z4700,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5394,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2982 121),(R (R Z6730 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z663,(R Z4164 u112 112),Z663,Z663⟩,⟨Z1327,(R Z4998 u120 120),Z1327,Z1327⟩,⟨(R u100 Z2251 100),(R Z5567 u112 112),(R u100 Z2251 100),(R u100 Z2251 100)⟩,⟨Z3208,(R (R Z6919 u6 6) u70 70),Z3208,Z3208⟩⟩,⟨⟨Z796,Z4324,Z796,Z796⟩,⟨Z1475,Z5112,Z1475,Z1475⟩,⟨(R Z2563 u54 54),Z5751,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3357,(R (R Z7005 u6 6) u70 70),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R (R Z7032 u6 6) u70 70),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),(R Z4394 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1508,(R Z5144 u120 120),Z1508,Z1508⟩,⟨Z2632,(R (R Z5849 u112 112) u120 120),Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3719,(R Z7340 u54 54),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1028,(R Z4606 u120 120),Z1028,Z1028⟩,⟨Z1614,Z5314,Z1614,Z1614⟩,⟨(R u57 Z2914 57),(R Z6158 u54 54),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4054,Z7683,(R u91 Z550 91)⟩,⟨Z1195,Z4909,Z1195,Z1195⟩,⟨(R u34 Z2132 34),Z5418,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z3095,Z6817,Z3095,Z3095⟩⟩,⟨⟨Z716,Z4210,Z716,Z716⟩,⟨(R u91 Z1379 91),(R Z5052 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,(R Z5618 u112 112),Z2325,Z2325⟩,⟨Z3264,(R (R (R Z6943 u6 6) u54 54) u70 70),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R Z7115 u54 54),(R u1 Z38 1)⟩,⟨Z911,Z4452,Z911,Z911⟩,⟨Z1525,(R Z5176 u112 112),Z1525,Z1525⟩,⟨Z2658,Z5872,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z411 1),Z3776,(R Z7408 u54 54),(R u1 Z411 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4640,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1645,(R Z5345 u112 112),Z1645,Z1645⟩,⟨(R u121 Z2938 121),Z6634,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z590,Z4100,(R (R Z7834 u46 46) u54 54),Z590⟩,⟨Z1219,Z4939,Z1219,Z1219⟩,⟨Z2175,Z5455,Z2175,Z2175⟩,⟨(R u121 Z3144 121),(R (R Z6887 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z747,Z4258,Z747,Z747⟩,⟨(R u27 Z1396 27),Z5074,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z5683 u120 120),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3280,(R (R Z6962 u6 6) u70 70),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,(R Z7199 u54 54),(R u65 Z116 65)⟩,⟨Z932,Z4496,Z932,Z932⟩,⟨Z1542,Z5203,Z1542,Z1542⟩,⟨(R u100 Z2689 100),(R (R Z6032 u6 6) u70 70),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z481,Z3830,(R Z7498 u54 54),Z481⟩,⟨Z1125,Z4676,Z1125,Z1125⟩,⟨(R u38 (R u34 Z1729 34) 38),Z5368,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u57 Z2954 57),(R (R Z6716 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z616,Z4136,Z616,Z616⟩,⟨(R Z1249 u120 120),(R Z4962 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2224,Z5498,Z2224,Z2224⟩,⟨Z3196,(R (R Z6905 u6 6) u70 70),Z3196,Z3196⟩⟩,⟨⟨Z775,(R Z4298 u120 120),Z775,Z775⟩,⟨(R u91 Z1428 91),(R Z5095 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2458 u46 46),(R (R Z5734 u112 112) u120 120),(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3319,(R (R Z6981 u6 6) u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3633,(R (R Z7280 u46 46) u54 54),(R u72 Z172 72)⟩,⟨Z985,Z4536,Z985,Z985⟩,⟨(R u27 Z1564 27),Z5247,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z6074 u6 6) u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z503,Z3868,Z7587,Z503⟩,⟨Z1158,(R Z4710 u120 120),Z1158,Z1158⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5400 u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6753,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z669,(R Z4174 u120 120),Z669,Z669⟩,⟨Z1331,(R Z5005 u112 112),Z1331,Z1331⟩,⟨(R u100 Z2258 100),(R Z5571 u112 112),(R u100 Z2258 100),(R u100 Z2258 100)⟩,⟨Z3219,(R (R Z6925 u6 6) u70 70),Z3219,Z3219⟩⟩,⟨⟨(R Z802 u8 8),(R Z4344 u112 112),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1483,Z5116,Z1483,Z1483⟩,⟨Z2578,(R Z5796 u112 112),Z2578,Z2578⟩,⟨Z3385,(R (R (R Z7016 u6 6) u46 46) u70 70),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R (R Z7036 u6 6) u70 70),(R u65 Z25 65)⟩,⟨Z878,Z4414,Z878,Z878⟩,⟨Z1512,(R Z5158 u112 112),Z1512,Z1512⟩,⟨Z2641,(R Z5853 u120 120),Z2641,Z2641⟩⟩,⟨⟨(R u72 Z334 72),Z3729,Z7365,(R u72 Z334 72)⟩,⟨Z1037,Z4614,Z1037,Z1037⟩,⟨Z1623,(R Z5320 u112 112),Z1623,Z1623⟩,⟨(R u57 Z2918 57),Z6218,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4064,Z7781,(R u91 Z558 91)⟩,⟨Z1199,(R Z4917 u120 120),Z1199,Z1199⟩,⟨Z2150,Z5428,Z2150,Z2150⟩,⟨Z3100,(R Z6870 u46 46),Z3100,Z3100⟩⟩,⟨⟨(R Z722 u70 70),(R Z4226 u112 112),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1383 91),Z5058,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,(R (R Z5634 u112 112) u120 120),Z2374,Z2374⟩,⟨Z3268,(R (R Z6947 u6 6) u70 70),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3546,Z7153,(R u34 (R u1 Z45 1) 34)⟩,⟨Z920,Z4462,Z920,Z920⟩,⟨Z1530,Z5181,Z1530,Z1530⟩,⟨(R Z2668 u36 36),Z5974,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3787,(R Z7441 u54 54),(R u65 Z437 65)⟩,⟨Z1089,(R Z4650 u112 112),Z1089,Z1089⟩,⟨Z1650,Z5350,Z1650,Z1650⟩,⟨(R u121 Z2942 121),(R Z6642 u54 54),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z598,Z4110,(R Z7839 u46 46),Z598⟩,⟨(R Z1226 u8 8),(R Z4945 u112 112),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2200,Z5462,Z2200,Z2200⟩,⟨(R (R Z3179 u46 46) u54 54),(R (R Z6892 u6 6) u70 70),(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩,⟨⟨Z754,Z4268,Z754,Z754⟩,⟨(R u27 Z1400 27),(R Z5081 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,Z5699,Z2421,Z2421⟩,⟨Z3284,(R (R Z6967 u6 6) u70 70),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,Z7211,(R u65 Z126 65)⟩,⟨(R u27 Z941 27),Z4506,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1546,Z5210,Z1546,Z1546⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z6040 u6 6) u70 70),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩⟩,⟨⟨Z486,Z3835,(R Z7536 u54 54),Z486⟩,⟨Z1132,Z4684,Z1132,Z1132⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z5372,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2974 121),(R (R Z6720 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4144,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4972 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2230,(R Z5504 u120 120),Z2230,Z2230⟩,⟨Z3200,(R (R (R Z6911 u6 6) u46 46) u70 70),Z3200,Z3200⟩⟩,⟨⟨Z780,Z4306,Z780,Z780⟩,⟨Z1450,Z5099,Z1450,Z1450⟩,⟨Z2488,(R Z5739 u120 120),Z2488,Z2488⟩,⟨Z3333,(R (R Z6987 u6 6) u70 70),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3642,Z7292,(R u72 Z179 72)⟩,⟨Z999,Z4544,Z999,Z999⟩,⟨(R u27 Z1572 27),(R Z5264 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z6080 u6 6) u46 46) u70 70),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z507,Z3876,(R Z7630 u54 54),Z507⟩,⟨Z1175,(R Z4718 u120 120),Z1175,Z1175⟩,⟨(R u101 Z1898 101),(R Z5404 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6768,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z674,Z4182,Z674,Z674⟩,⟨Z1350,(R Z5025 u120 120),Z1350,Z1350⟩,⟨Z2265,Z5584,Z2265,Z2265⟩,⟨Z3239,(R (R (R Z6929 u6 6) u54 54) u70 70),Z3239,Z3239⟩⟩,⟨⟨(R u72 Z808 72),(R Z4356 u120 120),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1495,Z5125,Z1495,Z1495⟩,⟨(R Z2588 u98 98),(R Z5813 u120 120),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3412,(R (R Z7020 u6 6) u70 70),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R (R (R Z7025 u6 6) u46 46) u70 70),(R u1 Z6 1)⟩,⟨(R u72 Z817 72),Z4366,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1501,(R Z5134 u120 120),Z1501,Z1501⟩,⟨Z2594,(R Z5832 u120 120),Z2594,Z2594⟩⟩,⟨⟨(R u100 Z187 100),Z3651,(R Z7314 u46 46),(R u100 Z187 100)⟩,⟨Z1011,Z4592,Z1011,Z1011⟩,⟨(R u91 Z1590 91),(R Z5296 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2868,(R (R (R Z6090 u6 6) u54 54) u70 70),Z2868,Z2868⟩⟩,⟨⟨Z512,Z3883,Z7668,Z512⟩,⟨Z1186,Z4728,Z1186,Z1186⟩,⟨(R u121 Z2096 121),Z5410,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3075,(R Z6800 u46 46),Z3075,Z3075⟩⟩,⟨⟨Z701,Z4192,Z701,Z701⟩,⟨Z1356,(R (R Z5038 u112 112) u120 120),Z1356,Z1356⟩,⟨(R u101 Z2310 101),Z5596,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3252,(R (R Z6934 u6 6) u70 70),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3508,Z7061,(R u65 Z30 65)⟩,⟨Z898,Z4426,Z898,Z898⟩,⟨Z1517,(R Z5165 u112 112),Z1517,Z1517⟩,⟨Z2647,(R Z5863 u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3757,(R Z7384 u46 46),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1042,(R Z4624 u112 112),Z1042,Z1042⟩,⟨Z1630,Z5326,Z1630,Z1630⟩,⟨(R u121 Z2931 121),(R Z6510 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z578,Z4086,(R Z7818 u46 46),Z578⟩,⟨Z1205,Z4925,Z1205,Z1205⟩,⟨(R Z2164 u98 98),(R Z5439 u120 120),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u57 Z3106 57),Z6877,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z732,Z4242,Z732,Z732⟩,⟨(R u91 Z1389 91),Z5065,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5648 u120 120),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3273,(R (R Z6954 u6 6) u70 70),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7177,Z88⟩,⟨Z925,Z4478,Z925,Z925⟩,⟨Z1535,(R Z5189 u120 120),Z1535,Z1535⟩,⟨(R u100 Z2676 100),Z6014,(R u100 Z2676 100),(R u100 Z2676 100)⟩⟩,⟨⟨Z455,Z3821,(R Z7475 u46 46),Z455⟩,⟨Z1095,(R Z4662 u112 112),Z1095,Z1095⟩,⟨Z1655,(R Z5359 u120 120),Z1655,Z1655⟩,⟨(R u57 Z2947 57),Z6676,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z607,Z4122,(R Z7852 u54 54),Z607⟩,⟨Z1232,Z4951,Z1232,Z1232⟩,⟨Z2214,Z5480,Z2214,Z2214⟩,⟨Z3186,(R (R (R Z6898 u6 6) u54 54) u70 70),Z3186,Z3186⟩⟩,⟨⟨Z765,Z4284,Z765,Z765⟩,⟨(R u91 Z1421 91),Z5086,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z5718 u112 112),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3303,(R (R Z6973 u6 6) u70 70),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R Z7232 u46 46),Z141⟩,⟨(R u91 Z970 91),Z4520,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1551,Z5221,Z1551,Z1551⟩,⟨Z2806,(R (R Z6052 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z495,Z3859,(R Z7555 u46 46),Z495⟩,⟨(R Z1144 u70 70),(R Z4694 u120 120),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1817 u103 103),(R Z5390 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2979 121),(R (R Z6727 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z654,Z4158,Z654,Z654⟩,⟨Z1318,(R Z4987 u120 120),Z1318,Z1318⟩,⟨Z2242,Z5521,Z2242,Z2242⟩,⟨Z3205,(R (R Z6916 u6 6) u70 70),Z3205,Z3205⟩⟩,⟨⟨Z789,Z4318,Z789,Z789⟩,⟨Z1469,Z5104,Z1469,Z1469⟩,⟨(R Z2537 u117 117),(R Z5748 u120 120),(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3352,(R (R Z7002 u6 6) u70 70),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3445,(R (R Z7029 u6 6) u70 70),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u1 Z836 1),Z4378,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1505,Z5139,Z1505,Z1505⟩,⟨Z2623,(R Z5844 u112 112),Z2623,Z2623⟩⟩,⟨⟨Z300,Z3715,Z7336,Z300⟩,⟨Z1022,Z4600,Z1022,Z1022⟩,⟨(R u91 Z1597 91),(R Z5307 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2883 u40 40) u54 54),(R (R Z6098 u6 6) u70 70),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R u91 Z541 91),Z3891,(R Z7674 u46 46),(R u91 Z541 91)⟩,⟨Z1190,Z4905,Z1190,Z1190⟩,⟨Z2112,Z5415,Z2112,Z2112⟩,⟨Z3090,Z6809,Z3090,Z3090⟩⟩,⟨⟨Z709,Z4204,Z709,Z709⟩,⟨(R u27 Z1372 27),(R Z5047 u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2317 101),(R Z5604 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3260,(R (R (R Z6940 u6 6) u46 46) u70 70),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z7111,(R u65 Z34 65)⟩,⟨Z907,(R Z4444 u112 112),Z907,Z907⟩,⟨Z1521,(R Z5172 u112 112),Z1521,Z1521⟩,⟨Z2652,(R Z5869 u120 120),Z2652,Z2652⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z3762,(R Z7392 u54 54),(R u104 (R u72 Z399 72) 104)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4634 u120 120),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1640,Z5340,Z1640,Z1640⟩,⟨(R u121 Z2935 121),(R Z6590 u54 54),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z584,(R Z4094 u112 112),(R Z7827 u54 54),Z584⟩,⟨Z1212,(R Z4933 u120 120),Z1212,Z1212⟩,⟨(R Z2168 u98 98),Z5445,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3137 121),(R (R Z6884 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z738,Z4252,Z738,Z738⟩,⟨(R u91 Z1393 91),Z5071,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,Z5660,Z2392,Z2392⟩,⟨Z3277,(R (R Z6958 u6 6) u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7188,(R u1 Z92 1)⟩,⟨Z929,(R Z4488 u112 112),Z929,Z929⟩,⟨Z1539,Z5194,Z1539,Z1539⟩,⟨(R u100 Z2683 100),Z6026,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z472,Z3827,Z7489,Z472⟩,⟨Z1106,(R Z4670 u112 112),Z1106,Z1106⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5365,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2951 57),(R (R Z6713 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z613,Z4130,Z613,Z613⟩,⟨(R u72 Z1239 72),Z4955,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2221,(R (R Z5490 u112 112) u120 120),Z2221,Z2221⟩,⟨Z3193,(R (R Z6902 u6 6) u70 70),Z3193,Z3193⟩⟩,⟨⟨Z772,Z4292,Z772,Z772⟩,⟨(R u91 Z1425 91),Z5090,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,(R Z5728 u120 120),Z2445,Z2445⟩,⟨(R (R Z3315 u112 112) u120 120),(R (R Z6978 u6 6) u70 70),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3619,(R Z7245 u54 54),(R Z165 u36 36)⟩,⟨(R u91 Z979 91),(R Z4528 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1558 27),Z5236,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2824,(R (R Z6066 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z499,Z3863,(R Z7572 u46 46),Z499⟩,⟨Z1148,Z4702,Z1148,Z1148⟩,⟨(R u100 Z1852 100),(R Z5397 u112 112),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6735,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z665,Z4166,Z665,Z665⟩,⟨Z1328,Z4999,Z1328,Z1328⟩,⟨Z2252,(R (R Z5568 u112 112) u120 120),Z2252,Z2252⟩,⟨Z3209,(R (R Z6920 u6 6) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R Z798 u8 8),Z4326,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1476,Z5113,Z1476,Z1476⟩,⟨Z2568,Z5752,Z2568,Z2568⟩,⟨Z3359,(R (R (R Z7006 u6 6) u54 54) u70 70),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R (R Z7033 u6 6) u70 70),(R u65 Z22 65)⟩,⟨(R u65 Z868 65),Z4398,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1509,Z5145,Z1509,Z1509⟩,⟨Z2633,(R Z5850 u112 112),Z2633,Z2633⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3722,Z7346,(R (R Z326 u5 5) u39 39)⟩,⟨Z1030,(R Z4608 u120 120),Z1030,Z1030⟩,⟨Z1620,Z5315,Z1620,Z1620⟩,⟨(R u57 Z2915 57),Z6191,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4058,(R Z7702 u54 54),(R u91 Z554 91)⟩,⟨Z1196,Z4910,Z1196,Z1196⟩,⟨(R Z2140 u46 46),Z5420,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z3096,(R Z6823 u46 46),Z3096,Z3096⟩⟩,⟨⟨(R Z718 u70 70),Z4218,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u91 Z1380 91),(R Z5053 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2361,Z5619,Z2361,Z2361⟩,⟨Z3265,(R (R Z6944 u6 6) u70 70),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3525,Z7123,(R u34 (R u1 Z39 1) 34)⟩,⟨Z914,(R Z4454 u120 120),Z914,Z914⟩,⟨Z1527,(R Z5177 u112 112),Z1527,Z1527⟩,⟨Z2660,(R (R Z5954 u6 6) u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z417 1),Z3780,Z7418,(R u1 Z417 1)⟩,⟨Z1069,Z4642,Z1069,Z1069⟩,⟨Z1646,Z5346,Z1646,Z1646⟩,⟨(R u121 Z2939 121),Z6636,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z592,Z4104,(R Z7836 u46 46),Z592⟩,⟨(R Z1222 u8 8),Z4941,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2193,(R Z5457 u112 112),Z2193,Z2193⟩,⟨(R u121 Z3150 121),(R (R Z6888 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z751,Z4262,Z751,Z751⟩,⟨(R u27 Z1397 27),Z5076,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2407 u39 39),(R (R Z5689 u112 112) u120 120),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3281,(R (R Z6964 u6 6) u70 70),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z7204,(R u65 Z117 65)⟩,⟨Z933,(R Z4498 u120 120),Z933,Z933⟩,⟨Z1543,(R Z5204 u120 120),Z1543,Z1543⟩,⟨(R u100 Z2693 100),(R (R Z6034 u6 6) u70 70),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z482,Z3831,(R Z7506 u46 46),Z482⟩,⟨Z1126,(R Z4678 u120 120),Z1126,Z1126⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z5369 u120 120),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u57 Z2955 57),(R (R Z6717 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z617,Z4138,Z617,Z617⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4963,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2226,(R Z5499 u120 120),Z2226,Z2226⟩,⟨Z3197,(R (R Z6906 u6 6) u70 70),Z3197,Z3197⟩⟩,⟨⟨Z776,(R Z4300 u120 120),Z776,Z776⟩,⟨(R u91 Z1429 91),Z5096,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2459 u40 40) u46 46),(R Z5735 u112 112),(R (R Z2459 u40 40) u46 46),(R (R Z2459 u40 40) u46 46)⟩,⟨Z3325,(R (R Z6983 u6 6) u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z3637,Z7283,(R u100 (R u72 Z174 72) 100)⟩,⟨Z989,(R Z4538 u120 120),Z989,Z989⟩,⟨(R u27 Z1565 27),(R Z5251 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2850,(R (R Z6075 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z504,Z3873,(R Z7599 u46 46),Z504⟩,⟨Z1160,(R Z4712 u120 120),Z1160,Z1160⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5401 u112 112),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6758 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z670,(R Z4176 u120 120),Z670,Z670⟩,⟨Z1344,(R Z5008 u120 120),Z1344,Z1344⟩,⟨Z2259,Z5572,Z2259,Z2259⟩,⟨Z3233,(R (R (R Z6926 u6 6) u46 46) u70 70),Z3233,Z3233⟩⟩,⟨⟨(R Z803 u8 8),Z4346,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1487,(R Z5120 u112 112),Z1487,Z1487⟩,⟨Z2580,(R (R Z5798 u112 112) u120 120),Z2580,Z2580⟩,⟨Z3386,(R (R Z7017 u6 6) u70 70),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7037,(R u65 Z26 65)⟩,⟨Z883,Z4416,Z883,Z883⟩,⟨Z1513,Z5159,Z1513,Z1513⟩,⟨Z2642,Z5854,Z2642,Z2642⟩⟩,⟨⟨(R Z352 u103 103),Z3752,(R Z7367 u54 54),(R Z352 u103 103)⟩,⟨Z1038,Z4616,Z1038,Z1038⟩,⟨Z1626,Z5321,Z1626,Z1626⟩,⟨(R u57 Z2923 57),(R Z6222 u54 54),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z560,Z4066,(R Z7782 u46 46),Z560⟩,⟨Z1200,Z4918,Z1200,Z1200⟩,⟨Z2155,Z5431,Z2155,Z2155⟩,⟨Z3101,(R (R Z6871 u46 46) u54 54),Z3101,Z3101⟩⟩,⟨⟨(R Z723 u70 70),(R Z4228 u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u91 Z1384 91),Z5060,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z5635 u112 112),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3269,(R (R Z6948 u6 6) u70 70),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,Z7157,(R u65 Z63 65)⟩,⟨Z921,Z4464,Z921,Z921⟩,⟨Z1531,(R Z5183 u120 120),Z1531,Z1531⟩,⟨(R Z2670 u36 36),Z5978,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3793,(R Z7458 u54 54),(R u65 Z441 65)⟩,⟨(R Z1091 u117 117),(R Z4652 u112 112),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z1651,Z5351,Z1651,Z1651⟩,⟨(R u121 Z2943 121),(R Z6644 u54 54),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z602,Z4112,(R (R Z7840 u46 46) u54 54),Z602⟩,⟨(R Z1227 u8 8),Z4947,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2201,Z5463,Z2201,Z2201⟩,⟨(R Z3180 u54 54),(R (R Z6894 u6 6) u70 70),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z757,Z4270,Z757,Z757⟩,⟨(R u27 Z1401 27),Z5082,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,(R Z5702 u120 120),Z2424,Z2424⟩,⟨Z3290,(R (R (R Z6968 u6 6) u54 54) u70 70),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7212 u54 54),(R u65 Z127 65)⟩,⟨(R u27 Z945 27),Z4508,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1547,Z5211,Z1547,Z1547⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z6042 u6 6) u70 70),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩⟩,⟨⟨Z488,Z3837,(R Z7546 u46 46),Z488⟩,⟨Z1134,Z4686,Z1134,Z1134⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z5382,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2975 121),(R (R Z6722 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4146,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4975 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2233,(R Z5505 u120 120),Z2233,Z2233⟩,⟨Z3201,(R (R Z6912 u6 6) u70 70),Z3201,Z3201⟩⟩,⟨⟨Z781,Z4308,Z781,Z781⟩,⟨Z1455,Z5100,Z1455,Z1455⟩,⟨(R u57 Z2490 57),Z5740,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3337,(R (R Z6988 u6 6) u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),Z3644,Z7296,(R u100 (R u72 Z180 72) 100)⟩,⟨Z1001,Z4546,Z1001,Z1001⟩,⟨(R u91 Z1580 91),Z5265,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6082 u6 6) u70 70),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z508,Z3879,Z7636,Z508⟩,⟨Z1178,(R Z4720 u120 120),Z1178,Z1178⟩,⟨(R u101 Z1902 101),Z5405,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3052,(R Z6773 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z677,Z4184,Z677,Z677⟩,⟨Z1351,Z5026,Z1351,Z1351⟩,⟨(R u100 Z2269 100),Z5587,(R u100 Z2269 100),(R u100 Z2269 100)⟩,⟨Z3240,(R (R Z6930 u6 6) u70 70),Z3240,Z3240⟩⟩,⟨⟨Z809,Z4358,Z809,Z809⟩,⟨Z1496,Z5127,Z1496,Z1496⟩,⟨(R Z2590 u98 98),(R (R Z5819 u112 112) u120 120),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3413,(R (R Z7021 u6 6) u70 70),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R (R (R Z7026 u6 6) u46 46) u70 70),(R u1 Z9 1)⟩,⟨(R u72 Z820 72),Z4368,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1502,Z5135,Z1502,Z1502⟩,⟨Z2600,(R (R Z5839 u112 112) u120 120),Z2600,Z2600⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3708,Z7319,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1014,(R Z4594 u112 112),Z1014,Z1014⟩,⟨(R u91 Z1591 91),(R Z5297 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2877,(R (R (R Z6092 u6 6) u54 54) u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u27 Z518 27),Z3884,Z7669,(R u27 Z518 27)⟩,⟨Z1187,Z4730,Z1187,Z1187⟩,⟨(R u121 Z2102 121),(R Z5412 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3076,(R Z6803 u54 54),Z3076,Z3076⟩⟩,⟨⟨Z703,Z4194,Z703,Z703⟩,⟨Z1357,(R Z5039 u112 112),Z1357,Z1357⟩,⟨(R u101 Z2311 101),Z5599,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3257,(R (R Z6935 u6 6) u70 70),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,(R Z7062 u46 46),(R u65 Z31 65)⟩,⟨Z901,Z4428,Z901,Z901⟩,⟨Z1518,(R Z5168 u120 120),Z1518,Z1518⟩,⟨Z2648,(R Z5864 u120 120),Z2648,Z2648⟩⟩,⟨⟨(R u72 Z396 72),Z3758,(R (R Z7385 u46 46) u54 54),(R u72 Z396 72)⟩,⟨Z1044,Z4626,Z1044,Z1044⟩,⟨Z1631,Z5329,Z1631,Z1631⟩,⟨(R u121 Z2932 121),Z6518,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z580,Z4088,(R (R Z7820 u46 46) u54 54),Z580⟩,⟨Z1206,Z4926,Z1206,Z1206⟩,⟨(R Z2165 u98 98),Z5440,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u57 Z3112 57),Z6879,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z733,Z4246,Z733,Z733⟩,⟨(R u91 Z1390 91),(R Z5066 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,(R Z5649 u120 120),Z2382,Z2382⟩,⟨Z3274,(R (R Z6955 u6 6) u70 70),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R Z7182 u46 46),(R u1 Z89 1)⟩,⟨Z926,Z4480,Z926,Z926⟩,⟨Z1536,Z5190,Z1536,Z1536⟩,⟨Z2677,Z6016,Z2677,Z2677⟩⟩,⟨⟨Z459,Z3823,(R Z7480 u54 54),Z459⟩,⟨Z1096,(R Z4664 u112 112),Z1096,Z1096⟩,⟨Z1656,Z5360,Z1656,Z1656⟩,⟨(R u57 Z2948 57),(R Z6677 u54 54),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z609,Z4124,Z609,Z609⟩,⟨(R u72 Z1233 72),Z4952,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2217,(R Z5481 u112 112),Z2217,Z2217⟩,⟨Z3187,(R (R Z6899 u6 6) u70 70),Z3187,Z3187⟩⟩,⟨⟨Z768,(R Z4286 u112 112),Z768,Z768⟩,⟨(R u91 Z1422 91),Z5087,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z5721 u120 120),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R (R Z3311 u112 112) u120 120),(R (R Z6975 u6 6) u70 70),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3615,(R Z7235 u54 54),(R Z162 u8 8)⟩,⟨(R u91 Z971 91),Z4522,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1552,Z5223,Z1552,Z1552⟩,⟨Z2811,(R (R Z6054 u6 6) u70 70),Z2811,Z2811⟩⟩,⟨⟨Z496,Z3860,Z7559,Z496⟩,⟨(R Z1145 u70 70),(R Z4696 u120 120),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5392,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u121 Z2980 121),(R (R (R Z6728 u6 6) u54 54) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z656,Z4160,Z656,Z656⟩,⟨Z1324,Z4988,Z1324,Z1324⟩,⟨(R Z2245 u36 36),(R Z5535 u112 112),(R Z2245 u36 36),(R Z2245 u36 36)⟩,⟨Z3206,(R (R Z6917 u6 6) u70 70),Z3206,Z3206⟩⟩,⟨⟨Z790,Z4320,Z790,Z790⟩,⟨Z1470,Z5109,Z1470,Z1470⟩,⟨Z2541,(R Z5749 u120 120),Z2541,Z2541⟩,⟨Z3353,(R (R (R Z7003 u6 6) u46 46) u70 70),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R (R Z7030 u6 6) u70 70),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),Z4386,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1506,Z5140,Z1506,Z1506⟩,⟨Z2626,(R (R Z5847 u112 112) u120 120),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3716,(R Z7337 u46 46),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1026,Z4602,Z1026,Z1026⟩,⟨(R u91 Z1598 91),Z5310,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2884 u40 40),(R (R Z6100 u6 6) u70 70),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u91 Z544 91),Z4050,(R Z7676 u46 46),(R u91 Z544 91)⟩,⟨Z1193,Z4906,Z1193,Z1193⟩,⟨Z2117,Z5416,Z2117,Z2117⟩,⟨Z3092,Z6814,Z3092,Z3092⟩⟩,⟨⟨Z710,Z4206,Z710,Z710⟩,⟨(R u27 Z1377 27),Z5048,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z5605,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3262,(R (R Z6941 u6 6) u70 70),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z7113,Z35⟩,⟨Z908,Z4446,Z908,Z908⟩,⟨Z1522,(R (R Z5174 u112 112) u120 120),Z1522,Z1522⟩,⟨Z2654,(R Z5870 u120 120),Z2654,Z2654⟩⟩,⟨⟨(R u72 (R Z400 u70 70) 72),Z3763,Z7404,(R u72 (R Z400 u70 70) 72)⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4636 u120 120),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1641,Z5341,Z1641,Z1641⟩,⟨(R u121 Z2936 121),Z6598,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z588,(R Z4096 u112 112),Z7832,Z588⟩,⟨Z1214,Z4934,Z1214,Z1214⟩,⟨(R Z2169 u98 98),(R Z5447 u112 112),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z3138 121),(R (R Z6885 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z739,Z4254,Z739,Z739⟩,⟨Z1394,Z5072,Z1394,Z1394⟩,⟨Z2401,Z5672,Z2401,Z2401⟩,⟨Z3278,(R (R Z6959 u6 6) u70 70),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R Z7196 u46 46),(R u1 Z101 1)⟩,⟨Z930,Z4490,Z930,Z930⟩,⟨Z1540,Z5197,Z1540,Z1540⟩,⟨(R u100 Z2687 100),Z6028,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z475,Z3828,Z7490,Z475⟩,⟨Z1122,(R Z4672 u112 112),Z1122,Z1122⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5366 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2952 57),(R (R Z6714 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z614,Z4132,Z614,Z614⟩,⟨(R u72 Z1241 72),Z4957,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2222,(R Z5491 u112 112),Z2222,Z2222⟩,⟨Z3194,(R (R Z6903 u6 6) u70 70),Z3194,Z3194⟩⟩,⟨⟨Z773,Z4294,Z773,Z773⟩,⟨(R u91 Z1426 91),Z5091,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2454,(R Z5732 u112 112),Z2454,Z2454⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R (R Z6979 u6 6) u54 54) u70 70),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3620,(R Z7272 u46 46),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z980 91),Z4530,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1559 27),(R Z5240 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z6068 u6 6) u70 70),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z500,Z3864,Z7574,Z500⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨(R u100 Z1853 100),(R Z5398 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6745 u54 54),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z666,Z4168,Z666,Z666⟩,⟨Z1329,Z5003,Z1329,Z1329⟩,⟨Z2253,(R Z5569 u112 112),Z2253,Z2253⟩,⟨Z3210,(R (R Z6921 u6 6) u70 70),Z3210,Z3210⟩⟩,⟨⟨(R Z799 u8 8),Z4328,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1481,Z5114,Z1481,Z1481⟩,⟨Z2571,(R Z5789 u112 112),Z2571,Z2571⟩,⟨Z3382,(R (R Z7007 u6 6) u70 70),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R (R (R Z7034 u6 6) u54 54) u70 70),(R u65 Z23 65)⟩,⟨(R u65 Z872 65),(R Z4406 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1510,Z5146,Z1510,Z1510⟩,⟨Z2636,(R Z5851 u112 112),Z2636,Z2636⟩⟩,⟨⟨(R u72 Z331 72),Z3725,(R Z7347 u46 46),(R u72 Z331 72)⟩,⟨Z1033,Z4610,Z1033,Z1033⟩,⟨Z1621,Z5316,Z1621,Z1621⟩,⟨(R u57 Z2916 57),Z6206,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4060,(R Z7719 u46 46),(R u91 Z555 91)⟩,⟨Z1197,Z4912,Z1197,Z1197⟩,⟨Z2144,(R Z5424 u112 112),Z2144,Z2144⟩,⟨Z3097,(R Z6836 u54 54),Z3097,Z3097⟩⟩,⟨⟨(R Z719 u70 70),Z4222,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1381 91),Z5054,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2362,Z5622,Z2362,Z2362⟩,⟨Z3266,(R (R Z6945 u6 6) u70 70),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z7127,(R u1 Z43 1)⟩,⟨Z916,(R Z4456 u120 120),Z916,Z916⟩,⟨Z1528,(R Z5179 u120 120),Z1528,Z1528⟩,⟨Z2662,(R (R Z5956 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z424 1),Z3784,(R Z7431 u54 54),(R u1 Z424 1)⟩,⟨Z1070,Z4644,Z1070,Z1070⟩,⟨Z1647,(R Z5348 u120 120),Z1647,Z1647⟩,⟨(R u121 Z2940 121),Z6638,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z593,(R Z4106 u120 120),(R (R Z7837 u46 46) u54 54),Z593⟩,⟨(R Z1224 u8 8),Z4943,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2194,(R Z5460 u120 120),Z2194,Z2194⟩,⟨(R Z3155 u117 117),(R (R Z6889 u6 6) u70 70),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z752,Z4264,Z752,Z752⟩,⟨(R u27 Z1398 27),Z5077,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2408 u39 39) u45 45),(R Z5691 u112 112),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3282,(R (R (R Z6965 u6 6) u46 46) u70 70),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7208,(R u65 Z118 65)⟩,⟨Z934,(R Z4500 u120 120),Z934,Z934⟩,⟨Z1544,Z5205,Z1544,Z1544⟩,⟨(R Z2695 u120 120),(R (R Z6035 u6 6) u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z483,Z3832,(R Z7516 u46 46),Z483⟩,⟨Z1128,(R Z4680 u120 120),Z1128,Z1128⟩,⟨Z1765,Z5370,Z1765,Z1765⟩,⟨(R u57 Z2956 57),(R (R Z6718 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4965,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2227,Z5500,Z2227,Z2227⟩,⟨Z3198,(R (R Z6908 u6 6) u70 70),Z3198,Z3198⟩⟩,⟨⟨Z777,Z4302,Z777,Z777⟩,⟨(R u91 Z1430 91),Z5097,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2460 u40 40),(R Z5736 u112 112),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3326,(R (R Z6985 u6 6) u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z175,Z3639,(R Z7284 u54 54),Z175⟩,⟨Z990,(R Z4540 u120 120),Z990,Z990⟩,⟨(R u27 Z1566 27),Z5259,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R Z6076 u6 6) u70 70),(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z505,Z3874,(R Z7618 u46 46),Z505⟩,⟨Z1164,(R Z4714 u120 120),Z1164,Z1164⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5402 u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6761 u54 54),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z671,Z4178,Z671,Z671⟩,⟨Z1345,Z5021,Z1345,Z1345⟩,⟨(R u100 Z2263 100),(R Z5577 u120 120),(R u100 Z2263 100),(R u100 Z2263 100)⟩,⟨Z3234,(R (R Z6927 u6 6) u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u72 Z805 72),Z4348,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1493,(R Z5123 u120 120),Z1493,Z1493⟩,⟨Z2582,(R Z5799 u112 112),Z2582,Z2582⟩,⟨Z3388,(R (R Z7018 u6 6) u70 70),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7038,(R u65 Z27 65)⟩,⟨Z887,Z4418,Z887,Z887⟩,⟨Z1514,Z5162,Z1514,Z1514⟩,⟨Z2644,(R Z5857 u120 120),Z2644,Z2644⟩⟩,⟨⟨(R u72 Z385 72),Z3753,(R Z7377 u46 46),(R u72 Z385 72)⟩,⟨Z1039,Z4618,Z1039,Z1039⟩,⟨Z1627,(R Z5323 u120 120),Z1627,Z1627⟩,⟨(R u57 Z2924 57),Z6251,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z565,Z4072,(R (R Z7784 u46 46) u54 54),Z565⟩,⟨Z1201,Z4921,Z1201,Z1201⟩,⟨Z2156,Z5432,Z2156,Z2156⟩,⟨Z3102,(R Z6873 u46 46),Z3102,Z3102⟩⟩,⟨⟨Z724,Z4230,Z724,Z724⟩,⟨(R u91 Z1385 91),Z5061,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z5636 u112 112),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3270,(R (R Z6950 u6 6) u70 70),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,Z7166,(R u65 Z64 65)⟩,⟨Z922,Z4468,Z922,Z922⟩,⟨Z1532,Z5184,Z1532,Z1532⟩,⟨(R Z2672 u36 36),Z5986,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z443 65),Z3794,(R Z7468 u46 46),(R u65 Z443 65)⟩,⟨(R Z1092 u117 117),(R Z4656 u112 112),(R Z1092 u117 117),(R Z1092 u117 117)⟩,⟨Z1652,Z5355,Z1652,Z1652⟩,⟨(R u121 Z2944 121),Z6652,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z603,Z4114,(R Z7843 u54 54),Z603⟩,⟨Z1228,(R Z4948 u120 120),Z1228,Z1228⟩,⟨Z2203,(R Z5474 u112 112),Z2203,Z2203⟩,⟨(R Z3181 u46 46),(R (R (R Z6895 u6 6) u46 46) u70 70),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z760,Z4272,Z760,Z760⟩,⟨(R u27 Z1402 27),Z5083,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,(R Z5703 u120 120),Z2427,Z2427⟩,⟨Z3291,(R (R Z6969 u6 6) u70 70),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,Z7216,(R u65 Z129 65)⟩,⟨(R u27 Z954 27),Z4510,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1548,Z5213,Z1548,Z1548⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z6044 u6 6) u70 70),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩⟩,⟨⟨Z489,Z3841,(R Z7549 u54 54),Z489⟩,⟨Z1136,Z4688,Z1136,Z1136⟩,⟨(R u100 Z1799 100),(R Z5383 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2976 121),(R (R Z6724 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4148,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4976,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2235,Z5507,Z2235,Z2235⟩,⟨Z3202,(R (R Z6913 u6 6) u70 70),Z3202,Z3202⟩⟩,⟨⟨Z783,Z4312,Z783,Z783⟩,⟨Z1457,Z5101,Z1457,Z1457⟩,⟨(R u121 Z2516 121),Z5742,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,(R (R (R Z6989 u6 6) u54 54) u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3645,Z7300,(R u72 Z184 72)⟩,⟨Z1002,Z4548,Z1002,Z1002⟩,⟨(R u91 Z1584 91),Z5266,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z6084 u6 6) u70 70),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z509,Z3880,(R Z7640 u54 54),Z509⟩,⟨Z1181,Z4722,Z1181,Z1181⟩,⟨(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117),Z5407,(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117),(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117)⟩,⟨Z3069,(R Z6776 u54 54),Z3069,Z3069⟩⟩,⟨⟨Z683,Z4186,Z683,Z683⟩,⟨Z1353,(R Z5029 u112 112),Z1353,Z1353⟩,⟨(R Z2272 u112 112),(R Z5591 u112 112),(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨Z3245,(R (R Z6931 u6 6) u70 70),Z3245,Z3245⟩⟩,⟨⟨(R u72 Z811 72),Z4360,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1498,Z5129,Z1498,Z1498⟩,⟨(R Z2591 u98 98),(R Z5820 u112 112),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3417,(R (R (R Z7022 u6 6) u46 46) u70 70),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41685 ok41685)
