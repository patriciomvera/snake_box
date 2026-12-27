import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s16650 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265006135112823734324) (lf 155653) (lf 155653)) (node (lf 12416524441) (lf 114362363936800) (lf 12416524441) (lf 12416524441)) (lf 1126030764565946594) (lf 3285391)) (node (node (lf 10330428900450345598996) (lf 9372081019704308629600) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9445602264933327044768) (lf 936857586761252924) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8121131061) (lf 878300895061114926)) (node (node (lf 1017911383462019235) (lf 140754065850496) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 14295802005) (lf 141304358985967) (lf 1117010368419266646)) (node (node (lf 4362477609) (lf 1153051256509431822) (lf 4362477609) (lf 4362477609)) (lf 17248821471) (lf 3457297) (lf 8412499016312405999656))) (node (node (node (lf 1630343) (lf 8265006138411358617658) (lf 1630343) (lf 1630343)) (node (lf 1423205656265465908) (lf 936845490522554404) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 140203907735727) (lf 3391869)) (node (node (lf 10671579283) (lf 135803645837326) (lf 10671579283) (lf 10671579283)) (node (lf 8486466154191170060422) (lf 129756332343366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 991351) (lf 954870335466537012)) (node (node (lf 11342766215) (lf 6051225688587089690638) (lf 11342766215) (lf 11342766215)) (lf 16711868569) (lf 70927023808577) (lf 1135033563021803622)) (node (node (lf 417827) (lf 114362363838484) (lf 417827) (lf 417827)) (lf 8634112179769926238370) (lf 3195173) (lf 8265105207707556298792))) (node (node (node (lf 18254004238) (lf 9371954901322555981888) (lf 18254004238) (lf 18254004238)) (node (lf 4362592287) (lf 1062971568856743972) (lf 4362592287) (lf 4362592287)) (lf 141303419363505) (lf 963877532842246168)) (node (node (lf 88521357582479) (lf 806241101328810020) (lf 88521357582479) (lf 88521357582479)) (lf 128657491869890) (lf 8389615675) (lf 1135014320964337722)) (node (node (lf 19998916642) (lf 8191093037137563779086) (lf 19998916642) (lf 19998916642)) (lf 14967070931) (lf 141304359002337) (lf 9298023787849274884120)) (node (node (lf 93696104730989123072213014) (lf 936852086921330714) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 131407143526599) (lf 3359031) (lf 7084387489496965791790))) (node (node (node (lf 117110136316053) (lf 9150611991234194735176) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738221944865) (lf 936857585955946544) (lf 35738221944865) (lf 35738221944865)) (lf 2007267) (lf 1116999920575774750)) (node (node (lf 6509830175) (lf 107764757454908) (lf 6509830175) (lf 6509830175)) (lf 131955422773448) (lf 14020102025499227619388) (lf 1080973874818842696)) (node (node (lf 7449468943) (lf 8781496933888400261134) (lf 7449468943) (lf 7449468943)) (lf 140202833862815) (lf 141303419248833) (lf 8486367051903113101342)) (node (node (lf 4362543157) (lf 1062939682750627872) (lf 4362543157) (lf 4362543157)) (lf 6912811049) (lf 3391829) (lf 9150611976940543574062)))) (node (node (node (node (lf 1204359) (lf 9298023803242437673012) (lf 1204359) (lf 1204359)) (node (lf 94905178124558541550665754) (lf 936857584882204704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980517101) (lf 3473779)) (node (node (lf 10805780631) (lf 9150666050922397696102) (lf 10805780631) (lf 10805780631)) (node (lf 1728707) (lf 1062971570467356732) (lf 1728707) (lf 1728707)) (lf 7852564533) (lf 954870335063883822)) (node (node (lf 10773348927598900822020) (lf 15839396019) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 12618104419007622332438) (lf 9445881521099734106334) (lf 1035951072684589152)) (node (node (lf 11879702697) (lf 1062937482922033172) (lf 11879702697) (lf 11879702697)) (lf 141302345490593) (lf 3375385) (lf 9371729708147047514152))) (node (node (node (lf 11275534470) (lf 9150548933142830039098) (lf 11275534470) (lf 11275534470)) (node (lf 16980091067) (lf 936852087592419364) (lf 16980091067) (lf 16980091067)) (lf 8855513644349823500462) (lf 3383707)) (node (node (lf 1319067) (lf 1071955127135223822) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 1153043564357222494) (lf 13490512069) (lf 13490512069)) (lf 2040055) (lf 1035935128759353396)) (node (node (lf 15503515783) (lf 6051252710184853962766) (lf 15503515783) (lf 15503515783)) (lf 16711852233) (lf 70926889590897) (lf 1144046259834699888)) (node (node (lf 1466515) (lf 999913476418420756) (lf 1466515) (lf 1466515)) (lf 134706081079493) (lf 3326245) (lf 8855464068462118993960))) (node (node (node (lf 1812111379) (lf 9298185939426093072448) (lf 1812111379) (lf 1812111379)) (node (lf 8523341855) (lf 7305757426680649449520) (lf 8523341855) (lf 8523341855)) (lf 132507057660081) (lf 1080971123154092056)) (node (node (lf 122608365609119) (lf 846775148047990832) (lf 122608365609119) (lf 122608365609119)) (lf 14027448463) (lf 16980599003) (lf 963877535526600768)) (node (node (lf 1548465) (lf 6936768483318561112078) (lf 1548465) (lf 1548465)) (lf 16846119067) (lf 141304358904033) (lf 9150341752166807830558)) (node (node (lf 1515671) (lf 129755526676506) (lf 1515671) (lf 1515671)) (lf 1108012517094375590) (lf 3244349) (lf 8265006131814288850990))) (node (node (node (lf 2080579607) (lf 9372081006510169096264) (lf 2080579607) (lf 2080579607)) (node (lf 96718788228421268288241712) (lf 1071971072335527984) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2023651) (lf 878304193193394216)) (node (node (lf 6510092321) (lf 1112511166368432188) (lf 6510092321) (lf 6510092321)) (lf 1522263958689046546) (lf 139104664527037) (lf 963886881576763476)) (node (node (lf 131403384938639) (lf 1071964472984059918) (lf 131403384938639) (lf 131403384938639)) (lf 9371954918371161194702) (lf 9482770506746634698944) (lf 8412724190796216795166)) (node (node (lf 4362543145) (lf 882802294725672992) (lf 4362543145) (lf 4362543145)) (lf 8121000009) (lf 3490135) (lf 9371981913024715604014)))) (node (node (node (node (lf 1597603) (lf 9150485879449511854132) (lf 1597603) (lf 1597603)) (node (lf 1126003273486450842) (lf 1071971071261786144) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 69826572574823) (lf 3424633)) (node (node (lf 1253525) (lf 9372081032898448162936) (lf 1253525) (lf 1253525)) (node (lf 1026937276696404162) (lf 129755661238342) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16712114389) (lf 1035935128356700206)) (node (node (lf 12148088997) (lf 130857722863726) (lf 12148088997) (lf 12148088997)) (lf 14430150857) (lf 9408965512754617893054) (lf 1144037463741677664)) (node (node (lf 132503030849705) (lf 882802293920366612) (lf 132503030849705) (lf 132503030849705)) (lf 141302345375905) (lf 3490073) (lf 8855301938875533361192))) (node (node (node (lf 13423149208) (lf 9150611983537613340730) (lf 13423149208) (lf 13423149208)) (node (lf 1581245) (lf 999906880422395940) (lf 1581245) (lf 1581245)) (lf 1974385) (lf 3539327)) (node (node (lf 1548449) (lf 1071938082557026324) (lf 1548449) (lf 1548449)) (node (lf 14027399365) (lf 1071986468585324638) (lf 14027399365) (lf 14027399365)) (lf 2039929) (lf 1144021519816441908)) (node (node (lf 11879653543) (lf 8191075022739054264334) (lf 11879653543) (lf 11879653543)) (lf 15101141145) (lf 70926889525313) (lf 8264852997332330070040)) (node (node (lf 93091568007182266614972436) (lf 1062971567783002132) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1099008066820260004) (lf 3260715) (lf 9298194933431208296488))) (node (node (node (lf 46732801155093) (lf 9298239982621621616704) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114341567) (lf 8781496952580097933360) (lf 17114341567) (lf 17114341567)) (lf 9445818464107209818288) (lf 878294296917508126)) (node (node (lf 8191210140627843104918) (lf 114361223217200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16040845519) (lf 17114816699) (lf 1080971125838446656)) (node (node (lf 15906349221) (lf 8191147080333092323342) (lf 15906349221) (lf 15906349221)) (lf 191323345518676) (lf 141304224751841) (lf 8486285987109820284958)) (node (node (lf 1466519) (lf 129756331982874) (lf 1466519) (lf 1466519)) (lf 8121016421) (lf 3440961) (lf 9150449847353957941294))) (node (node (node (lf 14429659287) (lf 8855464099248444571744) (lf 14429659287) (lf 14429659287)) (node (lf 106115691323553) (lf 1071986465498316848) (lf 106115691323553) (lf 106115691323553)) (lf 1859795) (lf 963877533915988008)) (node (node (lf 106113677910169) (lf 1153057306910392380) (lf 106113677910169) (lf 106113677910169)) (lf 14430134419) (lf 1139548161054703804) (lf 1080980471888609364)) (node (node (lf 1071961176731410574) (lf 1062958373240619022) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 9371954918370892693662) (lf 3227907) (lf 9371972897029367824414)) (node (node (lf 8120639513) (lf 9445525687243228184608) (lf 8120639513) (lf 8120639513)) (lf 8121098281) (lf 3211615) (lf 7896044232040197341236)))) (node (node (node (node (lf 4764852231) (lf 9298167918430513791028) (lf 4764852231) (lf 4764852231)) (node (lf 68723570860085) (lf 1153051257717391392) (lf 68723570860085) (lf 68723570860085)) (lf 1648379043718676526) (lf 3539321)) (node (node (lf 1269787) (lf 792711607729127438) (lf 1269787) (lf 1269787)) (node (lf 1468229558448218118) (lf 140751448604800) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16980549813) (lf 1144021519413788718)) (node (node (lf 1026919682362613922) (lf 7305577264003856629774) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 16711950551) (lf 70927023841377) (lf 1135032463510175844)) (node (node (lf 132504104607913) (lf 9445525680646158417940) (lf 132504104607913) (lf 132504104607913)) (lf 15772459235) (lf 3244315) (lf 8855337967672552390696))) (node (node (node (lf 95668115988614) (lf 9298059838636526469184) (lf 95668115988614) (lf 95668115988614)) (node (lf 2072765) (lf 999913477492162596) (lf 2072765) (lf 2072765)) (lf 8657969201) (lf 878304192119652376)) (node (node (lf 18144022454287) (lf 1112497970349654048) (lf 18144022454287) (lf 18144022454287)) (lf 1794255) (lf 17249018041) (lf 1026927929907249210)) (node (node (lf 828759099802173604) (lf 6936714440123032567822) (lf 828759099802173604) (lf 828759099802173604)) (lf 1008923978503880856) (lf 70926620958785) (lf 6862999526919656341528)) (node (node (lf 9002839869819446395028) (lf 936838892781600794) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1099008066820014244) (lf 3211569) (lf 8486313017503677579310))) (node (node (node (lf 10182981059645284720644) (lf 9372081002112122585152) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819226783) (lf 999906881227702320) (lf 12819226783) (lf 12819226783)) (lf 958515) (lf 878307491057238046)) (node (node (lf 1318945) (lf 1071953475719815216) (lf 1318945) (lf 1318945)) (lf 132506252353743) (lf 2072701) (lf 954873085252239432)) (node (node (lf 1433647) (lf 7305757407988951777294) (lf 1433647) (lf 1433647)) (lf 69825498701855) (lf 141304224555201) (lf 9150395795362336374814)) (node (node (lf 2023591) (lf 1071986464021921818) (lf 2023591) (lf 2023591)) (lf 7584145481) (lf 3227975) (lf 9150485876150976970798))) (node (node (node (lf 14429708439) (lf 9298240000213807661152) (lf 14429708439) (lf 14429708439)) (node (lf 7121298999747529801888) (lf 999906882033008700) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2007157) (lf 1080971124227833896)) (node (node (lf 123708011454617) (lf 15839297715) (lf 123708011454617) (lf 123708011454617)) (lf 1531287650685304852) (lf 115457138711704186634747998) (lf 1008923977362178134)) (node (node (lf 35737416622121) (lf 1071971070053826574) (lf 35737416622121) (lf 35737416622121)) (lf 70925010329633) (lf 3514795) (lf 6862972514117985091624)) (node (node (lf 16711622837) (lf 1062952876890357792) (lf 16711622837) (lf 16711622837)) (lf 15906726115) (lf 3514795) (lf 9150422829054728552500))))) (node (node (node (node (node (lf 286727) (lf 8412580087702768582708) (lf 286727) (lf 286727)) (node (lf 16711622825) (lf 129755526725664) (lf 16711622825) (lf 16711622825)) (lf 15906726117) (lf 3309935)) (node (node (lf 1261038683667218452) (lf 8855473108646722584676) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9445602263833815416992) (lf 1062958376327626812) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8389566565) (lf 878304193596047406)) (node (node (lf 1351717) (lf 114362498310214) (lf 1351717) (lf 1351717)) (lf 1098995421161226388) (lf 141304358887647) (lf 1135024766928781398)) (node (node (lf 7583703081) (lf 936833394820726804) (lf 7583703081) (lf 7583703081)) (lf 15101321377) (lf 3195157) (lf 8486285992607378423848))) (node (node (node (lf 11208351879) (lf 8486367067296275890234) (lf 11208351879) (lf 11208351879)) (node (lf 12953559227) (lf 8191147092427720228900) (lf 12953559227) (lf 12953559227)) (lf 140203773452463) (lf 3416479)) (node (node (lf 12550660251) (lf 999897533097164814) (lf 12550660251) (lf 12550660251)) (node (lf 1646665) (lf 1153035867104739398) (lf 1646665) (lf 1646665)) (lf 1040503) (lf 963877534721294388)) (node (node (lf 15503532199) (lf 7305604285601620901902) (lf 15503532199) (lf 15503532199)) (lf 15101239497) (lf 70927023743073) (lf 1144040762276560998)) (node (node (lf 1482931) (lf 129755526627348) (lf 1482931) (lf 1482931)) (lf 1876069) (lf 3227941) (lf 9298122875837170237480))) (node (node (node (lf 149536802865166) (lf 8486529200181396406336) (lf 149536802865166) (lf 149536802865166)) (node (lf 8523358271) (lf 1071986464693010468) (lf 8523358271) (lf 8523358271)) (lf 132507191877809) (lf 1008913529116033048)) (node (node (lf 122606352326807) (lf 891811143516471332) (lf 122606352326807) (lf 122606352326807)) (lf 14027448519) (lf 8523833403) (lf 1144021520219095098)) (node (node (lf 12685025445) (lf 1062939681542668302) (lf 12685025445) (lf 12685025445)) (lf 16846151899) (lf 141304359002305) (lf 8264898036627138740254)) (node (node (lf 1515699) (lf 1062952876487704602) (lf 1515699) (lf 1515699)) (lf 131407143297191) (lf 3424567) (lf 8264979110216524578862))) (node (node (node (lf 14295670933) (lf 8855473093253559795784) (lf 14295670933) (lf 14295670933)) (node (lf 70922862567473) (lf 8191246178216592326704) (lf 70922862567473) (lf 70922862567473)) (lf 2007251) (lf 1135014319085289502)) (node (node (lf 53330676293663) (lf 114361827221564) (lf 53330676293663) (lf 53330676293663)) (lf 131956429430990) (lf 141304224768237) (lf 1117002671837872200)) (node (node (lf 97318524477583) (lf 9445579720543152078862) (lf 97318524477583) (lf 97318524477583)) (lf 122610245099679) (lf 9482770506747171700960) (lf 8855301933377975222302)) (node (node (lf 3825639465) (lf 8781388857392947822624) (lf 3825639465) (lf 3825639465)) (lf 8121098341) (lf 3490133) (lf 8855473078959908634670)))) (node (node (node (node (lf 1335431) (lf 8265042163909842763828) (lf 1335431) (lf 1335431)) (node (lf 855787295844221082) (lf 1062958374448578592) (lf 855787295844221082) (lf 855787295844221082)) (lf 16980484325) (lf 3252619)) (node (node (lf 1253527) (lf 9298276037806919712880) (lf 1253527) (lf 1253527)) (node (lf 1859779) (lf 1071986466303623228) (lf 1859779) (lf 1859779)) (lf 7852433461) (lf 963877534318641198)) (node (node (lf 10773348927599102173188) (lf 130855843815534) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12618104422856248573974) (lf 9445881521099734106302) (lf 1080987068958376032)) (node (node (lf 12953460911) (lf 8781370836397368541204) (lf 12953460911) (lf 12953460911)) (lf 17248821457) (lf 3408153) (lf 9150422822457658785832))) (node (node (node (lf 13423018118) (lf 9298122885732774887482) (lf 13423018118) (lf 13423018118)) (node (lf 16980091067) (lf 1062952877158793252) (lf 16980091067) (lf 16980091067)) (lf 9372026984762365821102) (lf 3408255)) (node (node (lf 1269909) (lf 1153019920428040206) (lf 1269909) (lf 1269909)) (node (lf 14027399367) (lf 130857723101294) (lf 14027399367) (lf 14027399367)) (lf 2089207) (lf 1080971125033140276)) (node (node (lf 8486285992611741450374) (lf 882793497424560142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14295834777) (lf 70926889590881) (lf 1135043458626453624)) (node (node (lf 33538661720085) (lf 129756331933716) (lf 33538661720085) (lf 33538661720085)) (lf 130307497435301) (lf 3162411) (lf 9150611973642008690728))) (node (node (node (lf 5570207763) (lf 8855473088855513284672) (lf 5570207763) (lf 5570207763)) (node (lf 12953575611) (lf 936852088397725744) (lf 12953575611) (lf 12953575611)) (lf 141303419117745) (lf 1116999920173121560)) (node (node (lf 87421577519247) (lf 1112492473865175088) (lf 87421577519247) (lf 87421577519247)) (lf 14966972615) (lf 16980598971) (lf 1008913531800387648)) (node (node (lf 15906349233) (lf 882802293517713422) (lf 15906349233) (lf 15906349233)) (lf 1126021967331868826) (lf 141304358904001) (lf 9371702681051725103134)) (node (node (lf 2023609) (lf 936857584479551514) (lf 2023609) (lf 2023609)) (lf 1108016365720617126) (lf 3277117) (lf 8412580084404233699374))) (node (node (node (lf 5838675991) (lf 9150593983432754987092) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268288241696) (lf 1153035865628344368) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2023603) (lf 878307491728326696)) (node (node (lf 10805829785) (lf 129754990010428) (lf 10805829785) (lf 10805829785)) (lf 14430150867) (lf 1153060609606975724) (lf 1008922877850550356)) (node (node (lf 855780697969049742) (lf 1153029266276876302) (lf 855780697969049742) (lf 855780697969049742)) (lf 8265145767599913156766) (lf 9482770504547611443392) (lf 9150593953745941037086)) (node (node (lf 4362543129) (lf 936845490254118944) (lf 4362543129) (lf 4362543129)) (lf 8120999977) (lf 3178845) (lf 9372026949020989390894)))) (node (node (node (node (lf 106663500726406) (lf 9150548929844295155764) (lf 106663500726406) (lf 106663500726406)) (node (lf 1548349) (lf 1153035864554602528) (lf 1548349) (lf 1548349)) (lf 62129856897071) (lf 3449251)) (node (node (lf 12416458905) (lf 806232303759261710) (lf 12416458905) (lf 12416458905)) (node (lf 125358554259650) (lf 122059750932574) (lf 125358554259650) (lf 125358554259650)) (lf 16712114357) (lf 1080971124630487086)) (node (node (lf 15369314469) (lf 135805659873390) (lf 15369314469) (lf 15369314469)) (lf 16711868629) (lf 2105473) (lf 1035953271707844708)) (node (node (lf 12953460905) (lf 936845489448812564) (lf 12953460905) (lf 12953460905)) (lf 1153045214564843680) (lf 3522841) (lf 9150449844055423057960))) (node (node (node (lf 1171471) (lf 9298194943326812946490) (lf 1171471) (lf 1171471)) (node (lf 16980123837) (lf 129755526758436) (lf 16980123837) (lf 16980123837)) (lf 8657969263) (lf 878288798956634136)) (node (node (lf 1548437) (lf 1071941381091909658) (lf 1548437) (lf 1548437)) (node (lf 1646789) (lf 1153052362329292910) (lf 1646789) (lf 1646789)) (lf 13872528070710259515448) (lf 878307492936286266)) (node (node (lf 11879653541) (lf 1062937482519379982) (lf 11879653541) (lf 11879653541)) (lf 16711950489) (lf 70926889394241) (lf 9297870665461944008728)) (node (node (lf 6936804533563976614036) (lf 1071986463619268628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1062975421309026468) (lf 3309867) (lf 9150666016837537234984))) (node (node (node (lf 10182836929063844724740) (lf 9372026958916594040896) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819325103) (lf 9445579739234849751088) (lf 12819325103) (lf 12819325103)) (lf 1153054011731607728) (lf 878297595452440606)) (node (node (lf 8191210140627843104910) (lf 999897535378866224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14966972559) (lf 16846250171) (lf 1116999922857476160)) (node (node (lf 1941669) (lf 1062946278612533262) (lf 1941669) (lf 1941669)) (lf 1826911) (lf 141304224751809) (lf 8855220868584682405918)) (node (node (lf 1564839) (lf 1071971070859132954) (lf 1564839) (lf 1564839)) (lf 6913040457) (lf 3473729) (lf 9298023799943902789678))) (node (node (node (lf 10671546515) (lf 9371972933313251541088) (lf 10671546515) (lf 10671546515)) (node (lf 141300197744801) (lf 1153051258791133232) (lf 141300197744801) (lf 141300197744801)) (lf 1859763) (lf 1008913530189774888)) (node (node (lf 123708011454623) (lf 108864805953606) (lf 123708011454623) (lf 123708011454623)) (lf 14698569875) (lf 1153060609204256956) (lf 1117009268907638868)) (node (node (lf 8781505959783715618958) (lf 9445624756539425865742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1843297) (lf 3260675) (lf 9150620975343705309214)) (node (node (lf 12953526453) (lf 7305757417884556427296) (lf 12953526453) (lf 12953526453)) (lf 7583899689) (lf 3318163) (lf 8264979113515059462196)))) (node (node (node (node (lf 1171591) (lf 9298194940028278063156) (lf 1171591) (lf 1171591)) (node (lf 68723839311925) (lf 9445804910420125663264) (lf 68723839311925) (lf 68723839311925)) (lf 132507192090799) (lf 3187075)) (node (node (lf 155033153003538) (lf 1112485874513608718) (lf 155033153003538) (lf 155033153003538)) (node (lf 127007486189767) (lf 129757271851102) (lf 127007486189767) (lf 127007486189767)) (lf 16443547861) (lf 878304193998700596)) (node (node (lf 6912598055) (lf 936830095883141134) (lf 6912598055) (lf 6912598055)) (lf 15101255833) (lf 70927023841345) (lf 1144039662764933220)) (node (node (lf 1080969475564880040) (lf 936852086518677524) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15369789603) (lf 3277083) (lf 9150485872852442087464))) (node (node (node (lf 113260302033030) (lf 8855446067257749012544) (lf 113260302033030) (lf 113260302033030)) (node (lf 1564735) (lf 129756332064804) (lf 1564735) (lf 1564735)) (lf 141303419363565) (lf 878307490654584856)) (node (node (lf 52229017165851) (lf 114361223086112) (lf 52229017165851) (lf 52229017165851)) (lf 1925327) (lf 1153058410315284664) (lf 1035935129162006586)) (node (node (lf 163831125229602) (lf 882795696447848462) (lf 163831125229602) (lf 163831125229602)) (lf 1117015867253227672) (lf 70926084087873) (lf 9150395792063801491480)) (node (node (lf 9002857884217955877012) (lf 1062939682347974682) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892455) (lf 3391797) (lf 8855247898978539700270))) (node (node (node (lf 14295408787) (lf 9371900862525073948744) (lf 14295408787) (lf 14295408787)) (node (lf 17114325167) (lf 129755526856752) (lf 17114325167) (lf 17114325167)) (lf 111830139851395718072385586) (lf 1008913529518686238)) (node (node (lf 2214846489) (lf 1071955129416925232) (lf 2214846489) (lf 2214846489)) (lf 132506252353737) (lf 8389615677) (lf 1008916280780783688)) (node (node (lf 3288719375) (lf 936852086116024334) (lf 3288719375) (lf 3288719375)) (lf 69825364418591) (lf 141303956250849) (lf 9150422816960100646942)) (node (node (lf 2023575) (lf 882795697655808032) (lf 2023575) (lf 2023575)) (lf 7584145449) (lf 3293511) (lf 8486511175887282241582))) (node (node (node (lf 14429642887) (lf 9372026976508780085344) (lf 14429642887) (lf 14429642887)) (node (lf 9445602264933595545776) (lf 129755526955068) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8389599349) (lf 1116999921246863400)) (node (node (lf 1008911880453079192) (lf 16577822916) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 14295916741) (lf 115457138711704186634747966) (lf 1026938375871692886)) (node (node (lf 3288719401) (lf 1153035863346642958) (lf 3288719401) (lf 3288719401)) (lf 8657838113) (lf 3547567) (lf 7084333443002902364200)) (node (node (lf 12953526441) (lf 8781496943784004911136) (lf 12953526441) (lf 12953526441)) (lf 16846266603) (lf 3162467) (lf 9297996781644673400884))))) (node (node (node (node (node (lf 286739) (lf 8486367063997741006900) (lf 286739) (lf 286739)) (node (lf 1531963) (lf 1071964474192019488) (lf 1531963) (lf 1531963)) (lf 16980484331) (lf 3342703)) (node (node (lf 1261038684137005078) (lf 9150621013826612281444) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1614019) (lf 129756332261436) (lf 1614019) (lf 1614019)) (lf 8389566549) (lf 878307492130979886)) (node (node (lf 55528894308389) (lf 129755661099078) (lf 55528894308389) (lf 55528894308389)) (lf 52232641470535) (lf 141304358887615) (lf 1144031966183538774)) (node (node (lf 7583834161) (lf 7305631310497920057364) (lf 7583834161) (lf 7583834161)) (lf 141302345490641) (lf 3277077) (lf 9150368779262130241576))) (node (node (node (lf 13356032135) (lf 9371810782835944980538) (lf 13356032135) (lf 13356032135)) (node (lf 139100906021045) (lf 8781442902787499622436) (lf 139100906021045) (lf 139100906021045)) (lf 9372026984762366017742) (lf 3441021)) (node (node (lf 14698143899) (lf 129754385727502) (lf 14698143899) (lf 14698143899)) (node (lf 22012305478) (lf 1071986466974711878) (lf 22012305478) (lf 22012305478)) (lf 974951) (lf 1008913530995081268)) (node (node (lf 15503515811) (lf 936833394418073614) (lf 15503515811) (lf 15503515811)) (lf 16711950549) (lf 70927023743041) (lf 1117024662070427760)) (node (node (lf 1532083) (lf 1071964473386713108) (lf 1532083) (lf 1532083)) (lf 130307497681093) (lf 3260709) (lf 9371954888128416448552))) (node (node (node (lf 18254004256) (lf 8855464081656258527296) (lf 18254004256) (lf 18254004256)) (node (lf 8523341883) (lf 1153051257985826852) (lf 8523341883) (lf 8523341883)) (lf 141303419347153) (lf 1026927927625547800)) (node (node (lf 105014166282383) (lf 114361223118884) (lf 105014166282383) (lf 105014166282383)) (lf 14966989007) (lf 17114833147) (lf 900827140743299136)) (node (node (lf 1450149) (lf 8781388847497343172622) (lf 1450149) (lf 1450149)) (lf 14967070875) (lf 141304358969585) (lf 8412471989217083588638)) (node (node (lf 1564857) (lf 891820488694218778) (lf 1564857) (lf 1564857)) (lf 1108016365720846534) (lf 3359035) (lf 8486340039101441851438))) (node (node (node (lf 954862087250813074) (lf 9150620998433449492552) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 70922862567457) (lf 999913478297468976) (lf 70922862567457) (lf 70922862567457)) (lf 2007219) (lf 878297596123529256)) (node (node (lf 4362346521) (lf 135803646214204) (lf 4362346521) (lf 4362346521)) (lf 131956429430984) (lf 139105067180221) (lf 1135017070347386952)) (node (node (lf 105015240155279) (lf 114362363789326) (lf 105015240155279) (lf 105015240155279)) (lf 140202699612319) (lf 9482770506747171700928) (lf 9150449838557864919070)) (node (node (lf 3825639449) (lf 9445471644047699640352) (lf 3825639449) (lf 3825639449)) (lf 7584129097) (lf 3359063) (lf 9150620984139798331438)))) (node (node (node (node (lf 1597575) (lf 8486403092794760036404) (lf 1597575) (lf 1597575)) (node (lf 1126004373065261234) (lf 999913477223727136) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1135039063399416036) (lf 3375481)) (node (node (lf 10805780629) (lf 9372063014101892137072) (lf 10805780629) (lf 10805780629)) (node (lf 116561655931074) (lf 1153051259596439612) (lf 116561655931074) (lf 116561655931074)) (lf 16980582645) (lf 1008913530592428078)) (node (node (lf 125905424130211) (lf 140751448465536) (lf 125905424130211) (lf 125905424130211)) (lf 14967038151) (lf 9445881521099733975230) (lf 1117015865977405536)) (node (node (lf 16174686383) (lf 882795696850501652) (lf 16174686383) (lf 16174686383)) (lf 15101206689) (lf 3424537) (lf 8412580081105698816040))) (node (node (node (lf 13423149190) (lf 9150593969139103825978) (lf 13423149190) (lf 13423149190)) (node (lf 12953559221) (lf 891820489365307428) (lf 12953559221) (lf 12953559221)) (lf 9372026984762097385646) (lf 3441023)) (node (node (lf 1548443) (lf 114361222987796) (lf 1548443) (lf 1548443)) (node (lf 1646791) (lf 140753327751296) (lf 1646791) (lf 1646791)) (lf 2023655) (lf 1116999922052169780)) (node (node (lf 1384489) (lf 7305631307199385174030) (lf 1384489) (lf 1384489)) (lf 16711852185) (lf 70926889590849) (lf 1144050657881211000)) (node (node (lf 93091568025198314593337380) (lf 1071971070456479764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134705543946405) (lf 3195179) (lf 8855473075661373751336))) (node (node (node (lf 7748434236364146507923) (lf 9298194946625347829824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575599) (lf 8191201142220318539824) (lf 12953575599) (lf 12953575599)) (lf 1153054011731837104) (lf 1135014318682636312)) (node (node (lf 105014032031887) (lf 107764153450544) (lf 105014032031887) (lf 105014032031887)) (lf 16040714439) (lf 17114816747) (lf 1026927930309902400)) (node (node (lf 1941681) (lf 7305703364793423233038) (lf 1941681) (lf 1941681)) (lf 8389402709) (lf 141304358772929) (lf 6862972508620426952734)) (node (node (lf 1564851) (lf 1062958374045925402) (lf 1564851) (lf 1564851)) (lf 9076870067985174806694) (lf 3350935) (lf 8486367060699206123566))) (node (node (node (lf 5838725143) (lf 9150593984532266614870) (lf 5838725143) (lf 5838725143)) (node (lf 96718788228421268019740704) (lf 1062971569662050352) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2056419) (lf 900827139132686376)) (node (node (lf 12953329823) (lf 135805525262396) (lf 12953329823) (lf 12953329823)) (lf 14698586323) (lf 1153060609606975676) (lf 1026937276360065108)) (node (node (lf 1071961176731410598) (lf 936857583674245134) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 9371954918371161194654) (lf 9482761497348356702400) (lf 9298167906335885885470)) (node (node (lf 8120705081) (lf 1062946279820492832) (lf 8120705081) (lf 8120705081)) (lf 6778593321) (lf 3277149) (lf 7084387492795500675124)))) (node (node (node (node (lf 2483200005) (lf 9298122882434240004148) (lf 2483200005) (lf 2483200005)) (node (lf 35738222026805) (lf 1062971568588308512) (lf 35738222026805) (lf 35738222026805)) (lf 69826572574767) (lf 3473785)) (node (node (lf 1319065) (lf 792711603165724686) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 15839396036) (lf 1630279) (lf 1630279)) (lf 16980549861) (lf 1116999921649516590)) (node (node (lf 125906229469349) (lf 140753327513728) (lf 125906229469349) (lf 125906229469349)) (lf 14430150809) (lf 70927023841401) (lf 1080989267981631588)) (node (node (lf 16174686377) (lf 8191147083631627206676) (lf 16174686377) (lf 16174686377)) (lf 1594330349893869602) (lf 3162395) (lf 8412616109902717845544))) (node (node (node (lf 3154370575) (lf 9298239979323086733370) (lf 3154370575) (lf 3154370575)) (node (lf 1548469) (lf 936857585150640164) (lf 1548469) (lf 1548469)) (lf 7584210993) (lf 878297595049787416)) (node (node (lf 103364831690900) (lf 806241101060374560) (lf 103364831690900) (lf 103364831690900)) (lf 1712329) (lf 17249018101) (lf 963877535123947578)) (node (node (lf 12416524453) (lf 9445453619753585475598) (lf 12416524453) (lf 12416524453)) (lf 16711753881) (lf 70926621089889) (lf 6420223625954293252120)) (node (node (lf 9002857885867424759972) (lf 1153051256912085012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1099004218327990436) (lf 3326251) (lf 7084360467899201519662))) (node (node (node (lf 10182981059645284720658) (lf 9298276011418640646208) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12819325087) (lf 891820490170613808) (lf 12819325087) (lf 12819325087)) (lf 1153054011597390000) (lf 878300893987373086)) (node (node (lf 8191210140627843072142) (lf 1112511165563125808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16040714383) (lf 16846119099) (lf 1135014321366990912)) (node (node (lf 1941693) (lf 8781442890692871716878) (lf 1941693) (lf 1941693)) (lf 69825498701911) (lf 141304224686305) (lf 9371729702649489375262)) (node (node (lf 1564823) (lf 1153035864151949338) (lf 1564823) (lf 1564823)) (lf 6913040425) (lf 3522881) (lf 8412616113201252728878))) (node (node (node (lf 14429642899) (lf 8855473106447699329120) (lf 14429642899) (lf 14429642899)) (node (lf 106115288670369) (lf 891820490975920188) (lf 106115288670369) (lf 106115288670369)) (lf 1728691) (lf 1026927928699289640)) (node (node (lf 12953329817) (lf 135802975191110) (lf 12953329817) (lf 12953329817)) (lf 1744981) (lf 2089087) (lf 1135023667417153620)) (node (node (lf 1071961176664227982) (lf 999913476015767566) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8657838175) (lf 3318163) (lf 9371981904228622581790)) (node (node (lf 12416622761) (lf 936852087323983904) (lf 12416622761) (lf 12416622761)) (lf 8120770601) (lf 3342687) (lf 8486340042399976734772)))) (node (node (node (node (lf 1237127) (lf 9298239976024551850036) (lf 1237127) (lf 1237127)) (node (lf 1423172670715281460) (lf 6936768495413189017636) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 140203907735783) (lf 3219847)) (node (node (lf 155035032076315) (lf 107764153171982) (lf 155035032076315) (lf 155035032076315)) (node (lf 7896134315035445444742) (lf 130857723002990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16443547829) (lf 878307492533633076)) (node (node (lf 11342766243) (lf 1062930885449515022) (lf 11342766243) (lf 11342766243)) (lf 16711868617) (lf 70927023808625) (lf 1080990367493259366)) (node (node (lf 434227) (lf 1062952876085051412) (lf 434227) (lf 434227)) (lf 15504007331) (lf 3293467) (lf 9298059825442386935848))) (node (node (node (lf 113261375774854) (lf 9150593972437638709312) (lf 113261375774854) (lf 113261375774854)) (node (lf 4362592315) (lf 1071971071530221604) (lf 4362592315) (lf 4362592315)) (lf 132507192107217) (lf 900827138058944536)) (node (node (lf 52229017165839) (lf 135803645984800) (lf 52229017165839) (lf 52229017165839)) (lf 1794243) (lf 2056315) (lf 1080971125435793466)) (node (node (lf 19998818338) (lf 7305649321597894688782) (lf 19998818338) (lf 19998818338)) (lf 1117015867253129368) (lf 141304359002361) (lf 9297969744653746339864)) (node (node (lf 466967) (lf 936845489851465754) (lf 466967) (lf 466967)) (lf 7449927779) (lf 3424565) (lf 9150395804158429397038))) (node (node (node (lf 12147957909) (lf 8486529204579442917448) (lf 12147957909) (lf 12147957909)) (node (lf 17114325151) (lf 1071964475265761328) (lf 17114325151) (lf 17114325151)) (lf 2023669) (lf 1035935127282958366)) (node (node (lf 53328528793625) (lf 1153019922709741616) (lf 53328528793625) (lf 53328528793625)) (lf 1080987069898670280) (lf 8658067517) (lf 1026930679290298440)) (node (node (lf 7449485359) (lf 8191201123528620867598) (lf 7449485359) (lf 7449485359)) (lf 1576329145255452702) (lf 141303956250817) (lf 9297996769550045495326)) (node (node (lf 9076653869361316282518) (lf 7305649331493499338784) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8121016393) (lf 3457353) (lf 9298167915131978907694))) (node (node (node (lf 1253401) (lf 9298276029010826690656) (lf 1253401) (lf 1253401)) (node (lf 9445602264933595545760) (lf 1071964476071067708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8121131109) (lf 1135014319756378152)) (node (node (lf 1335331) (lf 135805659545710) (lf 1335331) (lf 1335331)) (lf 14295916693) (lf 115457138711704186634616894) (lf 1035945575126450262)) (node (node (lf 4362477615) (lf 1062971567380348942) (lf 4362477615) (lf 4362477615)) (lf 1585337444088922144) (lf 3211535) (lf 7379481348182792060968)) (node (node (lf 12953526425) (lf 9445579730438756728864) (lf 12953526425) (lf 12953526425)) (lf 16040943843) (lf 3211631) (lf 9371783757939645825076))))) (node (node (node (node (node (lf 1161947396767268868) (lf 8855301945472603127860) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 4094124059) (lf 1153029267484835872) (lf 4094124059) (lf 4094124059)) (lf 16175177957) (lf 3482023)) (node (node (lf 1261038684137005076) (lf 9150666049822886068324) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1630403) (lf 1071971073140834364) (lf 1630403) (lf 1630403)) (lf 8389566517) (lf 900827139535339566)) (node (node (lf 10773132748219717271556) (lf 1153030368271532102) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 12618104422856248672278) (lf 141304358756543) (lf 1026943873429831776)) (node (node (lf 11216124835161333678120) (lf 936836693355659284) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 123710025113761) (lf 3293461) (lf 9297942731852075089960))) (node (node (node (lf 13490266265) (lf 9298059835337991585850) (lf 13490266265) (lf 13490266265)) (node (lf 1548475) (lf 9445525689442251440164) (lf 1548475) (lf 1548475)) (lf 9372026984762366017710) (lf 3359103)) (node (node (lf 981886983952621714) (lf 1071934784022142990) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13490512069) (lf 1071978771064406110) (lf 13490512069) (lf 13490512069)) (lf 974935) (lf 1026927929504596020)) (node (node (lf 15503581351) (lf 1062934183984447502) (lf 15503581351) (lf 15503581351)) (lf 15101239449) (lf 70927023611969) (lf 1135039060579942512)) (node (node (lf 1466531) (lf 936857584076898324) (lf 1466531) (lf 1466531)) (lf 125909316706469) (lf 3309861) (lf 8486529186987256873000))) (node (node (node (lf 1204243) (lf 9150611986836148224064) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 882808892869279792) (lf 8523341871) (lf 8523341871)) (lf 141303419347121) (lf 1035935126880305176)) (node (node (lf 122606352326799) (lf 135803646017572) (lf 122606352326799) (lf 122606352326799)) (lf 16040730831) (lf 16980599019) (lf 954870336271843392)) (node (node (lf 15906250917) (lf 9445471634152094990350) (lf 15906250917) (lf 15906250917)) (lf 14698569883) (lf 141304358969537) (lf 8486258965512056012830)) (node (node (lf 1515687) (lf 114362363887642) (lf 1515687) (lf 1515687)) (lf 1108016365720846502) (lf 3178813) (lf 9150422825756193669166))) (node (node (node (lf 1237015) (lf 9150666034429723279432) (lf 1237015) (lf 1237015)) (node (lf 70922862469153) (lf 129756332163120) (lf 70922862469153) (lf 70922862469153)) (lf 2056439) (lf 878300894658461736)) (node (node (lf 6509830169) (lf 999902483382517820) (lf 6509830169) (lf 6509830169)) (lf 5839167571) (lf 141304224719085) (lf 1144024269602144328)) (node (node (lf 131404458762415) (lf 129755526578190) (lf 131404458762415) (lf 131404458762415)) (lf 140202699579551) (lf 9482770506747171569856) (lf 9298023791147809767454)) (node (node (lf 8120639541) (lf 6936768493214165762080) (lf 8120639541) (lf 8120639541)) (lf 7584129065) (lf 3424599) (lf 9298194936729743179822)))) (node (node (node (node (lf 1597587) (lf 8855337974269622157364) (lf 1597587) (lf 1597587)) (node (lf 9224227824150620029082) (lf 129756332032032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1957999) (lf 3408249)) (node (node (lf 12416393365) (lf 9372081028500401651824) (lf 12416393365) (lf 12416393365)) (node (lf 125357748953282) (lf 114362498449478) (lf 125357748953282) (lf 125357748953282)) (lf 16712114405) (lf 1026927929101942830)) (node (node (lf 15369281699) (lf 130857722298419) (lf 15369281699) (lf 15369281699)) (lf 9076798001593970114710) (lf 9445881518900173848766) (lf 1135030264486920288)) (node (node (lf 106114751783081) (lf 936838892378947604) (lf 106114751783081) (lf 106114751783081)) (lf 17248821409) (lf 3473689) (lf 8486367057400671240232))) (node (node (node (lf 109962438312070) (lf 9298167921729048674362) (lf 109962438312070) (lf 109962438312070)) (node (lf 12953559221) (lf 114362363969572) (lf 12953559221) (lf 12953559221)) (lf 9372022478413690945710) (lf 3506559)) (node (node (lf 1319061) (lf 135803645886484) (lf 1319061) (lf 1319061)) (node (lf 14027399365) (lf 1153052360450244718) (lf 14027399365) (lf 14027399365)) (lf 2023639) (lf 1135014320561684532)) (node (node (lf 3288670245) (lf 936836692953006094) (lf 3288670245) (lf 3288670245)) (lf 16711950537) (lf 70926889525345) (lf 1144052856904466556)) (node (node (lf 93091568025198314593337364) (lf 1153035863749296148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1099008066820260036) (lf 3244331) (lf 9150620980841263448104))) (node (node (node (lf 1220629) (lf 9150666030031676768320) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 1062952877964099632) (lf 12953575583) (lf 12953575583)) (lf 1085498367919390896) (lf 1144021517937393688)) (node (node (lf 8191075032088930599054) (lf 891811144321777712) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 13893165199) (lf 17114816731) (lf 1035935129564659776)) (node (node (lf 1548453) (lf 936845489046159374) (lf 1548453) (lf 1548453)) (lf 1024085) (lf 141304224751857) (lf 8264925058224903012382)) (node (node (lf 1466535) (lf 999913476821073946) (lf 1466535) (lf 1466535)) (lf 7584145509) (lf 3375425) (lf 8855301942174068244526))) (node (node (node (lf 10671562903) (lf 8486529217773582450784) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744829) (lf 9445732861622180626480) (lf 141300197744829) (lf 141300197744829)) (lf 2056371) (lf 954870334661230632)) (node (node (lf 15100813471) (lf 1153024870713393212) (lf 15100813471) (lf 15100813471)) (lf 14295916691) (lf 1153060609606910140) (lf 1035944475614822484)) (node (node (lf 1071953480082833550) (lf 8191246159524894654478) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 9371954918371161129118) (lf 3162371) (lf 9150611968144450551838)) (node (node (lf 8120639529) (lf 8781442900588476366880) (lf 8120639529) (lf 8120639529)) (lf 8121098313) (lf 3162463) (lf 7379535397975390371892)))) (node (node (node (node (lf 1105927) (lf 9150593965840568942644) (lf 1105927) (lf 1105927)) (node (lf 68723839311931) (lf 1071986464424575008) (lf 68723839311931) (lf 68723839311931)) (lf 69826438291503) (lf 3506553)) (node (node (lf 1515673) (lf 806241099852414990) (lf 1515673) (lf 1515673)) (node (lf 56630687899719) (lf 130855843954798) (lf 56630687899719) (lf 56630687899719)) (lf 16980549845) (lf 1135014320159031342)) (node (node (lf 15369412773) (lf 6493920524759159963662) (lf 15369412773) (lf 15369412773)) (lf 15101255881) (lf 70927023841393) (lf 1117018065000661092)) (node (node (lf 16174817457) (lf 8781442893991406600212) (lf 16174817457) (lf 16174817457)) (lf 15504023779) (lf 3195163) (lf 8486403086197690269736))) (node (node (node (lf 1215997190170861574) (lf 9372062984415078187066) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16980091061) (lf 1062958374717014052) (lf 16980091061) (lf 16980091061)) (lf 70926084202545) (lf 878300893584719896)) (node (node (lf 1302559) (lf 107764153319456) (lf 1302559) (lf 1302559)) (lf 1695939) (lf 16712114361) (lf 1008913531397734458)) (node (node (lf 12416589993) (lf 6493992582353198022670) (lf 12416589993) (lf 12416589993)) (lf 1117015867253227720) (lf 70926621089857) (lf 8264925054926368129048)) (node (node (lf 9002857885867424759956) (lf 1062937483324686362) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9003074083391570215076) (lf 3178801) (lf 8264952088618760306734))) (node (node (node (lf 10182981059645083369476) (lf 9372062987713613070400) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114325179) (lf 114362364067888) (lf 17114325179) (lf 17114325179)) (lf 958547) (lf 878304192522305566)) (node (node (lf 8191210140077751713934) (lf 129754386006064) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8781650092566125265038) (lf 9372081034554964132026) (lf 1144021520621748288)) (node (node (lf 129754989985956) (lf 9445525677347623534606) (lf 129754989985956) (lf 129754989985956)) (lf 53332690001951) (lf 141304224686273) (lf 7084360459103108497438)) (node (node (lf 2023615) (lf 1062971568185655322) (lf 2023615) (lf 2023615)) (lf 8121098343) (lf 3547567) (lf 8486403089496225153070))) (node (node (node (lf 10671546503) (lf 9150666047623862812768) (lf 10671546503) (lf 10671546503)) (node (lf 141300197695649) (lf 114362364166204) (lf 141300197695649) (lf 141300197695649)) (lf 9224480056518695862450) (lf 1035935127954047016)) (node (node (lf 15101075617) (lf 16577593540) (lf 15101075617) (lf 15101075617)) (lf 5704933397) (lf 70927023726687) (lf 1144030866671910996)) (node (node (lf 1450033) (lf 129756331884558) (lf 1450033) (lf 1450033)) (lf 6510338081) (lf 3416479) (lf 6641611585233067819048)) (node (node (lf 12416622745) (lf 8191201133424225517600) (lf 12416622745) (lf 12416622745)) (lf 16040960235) (lf 3490145) (lf 8855274923874838855732)))) (node (node (node (node (lf 1368199) (lf 7896071256936496496698) (lf 1368199) (lf 1368199)) (node (lf 1423205656265465914) (lf 882802294994108452) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 132507192058031) (lf 3375485)) (node (node (lf 155035032051730) (lf 114361222938638) (lf 155035032051730) (lf 155035032051730)) (node (lf 8486430125394151096454) (lf 140753327652992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443416757) (lf 900827139937992756)) (node (node (lf 11745435815) (lf 8781316789903305113614) (lf 11745435815) (lf 11745435815)) (lf 14430052505) (lf 70927023808609) (lf 1117019164512288870)) (node (node (lf 483379) (lf 891820488291565588) (lf 483379) (lf 483379)) (lf 15772442787) (lf 3178789) (lf 8265096200508301541416))) (node (node (node (lf 3288604687) (lf 9298167925027583557696) (lf 3288604687) (lf 3288604687)) (node (lf 4362592303) (lf 1153035864823037988) (lf 4362592303) (lf 4362592303)) (lf 141303419363537) (lf 954870333587488792)) (node (node (lf 52228882915343) (lf 1071944679626792992) (lf 52228882915343) (lf 52228882915343)) (lf 1925315) (lf 8523849851) (lf 1116999922454822970)) (node (node (lf 19998916654) (lf 936838891976294414) (lf 19998916654) (lf 19998916654)) (lf 1117015867118911640) (lf 141304359002353) (lf 9297996766251510611992)) (node (node (lf 516119) (lf 8781442897289941483546) (lf 516119) (lf 516119)) (lf 7449927751) (lf 3506485) (lf 9297969756748374245422))) (node (node (node (lf 14295441557) (lf 8855464086054305038408) (lf 14295441557) (lf 14295441557)) (node (lf 1581121) (lf 1153029268558577712) (lf 1581121) (lf 1581121)) (lf 2056437) (lf 1080971123556745246)) (node (node (lf 4362346527) (lf 1153057306105086000) (lf 4362346527) (lf 4362346527)) (lf 123159329751240) (lf 8389566525) (lf 1035937878545055816)) (node (node (lf 61026184060943) (lf 1062952875682398222) (lf 61026184060943) (lf 61026184060943)) (lf 123710025195679) (lf 141303956119745) (lf 8412580075608140677150)) (node (node (lf 1515577) (lf 936838893184253984) (lf 1515577) (lf 1515577)) (lf 8121016361) (lf 3342675) (lf 8486529190285791756334))) (node (node (node (lf 1261025489527685140) (lf 9372063005305799114848) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9445602264933595480224) (lf 1153029269363884092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8121131093) (lf 1144021519011135528)) (node (node (lf 303139) (lf 140750643159168) (lf 303139) (lf 303139)) (lf 16443416773) (lf 115457138711701987074490430) (lf 1080981571400237142)) (node (node (lf 7583703087) (lf 1071986463216615438) (lf 7583703087) (lf 7583703087)) (lf 15101321425) (lf 3326223) (lf 7822203205952626606120)) (node (node (lf 16711688377) (lf 891820489096871968) (lf 16711688377) (lf 16711688377)) (lf 16846282987) (lf 3244399) (lf 7379562419573154644020))))))
set_option maxRecDepth 524288 in
private def p16650 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa14147828d074a2b445b280928197006c01d802d019603342eb4b69812e022c0ee44a7853a129c14f46038076180c01e4b67812e06da301c2590c052d961a482c096c70b5401d4b4b819a2d2a1fcc3f90581134612b84d104192d8602380a696bf047c0b643fb83f604e2063c0c705a62cb21fcc3fb07f211da5aec49d03750c1607f830494530a1416049c1868e11da4cdc2530b99170e2e18a8100422c0c1548a768b87170c4ad801b16060acc53b45ff85aa2cb22e1ca8502a628a407f814d149602bc4cd801501522704024801902b615c42d7813c85330acc0154003883217f42ff85ad0b862b3c001829896b70eac1474b59812a188a5abc3ab05252d3e2628510966b14f42764ad187f60fe4049c2fb05fe11da044c09301112b0e1808b3c957b0eac55ac2b3051d21c6177804c8c470aa4010802a8c4300dc561813c8c3b0024015461b81fe04f2309c2d115a1182e146860989360ec2303c0150216015c1d182f5052517ee01080128bf30a340158315053917ce04a8030874f2d44014430582c204f217bc2b300610ba61d383ad08ed012e17b830500960ba22f7c021055200b22edc049013d09d614c84190be6176a138c27104e917b6166829c8bd304f400180368baf04c409b81dc894f006c2f6430d895e21c2165c2cb06190c1e253830689fb129c55e44b3894212ca184c4a70611128e25184fc89ff128c27f44f9894613e227dc4a309f506b61e88ab4833b06740d641b1833a06c2134c23d04d117360d28b348b27175c2c941c18c2607022dac5cd0b6916a62e685a88aff17342bf45a18c3a16822f1c5f90bd1177e2fc85e28b03181c2c045dd8c0e17722ecc6230c4115c630585708b87182c2ec43958c360e522b7c61b0add15ce30d85ee88b7182422d43958bf60e52174c5df05d107062e181c0800f15cc00345718ae2001a2b7c56f000d2c1e2568b0695fb152c57e4abb895a2aea284c4ab0a111cee0f6873a84230694108451189561442285c4ab0a15143e255850e809b06a402641b7834606da1e4c4ad07912ae62568ab8879b12b41e643c5895a0f1243ac4ad10e90f1e25683c6879712b41e542a1850e0a8214ec28705390e8614583a085270a141494291850a0a42080c1a702010c3e257830e96570b545a7446b88d62caa5aac2c916592c062a78b0096a70ab4015460382c607722f9c5f30c0509d613a8b51803a007c0ee4b4f804605a401e4b4d892a13c2176c2ed06952d2e06581dc969315d42ce4b378ad22cdc2b545978c3a165a146c28505190a3e142828e899f133c2864b47855e0b7a5a2c01b0051083e0d2820e841b06941064b43812a03ea5a0c2eb08ed2cfe0fe8028967b0a14159828c8e831d9c06d87408b2b16542e34ae3801a0b022c1c61d0b05179e30985e687ff006c01643fd85820ffc1fe84768bc32b8c2f04b3b856a0b9259cc46108da13c259bc48d09e12cd6265820c96670a2c23b4b31803600f2597c1fd04f1180659380fa8b9718042e54b2d803600ea595c1cf08e60f1a2cdc6010b352ca601082a9053d2c9e139827703b92c960d481a700252c8e2b684210acd2c8613b856c86e3030406281dc86db0dc415c836c8a1b12ac2864b1f834601740fb81b6841706941054b1d887e0b8a105c25504152c6e128827a96330cf419c8545162f124425d4b1584a2152c1404209833e0822314c5cf0c4f18a4313409b817e026a589c0f704fd2c46024809a961f01ac1dc4b0d812200aa2dec6130b792c2e02881ae8b8b18a42e24b09823e05ac0e28138960f048c1e4459189521642582c2b505bd2c0e04a802a82eb096c210811f02e92c0625482030b212bfe12d842895fb07ec128819904f52bee13d8af983a604e225dc4a9040612ea579c4a90975179657985e4835f06740d74af7895613142844af58baa020a570c4ad15c12bce314860c95e310242774aef8ba21846309861095db12542764aeb810a17562bc86168377068c0dd45bb834607cc0db40d3880e0462067c0cf03aa034a2bbc5bb0aee162c041457b8af61752574c09500511636309858c95cf12a42478ae1038e12ea572c4a9092607e425d4ae38c46162a570c39707912b7e31185ba8b23123425d458588de07722bcc5790b2106d60d181b48373068c0dc41718c5217920b7c16f03a605c2279c6010b0906ce0d181b289df13cc22f84ee95bb0694265821095b71254278888d88da0ec22e0c49709e10ee611f826d038217042e743b3895a04941ce83c685070ecc23083b884ff0a0c0e2827e9117213c445851b11192b6624d83ae861b0c3414e4ad783a609ea185c4a706150a7e143829e95ab07ec10080fa9577048c1e545ed807600f4016802b00f209641008aba8b57186c2d545b38c0217b22bac5750b652b4e1fb82c08b4f17cc2d345ad8c3a16b2561cac30b592b461a282c0959f057409e4acd805a00ac565c2010271170631485c0959310f4563c2c705c1022604481dc8b2b186c2ca4ac58b2e2b0e30e857c8b47182c2d14ac1859200f255fc2bb05bd17de2fc85f6957b0b9c1834abb895a048c0ee410d821a004a071c24101c609b2211c4ab08462ae609383cc956f2ad444483e70f5d2ad61e783d50f6521d609183c690e30c3c038833e90df21d443783d710e121d61f183d110e909a60f0821504d11cee0f081eb0e75) (q (ReplayFast.packedGroup 6 0x16123ccc3f310ce218c1ef879891e308d403242ab80420aac4784bdf89760cfa5eec4c5091a13b25edc2b505c12f662258086971f0ad45c74bd7856a12825eac37f05c92f4e1c582e283e7068c0f94bd186960b025d1c4431745002e005802a979f00841504bcd8956109a5e5c2b905c12f2625484ab0ad5173622585cc978f270405345cd87220b922b4c5cd09a215a25e2c1670a0a109a5e1c2b705c52f06103813e83e707cc0ee4601871e18025dfc4af09560db25dec24d04f52eee254833c977309340b64bb784c6284a5dac2510a1d134e26982108177081c05d4ba1846a04625c1c24f16f308c413c4b758346069c08c4b31822207d411a81b288330efc20c4aff80de0772546c25302d90d9e1b38566859f0a1c54682ce950b081c5428b49017510660ae8418951b006c59240c582ca031401c40bb817602724e0c34913812a0622f846d076929fe257807903b91e5e00a8b828aef07942bb43f387e61e5a4cdc24f1335079e0f38ba093eb090c5bc49c9848a2722487c2451501018e117806291b312644fa48a7891e12ea0d0c1a1114d22fe03780d4916709340b948b186ea2dd243acaff0849129e1cb8874800f13cc00341a18342129c46c459b85520a3a253c14d121d06860d085b10b36067c01f88bf015e02a445885db116506860cf81a1094d294e5aa859d13fb09640b6496380362c0a16ccbb705b123c6161829c85b3032c16c8a7f051a2b0c17f82fb016a02541c6803100560b7c25d88ef803a1e6c19e42d9951a0b644b180a913fa053452942d9976a2cb400d88ef11e22cc416c8bb7856629fa5dac2c9019516be2d185ae96670a245994ac788862b1a5d9c2af051d2ec616282e2975f110c1588ac6972b0b145ca4a53807e294a5d6c15f01352eae00d8b5505b216725b3c0490135266e078827c885b08a44cd4427885a0aec2134061893e01845b34ba983e20702302c2450c092e9e0358084974b18442594ba3871a0b8a5b9c48116e52e86240819c836b12640da4b9f8a7221962408864973b096c2874b798a362dde25f84a296e72bbc4324b1b8af20372562c5cf0c4e13ea09fc5ab027d2a460f586310af609b24adc47b12b5272626184a28ecf07d424e8115037118162618359094516ee0fc84930369018e24f80630b750e1e0ff854716350b6612c8b7880ef0e1c54e8a950c0a296c03b82d9015e02a44d189c900921d9c00d802112ce2a440af809b16e62a6a04dc0bf01362b1442f4767952a0b6415a8b028bd7081c04f8b4915090b6603b8a950c0a296c501803f16ee259a03bca950c0a296c47c88fb05b60b645cf8a03007e259c00d803b0b3a17ac1ff802b00ee047c10081dc870f2a543028a5b087e0b1c54f8b9d12ce00fc50180b1015229ec27789c904c613745d0838701de03dc54d80bf0ecd2e865828a94973f0e3454a4b9d952a0b1c47c88fb173a0b6c5c34b9d96ee2a525cdc23104fd2b3e07f8ace97330afc217421f84c6087a5cbc38d05bd2e561c382de972707dc0d946058c0a2a525c8c01b01d600e25c7c091006118160c68443153a2e3c218859d12ce05145198161060a16d620c85b50c092e3e1dd83bf15222e3616182ab1717008414f4b89872e0f122cec01b15810dc600d813702620dc401c421f89ba087a0a0c59d0aea050204fc207013d2dbe0fa81b2846708cc2774b43871a2d0a250c37f09410c6e15a82c306362dba5c3c01b166217ac5bc408787160b92040c1e5010101b603684fc80ff021c0de807e970b12fc27c486583ce12ca3cdc2c3058a0c3a13ec1fd04f9128616282de838311fc2594069894207c403481c08f2f21943cd83d70f2d2e0e09781ab021517562ea8084970301d40094b7f86aa13f242fc019006d1e5642f87948c3f171430f486587e20f6c43243f387b20fbc1f987ae90c312b4255842490bf217c43083f307ca1eaa430c85f0f660fb4443485f87de0fd41f487a88f2b1e54430885f07d6219a430c3e707e221823cac7990f360f8c3ca42dd858e10fc16e407780ee01bc0154b7d805600b408f8aca96f70b2400d8b310bd60ad45bcc02b005a047c5b44b7785922c125bac4f706b92dce1628b0496e30ad45644b6f85560b7a5b2c2d5166115de2bb81b0968b107c1e3c127078d132608f813881bb01a406e8084898f131c26482c0950f091c27d4a8582ba04fa540c4c3041129de25f84fa890b12140f5821b16150c6e010829d063600aa2eac5d50965292e121826a93eb08dc58f408180a2020242ec85d0f361e5c1e8879490bb27d41f583df10b927d643283d510c1256e29681ed09662bbc13548e584ba14421fec28707f9045e24e8116811f023c0c4806f1689083e265820e91c702445a2434386860d045b545f980420ab458640cb819629da08bc1170369032e56180cb14ed17ae596825916610ff616683fc894f056c09d42cf855a0b3c01084a68597008414382ad0595170e2b985ea8197170c47188e512b6006c05a85f905660a3c016802b022608044fa82d51656032c09c49f5803600b40158201051e044c5408a8715762d945258a85080e04e41df8435023e05743f145f980360aa416785f892b7256c2e189f5007e2d945254b6d82c218821a3c349068e2dae1d283a908ed2d960a68a84854f0a9c14646038b36001a047c01b0c06175c0478b44819b) (ReplayFast.packedGroup 6 0x206410a883e836311c4236834a835b06545c7418b819e2e3c0488193008b01143a0410180220404238846d073e2f42022c0df01ca1cca021c0ab029205340a280af09de112c2d38043008a090401980cf167213bc2258adb031606b40d882e3058e0b0c1e283850326154c55b8884870b1d8401a87cc836315642a883c6835b0eec2778b3915b6062c22583850326154c0d681b0870b2b6c01980cf09de112c3a883cf07090f1e3e880350ec90e163e580350ebd062e225818b031210041e38385108a0f543c84401858e0b8c2a8884f0f260f9c42343c7878e212c3c783e710850e161ed83cf0f190906044814d172e259a0d8c887108e22140c983db0f5501160218149029a13bc22585a7015605140578241070a13c42cc846308c20d2c20085b3078a01140d8896705922b8c56041b18962112c0c588910361011656d80450066033c56d87528b670a1c2d94045831201123a9c04503261d441eb83e310851d463b180350f9d0e161208145029a052456d84ef089611b41c2855903260b8c16183c500891cc60b087550ea210443a9461582c22eaa022c0450c2a1ea41e887ac8c2b0fac1ef8882870b13140a6814909620e12120c149029a13bc22582c717a501161f883d707c61e9a021c0430962097c0a4814d09de112c02284f1098a06c2022c241008607b4258825f02920534277844b0a2605dc23c845f0eae2ec417182e50ad60b1c44888e50336009c25986150b02011407480e50e611d5e0a4814d071613ba2e9c4c309f5090602181ed02920534277851302ee090406f826d0ba61604022404382920534277844b015602bc027804309e21d5c2a88b3a8eaf131412f8149029a0e16277844b03630e2c2b5404395ba13bc231847908be125424684990eae1fe4418804301d20e2c416404383c2097c277844b0a2605dc3ac8b37106e0e14121826d0ba2174c2de85810362010c08280330f16033c0c4875b006a1f1a3acc54117620b8c41682c70592144444888e503aa1f1c3ad879b006a229c41447578932123422f846309de112c47582150eae15045d882e3102e0b1c16480e90a22224447281d50f7a1d643cd80351026229e1ab89308eaf097c225838b166d16ce16182c08b4f0e145d84573972e2a7a1fcc0bf02b627da1aec28506860fe216cc3f705a228a2066c0cd133229ac5cb8a5e82170ac456440cd94d6297c06682b1114e2eca084c2af0941033602780cd016a055453940cd94d6297c15784a114de27c41bb828f07460a3417d82ff05ea2e6c02788dd11be02b416c85a7144e06ec00a81ab021201f45aa803112ae04b405e810b0b3e16942b985b306ba0d4407284f514e613643ab8b6b019a028c15d45a782a629ca084c015035601642c385a701fe04224fcc2d5170d23be018802d003e2da2453c28d05f60e3404a887100620a6445388ee93ef02745a4813a8c3f02c40ab42098982138430f8208836b07d40da49c3823e2fa2448c25b169d223e2a2889085770ae415d84d69117145c445888f10a5267601082a90c4600b418a84a7179d25761548021005d145e27a851691db14845f3448b81da2e0a050c48b014123ae47588ed01962dec4ae44cd899a0b024aec0cb056a25724afc2c717450b761c582dc92bb257c5268a83151226744fb8a4f12ba032c53c88e7071a02a416f89c3058e01245d68a8a93ef29e447380cb00322b1c0a28a8b1456058407f8621017a29ec4fb89f895132b0c53d4a798942032a526c31b019527de06588ed11d62d544af80a9015e270c5b3899c92bb00fc4fc48e982c2026a473c0cb14f2293447488e716aa257401f89f7071a29e41588bf315112c761638b1c97e70b94203828e97df099c16c4a4d97de29325f8c2af05192fbe0a68a8897db2a7c21c8a5a9123108412d850a801300240164855911e222c428c88f1121145e28b888b111e214228bc51d0a4a145c42a4beb84b205ca448c5311121223e29b8521111d214628e851510a1223e296888e97d3096453f4be78a2a147c41f418f831e07ec5de4191812a0ad4018838d05ca064408f8be712c605aa5f3c24d04b22d0a264c19109912e5e1578b4a90e30abc5cb4399851e0a3424d83990761166656d85c1052515c62cd8609054d0eae103813f0b8e08721cec125073a0f22050c1e500a206c2039c3ab1765016e03980a100b621c2178c03d04b200ea03ac2f100ea013204fc04901fe15c42cc809e8c0703fc10380150092180c2ed4be382ba2f8a5f2c12f11852f8e0ad88a897c306940d181850d56085435e4bab803218823fbc21b042e1fda2d1c5a3020d2d2e180828c82cb03fc00a8164964b052405a45fb834e06a414385fa95531374404405386ee2aa2003c00700a52c3616482e08113051404443718566258a044c371011211a422e814d07622ad247dc3bf0b690dc6044814d11f50226044801b011e0a14592408f829a23e2044c089011e053400d8b0d018b0acc54a408980362d2c0628371011200a25a5cb7b1722052400d82b307fe02d409b813103122d2c01c4b91829a2a520b1c2b302c516d62da861a96ab0ac45d5416396d200aa044c08902c62e42029c0150356014a489c0ff0282176a0b2c1ab0211023e2ce8b5505920594047437183120dc2488c4f30b49219e193803090c72e4c01841dd9222244c0ee458588ce))) (q (q (ReplayFast.packedGroup 6 0x804101833c85b30d0c16c4449877e1a42200c4e309ce2cca1c1c2851255048627284e9166501c60388120813b0acc1c1809c878f0acc5814341858a0d0416043c385e205b21d9c43507650a7e0e28172804b00941e1829e87670efc0ae85b480db11fc03685e509650ec60ff8af287570d544fa820f0615096612c8afe86b70b9c02882f8854b163c2ee82a484570d6c124806d16ee083e2f1862e8417028c10541f9892607e40dc407b80f62e02041c06b01050746115820e811f06340e8808e866f034c15a8bd483a306340d4c0d3039a07440d281a9066e010c0a483ab071a0abc25080b505c22f2c16480d5014d0eae06982af05c90cde0a68908831b2344069847308de073c0e681d1031a22d42fd81dd058a0b2416388d301aa225c46d851102e60f3405e873083bb034c5ed418d871a034c59d41518a2e215442c40d381a602240ee83c701a611ac5c681c308ca112c57981cd08de142c2248151031a065c4528915120a0efc0b087cd0fd214843f241dd82a2034c218889f0bf6051448188c502c223ea0a8c3c71216034c1e38465038611242258af302a20514235847308ca0ec41d54151832a034e1e380d3039a05440e7816d0b3905460ee88d703ba0f1c0a880d3086211ac1d983371182101c5ba433791b616d45c6845083bb073c0e683c702e6034c23281c303a211d45f1840103ba111457982b5066d10061e380d302a211d45f181cf039a05cc0e181a5034610041df87830f8a1ee40c087cd046209ec222855711d608643f3440181a611d45c68151039a0f1c2378905088a054c285890711862f942004475878e11aa0a8c1510386073c0a7813888a3236c1df88ce87672f8c46d8161112d0cde19b83b30fb2101c1e887d487670f4c1ee84070fc10cde3eb87e5080e0fa43ef415183860cdc0e78150866f034c15a81c3039e04e408983c701a6070c0e7846b171a11340e6817303a22ecc46683370aba07740d281a3113a23cc470815f077e1f343e282150f710cde5d983b308ca11d40e880af172a0e441878303066d034e1e380d3039e070c227815182a604e2069c8d102a20f1c069844e82a3054446841a78206055a0a8c3c7089e0f1c4858151078e11ac28981cf039a06940d1815d02da1ddc3bc87830812101c3c387810906086426083d307a213843be87850c4a157419a83290b7a1dec39a84850efd05461e3846f039e07340e1850b08a2242c468890d02da057420088c502a209ec0d380ca88030f1c21881cf039a0574567816d0f1216ac20485b70f0e146c0c341a784c61dea069c1a7034604b409780d311890eae15a83aa878f11cc23281cf039a070c2fd83c9078e053421e843b02aa054c579827b019604e446288d1121a101c131812f0f261e341e8878e878f242416388f9168e0ad4239846517662cf41d8811310cd0ece44e803f116d0db61ee871686bb0b1c438435787520d72186c37b14010ba6214850a845b007c01641f789ae2cca0f9c1d302620a02046c4d705d1002611681f7078e00240e9809504f101861ac824916ed017615b8b98807310545434009878e002404a827e801300240d1808d03ae2c9c02e80b480130234127823b08020f1c01c805d17262c7c24e849301ea09fc0048561066204443ca400980ba2e4c2898b1f093a124c230847908c62364030856302a6044400482b5055a0c7c22783c906da103c0f98357061a1d2c3ba83d50ee10d5e43f87a507d621ca186c0e1141d07ce0f9862d0c22179c1ab830d01c20d64506430d87660c343b743b3896607bc3a283d10e8d0d5e1ab87690ed60fac3a1435786ae12cc0f7879f00da1e821abc86d00da21aa186c74907aa1dca0f9ca7709f613fc261875d105e0d5c4154009866e002401680a700420d14186408d83ee0f1c13c808d03e505ae0b58b6302d903c6078824f01a101b61ad806c853b2f3c14e82cd07650fce26e88ea870b0e143cc83f307ba0fd43d6447189ae11da200c4ab04a207ca1e3c145073d0e163cc83f311120f843d9408d88ba02340db437f87460e141bf43ab90ba0eac1e983ed07d21eba1d5c3ab07ba0f843d543ab8f4e0fd4442439f81222e4a1c2c3eb07c619e21bfc67b0e4a0f9c38b403984962c7c22f820c8047008c01c4121863e0a7c187411d8242047217bc09505ed0d2e101813884e302540108b52836b032c15a834b1292032c18d8a4911d606d4138434b8196232c4648b7a858710840b64271959229420dac019148e01cc50e82b117662fcc20382e101fe0b145b688e7017a0e344f34141822206d208ec11d0025030e07f8207075608740bd85a30b9102ee16a8ad2813b02542f981370262027406480c314fe2eec2eb409d812a2efc07d82710055021e15a808680870d2c0a680ab008602bc1c28145013a13741bf8572813b0b0c16482c5058e027400280ff1376290c4a18a3711d2290204ec2c9058a02740a080bb017225f20a0c9d7017a249a04ec2c305920b1c04e89cd13b21854493409d85920b14163820701762904558897d013a2d2418240bb840e050405d4385828a27844db80ff09ba286422585a7142a0dfc16382c90586285c4998a0b0032058405f862086ff112c5e9434b829206b60a688ea83170ad45634043815e05340558043035a0dfc0448b970316280a0d6c1ad16750b8e22f888c8483) (ReplayFast.packedGroup 6 0xa1c174850b0a3a04842b98403160e0dfc12f86cc88071c7c1f1871285d30534142813f039e10e42198a5d06da0234145828705d2071c0fd83c909c61c7a1b6c2bf05160adc143840285d3053414080b104f5073e09f8599011a0534145800d050e1c7458383c9039e071c0e9858f06fe097c368828104f6048429080f900510236046852d0b6a0db409f808d0a5a16d427283bb029a0afc15b82e908720f5c2eb86d30e2e10a40fd811f022604e2174c08d0a5a16d427283bb029a1c5439286d103f6102c09f82bf050a0adc39381130a2a2a0409c872903a6047c1744599857e0adc43085a689cb13942cc87248b6b163c2da81ff0da20f6c335452d811a04fc29685b50bba17941ed85310cea102c33e45e58bba1c5433c840b07c21c9c3708533065e1c2a2eec3cf07aa19e2296c08d04be0db61e883cf0e49097e12f813f06da14b22dac2030b1d14b6285840b0e2d0db612f813f096214dc285840b0e2907ce25584c51665063e36983d10d9902360a9808c80bb063c57e805c83c71c641e986e4811b078c203814d03e60db421e85d7050a023458485dd0d1e0f4434a436d829a078c20381f3027e114c1b683d10a5a1b4c142815508121cac28d872d0842134434a86bf02fa085c523452d829a14b21b6c14d027e1c5c1b686cd0a5b07ec09c81d302aa09ea1b6c52d08121c62186c30d06da1b72186c3d30b6907ce0a681e3080e04fc1018139061a10f400582b50bae07cc2f282670d9a0f4c36245e5850a0a1c4ff83bf14090c36101813903a6132425d849108be2c0457283bb027e003c229805d0a1a17cc30086150d4e0c341ce85e50c890c36142809506660c343834615850a0f4c34f86150c7a0254199830d0db51856007807d073a1792300c6d907a61bb22f9c4bb09222b9409f82bd050a0adc0078027065e0c741ce836b0be618042f286eb0dea14cc18680ed0d8d180614286af0d4a14cc18680ed0d3917ce142864d0c8614cc18680ed0c75179614280511341020e0f2808283c7101c20485e507aa0f7c1f087190e2e1b7457283290d4e1bb40f18487063a0cd437d80830c89179633a83d307a219b433d83290cde19f4197834d0ce5178e028898c8107014404145e18dc61b9428a86e68bbb057423145d7850a0a1c52e83bf14a915662ac867c8b9b0a141438a75077e29f22e4c3f50a561b7c3848331005116de19a80288b6b0f4437145a7850e0a2c1e2828511ea23f41df84330e39168e1eb872c89cf139c392871d0b330f7c33c458f857e1644579848f081915ce2628aec8a9f153c39045598cd614b433d454f8e3e14b4367450b8a161c9c392852d0da11486290870d0e1e14a438545218a421c9c29a872a8a4314bc29587248a3b147429285370e59147636b851d0da5142e28586d50a521b4a285c5370a621caa274c5370e19139e145828509ce19dc1f383f10e26051c38f44e785160a141eb83db079e19ec0a3867489cb0f5c1ed867a89c70fc433b4147891e051a1e6c1230799130634e82190d65120e38a867507e21c5a09fc285027e03340a68a9e827f0a142418a07027e00fc4b5413f850a2a6448088ff16f5001600281068187081c07f80c3030205f4083813f0b3d124e1a9830e890b2ea40f8806b15d5120e0058285153111d603581f115ea12ca14dc29b078911ce0c88ae10849118e52e815b12d1100e0e983c910e90eae40883d710190e86201839905050e7603288f10b75058e3c18ae10f01051e1da8147075d04de0108129079104c61ce813702622d440b1439d856623ba1a7c4090a9e13ba12cc20104b10cfe12780ed04f10ce624783ae85f311ec4ad84b3037e2baa041c2e70106178417c408581ce021217ec47b0a5612ca040c06b01010ae6248885b091a0d3c43442a588162d3211bc0e500fd0746051825503a1082e0f3810302710756113820a836f05f411f826c828308dc0a040f581ea2cba0cfc1fb032609e2017c2b3005d06462128127085503c61ce83c90516004a064c06f01e102362ce811f14a5002e04a838d056a11cc018800b15aa0b94069827103aa118a005c33f00160ad404a838d00620b9424185cd067a153c58c83430672034c55f82b90c3a11cc1428bb305320bec08e8b51027211d4046400b856a0254018838d067e0b9424182ab087e2aec2228abf001602c406483a102260a0a064c38d056a0b9404a8031067e0aac241843f15761114289833d0aba153c19c849116320d0c0698abf057211cc0c880d911d6118c23a80c909ae11dc04982fd075e06dc1d5819f090a08540f0882b1066209c39f8ba7052e0a92242c84910720f4c426419f90121fec40d87bf102a1cf40f5819f094a046c0be8b0e875712141d5821710061ffc1e9880487571fc43f787ed0fe61ce43fe87f5052e01ac1d544858432086c412882110461f0440f841706aa2ac2231cb5100550cfe1c682b500f20cfc2318484867f02c41c682b505ca0cfc22285cd012a00c40ab8113176601da19fc079071a0ad404a803109760cfc17584858f360b7a0eac38d0572074c0e681d703aa03ec30082510906121423182eb17bd1216187879b06dd120e19c8b17067911d61258255168511ce2578bba85730ae416f4259823e0962235c87710f214b441d4451855a0f045c5444b90fe2204296884081ab07240e280d48687)) (q (ReplayFast.packedGroup 6 0x34c09681fb0aba15842a589c30e220234396870508f60f7437380270c9e07c4073836780d617521a0c11f151907e61e1816e832b047c5f5418980220a241438079061e0e041b34133878600f2075c0eb032a04ca0a5c113068104ce143828b01d62c1c14280110a2604cc0a587270e3a0edc39283dd07a21b8438a8027076a192424e81f103261aac1ec86d0829703ac099828705162c1c096837f06da009c1ed83d7079e052c1a083290dda191415f8285056e003c0c4839d08521a3c0fc84130d4e01444d2414b850e0a2c58382bf050a0adc395871705060ed40a5849d0326062435686d30852086c2e643db81d60a1c1458b07026604b41bf836d004e004428982850e42191c1db84030e3e0ed40f8849d03261aa436783d984360f5607282f8876f03ac0998011057e0d04206814707230a1454a437f87b20fbc1f2871f068205e21b6c6df07ae0f3c37183410db90dae1c88bc286b700342db802c824f086c10b869a81d7049c075800d005a00a4198832b033719cc1a6866e828f0e2c5e14127828a00441458285001a0a1c0a381270882111c1e282830e260f7c1f087170b6e1b72093c011028e049c0cd834109cd066e38a83db0e25049e00882bf05160a1415b828707920f14093842b0336151c20e814d0505051e15f828b056e0a1c1f583d507da0f9c0a3837f0e3a0f241e281270856151c0cd4147851600341438441078a1b7c2db871e81d70a2c143867d01d61c641ea83e70e421c9c1e28441002103ae075872b05160a140a34341891e0a2c14283b481d719f4075801106820a1c2208b8907be1c821a0c3f10e4d03ae075867c8587096c16141e384a2078a082c37302090ce61448340853b008414e42db8a4a0b6a18cc0d317c1018628c806086270b342284025859a0092003c015000d0b6e218885084fb0a2c1438b0684f70ca4113c34d0ded07de1188afc83c70afc15e81d7049607da0a1c22709a104661428289093e0c0a082c0770dae148c36840eb87d61c6203bc0770a7614943884081810213a438540818a7614e439240778e52149c385401181d60174008827b0da9004602e8081050a004414186cd00ee1b441e783e701050046008813f0102136402e850b0da614ac36585150dae066436783df07ba1564362813305b61152008c28501020a2c19c813f010204141f9805d00221b345d0812d032a020c22a83d3056a1b12082c13f01020fcc02e86d101020a140a18bec81d703ac142813f01020fcc082814914b5041609f8081050a0fcc13380b1140503ae13d80eb027e01742858081050a01da075c27b023203ac11a85ba81d7046435780eb097602040f18719050a003c24886f5020a19341ce8051134504161458287066a2c1c37283d30e4103ae357808103c61c64244867d020a09f409f82bd050a0adc199870f06420dd41bd8a3113b603ac1b5427d850a0a24326827d062612441818703009e01ac2bb427d8c9a0a1400786f5073a178a0f1c28b050a09f208cc08105160a1419c810300221c6457286af023212240f1870f064a1bd4199864d014216fc2ef831906b61c0a0f1c13f05160a1c29d85270e4e1cbc25d8b07032a117c2488721111e1a5c1b6833503c50db637a86af050a003c326806500a205f44c8427d891e0eda13dc081047213ba119c0df006a0e0a0e7c00d005101761188233032e01720ccc28b050e073a02ec081046601740068199167e2ef20ccc28b050e071c1e482330102113402e82bf001a0adc2178251167e09ea02ec28b050e2c1c02e8199089908ce20f8193027e02041428233152a107c0068433153a0db44af827d0051107e040828517da08ce040813f04660fcc393441d86fe120a1d3c3a7083a1c4428a870e883b147c295872e874f1cac39685190e190ba61458287083e2ae215cc0cb040e271a12fc46302c205744a541ff8d0a0614349412184b62d7a040c121081202020e7c41d0789071e0e38ad6811b0a2c1438723160e19fa041c28b050e1b3c583866a81030484143828b029a02340408083039e0f1420e83c9025a04fc12f872b0e5a146c0ff86d284bf0a1c145814d011a04840408083039e0f141e481d3038e1074256812d01a604fc1fa85e103fe097c19883a684bf23b4225872f0a661b5a0ffc1d3038e00345748280839f04b409f800d0e3e1724390408381020484046814d027e020c38f854f0e4219dc28a852b03f61c8c38480f71629020e145828701060f120bcc28b050e1c4c583867481070a2c1438b07083a19ec33e85150cfd0206090814d027e0a2c1438081078a2c1c1e48b45083a2b9c0e381d30b222bcc041817905020a2c1438b07001a2ba20bcc6d50cd61b3436b83ed0a321b1419786ca81072b940088119027e0a1404181cf0e321a5c0bc8a1f020a1aba0e7c13f0a66146c388871b065e0fb415c40838cfa146c33f408182421024572808d0d5204fc390848701021c8c28c870906660c9418c86470dde020c37e4081811a1c840a680810d9e05541c3408195ca1aa4243813f050a003c0f0853304361c2419983250c8e01943778b0b00a216fc4c8857904ce020418c86fc824302340a6813f057e0a2c14282b7050e16640e784390866233452e81210b1e071c0ff84b707922ccc21286cf098a14c43904121850a053409f81cf087223342cc808d0516) (ReplayFast.packedGroup 6 0x1cb41aa870c811b07c42594085890e11ec356406780c20adc582406180220a2c1438b0701a603ac15f82bd05120adc04684f500c20214013811102da03641c7856701f6080c19484b5063a11dc1b484d704aa028c06b8067026a04640b989f50c5a16342f384fd0c7e07ac5d340d7801a0adc2c280d7023e00f20b9c6cb069a1b1a0b6c287010a009c030808d00220a2c58380eb02da156c18b832302e606540c786c8832b12fc008851305160a1c583824301ca037c323864b0c6607b423d84b30c1a189c0ba8a770c6a103c08f89fc831f0044289812d01061b4c31d86c708f611d402780510d3a1d9c0c741738022144c0b981950da618ec24286c6832b090c0dc81950c96256c10b81b30c7106e600885130de618fc0f6836683670044289822b032a0754319419585ce090c008851303d601ac5d385890b26189c0b8861914ee0c245d483bf0e3d05ce0088513001a190438086c903d60b0c17c811f042e1ad40ea825302d505b60888287010a009c030808d09ea00441458b0701a603ac15f82bd05120adc2b3837f065212d418e847706d2135c5068119026b1be41a686e882330dfc25f80110a260d5436587090c86090c0f58ba70b12189c0ba8a770d1a103c1a04111850a23da042c28b050e2c1c09680eb0222072c0ec84a90272044c042411180c203ac069828b050e2c1c142800d005603d40508a57012a1b3c50080df02fa197412c869081eb0a141438a8e814300340158285077e295c54b809513f2280401f896480c3018400680eb0056028412680628143018400680eb011a13d4015828b050e2c1c15f82b7085e113c050815315950286075800d00c200ac0e98062810b0c340bc86df07d21c7a031c23101e901861438027002215842ae81fb011a0a2c58380d301d6003415b8061007a00ec178811f0992270c081833b00c6021438f80a10c8d021607581fb002215742b08027001a0adc03082f101a600f401d89c30992040c19d8063011a144c088864b0e020d5403580850c4e05c45c283bf061502160738589010a01fc0f2804f02321ab2088c0eb03f600442ae8561004e003415b806105e2034c01e803b13861324081833b00c6023408f8513014219041aa81110c1a21941e88637022a1912088c0110a26189c4e48b850c72103c54640a18022144c0f882fd0c1a185c3138579010a06fc53b840f02d9018e00885130e1a190c37c847b03e212cc307861715be15e45d380d904f2084c031819d0d4901861428287004e00442b0855d03f6023425f851305162c1c06980eb00c21c24386864308f607c4259860d0c4e05d4346811f049a05cc207843b14ee09241e8865b0e0e270c56c833a80c30a1c01380110aba023425f851305162c1c14480610e3e191c07381f105fa183430b86270af202145d38067037e1bf424984a280c3009c008855d03f6023425f851301a603ac09a80a100c205d43308695032a270c20782270e01028601380110aba192c07381fb011a12fc316858d00fe013c05081b308f2121c0dc86ac8143040c05081110d590286316858d0c562b7c05081e50de62e9c18887008367009c008855d0c9618b42c6807f009e18ac2ec81fb0a261384109834d03661bcc356831103ca2e9c380413583f608fc0738134847f0044289828b050a08fc316861110ca0f4431b8645022a12741da423f897e004428980610c6605d431a81951386103c320822786aa13e20bac417150d04d625f80110a260a2414381f105fa183430b86270af202145d38067037e128c53b8353081e105c187868b023e22ca046c011025a04d42ae85610a961cb4388808d02ea08fc013864f03e20bf430b8579174e1c141888226847f0f743734175825a023407381750c9d04d6008828b050e2c1c0968135047e15142a4837f004e09ec04186d307ba1b1213dc0e90e121c341ee86da847f04b436b808d01d20394388864f0ab61cb40bac3dd004e1b9a09ac13500220a2c1438b0701d605d436b827b047d0db614289e884f70a1c069812d011a047c13d802706da28241df8a110876283a1b6c2bf057a0a2c144838f01f6159c0ea84a9096a11c213dc00d0dce00ac15f82bd05160a241e983dd0e361cb424784a908ee2da412984d6847f04b404682bf056e1a64217817d0bad05d600885130a8a15240ba827b004e08fc369863b0d9611ec0f884b30c2e15e45d380dd0d92062432c423f8022144c161870d0d2a192c0be823f03d609b42e8858d174e037438081890cc10b0e008851303da11ec25986170c3215e42bd81b70c6a0be403f821b009e2cc4340427b82ea00442a4854505160a1c58380eb001a00ac008851304f60b0c38f86cf0d221c240f681b715de0bf2161c2c307ba1b4a161c3dd0d2a05f404a89ea84f7004428986c50d0e1b8c0be823f03da11ec1368ba50ba104d600880d301d6003415b803d023e0db413d838105860adc006803b007a04b4143808d0dce2df4015813504b2270c3828963052e22e21c0c12d07021b5c04686e701d21c442ad83dd0e590e0615b800d007600f406984ab0a9209641bf427b81d60db415b800d007a047c161827a86ff0dfc07280e70d950dfe31d80e90c8509ee01380110a261b5c32780e503d609ec2ad83170e5a1c141b3c47b06cd09ee008856704f61c421b6c2b7001a00f401d80110a26)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc030867d01d60af400682b7049a0bc4127869706de198c0bd803512a103be0088061001a00a4075827300c5039e1a9835500f219c205fc35306b20d5433180790e05029e53083bf14d101a60348061083a029c0aa80a7050a053c14140a7802201a403080a7017e01a414582870792074c03080eb001a00b45748b2f066215b206ec6950da608cc33040bf89ca19dc38e83f10e3d029e03081ce81430a2c14283b502a60eba007c2bf001a0adc0078287032203c4212408d811a19e40c086d0811b060c0c2866a80d301841ad4067801a0adc0fc406180c20afc05f840d01ba019c0fa811680cf018415f80bf00d20044079840d0296159406e84d101ea028406e80eb036a01a403082bf017e10340a5808501e603bc03380110aca096c0738513023e0a2c144800d02d62d7c05381890a0211dc24d808d030a03e2077c1a3034a03d406540dd80ce0184034801101e60afc05f840d0296159412d856d01ce037408f80eb001a05ac5af81890a020d840a18139046a021407782130022144c14582890392070c0ef820101a211dc04c849b01f203ec35f83d50c7103ee11e820881f318ec34e86d30d92044436340f5824e1302079c0dd00ce047c07583fa81bb044c06e40e7895212ac2b240dd857e018420680bf81420e42053c11f057e003415b816b16be218412c40a1802201840a3408d8e4a1bfc32486ab02221bc203fc07f01e61c7203fc0bf080501a60308727050e0a2c033806908461c84075808d030a1b5403f8231070d01a60338061056e0afc034811f05160a1c050408d80d20184033811f057e0a2c15b8287011a02861e48424811b0a1c145806708461c8403082b7057e01a443087270022023c14582890a0211dc25a807e80d3019c145828715721c84030872700d2052c03f406980ce0a2c1438ab90e420184053872680cf0afc03080690296103415b80670856023407580a100d60374394872301f61a6206ec06100ce0adc15f842b011a01a40a580a100d61034075828501ba039c38e841714b9039e0758061056e0afc033842b011a01a40a5840d014201ac07c80dd8d261a442088a7081430afc2068011056e10ac006803d01d6157c5e180a101ba1a4c3488411155503765e182b7001a00f407580dd0e3a105c07340a1856e0afc215872901421a62034c0670022018415b82bf0856023407585650ac601a420680f50e521c8c34c817f01f7104c53840f5856e003401e80f50d261a441c7841112fe29c401f8a1681eb03d438e817f01f3105453840f5817e03ce39283d10e2902fe1e783d70e2d029e1e7871880d3018415b82bf00ce10ac04680690e4e1c8403fc3d70e5501a603380610ac6144c15b82bf08560234006803d01d601a40e681d303c6092c137824f093a046403f87290b461c8a03fc08d00fe1c7432e817f082a00d44aa407f897e07ec20b81750c562b7c03f87250d7a1aac10c820a80ff07ec07d817f07ae06d44df82070d7d01a628982b7057e10ac0468119056e0afc215808d001a00f403f871d0e4a1ca408d84bf082e091c0ba81a10c5a029c07c80f30c9201a432f40a783f62de203fc1fb011a05fc053841307ae255401a807f0cc1029e0bf8723082a255401a865d00ff03cc5bc406780ce094400885070a0a095c00782bd04ba029c03080eb00d60adc006803d028e26f4534894f14ca02fc076865280cf018415f828b056e0a1c03f808d00c20044033854d0a8e03d408cc6930d2a0f5c34840f5811a01845e181fb056e003401e80eb01ba039c07a80350cbe08c4075833e81eb0184075871d056e003401e828702ba0efc4a640ed82c205744a740e794d225e401f8035142203b432f40dd856e003401e80eb014305fc5348161129d023614582870799019e033806100d600440758147056e003401e82bf129e09f4214816114d101fe583842880cf1a14030806b00ce03ac03f836d01be03a432983610d1901fe15b800d007a0db407280df0c6a22fc329406b83fe05f40bf86d080cf03ac03082b7001a00f4008836b057e0adc1438a61129e09f42148a6902c21122030c06100ce0374030807f0e060284073872b05160a1c583872101d601ac07a80110daa144c0468697084201ac04681210d2d023607281f1094a046c0be81b70772174422c8611011903d60fb80a081cf151400840a180c201fc381806701a60a2c144872f0022144c05086d50486039c39584a9065e0ca419a84b50e1e1bd4326847706aa01ac25e84fd041e128a073c6d50022144c25881ed0ace0c8c19886f50c9a2ea403580e515d50286030872f002201fc38180670ac21574387872b01420376013864c81430d54008851301ce07c45d3806b0b12164c0b88619060e115c046407f80ce0184075831f063a0c5c188864d0e561c3c37a80e703e201fc35781f501420e9c09f8ba90ace185c2bc80dd0cc608bc19f40a180c2019c18f864d063a1cac0f883110dea0c5c38780110a26152c5d481890c2e2c6c331407f8e5611fc0f8870f00a201fc2c5859315be18640d781c1173e084c1d38afd0da9019e03086e505160a1c583872101a603ac15b806705be03d414b8703095e0282033c0610dca0a2c1438b070e420034015833307ba1caa030c01100c20e2c033411180a211d203cc289050e01e418740fb857a003c19f80a681af) (ReplayFast.packedGroup 6 0x1443168611001a0da4034805f00b900362898029004e1a7400688650da60c74190802a80bf002411c834f17860a14549405d90ca1b4a028c4c3048a13d430284a300de196201cc0290d96002411c800d056e132c0e8842d0076196434280e1006a0e0c0548210804f002411c80270d4a0784028813f00e200e41a7870d090212cc307861915be15ec02e86b703a210b432d868d01be06da02ec1e1042a09a40ce8177034d00e6028813f00e2002411c80390d6e0854475403980a204fc0388009047200a42658039166d01460048513012e01743858185011d009e0048239004e144c29385390a76025c3948bdd0e49009e0048239027e01c401384c50a7e13c45e180eb0072022c0048239027e1314152853f0a7a1afc35e83e30d7100e6004853f047200a412b8568804f03a4004802700a2117c25e84cb017e00e439d806d00c2183430c86270af609ac02f82150d62128c302835306aa195403c86a280bf1b0c251835306b20d540428656807300e4004802700a2132c05f84bd027e01c4074823900520afc15b834f00be02840bb808d04fa047c2128066814307840048239069e02fc074828b050e037413682150b9e1af43618627019213ea02fc6ab0c6e035c0c28a90807300240138051099602fc25e813f00e203a411c80a1069e037401c86370d02035c0f58629036d00e605f81e1042a017c314803881bb002411c88ea80731af436180390d05035e07a86aa8143002402884cb017e117c01380e90e7601b402f85d10c220186259886508fa0284353405f84d606dc34082150d050146013813f00e2002411c802905160a1c2e082a509e22cdc23c848d00a205f402f843f078a018434a868f07a21a42030c13f00e200a40048239166e009c2e084f108f21234028805f087e06040bb873b01d210b403684b30c2e17dc1be80610133047c03340518e7603a4028842d017e09b42e88611096601b2028c73b013201442e8409984da06dc121869880a31cec308858d09661bcc356864b00a208da02fc13f00e200a40048239166e0a2c143817d0302017c1748b070cc9017e09f80710052002411c8b3702ee009c2788479091a113c207873b054a03a415f82b7085e10b405f805f00db1ab403686be80bf12cc306862700be0f4439185d30d75017e38d85d30d71009e09f807100be009a038c009047210240798bc3011e0c64065405f8012017c09f80e9047200a41458287097a132c05f8071178615ac04c81e1011603bc35e86c304da173c313803909f61a0c064c40f08222ae435d409981d21aac35086b1030a020431686310bce15ec13681bd16fe0c84351408b842a032a038c0e9001208e41a78071011601b4356408b899602fc237846701d207b4064860d0c32189c2bd81b704da09ac0c080e280e3002411c834f099602fc25e80e905160a2400682b7050e1afc34d86c303da219430680990c4e2c1c251835306aa01c435a402781d2002411c8029001a0adc278848d004e1ab403686bf03a210b401d80dd01522b72036c1e10e5a085452585cf0c4e2724302835301ae022c330402788f2119422e80e903da12cc30686190c4e15ec0db806d017e09b41358181004e119422e80e3842a199c35886810c0a096432a4027857a0a1415b86830cd21b0c013825905be195c1b78359152501b60f680e90012017c25986190af606dc145828703a210b40368653160e038c0c0866481eb1ac4040c28b050e00e427d8681081e104455c86a880bb00a4004807700ba0202079c02900122f2420040ef805200240358185085a1af2075c009092a123424c86a70d5a0f8c35540e7840e26f2064c05f10ca12cc23f86a0817f090c11e86c28133090c30686190c4e15ec251826d03020182036c00d056e0a2415e836f00e207b4259860d0c32189c2bd809900da06dc34c406d83da090c1aa806d09fe1bbc20b8688813306dc345406d86aa01b427f865d082e194a040c0810d961b4c29a86d0812f08e45784077820a01dc365408b80f21c02042c0790d6901be1a9807900d31b241aa86d680c3018433f405d891a07ca014c02900b9017e02f8497050a0a24181400f85160a1c00783c480c707ec57d406181ce0d643284029850e0a2c00485570a86003c1e2855300fe12540504009801a0184016802900de0cc4195819b00c200340168029066a0cac198801100d200242b3819900c61bcc1ef86ee80c700240378063069a02fa031c061001a00a40168335066201bc1a6870c801301840068029005a0c7c0458097012a0cd4198806f0022144c03480eb0a960024042806301321c04396822b04620cfc330409983de12cc30685c5069a0af415b83690df21c44115865b049e032413c80990426243c05186b680c701840068029005a0cc418f801100d2152c0458009066a0cac037851301d61bac37486f30dee1a841aa88650c1a189c5bb823b00c502fe0348061001a00a40168331066a00442b3819907be1c22037c061001a00a4016833100c2003401480950e1e01bc36a80e900c219f40c080eb06d901be38780610022144c006802900d203ac2a5855d03fa1cbc39580bf01de03cc13c80f500de002435788650c1a189c4e482230d8103d6077801100d2152c387872f017e0184006802d057a0adc1b7866301c20ad450640f38e1e0044034854b0e5e)) (q (ReplayFast.packedGroup 6 0x143c28481c508be2bca050c4350831003e0c9800e80b312bc02c409f88822f12014c2b300510266230846d09d90026004830e80a7014c1ba837b141901f643b807d10f1014e0298a12812721ec43c851b107500060a9800080fb145443d407788d601dc43e8537107d01de298852f0a5220f2038c071048220ba038c0710436086441040718fe6085c400406b8fee207410a883480a3145c0a8888b05b614a442b4025836a06ac48b4001800200940388155019601441678a3480a32d940ac85ff016e0b3c03b89ca804b01440a68021055a00945664051829a0144000896d14c200fc504405184e202c405780a9029a00040288271012a02c405780a900020a6400b8a350196272c30189a680a328b453a89c5133e01b452a401d812a0acc03e82f70532007c00e8139061e0d0a026c0cb12ca0ae452b8a99138e056c035403d8552188c2f78025159500060a9809300022cac16a804d052a0fdc00d803d00760bc40ac807102aa023406180990122238c096813904060724068836306ca0d7c19d805b0026014407e80e3084a03bc2188a57030e16e42d6813c8133000404982b30141024e044800182a60554000407d85660bec1464001809a00040a6896500d3280401f8a5680032b0c0004047840e01aa000c04d029a032c1fb80b5000224fc4a788a1113e24bc48d81ab002a04bc13080ff005e041c2d285cb0132088410e897b09b2081420683a501e22cf405f809280030004017c40715690006026814d052a040407c801907ee02d4042809b019600bc151828f051a0ea41d282f5074600540d580ff02ca167c2d2856f09e6011c000807d00622c2404b813900ce01a421381c301aa13445e3402f8356027c14a803f14ca0ddc1598b3d156a202c4078327064a0e9401783aa813f03fc00a81ab003222f445d89eb025e056c07981070afa167c42f85ab0ade02dc09d8047167a2ad4102849b074a2f1a026c153009901ae10f8bc10b8d013603580af009901ae0a6806a813706ec24f83a9052501ae05480b1015e027c03580af016202a400c809b01d706d451089930c0626f204dc0af016202a4065810d013626e409780150356056c07f81070b3e16ac30d409b819604341598049051a0a3c17a83a300ae231446380eb02b6026c51c4057802a06ac3cb891100ad043645688af131e260c07f820707f203ac4d4409f813e01ae03580ca813f006404f80ca820b025c09c406b927e246c00a893f129e2494035891a8203288407dc03f13bd03e64c9803f130d027e4d08a2f002a28bc4d0809f138d013603880c30162013404640f583620202079c5830b420012078c347010103be06580bb176e27aa060c293081a125c04584ec809b0b5400d8b65165a05a405280b5018e0304080801305e60132075c2d9156903a60e98ae110e9038e1fb843b084903865ad832316ad00be0338137005d014602880f081bb08145b040d7829a26ca064c2b305ee044c1474005802a06ac00281ab0c0d030e0aa80b4817f140415d40bb8176033413281b4817709845f740a180362df45b2409983561374110407b856601ea03fc01900fd01ee1808091052600c430e811500c90026004807a812f002408e408d801202ea045c009098d0216004861281070024086408180120b02009c009002501fe0b0827480070574001407996de218a03bc20701fe27da038c0090bfe029405d406f89aa0842036c01500d706ac0614069895a2f32033c12315c10186305828e80bf0d241fe405989362d0202ac2ab171a2ecc5f884a7062a2572000c0590002015202ec1c71165014600481250252004a01cc009099e13342864029891e0bfc1484027855e0b72008c01f0255003e0fd819f02262be2006c1c3039a023c0bb828080130044004800d0aaa1544007802709320eec145828509ca01fc08a83b4804f00e4007800d001215042aa802707ae1ca2013c009001a15540138029011a05dc15b82bf0a82003c1dd8425013201aa013c05d00a2009c121803903da003400485550a26017c35e806116e609b2030c0df03a2197a02fc03907ae003a028c039001e0034004855500a1017601382430072003c1dd800d001215442aa85130986017c355805d0101017e1458285042a09a42e8807f0b7a12541da810303cd0176318857b04d201461eb86aa8073003c013800d001215042a885550a261c9439681850822090c01c86ad00a21afc2618ac504d1014600680090aa2003c2aa83bb05160a240d284cb0452014423b849500fd00e600680090a821544396800f0aaa1c942088027030a144c14582890346126401c86bf0996089423b805183ae083201cc243098613ec318857b00a207a40a0867a801f003400485410aa2155401c800f0e3d014613680e511b2192a01cc00d001215042aa8039001e1c7201cc00905160a141f183f102f2125420583ae804f003400485510aaa00a436886d307ae0fc4041400d8012003446c8141039d00360148027001208e400686d7098a0a9436680390da60174277853f00a101760148027001208e400686d700721b4c26282a50d9a1024028c3e30da100e6262848d16690036014802700721acc3658009057a0adc27a805d081201dc09f80510ad618b4308800d06d201a402f405d89ea00a401380390d661a74365800904720af415b84ef0a26) (ReplayFast.packedGroup 6 0x1601a8037019600144c9805b144200a41d18ab514ad016e0a9805a800b016c001800502a603ea002c003006e032c01a803f130e0174002859f0b560c12002ca01025e001202ec0350b0e15d4182405b800601c201bc037007e000c0aa8a0e806f0554533403580262aac0a6807500b9001e01a805b141e0b2c5508061006e001c4e840378032004c5558161017200dc2be8a950b2e2d2c58889aa800f016c1658aa10032004c5558035141e0d1401f8a670292032c0a28a3b01fe0c142d88b6d0b9602dc06f80db015626ac0d5800701ba0872030c0c500b7016c01a814d00d1017e01f8a0080b7053401a801302aa054c02d8ab50196040407c83a30052017602f8a10806b0174084803500bb002c5c8800280b70acc048807b060200c430e806503ea041201cc03106660e12015c2b517b1005e1de8394802700e4009835d002602bc00089ab005600044e88013007203241e38a3b002e01b201ac00303520272015c0a90025002614a828d051e0bec3048adb072e0e6c3ce87b100120a5c3d14013802600e4084802b0002283a015c00100b600e4009802b055e110c5ea402b807200ac017c2b316962c92015c03900260004159814507320212009c02b0072004c5cb82af058e00bc05a814f073203d4030402b8072004c01382af058e2ecc5f88baf00562d1c05683270062044c0ab402b805617ec02e401380722b0c01a800100720c4c0098570806b00d40008071941e016e01f8a66806b00e459e82ff05f60acc1478001035205140a48b250376032c0308adb00c611a41cd8131001207140b3809f15e6014c1c9833d00e2016c01a40718146266c038407780022a5203ac00b000500e601c8b71000101be1c58b1c80732a5401c8a5b001600fc501403983162a5201ac39300a61f7401a876c80570004163802b07ee11cc074803880db02c430180ca80cf134c037808080bf00fc534405d87ee0004163802b10c203c45d9405b89ba2ab202cc43501dd015e4c2802913e500f60a989df076600f4504404d938216ca024cb5d0376127c1494047858a0ce41ab40138bf6004a017c10b000100ae21e80008043022c275401d874600a2009c2cd16520f0401082a9003a17b4147828d075a0164009805f16960172014c0290609008e0448022805316bc0b2401d895e016a001c0b1008e2d6400e8047000600bc227401d800600a40008047012a0acc1c7801d0a060b44064828f0056018c1cc8adb04ee12e4591842e803b000c014801d008f295c54a8001015202bc0aa80cb00ce2682015c02b0062007c09c402988aa00042294003808e000c02b800100f9000e02b800100060134071802914c229a4053806d129e01245ad82a300fd01260148a6100da253c00c804880db0dc4026c02914ad012602b80a902aa02bc075402980ae011c55e804900ae000c023802906e225b41d9893e8093011c0248abd00ad01260588057008e00cc024815f0002000c07180cb04c6025414c82f7003e0fec09c829f0f9d012600080a9015e02c44d6806d019500a60008979018e00a4553404780ae000c02380c70a2602a4058804c8007000c53380a902a602c405789bd144201d406540038006015c00080a9016202bc0658077155e275402489ae80ef00041c4807702a6025455a82b305ee1874205809706962c8409c406780ce2a5a03bc0c702de09c45478a97077e10d407687e307962aec00f8ae880af2a54064861e8007015c05880af02a602a4065807704e2000a03bca21137a01d64c980e71225000e001805680db274c0368a3c80cf271c024c0490bd5000e00080af02a602a4001801d155e2a8c1d98a3e80072a5c5478a93086a0efc00182a312c6271c4d0896504be2d9a02bc05714cd0076064803d071e007202dc4ad0541015e54a8057141e008c01f89768027008417782eb053a004a02bc0af015202c44d589d1019601240648a3b05662cf414782f50746015a01ec2a70b3617bc01e899c80470acc1478b3d00360ffc14c811315962df404b805b004500f6089803c80c72b84033822c80bb008418a807501062572014c029017e01dc289802907260534058851300520e4c1b98062805300040a680e3005213dc1ba805c80530004289814d01c602fc0798029080a102c0aa80c105260a3c04c829b065203f2014c00101c600a405f407d8b362674153407788160a4c191828e80c702fc28980e10222018c17b405d8a2601da014c51300ba2ed4014807c80bb144c02e8092817f2a4c05f80470a260e4c0a6800106f2144c52b8a97086e099c27b8114817f011c289839300a6000450884f700ee00042198a1080ef21ec5da8af700bb02fc03b40479526011c02e843709ee144c00080b10196098c0bb815d02362e7442981c702ee05745dc87ea80bb017452b40478002011c05880cb04c6054c51e80a9015e274c4d681ab040e176c2ca821c808f011c000808914d101760448047829a01740588a6511ce0004553897502be011c05489ce80bb053408b8119086e13dc0768513000202c4065826302362e7402e885282371fac5da87ce8233053452b411780022a5a08ac87b176a20ea014c0290761044600080e30222014428781d3038a04e417b4111800202fc049810d864a0cbc14640fd90de21da079c375154d03be1df87e281c710cc21c8a68817f))) (q (q (ReplayFast.packedGroup 6 0xb1c0ee400781a62cec0e6846f0a220e341c58009016200a400c803309ee034c047800d04ce008a002c0130592001400a80130592003c1bb8083000e004c1648377013d004e0028003002601841bb8072802b000402f400f800a0dd400782c906f6002c032400f800a144c0298003802e000a002c2d3058a0042000c035000a00040a6815302aa00bc03e816f00a2025c00a81ab01fe00dc0078025040a04bc083859f0b4a16ac2e5813b02fa0872007c02f000a00040aa831b00e22ecc5f882b117e62e24203832501ee003c1c24037809e0ad403c4025800200945d98070804b101c2058025030a01aa01ac005000200bc0388b9700fd00be0028b710003000403d4005829a001200bc08900210016008800b0022001400b82b5005d005e008831b02a6005a017c0050022103c18d816f02a605540178445081209fc05d8035006e13740ae87d2806b00d40424037807e0ecc02c402f802200bc05580050636054c0aa82e1058a00dc01e83b300d100f60088005063605540a98011058a00dc01e8a85006900f61d98094806f02140498a85006d00be0028011081e0c6c0b78153008200f40ae80871766101c01740418022054c0aa8079000e0014008840f063605bc0aa827f017600d40ae8acf0f6a16b40d585fd0142024201ac3b300e90096403817f0f69005e02183b300b50016008831b02aa02740a9808f00da0ac45d983a100c6102c023806715860044045831b00ba01b45d983a3077e03fc0da8035015e0264002804902ca206c2cf85a909be136c02080170096160422d4023886e214a00ec0110027008c009801d145d004e03b81030025001600280248163001445140af800a2262054c00512e1029e0028966814700144a9409f800a24ca04ec0051135026e002891c8133001448b4097800a258204ac0051245024e00289208123001448c408b800a24da020c0050081021e002893a810b001449c4083800a24d203fc005123d01f6002895480f700144bc4075800a2562039c005125d01c6002896880db00144a54069800a25ba033c00512a10196002893080c300144ba405f800a25f202ec0051299016e002892c80b300144b94057800a25fa028c00512890136002894280870014494403f800a251a01ec005127900e60028980806f00144a04035800a2252019c005115500a600288a8803300144494013952e28bc00882cf151e02241d98a56802300144bb800502aa032c00089790022253c4b28ab515862af41d1891b127e1e5c2d78ace802300140a689768013034c1648bda800b00640028013028a00240088029055e0534084828d17b2052452082f5148a06b41bb80bd09ba22c42e18350805300640098145029a28ca00cc005002600d408480330086052447382af051e0e8c00c8009005226c201ac00517ae00cc00c8a9a806700cc00c8013000a00d41578149051e0e8c02b80088067004c0028043006a0abc5ec8019006626d201ac005002600ac0198019153d00ce00880bd001222c42f885ad060900660a68013802200fc0028bd70066296401988d5003206340048013002200145cb82af051e0a3424d8a6d00e62b4401a8033002200145cb8a6d01b2030a01aca23074a265446a818d01b202b4024804d036a02ec13f81ab14c62e241df8804803300145eb8005071600cc536801914b100ce008803f000a00cc009816f002202f41bb83530012058401a838b019a22c42f885f50b5a15fc2f4403581b21d3c06780d50146122c05687c30f9206d40728217042a1cdc3ee88d90f6d007e1df87da8013002401a8013000a004452e8b971766265c538815500e6006404d840b036a28941c58b130356033405d8aa880130014008801317ae007c01b814500860ad4015814d029201e427782b5063603644758a9d14862a9455981ab04ca13745d98009001e202200fc035002600145eb801f006e29745cb8996806f010c06b401f806e00140a2812d00260c6c15a802b005a05340a48031003e0f2c01c819715620e7c008801306ee2a744758a4315662cf413281ab064e200201cc2b500720b9201bc12d006a004c0028a5d055e2cf40188327003229c201ac03f002100661578bf28023004c0028033056a002c0088a1702a605540a689e313f605bc4f7815b140a2e5c5f98bb30136262c1c584070356286c21c87ba802300d4002831b001600f45058019006e0ad4009803317662fc40288145021e044c4f6816f171200c4008815f077e10d4196816304ea0fd43f24051800a002c01e8b97131200dc4f0805113da052402bc02911d5014601e800500160c6c4f083b3141500f6002800b056a2f5c009815302aa053401e803517e62ecc5f8838b021a2c4c203840b064e18740188105038a143c02880cd0766279201ec00502aa054c01b800b0636277402b8b97006900de00282b507460a3c01ac00500160c6c00989ff140628140a9814d13b60ecc4f4402f97120162003c445010d001600380af000900760a98a94800f001c002c005029a26ac002814d005e032c01a8a95028a0acc51d801d051d00be0a48004800f001c0558005005e2a52003c14d000b001401f8003141e00d401e805e800b00140598037000e299201bc005006e02bc4f5403786a6032c019801302de00d4076800501b202f405580e7019e17e43a682d700cd) (ReplayFast.packedGroup 3 0x2005c2c9000100160448001800200445cb800c800300445eb800d000a00440058055000202a2005c011175e002c5f8400580220abc002800f0026000456380a2802705dc005c011058e21c45d9802705fe000401082af168e2e6c19380310c3a044c1cc82e3020a020417680d5015a00e404f88eb09ba0112002c00f052a004415780011766002c0098113028a05bc0188b89064e2d1c00280570146057400f40138002015c000804d00260ecc051401380020044026809b17660abc14a8149005601e44758b8915b600e40d583bf09ba206a007cbf10021003600080a680130b2404040038016000a003c337000e)) (q (ReplayFast.packedGroup 2 0xad400d800d002e004c037801f0942076c06880a500090006005800f002a0ad4000811f0031001600480050836004200cc00f00590016005801900030014099800080130024000401f961a000200dcb7b000100660468000802f0bc400040158b3a0002009cb2b00010046002844c801f006c000400d8076) (ReplayFast.packedGroup 0 0xe80030016001c00780150002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16650 : (runProg 6 (evenMask 217) (s16650,get4 s16650 0) p16650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h68 h70 h85 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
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
  have u40 := (R u46 (R u38 (R u37 Z1907 37) 38) 46)
  have u34 := (R u46 (R u38 (R u37 Z1910 37) 38) 46)
  have u54 := (R u46 (R u38 (R u37 Z1913 37) 38) 46)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u78 := (R (R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72) u102 102)
  have u86 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u102 102)
  have u14 := (R u78 Z671 78)
  have u22 := (R u86 Z1095 86)
  have good : Claims4 f s16650 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5601,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1428 91),(R (R Z7445 u34 34) u40 40),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2748 u85 85),Z3823⟩,⟨⟨(R Z588 u44 44),Z5852,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1657,(R Z7697 u40 40),Z1657,Z1657⟩,(R u57 Z2950 57),Z4372⟩,⟨⟨(R Z878 u85 85),(R Z6568 u34 34),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u108 Z2158 108),Z3239,Z4640⟩,⟨⟨(R u8 Z1218 8),(R Z7171 u54 54),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u108 Z2467 108),Z3395,Z5334⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5656,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z7504 u40 40),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,Z2841,Z3874⟩,⟨⟨(R u78 Z645 78),(R Z6140 u40 40),(R u78 Z645 78),(R u78 Z645 78)⟩,⟨Z1815,(R (R Z7773 u40 40) u54 54),Z1815,Z1815⟩,(R u57 (R u27 Z3003 27) 57),Z4436⟩,⟨⟨(R u91 Z970 91),Z7054,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u108 Z2259 108),Z3271,Z4704⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7249 u34 34) u40 40),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2537,Z3489,Z5390⟩⟩,⟨⟨⟨(R (R u8 (R (R Z376 u4 4) u6 6) 8) u40 40),Z5737,(R (R u8 (R (R Z376 u4 4) u6 6) 8) u40 40),(R (R u8 (R (R Z376 u4 4) u6 6) 8) u40 40)⟩,⟨(R u27 Z1559 27),(R Z7558 u54 54),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2894,Z4092⟩,⟨⟨Z755,Z6354,Z755,Z755⟩,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R u57 Z3112 57),Z4508⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z7090,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,(R u101 Z2313 101),Z3293,Z5010⟩,⟨⟨(R u27 Z1377 27),(R Z7345 u40 40),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2632,Z3572,Z5521⟩⟩,⟨⟨⟨Z501,Z5776,Z501,Z501⟩,⟨Z1620,(R Z7652 u40 40),Z1620,Z1620⟩,(R u121 Z2932 121),Z4244⟩,⟨⟨(R u8 Z786 8),(R Z6494 u34 34),(R u8 Z786 8),(R u8 Z786 8)⟩,(R (R Z2060 u72 72) u102 102),(R Z3180 u54 54),Z4576⟩,⟨⟨(R u21 Z1164 21),Z7126,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2418,Z3310,Z5263⟩,⟨⟨(R u27 Z1395 27),(R Z7408 u54 54),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2657 52),Z3708,Z5574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1470,(R Z7453 u40 40),Z1470,Z1470⟩,(R u86 Z2794 86),Z3839⟩,⟨⟨(R u68 Z596 68),Z5863,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7724 u54 54),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2955 57),Z4388⟩,⟨⟨(R Z908 u22 22),(R (R Z6618 u40 40) u54 54),(R Z908 u22 22),(R Z908 u22 22)⟩,(R Z2194 u44 44),Z3258,Z4656⟩,⟨⟨(R u86 Z1228 86),(R Z7199 u54 54),(R u86 Z1228 86),(R u86 Z1228 86)⟩,Z2471,Z3432,Z5339⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z5684,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u86 Z1535 86),(R Z7514 u40 40),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2855,Z3881⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z6162,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u68 Z1848 68),(R Z7811 u40 40),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 (R u91 Z3029 91) 121),Z4452⟩,⟨⟨(R u91 Z982 91),Z7068,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2263 108),Z3275,Z4720⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7267 u40 40),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2584,Z3496,Z5404⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5741,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1572 27),Z7634,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2901,Z4108⟩,⟨⟨Z760,Z6450,Z760,Z760⟩,(R u101 Z1988 101),(R u121 Z3137 121),Z4524⟩,⟨⟨(R u86 (R u70 Z1135 70) 86),Z7107,(R u86 (R u70 Z1135 70) 86),(R u86 (R u70 Z1135 70) 86)⟩,(R u101 Z2322 101),Z3298,Z5205⟩,⟨⟨(R u91 Z1381 91),(R (R Z7359 u34 34) u54 54),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2644 u116 116),Z3601,Z5535⟩⟩,⟨⟨⟨(R u27 Z518 27),Z5788,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1628,(R Z7665 u40 40),Z1628,Z1628⟩,(R u121 Z2936 121),Z4268⟩,⟨⟨(R u8 Z797 8),Z6516,(R u8 Z797 8),(R u8 Z797 8)⟩,(R (R Z2086 u33 33) u45 45),Z3202,Z4592⟩,⟨⟨Z1193,(R Z7135 u34 34),Z1193,Z1193⟩,Z2429,Z3314,Z5292⟩,⟨⟨(R u27 Z1399 27),(R Z7424 u34 34),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u52 Z2661 52),Z3722,Z5580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1498 u85 85),(R Z7466 u40 40),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2811,Z3860⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z5872,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1762 u66 66),(R (R Z7738 u34 34) u54 54),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u121 Z2975 121),Z4404⟩,⟨⟨(R u86 Z920 86),(R Z6702 u54 54),(R u86 Z920 86),(R u86 Z920 86)⟩,(R u108 Z2251 108),Z3263,Z4672⟩,⟨⟨Z1234,(R Z7228 u34 34),Z1234,Z1234⟩,Z2481,Z3437,Z5369⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z5695,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z7526 u34 34),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,Z2859,Z3886⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z6225,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u68 Z1857 68),(R Z7846 u54 54),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3052,Z4468⟩,⟨⟨(R u68 Z1021 68),Z7077,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u108 Z2267 108),Z3279,Z4930⟩,⟨⟨Z1331,(R Z7284 u54 54),Z1331,Z1331⟩,(R Z2589 u116 116),Z3522,Z5410⟩⟩,⟨⟨⟨Z475,Z5748,Z475,Z475⟩,⟨(R u91 Z1586 91),Z7641,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2909,Z4192⟩,⟨⟨Z773,(R Z6462 u40 40),Z773,Z773⟩,(R u101 Z1998 101),(R u121 Z3144 121),Z4540⟩,⟨⟨(R u86 Z1139 86),Z7113,(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R u46 (R (R Z2352 u14 14) u45 45) 46),Z3302,Z5230⟩,⟨⟨(R u91 Z1385 91),(R (R Z7374 u40 40) u54 54),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u52 Z2649 52),Z3616,Z5539⟩⟩,⟨⟨⟨(R u91 Z548 91),Z5839,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1640,(R Z7685 u54 54),Z1640,Z1640⟩,(R u121 Z2942 121),Z4284⟩,⟨⟨Z809,Z6532,Z809,Z809⟩,(R u121 Z2106 121),(R Z3209 u110 110),Z4608⟩,⟨⟨(R Z1198 u85 85),(R Z7142 u54 54),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2433,Z3321,Z5302⟩,⟨⟨(R u27 Z1404 27),Z7433,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2665 52),Z3752,Z5590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5636,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1507,(R Z7487 u54 54),Z1507,Z1507⟩,(R (R Z2829 u39 39) u53 53),Z3864⟩,⟨⟨Z618,Z6123,Z618,Z618⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7747 u34 34) u40 40),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u121 Z2979 121),Z4420⟩,⟨⟨(R Z933 u66 66),Z7044,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u108 Z2255 108),Z3267,Z4688⟩,⟨⟨Z1245,Z7237,Z1245,Z1245⟩,(R u121 Z2519 121),Z3445,Z5378⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5715,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z7541 u40 40),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,(R u52 Z2877 52),Z4076⟩,⟨⟨Z726,Z6316,Z726,Z726⟩,(R u101 Z1895 101),(R u108 Z3097 108),Z4492⟩,⟨⟨(R Z1037 u116 116),Z7084,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u108 Z2271 108),Z3283,Z4979⟩,⟨⟨Z1357,(R Z7312 u40 40),Z1357,Z1357⟩,(R Z2593 u116 116),Z3546,Z5516⟩⟩,⟨⟨⟨(R Z485 u14 14),Z5752,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1596 91),(R Z7647 u34 34),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2918 57),Z4212⟩,⟨⟨Z777,Z6485,Z777,Z777⟩,Z2045,Z3158,Z4556⟩,⟨⟨Z1148,Z7119,Z1148,Z1148⟩,Z2392,Z3306,Z5244⟩,⟨⟨(R u91 Z1391 91),(R Z7395 u54 54),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2653 52),Z3645,Z5548⟩⟩,⟨⟨⟨(R u91 Z557 91),Z5848,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1653,(R Z7692 u34 34),Z1653,Z1653⟩,Z2946,Z4300⟩,⟨⟨Z822,(R (R Z6558 u34 34) u54 54),Z822,Z822⟩,(R (R Z2141 u34 34) u44 44),Z3232,Z4624⟩,⟨⟨Z1206,(R Z7150 u40 40),Z1206,Z1206⟩,Z2445,Z3337,Z5328⟩,⟨⟨(R u91 Z1424 91),(R Z7441 u54 54),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2732 101),Z3763,Z5595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5602,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1429 91),(R (R Z7450 u34 34) u54 54),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u86 Z2786 86),Z3824⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5853,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1658,(R Z7702 u54 54),Z1658,Z1658⟩,(R u57 Z2951 57),Z4376⟩,⟨⟨Z883,(R Z6570 u40 40),Z883,Z883⟩,(R Z2168 u110 110),Z3245,Z4644⟩,⟨⟨(R u8 Z1220 8),(R Z7180 u40 40),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u108 Z2468 108),Z3413,Z5335⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1528 86),Z7507,(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z2850,Z3875⟩,⟨⟨(R u78 Z647 78),Z6150,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1818,(R Z7775 u40 40),Z1818,Z1818⟩,(R u57 (R u27 Z3012 27) 57),Z4440⟩,⟨⟨(R u91 Z971 91),Z7059,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2260 108),Z3272,Z4708⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7254 u34 34) u54 54),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2541,Z3491,Z5395⟩⟩,⟨⟨⟨(R (R u8 (R Z377 u6 6) 8) u40 40),Z5738,(R (R u8 (R Z377 u6 6) 8) u40 40),(R (R u8 (R Z377 u6 6) 8) u40 40)⟩,⟨(R u27 Z1560 27),(R Z7564 u54 54),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2895,Z4096⟩,⟨⟨Z757,Z6366,Z757,Z757⟩,(R u101 Z1985 101),(R u57 Z3118 57),Z4512⟩,⟨⟨(R u86 Z1132 86),(R Z7092 u54 54),(R u86 Z1132 86),(R u86 Z1132 86)⟩,(R u101 Z2316 101),Z3294,Z5201⟩,⟨⟨(R u91 Z1378 91),(R Z7350 u54 54),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2639,Z3575,Z5525⟩⟩,⟨⟨⟨(R u78 Z504 78),Z5779,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1621,Z7655,Z1621,Z1621⟩,(R u121 Z2933 121),Z4248⟩,⟨⟨Z787,(R Z6502 u40 40),Z787,Z787⟩,(R (R Z2061 u72 72) u102 102),Z3186,Z4580⟩,⟨⟨Z1180,Z7127,Z1180,Z1180⟩,Z2421,Z3311,Z5264⟩,⟨⟨(R u27 Z1396 27),Z7409,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u52 Z2658 52),Z3713,Z5577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1494 u85 85),(R Z7458 u54 54),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u86 Z2797 86),Z3854⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z5869,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7730 u54 54),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2956 57),Z4392⟩,⟨⟨(R Z909 u22 22),(R Z6622 u40 40),(R Z909 u22 22),(R Z909 u22 22)⟩,(R Z2195 u44 44),Z3259,Z4660⟩,⟨⟨(R u86 Z1229 86),Z7200,(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u108 Z2478 108),Z3433,Z5360⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z5685,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u78 Z1536 78),(R Z7519 u54 54),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2856,Z3882⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z6166,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u68 Z1851 68),(R (R Z7815 u40 40) u54 54),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 (R u91 Z3038 91) 121),Z4456⟩,⟨⟨Z985,(R Z7072 u34 34),Z985,Z985⟩,(R u108 Z2264 108),Z3276,Z4724⟩,⟨⟨Z1324,(R (R Z7269 u40 40) u54 54),Z1324,Z1324⟩,Z2586,Z3517,Z5405⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5743,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1580 91),(R Z7635 u40 40),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2905,Z4112⟩,⟨⟨Z761,Z6452,Z761,Z761⟩,(R u101 Z1995 101),(R u121 Z3138 121),Z4528⟩,⟨⟨(R u86 Z1136 86),(R Z7108 u34 34),(R u86 Z1136 86),(R u86 Z1136 86)⟩,(R Z2325 u110 110),Z3299,Z5207⟩,⟨⟨(R u91 Z1382 91),(R Z7362 u40 40),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2645 u116 116),Z3602,Z5536⟩⟩,⟨⟨⟨(R u27 Z522 27),Z5799,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1629,(R Z7666 u40 40),Z1629,Z1629⟩,(R u121 Z2938 121),Z4272⟩,⟨⟨(R u78 Z804 78),(R Z6522 u54 54),(R u78 Z804 78),(R u78 Z804 78)⟩,(R u121 Z2093 121),(R Z3205 u110 110),Z4596⟩,⟨⟨(R Z1195 u85 85),(R Z7136 u34 34),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2430,Z3315,Z5295⟩,⟨⟨(R u27 Z1400 27),(R Z7426 u40 40),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u52 Z2662 52),Z3742,Z5583⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z5629,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1500,(R Z7467 u40 40),Z1500,Z1500⟩,Z2813,Z3861⟩,⟨⟨(R u68 Z608 68),Z6110,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R (R Z1763 u66 66) u102 102),(R (R Z7743 u34 34) u40 40),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,(R u121 Z2976 121),Z4408⟩,⟨⟨(R u86 Z922 86),(R Z6704 u54 54),(R u86 Z922 86),(R u86 Z922 86)⟩,(R u108 Z2252 108),Z3264,Z4676⟩,⟨⟨(R u86 Z1238 86),(R Z7230 u40 40),(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R Z2485 u110 110),Z3439,Z5370⟩⟩,⟨⟨⟨Z300,Z5700,Z300,Z300⟩,⟨(R u86 Z1541 86),(R (R Z7528 u34 34) u54 54),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u52 Z2864 52),Z4056⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z6285,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z7852 u54 54),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,(R Z3075 u44 44),Z4472⟩,⟨⟨(R u68 Z1027 68),(R Z7079 u54 54),(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u108 Z2268 108),Z3280,Z4935⟩,⟨⟨Z1354,(R Z7290 u54 54),Z1354,Z1354⟩,(R Z2590 u116 116),Z3524,Z5412⟩⟩,⟨⟨⟨(R Z480 u14 14),Z5749,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1590 91),Z7642,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2910 u116 116),Z4200⟩,⟨⟨Z774,Z6474,Z774,Z774⟩,(R u101 Z1999 101),(R u121 Z3149 121),Z4544⟩,⟨⟨(R u86 (R u70 Z1140 70) 86),(R Z7115 u54 54),(R u86 (R u70 Z1140 70) 86),(R u86 (R u70 Z1140 70) 86)⟩,Z2382,Z3303,Z5231⟩,⟨⟨(R u91 Z1387 91),(R Z7375 u40 40),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2650 52),Z3617,Z5540⟩⟩,⟨⟨⟨(R u91 Z550 91),Z5842,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1642,(R Z7686 u54 54),Z1642,Z1642⟩,(R u121 Z2943 121),Z4288⟩,⟨⟨Z813,(R Z6534 u34 34),Z813,Z813⟩,(R u121 Z2109 121),(R Z3210 u110 110),Z4612⟩,⟨⟨Z1199,Z7144,Z1199,Z1199⟩,Z2435,Z3323,Z5304⟩,⟨⟨(R u91 Z1421 91),Z7435,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2666 52),Z3756,Z5591⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5645,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1513,Z7488,Z1513,Z1513⟩,Z2836,Z3866⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z6124,(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z1797,(R (R Z7760 u34 34) u54 54),Z1797,Z1797⟩,(R u121 Z2980 121),Z4424⟩,⟨⟨(R u27 Z954 27),(R Z7045 u40 40),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2256 108),Z3268,Z4692⟩,⟨⟨(R Z1252 u72 72),(R Z7240 u40 40),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u121 Z2523 121),Z3446,Z5379⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5734,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1553,(R (R Z7543 u40 40) u54 54),Z1553,Z1553⟩,Z2887,Z4080⟩,⟨⟨Z728,(R Z6318 u40 40),Z728,Z728⟩,(R u101 Z1896 101),(R Z3100 u116 116),Z4496⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z7085 u34 34),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u108 Z2272 108),Z3284,Z4988⟩,⟨⟨Z1358,(R Z7317 u54 54),Z1358,Z1358⟩,Z2594,Z3564,Z5517⟩⟩,⟨⟨⟨(R u78 Z492 78),Z5760,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u91 Z1597 91),(R (R Z7649 u34 34) u54 54),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2929 57),Z4228⟩,⟨⟨(R u8 Z782 8),Z6486,(R u8 Z782 8),(R u8 Z782 8)⟩,Z2054,(R u46 Z3168 46),Z4564⟩,⟨⟨(R u21 Z1151 21),(R Z7120 u40 40),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2401,Z3307,Z5255⟩,⟨⟨(R u91 Z1392 91),(R Z7401 u34 34),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2654 52),Z3649,Z5567⟩⟩,⟨⟨⟨(R u91 Z558 91),Z5849,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1654,(R (R Z7694 u34 34) u54 54),Z1654,Z1654⟩,(R u57 Z2947 57),Z4304⟩,⟨⟨(R Z828 u72 72),(R (R Z6560 u34 34) u54 54),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u108 Z2145 108),Z3233,Z4628⟩,⟨⟨(R u8 Z1207 8),(R Z7151 u40 40),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u46 Z2451 46),Z3339,Z5329⟩,⟨⟨(R u91 Z1425 91),Z7442,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2734 101),Z3765,Z5596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1447,(R Z7451 u34 34),Z1447,Z1447⟩,(R u86 Z2788 86),Z3825⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5854,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7709 u40 40) u54 54),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2952 57),Z4380⟩,⟨⟨Z898,(R Z6590 u54 54),Z898,Z898⟩,Z2181,Z3246,Z4648⟩,⟨⟨(R u8 Z1221 8),Z7193,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2469,Z3417,Z5337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5662,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1533,Z7510,Z1533,Z1533⟩,Z2853,Z3876⟩,⟨⟨(R u78 Z648 78),(R Z6158 u54 54),(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R (R (R (R Z1840 u4 4) u34 34) u40 40) u44 44),(R Z7794 u54 54),(R (R (R (R Z1840 u4 4) u34 34) u40 40) u44 44),(R (R (R (R Z1840 u4 4) u34 34) u40 40) u44 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4444⟩,⟨⟨(R u91 Z977 91),(R Z7060 u40 40),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2261 108),Z3273,Z4712⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7255 u34 34),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2573,Z3493,Z5402⟩⟩,⟨⟨⟨(R (R u8 (R (R Z379 u4 4) u6 6) 8) u40 40),Z5739,(R (R u8 (R (R Z379 u4 4) u6 6) 8) u40 40),(R (R u8 (R (R Z379 u4 4) u6 6) 8) u40 40)⟩,⟨(R u27 Z1566 27),(R Z7565 u54 54),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2899,Z4100⟩,⟨⟨Z758,(R Z6370 u40 40),Z758,Z758⟩,(R u101 Z1986 101),(R u121 Z3132 121),Z4516⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),Z7093,(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,(R u101 Z2317 101),Z3295,Z5202⟩,⟨⟨(R u91 Z1379 91),(R Z7353 u34 34),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2641 u116 116),Z3589,Z5527⟩⟩,⟨⟨⟨(R Z509 u66 66),Z5780,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1622,(R Z7662 u40 40),Z1622,Z1622⟩,(R u121 Z2934 121),Z4260⟩,⟨⟨(R u8 Z794 8),(R Z6504 u40 40),(R u8 Z794 8),(R u8 Z794 8)⟩,(R (R Z2063 u72 72) u102 102),Z3193,Z4584⟩,⟨⟨Z1182,(R (R Z7129 u34 34) u40 40),Z1182,Z1182⟩,Z2424,Z3312,Z5265⟩,⟨⟨(R u27 Z1397 27),Z7410,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u52 Z2659 52),Z3716,Z5578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5612,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1495 u85 85),(R Z7463 u40 40),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2800 u102 102),Z3858⟩,⟨⟨(R u108 Z604 108),Z5870,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1760 u66 66) u102 102),(R Z7731 u54 54),(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,(R u121 Z2973 121),Z4396⟩,⟨⟨Z913,(R Z6626 u40 40),Z913,Z913⟩,(R u108 Z2201 108),Z3260,Z4664⟩,⟨⟨(R u86 Z1231 86),(R Z7205 u34 34),(R u86 Z1231 86),(R u86 Z1231 86)⟩,(R u108 Z2479 108),Z3434,Z5367⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z5690,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u86 Z1537 86),(R Z7522 u34 34),(R u86 Z1537 86),(R u86 Z1537 86)⟩,Z2857,Z3883⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z6202 u40 40),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z7816 u40 40) u54 54),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4460⟩,⟨⟨Z989,Z7073,Z989,Z989⟩,(R u108 Z2265 108),Z3277,Z4728⟩,⟨⟨Z1329,(R Z7270 u40 40),Z1329,Z1329⟩,Z2587,Z3519,Z5408⟩⟩,⟨⟨⟨Z455,Z5745,Z455,Z455⟩,⟨(R u91 Z1584 91),Z7638,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2907 u116 116),Z4116⟩,⟨⟨Z764,(R Z6454 u34 34),Z764,Z764⟩,(R u101 Z1996 101),(R u121 Z3142 121),Z4532⟩,⟨⟨(R u86 (R u70 Z1137 70) 86),Z7109,(R u86 (R u70 Z1137 70) 86),(R u86 (R u70 Z1137 70) 86)⟩,(R u46 Z2341 46),Z3300,Z5223⟩,⟨⟨(R u91 Z1383 91),(R Z7367 u54 54),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2646,Z3613,Z5537⟩⟩,⟨⟨⟨(R u27 Z531 27),Z5820,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1631,(R Z7679 u54 54),Z1631,Z1631⟩,(R u121 Z2939 121),Z4276⟩,⟨⟨(R u78 Z806 78),(R Z6524 u54 54),(R u78 Z806 78),(R u78 Z806 78)⟩,(R u121 Z2096 121),(R Z3207 u110 110),Z4600⟩,⟨⟨(R Z1196 u85 85),(R Z7137 u40 40),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2431,Z3316,Z5296⟩,⟨⟨(R u27 Z1401 27),(R Z7431 u54 54),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u52 Z2663 52),Z3746,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5630,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1501,(R Z7480 u54 54),Z1501,Z1501⟩,Z2815,Z3862⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z6121,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1765,(R (R (R Z7745 u34 34) u40 40) u54 54),Z1765,Z1765⟩,(R u121 Z2977 121),Z4412⟩,⟨⟨Z924,(R Z6706 u54 54),Z924,Z924⟩,(R u108 Z2253 108),Z3265,Z4680⟩,⟨⟨(R u86 Z1240 86),Z7233,(R u86 Z1240 86),(R u86 Z1240 86)⟩,(R (R Z2511 u33 33) u53 53),Z3441,Z5376⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5703,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z7531 u40 40),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,(R u52 Z2866 52),Z4068⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z6302,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,(R u108 (R u68 Z1862 68) 108),(R u108 Z3090 108),Z4484⟩,⟨⟨(R u68 Z1029 68),Z7081,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u108 Z2269 108),Z3281,Z4938⟩,⟨⟨Z1355,(R Z7291 u54 54),Z1355,Z1355⟩,(R Z2591 u116 116),Z3525,Z5510⟩⟩,⟨⟨⟨(R Z482 u14 14),Z5750,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1591 91),(R Z7643 u34 34),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2911 u116 116),Z4204⟩,⟨⟨Z775,Z6476,Z775,Z775⟩,(R u101 Z2000 101),(R u121 Z3150 121),Z4548⟩,⟨⟨(R u86 (R u70 Z1141 70) 86),Z7116,(R u86 (R u70 Z1141 70) 86),(R u86 (R u70 Z1141 70) 86)⟩,Z2388,Z3304,Z5234⟩,⟨⟨(R u91 Z1388 91),(R Z7376 u40 40),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2651 52),Z3619,Z5545⟩⟩,⟨⟨⟨(R u91 Z554 91),Z5843,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1649,(R Z7688 u34 34),Z1649,Z1649⟩,(R u121 Z2944 121),Z4292⟩,⟨⟨(R u78 Z815 78),(R Z6536 u34 34),(R u78 Z815 78),(R u78 Z815 78)⟩,Z2117,Z3211,Z4616⟩,⟨⟨(R Z1200 u85 85),(R Z7147 u40 40),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u46 Z2438 46),Z3326,Z5306⟩,⟨⟨(R u91 Z1422 91),(R Z7436 u40 40),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2667 52),Z3757,Z5593⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5648,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1521 u14 14) u22 22),Z7501,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,Z2837,Z3868⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),(R Z6130 u34 34),(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨Z1813,(R (R Z7766 u34 34) u54 54),Z1813,Z1813⟩,(R u121 Z2981 121),Z4428⟩,⟨⟨(R u91 Z964 91),(R Z7050 u54 54),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2257 108),Z3269,Z4696⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7245 u54 54),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2529 121),Z3447,Z5380⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z5735,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1554 27),(R Z7544 u40 40),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2888,Z4084⟩,⟨⟨Z733,(R Z6320 u40 40),Z733,Z733⟩,(R u101 Z1898 101),Z3105,Z4500⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z7086,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,(R u108 Z2274 108),Z3291,Z4989⟩,⟨⟨(R u27 Z1365 27),(R Z7335 u40 40),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u52 Z2595 52),Z3566,Z5518⟩⟩,⟨⟨⟨(R u78 Z497 78),Z5774,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u91 Z1598 91),(R Z7650 u34 34),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2930 121),Z4236⟩,⟨⟨Z784,Z6490,Z784,Z784⟩,(R Z2058 u102 102),(R u46 Z3174 46),Z4568⟩,⟨⟨(R u21 Z1152 21),Z7123,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R (R Z2406 u39 39) u45 45),Z3308,Z5256⟩,⟨⟨(R u91 Z1393 91),Z7402,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2655 52),Z3656,Z5570⟩⟩,⟨⟨⟨Z565,Z5850,Z565,Z565⟩,⟨Z1655,(R Z7695 u34 34),Z1655,Z1655⟩,(R u57 Z2948 57),Z4308⟩,⟨⟨Z830,(R Z6564 u34 34),Z830,Z830⟩,(R u108 Z2147 108),Z3234,Z4632⟩,⟨⟨(R u8 Z1209 8),(R Z7164 u54 54),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R (R Z2460 u40 40) u44 44),Z3384,Z5330⟩,⟨⟨(R u91 Z1426 91),Z7443,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2738 101),Z3820,Z5597⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5604,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u21 Z1455 21),(R Z7452 u34 34),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u86 Z2792 86),Z3830⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5857,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7710 u40 40),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2953 57),Z4384⟩,⟨⟨(R Z904 u22 22),Z6598,(R Z904 u22 22),(R Z904 u22 22)⟩,(R Z2193 u44 44),Z3247,Z4652⟩,⟨⟨(R Z1223 u22 22),(R Z7194 u40 40),(R Z1223 u22 22),(R Z1223 u22 22)⟩,Z2470,Z3418,Z5338⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5670,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z7511,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,Z2854,Z3880⟩,⟨⟨(R Z670 u69 69),Z6161,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u108 Z1846 108),(R Z7810 u40 40),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 (R u27 Z3015 27) 57),Z4448⟩,⟨⟨(R u91 Z980 91),(R Z7065 u54 54),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2262 108),Z3274,Z4716⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7257 u40 40),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2577,Z3495,Z5403⟩⟩,⟨⟨⟨Z406,Z5740,Z406,Z406⟩,⟨(R u27 Z1571 27),(R Z7633 u34 34),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2900,Z4104⟩,⟨⟨Z759,(R Z6372 u40 40),Z759,Z759⟩,(R u101 Z1987 101),(R u121 Z3136 121),Z4520⟩,⟨⟨(R u86 Z1134 86),Z7094,(R u86 Z1134 86),(R u86 Z1134 86)⟩,(R u101 Z2320 101),Z3297,Z5203⟩,⟨⟨(R u91 Z1380 91),(R (R Z7354 u34 34) u40 40),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2642 u116 116),Z3598,Z5529⟩⟩,⟨⟨⟨Z512,Z5783,Z512,Z512⟩,⟨Z1626,(R (R Z7664 u40 40) u54 54),Z1626,Z1626⟩,(R u121 Z2935 121),Z4264⟩,⟨⟨(R u8 Z795 8),Z6514,(R u8 Z795 8),(R u8 Z795 8)⟩,(R u57 Z2067 57),Z3195,Z4588⟩,⟨⟨Z1183,(R (R Z7134 u34 34) u54 54),Z1183,Z1183⟩,Z2427,Z3313,Z5266⟩,⟨⟨(R u27 Z1398 27),Z7423,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u52 Z2660 52),Z3719,Z5579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1496,(R (R Z7465 u40 40) u54 54),Z1496,Z1496⟩,Z2806,Z3859⟩,⟨⟨(R u68 Z605 68),Z5871,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R (R Z1761 u66 66) u102 102),(R (R Z7733 u34 34) u40 40),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,(R u121 Z2974 121),Z4400⟩,⟨⟨(R u86 Z916 86),(R Z6701 u54 54),(R u86 Z916 86),(R u86 Z916 86)⟩,Z2222,Z3262,Z4668⟩,⟨⟨Z1232,(R Z7207 u40 40),Z1232,Z1232⟩,(R u108 Z2480 108),Z3436,Z5368⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5691,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u78 Z1538 78),(R (R Z7523 u34 34) u40 40),(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2858,Z3885⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z6204 u40 40),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u108 Z1855 108),(R Z7817 u40 40),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4464⟩,⟨⟨(R u52 Z1002 52),(R Z7074 u40 40),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u108 Z2266 108),Z3278,Z4732⟩,⟨⟨Z1330,(R Z7271 u40 40),Z1330,Z1330⟩,(R Z2588 u116 116),Z3521,Z5409⟩⟩,⟨⟨⟨Z459,Z5747,Z459,Z459⟩,⟨(R u91 Z1585 91),(R Z7640 u54 54),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2908 u116 116),Z4120⟩,⟨⟨Z772,Z6458,Z772,Z772⟩,(R u101 Z1997 101),(R u121 Z3143 121),Z4536⟩,⟨⟨(R u86 (R u70 Z1138 70) 86),(R Z7110 u40 40),(R u86 (R u70 Z1138 70) 86),(R u86 (R u70 Z1138 70) 86)⟩,(R u46 (R u38 Z2346 38) 46),Z3301,Z5228⟩,⟨⟨(R u91 Z1384 91),(R Z7372 u40 40),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2648 52),Z3614,Z5538⟩⟩,⟨⟨⟨(R u91 Z544 91),Z5838,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1636,Z7681,Z1636,Z1636⟩,(R u121 Z2941 121),Z4280⟩,⟨⟨(R u78 Z807 78),Z6530,(R u78 Z807 78),(R u78 Z807 78)⟩,(R u121 Z2100 121),(R Z3208 u110 110),Z4604⟩,⟨⟨(R Z1197 u85 85),Z7140,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2432,Z3317,Z5300⟩,⟨⟨(R u27 Z1403 27),Z7432,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u52 Z2664 52),Z3750,Z5588⟩⟩⟩,⟨⟨⟨⟨Z88,Z5635,Z88,Z88⟩,⟨Z1504,(R Z7486 u54 54),Z1504,Z1504⟩,Z2824,Z3863⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z6122,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1773,(R (R Z7746 u34 34) u40 40),Z1773,Z1773⟩,(R u121 Z2978 121),Z4416⟩,⟨⟨(R u86 Z927 86),Z7041,(R u86 Z927 86),(R u86 Z927 86)⟩,(R u108 Z2254 108),Z3266,Z4684⟩,⟨⟨(R u86 Z1242 86),Z7236,(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u121 Z2516 121),Z3443,Z5377⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z5706,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u78 Z1545 78),(R Z7536 u54 54),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2868,Z4072⟩,⟨⟨Z724,(R Z6310 u34 34),Z724,Z724⟩,(R u101 Z1894 101),(R u108 Z3094 108),Z4488⟩,⟨⟨(R u68 Z1032 68),Z7083,(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u108 Z2270 108),Z3282,Z4972⟩,⟨⟨Z1356,(R Z7304 u54 54),Z1356,Z1356⟩,Z2592,Z3545,Z5514⟩⟩,⟨⟨⟨(R Z484 u14 14),Z5751,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1592 91),(R (R Z7644 u34 34) u40 40),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2917 57),Z4208⟩,⟨⟨Z776,(R Z6482 u54 54),Z776,Z776⟩,Z2009,Z3155,Z4552⟩,⟨⟨(R u86 (R Z1143 u85 85) 86),Z7117,(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,Z2389,Z3305,Z5236⟩,⟨⟨(R u91 Z1389 91),(R Z7389 u54 54),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2652 52),Z3620,Z5546⟩⟩,⟨⟨⟨(R u91 Z555 91),Z5847,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1651,(R (R Z7689 u34 34) u40 40),Z1651,Z1651⟩,(R u121 Z2945 121),Z4296⟩,⟨⟨(R u78 Z819 78),(R (R Z6540 u34 34) u40 40),(R u78 Z819 78),(R u78 Z819 78)⟩,(R u46 Z2124 46),Z3219,Z4620⟩,⟨⟨Z1201,(R (R Z7149 u40 40) u54 54),Z1201,Z1201⟩,(R u46 Z2439 46),Z3331,Z5327⟩,⟨⟨(R u91 Z1423 91),Z7439,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z2729 101),Z3762,Z5594⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5655,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1524 u14 14) u22 22),(R Z7502 u34 34),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,Z2839,Z3873⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),(R Z6138 u40 40),(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨Z1814,(R (R Z7767 u34 34) u54 54),Z1814,Z1814⟩,(R u121 Z2982 121),Z4432⟩,⟨⟨(R u91 Z967 91),Z7051,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2258 108),Z3270,Z4700⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7248 u34 34),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u121 Z2532 121),Z3488,Z5383⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5736,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u27 Z1558 27),(R Z7545 u40 40),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2893,Z4088⟩,⟨⟨Z739,Z6341,Z739,Z739⟩,(R u101 Z1899 101),(R u57 Z3106 57),Z4504⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z7087 u40 40),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,(R u108 Z2275 108),Z3292,Z5000⟩,⟨⟨(R u27 Z1372 27),Z7341,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u52 Z2600 52),Z3569,Z5519⟩⟩,⟨⟨⟨(R u78 Z498 78),Z5775,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1606,(R Z7651 u34 34),Z1606,Z1606⟩,(R u121 Z2931 121),Z4240⟩,⟨⟨(R u8 Z785 8),Z6492,(R u8 Z785 8),(R u8 Z785 8)⟩,(R (R Z2059 u72 72) u102 102),(R u46 Z3177 46),Z4572⟩,⟨⟨Z1158,(R Z7125 u54 54),Z1158,Z1158⟩,Z2412,Z3309,Z5262⟩,⟨⟨Z1394,(R Z7403 u40 40),Z1394,Z1394⟩,(R u52 Z2656 52),Z3706,Z5572⟩⟩,⟨⟨⟨(R (R Z587 u4 4) u44 44),Z5851,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1656,(R Z7696 u34 34),Z1656,Z1656⟩,(R u57 Z2949 57),Z4312⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6566 u34 34),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u108 Z2157 108),Z3236,Z4636⟩,⟨⟨(R u8 Z1211 8),(R Z7170 u54 54),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u108 Z2466 108),Z3390,Z5331⟩,⟨⟨(R u91 Z1427 91),(R Z7444 u34 34),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 Z2740 101),Z3821,Z5598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16650 ok16650)
