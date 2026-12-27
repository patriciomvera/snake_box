import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s24370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971124227833896) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 990890336124108848) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504854511682) (lf 6936768495413189017636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 17114833121)) (node (node (lf 918828892453707908) (lf 1080987068958376032) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62125695672361) (lf 720660604922314760) (lf 62125695672361) (lf 62125695672361)) (node (lf 8255152219) (lf 1071977664975962182) (lf 8255152219) (lf 8255152219)) (lf 3424553)) (node (node (lf 981886983952629915) (lf 6641584558137745408030) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1368215) (lf 87970325725196) (lf 1368215) (lf 1368215)) (lf 16175128745) (lf 3539291)) (node (node (lf 35736342732825) (lf 720652914179440652) (lf 35736342732825) (lf 35736342732825)) (node (lf 103915996946589) (lf 990869989521670158) (lf 103915996946589) (lf 103915996946589)) (lf 2056419) (lf 107214867136570))) (node (node (node (lf 1335443) (lf 1135001672419401772) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 120952453627955) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 11006427172) (lf 1925327) (lf 1925327)) (lf 3195139)) (node (node (lf 97317584773263) (lf 138551552344184) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318390276241) (lf 792723697592205320) (lf 97318390276241) (lf 97318390276241)) (lf 53332555767837) (lf 3408183)) (node (node (lf 6241394717) (lf 9371756729744811786280) (lf 6241394717) (lf 6241394717)) (node (lf 12953526425) (lf 103363488743436) (lf 12953526425) (lf 12953526425)) (lf 8389533803) (lf 3359079)) (node (node (lf 106113677861009) (lf 806229005224329230) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341883) (lf 738675005982015514) (lf 8523341883) (lf 8523341883)) (lf 16980549845) (lf 878300893584719896))) (node (node (node (lf 1105927) (lf 107214464286772) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 1466448) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513271053890756686) (lf 1071953475719954480) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3293453)) (node (node (lf 5704687645) (lf 1080958478233501740) (lf 5704687645) (lf 5704687645)) (node (lf 417811) (lf 557064) (lf 417811) (lf 417811)) (lf 9298167940976408625308) (lf 3440961)) (node (node (lf 121508719763613) (lf 864785694508711980) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504349) (lf 693632412504244238) (lf 33539064504349) (lf 33539064504349)) (lf 69826572574767) (lf 3482023)) (node (node (lf 29140078370853) (lf 135800021450778) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356162593) (lf 10335420442) (lf 35738356162593) (lf 35738356162593)) (lf 2056315) (lf 878304192388087836))) (node (node (node (lf 1188972293469052932) (lf 1035935129564659776) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 131403519221903) (lf 76970377445384) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804051) (lf 12617121852) (lf 14832804051) (lf 14832804051)) (lf 3244315)) (node (node (lf 3825410057) (lf 9297933715856727310360) (lf 3825410057) (lf 3825410057)) (node (lf 516153) (lf 8117206980551277395980) (lf 516153) (lf 516153)) (lf 7852564549) (lf 3293515)) (node (node (lf 88521357582479) (lf 103362079457288) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899516968988) (lf 738668409583337486) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1974385) (lf 3391869)) (node (node (lf 8412526040113757855876) (lf 846775147242684452) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 846764695439769632) (lf 106115288670369) (lf 106115288670369)) (lf 16980599005) (lf 1035935127282958366)))) (node (node (node (node (lf 286727) (lf 1144021519011135528) (lf 286727) (lf 286727)) (node (lf 11342766245) (lf 11812134960) (lf 11342766245) (lf 11342766245)) (node (lf 647235) (lf 8117360116132747804708) (lf 647235) (lf 647235)) (lf 17114603713)) (node (node (lf 9961593105864873598986) (lf 1035953271707844708) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11216124826914795126824) (lf 84667093172232) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12765696388745191374874) (lf 15972810832) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3457325)) (node (node (lf 2214830107) (lf 6641602578033813061672) (lf 2214830107) (lf 2214830107)) (node (lf 3825639465) (lf 738667309400621068) (lf 3825639465) (lf 3825639465)) (lf 1974441) (lf 3342685)) (node (node (lf 10625612834976808796184) (lf 846775145632071692) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7084401006900703232156) (lf 9530114062) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1728691) (lf 123158389719136))) (node (node (node (lf 1089541) (lf 878307492130979886) (lf 1089541) (lf 1089541)) (node (lf 3288702989) (lf 130853897093188) (lf 3288702989) (lf 3288702989)) (node (lf 1053962173398220994) (lf 1071946878650286116) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 3514795)) (node (node (lf 96767761850510) (lf 774702708455473176) (lf 96767761850510) (lf 96767761850510)) (node (lf 106114751733905) (lf 90165322481672) (lf 106114751733905) (lf 106114751733905)) (lf 12839492374438441861148) (lf 3522871)) (node (node (lf 4093878285) (lf 9297996775047603634216) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550665754) (lf 9395798028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7584129069) (lf 3506535)) (node (node (lf 8265006124671624741008) (lf 135799216046094) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575611) (lf 792718201510559770) (lf 12953575611) (lf 12953575611)) (lf 16443416757) (lf 1008913529116033048))) (node (node (node (lf 1543626759) (lf 878307492936286266) (lf 1543626759) (lf 1543626759)) (node (lf 26941189316623) (lf 135805658841168) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107603027) (lf 990888681219424304) (lf 6107603027) (lf 6107603027)) (lf 3244303)) (node (node (lf 10182981059645553131524) (lf 1135002773273673774) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1466515) (lf 573448) (lf 1466515) (lf 1466515)) (lf 193520556802080) (lf 3195205)) (node (node (lf 990895282651873420) (lf 98418102820912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977645) (lf 8781343811501069385742) (lf 35738221977645) (lf 35738221977645)) (lf 110620845065368920025317422) (lf 3473779)) (node (node (lf 88253503491431971867082756) (lf 846764694902824992) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779568176) (lf 6493992592248802672672) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8523833435) (lf 1026927927893983260))) (node (node (node (lf 1155085) (lf 1135014321366990912) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 9395339272) (lf 16040583343) (lf 16040583343)) (node (lf 1540295949585891350) (lf 120952453644356) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3522847)) (node (node (lf 12416458905) (lf 6641584557038233780252) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 693631312992616460) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15369789605) (lf 3244369)) (node (node (lf 720663361889681550) (lf 12013060104) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139101174472891) (lf 792711604306575374) (lf 139101174472891) (lf 139101174472891)) (lf 7583965233) (lf 3383707)) (node (node (lf 6912532515) (lf 90165322604580) (lf 6912532515) (lf 6912532515)) (node (lf 7121298999747529801888) (lf 8781496943784004911136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16980549821) (lf 774711499381112872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307491996762156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 103366106054716) (lf 12416589993) (lf 12416589993)) (node (lf 876635) (lf 846766894597242916) (lf 876635) (lf 876635)) (lf 16175079617)) (node (node (lf 96217938911367) (lf 1144039662764933220) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 1071941381091704840) (lf 106114751783085) (lf 106114751783085)) (lf 14698569883) (lf 3211569)) (node (node (lf 1946378253) (lf 6862972514117985091624) (lf 1946378253) (lf 1946378253)) (node (lf 8120705081) (lf 8781388846397831544844) (lf 8120705081) (lf 8120705081)) (lf 876643) (lf 3490145)) (node (node (lf 88521357631633) (lf 98415686582284) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808193998979228) (lf 130851414065166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8121131109) (lf 131954482741360))) (node (node (node (lf 4630585349) (lf 1080971124630487086) (lf 4630585349) (lf 4630585349)) (node (lf 11068316686594672459788) (lf 573491) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449747535) (lf 846773491532791856) (lf 7449747535) (lf 7449747535)) (lf 3211529)) (node (node (lf 1812127763) (lf 837761899331797032) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 96761587040264) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 139103322218653) (lf 3506491)) (node (node (lf 88521223397517) (lf 9371810772940340330536) (lf 88521223397517) (lf 88521223397517)) (node (lf 16845856923) (lf 9395814412) (lf 16845856923) (lf 16845856923)) (lf 1639371844128374828) (lf 3244397)) (node (node (lf 6644080675) (lf 1071955127135223822) (lf 6644080675) (lf 6644080675)) (node (lf 12819325103) (lf 846761396904886298) (lf 12819325103) (lf 12819325103)) (lf 974951) (lf 107212585238552))) (node (node (node (lf 4765048839) (lf 1035935129162006586) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585039) (lf 15972810803) (lf 61027123585039) (lf 61027123585039)) (node (lf 8043744303020015894674) (lf 8781641067768174051376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178773)) (node (node (lf 5838725143) (lf 138548129792120) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 130849266335752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101304993) (lf 3342661)) (node (node (lf 18144022421519) (lf 98415820259336) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311917) (lf 720654011073822734) (lf 68723839311917) (lf 68723839311917)) (lf 140203773452495) (lf 3424633)) (node (node (lf 125905692598437) (lf 87965628260384) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208974138999439392) (lf 738678305187987488) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 16980598971) (lf 1135014318951071772))) (node (node (node (lf 9887652997285959254020) (lf 1035944475614822484) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959783715618958) (lf 738668406630367240) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843415) (lf 655428) (lf 1843415) (lf 1843415)) (lf 3326241)) (node (node (lf 50029859659795) (lf 9297915703657241051164) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515671) (lf 84671790792716) (lf 1515671) (lf 1515671)) (lf 61029808365639) (lf 3391829)) (node (node (lf 855771350710796430) (lf 135804450734088) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399599773) (lf 846754799835119630) (lf 103916399599773) (lf 103916399599773)) (lf 1007715) (lf 126456924258315)) (node (node (lf 15503515811) (lf 1112510065246175268) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 1071944679626932256) (lf 680003) (lf 680003)) (lf 2089087) (lf 878304193193394216)))) (node (node (node (node (lf 1597573) (lf 1026927928967725100) (lf 1597573) (lf 1597573)) (node (lf 128654538801314) (lf 16577429564) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794253) (lf 990882084149559332) (lf 1794253) (lf 1794253)) (lf 1144052859925168320)) (node (node (lf 927837191354318991) (lf 1144040762276560998) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 132503030849705) (lf 87965493886984) (lf 132503030849705) (lf 132503030849705)) (lf 68725987057755) (lf 3391797)) (node (node (lf 51129237069837) (lf 7084360464600666636328) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526453) (lf 8781442889593360089100) (lf 12953526453) (lf 12953526453)) (lf 1958123) (lf 3391845)) (node (node (lf 88521223381137) (lf 12013633548) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592287) (lf 8117288053041151606810) (lf 4362592287) (lf 4362592287)) (lf 8389566549) (lf 878287699444989976))) (node (node (node (lf 303109) (lf 878307492533633076) (lf 303109) (lf 303109)) (node (lf 12684992677) (lf 130849870561350) (lf 12684992677) (lf 12684992677)) (node (lf 7449731087) (lf 96761721421872) (lf 7449731087) (lf 7449731087)) (lf 3178765)) (node (node (lf 5704458259) (lf 837764098355052588) (lf 5704458259) (lf 5704458259)) (node (lf 1466419) (lf 12616957960) (lf 1466419) (lf 1466419)) (lf 8265136760400524181660) (lf 3309885)) (node (node (lf 121506572230797) (lf 9372080988917983051816) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 8781641047976964751372) (lf 35738222026797) (lf 35738222026797)) (lf 1957999) (lf 3162479)) (node (node (lf 1859747) (lf 846775146571595802) (lf 1859747) (lf 1859747)) (node (lf 17114325167) (lf 1071941381092048922) (lf 17114325167) (lf 17114325167)) (lf 2023639) (lf 878296495806578716))) (node (node (node (lf 9740061028098481635332) (lf 1144021520219095098) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879702671) (lf 720652908340805640) (lf 11879702671) (lf 11879702671)) (node (lf 64327672045637) (lf 12617023548) (lf 64327672045637) (lf 64327672045637)) (lf 3326229)) (node (node (lf 7895918115861830975622) (lf 6641539518842936737816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 5903597691702104670220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15504007331) (lf 3162443)) (node (node (lf 10551816850933027127318) (lf 98417296834568) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570745373) (lf 6493992582353198022670) (lf 68723570745373) (lf 68723570745373)) (lf 8855513644349823500462) (lf 3539321)) (node (node (lf 8412526040113757855906) (lf 16577200160) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559225) (lf 792721499911225376) (lf 12953559225) (lf 12953559225)) (lf 8389615677) (lf 878300893987373086))) (node (node (node (lf 774704907479523460) (lf 1080981571400237142) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622121) (lf 78070694395912) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843353) (lf 15972810820) (lf 1843353) (lf 1843353)) (lf 3195173)) (node (node (lf 85232590957988797898440714) (lf 7896071240443822080028) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 720652910756888588) (lf 1466519) (lf 1466519)) (lf 1108016365720846502) (lf 3473751)) (node (node (lf 53328528793629) (lf 130853897093128) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557138589) (lf 990869989521653774) (lf 106115557138589) (lf 106115557138589)) (lf 111830139851395718072385586) (lf 107213659177000)) (node (node (lf 22542605918217) (lf 96765009756208) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221260487139394) (lf 10738073632) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 17114816751) (lf 954870334661230632))))) (node (node (node (node (node (lf 155653) (lf 92367030345768) (lf 155653) (lf 155653)) (node (lf 10920724719606218145828) (lf 990888683031461936) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12027664488512300269574) (lf 792723698934480932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 17114833089)) (node (node (lf 1171471) (lf 123153356161035) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 738675003700232200) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241869851) (lf 15972810822) (lf 6241869851) (lf 6241869851)) (lf 3457321)) (node (node (lf 981886983818403986) (lf 6641602572536254922782) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361316282518) (lf 8781370831999322030092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1892521) (lf 3178845)) (node (node (lf 53328528777241) (lf 1112477078286237708) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971885) (lf 9530032142) (lf 139100905971885) (lf 139100905971885)) (lf 2056403) (lf 107215269789760))) (node (node (node (lf 1597587) (lf 1135014320024813612) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 120958292295748) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794243) (lf 1071946878650204196) (lf 1794243) (lf 1794243)) (lf 3227907)) (node (node (lf 97317584773261) (lf 139651063988344) (lf 97317584773261) (lf 97317584773261)) (node (lf 132503030833321) (lf 846766893925957640) (lf 132503030833321) (lf 132503030833321)) (lf 68725987057693) (lf 3424567)) (node (node (lf 33537319477261) (lf 7084387486198430908456) (lf 33537319477261) (lf 33537319477261)) (node (lf 864792845361676440) (lf 76970512121868) (lf 864792845361676440) (lf 864792845361676440)) (lf 7584178221) (lf 3408231)) (node (node (lf 123708011454609) (lf 1112473779885522958) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228243487) (lf 738675006653104154) (lf 4228243487) (lf 4228243487)) (lf 16980549813) (lf 878304192119652376))) (node (node (node (lf 1006706695) (lf 1135006070465912884) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 974928) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470445649) (lf 96762392526896) (lf 184725470445649) (lf 184725470445649)) (lf 3326221)) (node (node (lf 10182836931263069306884) (lf 94567664648236) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1482931) (lf 130849266237448) (lf 1482931) (lf 1482931)) (lf 1843297) (lf 3522881)) (node (node (lf 121508719730829) (lf 9298023798844391161900) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 693632413309550606) (lf 68723570860085) (lf 68723570860085)) (lf 61030076833839) (lf 3359091)) (node (node (lf 55528357437477) (lf 990890334647713818) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222010417) (lf 1071941381092147226) (lf 35738222010417) (lf 35738222010417)) (lf 8523849851) (lf 878307490923020316))) (node (node (node (lf 106507) (lf 1080971125838446656) (lf 106507) (lf 106507)) (node (lf 11745419407) (lf 76970511663112) (lf 11745419407) (lf 11745419407)) (node (lf 16443482325) (lf 120958896275516) (lf 16443482325) (lf 16443482325)) (lf 3277083)) (node (node (lf 31338296188937) (lf 6641539521041959993372) (lf 31338296188937) (lf 31338296188937)) (node (lf 466967) (lf 78074720927756) (lf 466967) (lf 466967)) (lf 7852564517) (lf 3342667)) (node (node (lf 105014166282383) (lf 4563820552) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187765) (lf 8117306060842591354894) (lf 106115557187765) (lf 106115557187765)) (lf 7584211025) (lf 3416479)) (node (node (lf 2751782947) (lf 98417297096740) (lf 2751782947) (lf 2751782947)) (node (lf 12953526449) (lf 846764695573987360) (lf 12953526449) (lf 12953526449)) (lf 16980598973) (lf 1080971123556745246)))) (node (node (node (node (lf 548871) (lf 878297596391964716) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 16577331248) (lf 11879653543) (lf 11879653543)) (node (lf 745551) (lf 96768029491236) (lf 745551) (lf 745551)) (lf 16980517089)) (node (node (lf 87420906365063) (lf 1080989267981631588) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124835161333678124) (lf 84667764260872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832853203) (lf 130856648556636) (lf 14832853203) (lf 14832853203)) (lf 3440943)) (node (node (lf 18143888236557) (lf 6862963506918730334248) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 738667310071709708) (lf 8120639541) (lf 8120639541)) (lf 131956832239784) (lf 3318163)) (node (node (lf 10625756967207516225564) (lf 98415686483980) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 1071934784022380558) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9224480056518695862450) (lf 125357412974692))) (node (node (node (lf 872488965) (lf 954870335063883822) (lf 872488965) (lf 872488965)) (node (lf 4094009381) (lf 135805658841156) (lf 4094009381) (lf 4094009381)) (node (lf 14832738445) (lf 120957285662756) (lf 14832738445) (lf 14832738445)) (lf 3547567)) (node (node (lf 96767761850508) (lf 774704907478728732) (lf 96767761850508) (lf 96767761850508)) (node (lf 132504104607889) (lf 990882084149297160) (lf 132504104607889) (lf 132504104607889)) (lf 12839492372788973043740) (lf 3359035)) (node (node (lf 6241361933) (lf 9371783751342576058408) (lf 6241361933) (lf 6241361933)) (node (lf 11585104750433446281242) (lf 1071933684510654476) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 8389533741) (lf 3539303)) (node (node (lf 8265006124671490523280) (lf 135799216062478) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575599) (lf 792718202181648410) (lf 12953575599) (lf 12953575599)) (lf 1135041811574325428) (lf 1026927927625547800))) (node (node (node (lf 2617368583) (lf 954870335869190202) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994319) (lf 14765416540) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 11811815472) (lf 6107619411) (lf 6107619411)) (lf 3260687)) (node (node (lf 10182981059645553180676) (lf 864790094165835828) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1482805) (lf 130849266253832) (lf 1482805) (lf 1482805)) (lf 193520556703776) (lf 3227973)) (node (node (lf 990895282853224588) (lf 76969236594696) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221977629) (lf 6051252710184853962766) (lf 35738221977629) (lf 35738221977629)) (lf 110621361578709332567638062) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 87965494042656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568160) (lf 6936714450018637217824) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8523833403) (lf 1035935127148740636))) (node (node (node (lf 1206980094170578948) (lf 1144021520621748288) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040452239) (lf 1071933684510195720) (lf 16040452239) (lf 16040452239)) (node (lf 1540295949585793046) (lf 573508) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3178785)) (node (node (lf 101165808427158) (lf 6862945485923151052828) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515699) (lf 693631313126834188) (lf 1515699) (lf 1515699)) (lf 16443547813) (lf 3260753)) (node (node (lf 855771900802187414) (lf 12013142024) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399665325) (lf 792711604440793102) (lf 103916399665325) (lf 103916399665325)) (lf 1974511) (lf 3441023)) (node (node (lf 6912598055) (lf 98417297195044) (lf 6912598055) (lf 6912598055)) (node (lf 1597507) (lf 87966299488288) (lf 1597507) (lf 1597507)) (lf 16980353213) (lf 878296496611885096)))) (node (node (node (node (lf 1106053) (lf 954870334929666092) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 990895284127760444) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328519692063621130) (lf 103365099356196) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 139654890127584)) (node (node (lf 783713206245908614) (lf 1080990367493259366) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524526737) (lf 738678302235164680) (lf 97318524526737) (lf 97318524526737)) (lf 16846119067) (lf 3244337)) (node (node (lf 4093878299) (lf 7084333443002902364200) (lf 4093878299) (lf 4093878299)) (node (lf 3825541145) (lf 792710504794947596) (lf 3825541145) (lf 3825541145)) (lf 1007723) (lf 3514795)) (node (node (lf 106113677910173) (lf 990890333708189708) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 6051252716781923729434) (lf 1564735) (lf 1564735)) (lf 8121131093) (lf 13087408248))) (node (node (node (lf 106501) (lf 1135014320159031342) (lf 106501) (lf 106501)) (node (lf 11879686309) (lf 1466438) (lf 11879686309) (lf 11879686309)) (node (lf 5436465167) (lf 846773491667009584) (lf 5436465167) (lf 5436465167)) (lf 3227913)) (node (node (lf 10403111059) (lf 864783497096069160) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 990888681219162120) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 139103053717661) (lf 3522875)) (node (node (lf 103914654638235) (lf 1008898683561574440) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 990868890010124300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1639378441600843820) (lf 3260781)) (node (node (lf 10699552943005363372067) (lf 792718200235491354) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325087) (lf 8117414153830718210074) (lf 12819325087) (lf 12819325087)) (lf 974935) (lf 1135014318682636312))) (node (node (node (lf 10134610055) (lf 1080971125435793466) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567662002214) (lf 15973376110) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1744981) (lf 130853695766576) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 10671562903) (lf 5829873772398985314328) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025317) (lf 14764703752) (lf 134702591025317) (lf 134702591025317)) (lf 1843361) (lf 3162439)) (node (node (lf 34636831121423) (lf 98416625664008) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311901) (lf 8117288046444081840142) (lf 68723839311901) (lf 68723839311901)) (lf 140203773452463) (lf 3449251)) (node (node (lf 125906229469349) (lf 87968916750368) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 8117306070738196004896) (lf 106115691323553) (lf 106115691323553)) (lf 17114816699) (lf 1144021518205829148))) (node (node (node (lf 95117487743109) (lf 1080980471888609364) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 846754799297871880) (lf 1450033) (lf 1450033)) (node (lf 1761433) (lf 130849266335812) (lf 1761433) (lf 1761433)) (lf 3391779)) (node (node (lf 85231410240267290920763402) (lf 6641602571436743295004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023609) (lf 6051252709085342334988) (lf 2023609) (lf 2023609)) (lf 13208400242012121219110) (lf 3359063)) (node (node (lf 1318945) (lf 417800) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 846754799969337358) (lf 139100906021037) (lf 139100906021037)) (lf 1007699) (lf 107212585435160)) (node (node (lf 15503581351) (lf 1071955128611618852) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 990879885126320160) (lf 811075) (lf 811075)) (lf 14093884496544902529086) (lf 864783491928686632)))) (node (node (node (node (lf 1204359) (lf 1035935128222482476) (lf 1204359) (lf 1204359)) (node (lf 128655344124076) (lf 1071960077420576828) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925325) (lf 11006410788) (lf 1925325) (lf 1925325)) (lf 139654084690112)) (node (node (lf 927837191354310790) (lf 131954482544752) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751783057) (lf 87966299193352) (lf 106114751783057) (lf 106114751783057)) (lf 68725718605909) (lf 3424565)) (node (node (lf 51131384569883) (lf 8264952085320225423400) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622761) (lf 846753700323491852) (lf 12416622761) (lf 12416622761)) (lf 1925347) (lf 3457381)) (node (node (lf 106113677893785) (lf 9396215820) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523358271) (lf 87971265249306) (lf 8523358271) (lf 8523358271)) (lf 8389566517) (lf 878294296514854936))) (node (node (node (lf 565253) (lf 954870335466537012) (lf 565253) (lf 565253)) (node (lf 11611185293) (lf 120958292295760) (lf 11611185293) (lf 11611185293)) (node (lf 16040714383) (lf 96762392510512) (lf 16040714383) (lf 16040714383)) (lf 3195149)) (node (node (lf 3557007385) (lf 864785696119324716) (lf 3557007385) (lf 3557007385)) (node (lf 434227) (lf 1071960072789655560) (lf 434227) (lf 434227)) (lf 9298167940976811344028) (lf 3350935)) (node (node (lf 121508719730843) (lf 8412526040109193527340) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 130851279847436) (lf 35738222026781) (lf 35738222026781)) (lf 62129856929895) (lf 3211631)) (node (node (lf 1351717) (lf 98416626008090) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 10335338522) (lf 17114325151) (lf 17114325151)) (lf 206716307161204) (lf 878297595318222876))) (node (node (node (lf 1188963496369373188) (lf 954870336271843392) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040468655) (lf 738667307118723080) (lf 16040468655) (lf 16040468655)) (node (lf 6241820741) (lf 1071960072789721148) (lf 6241820741) (lf 6241820741)) (lf 3490073)) (node (node (lf 1253401) (lf 6862900447727854010392) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925874) (lf 6051171644292049518604) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8634112179769926238370) (lf 3195211)) (node (node (lf 10551816850933027094542) (lf 98418102239240) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 95507501207548606221221916) (lf 6936714440123032567822) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9372026984762365821102) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 1071944679626792992) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557105825) (lf 792721500045443104) (lf 106115557105825) (lf 106115557105825)) (lf 8389566525) (lf 878304192522305566))) (node (node (node (lf 918820095555379332) (lf 1135024766928781398) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695688745) (lf 990869989521211400) (lf 62125695688745) (lf 62125695688745)) (node (lf 123159665344664) (lf 655430) (lf 123159665344664) (lf 123159665344664)) (lf 3309861)) (node (node (lf 102815008792731) (lf 864776898415689756) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 720652910891106316) (lf 1564839) (lf 1564839)) (lf 1892581) (lf 3490135)) (node (node (lf 35736342749209) (lf 806222408020246540) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 9530015758) (lf 139101174472885) (lf 139101174472885)) (lf 2023669) (lf 107213927612460)) (node (node (lf 26940786663433) (lf 135801497747504) (lf 26940786663433) (lf 26940786663433)) (node (lf 1459212463387459588) (lf 1071944679627030560) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 17114718399) (lf 1008913530189774888))))) (node (node (node (node (node (lf 90119) (lf 107213658980392) (lf 90119) (lf 90119)) (node (lf 10920724715757726105608) (lf 11811577904) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12027736546106338197510) (lf 792723699068698660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17114734817)) (node (node (lf 9961593097067773902854) (lf 123158389522528) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446953) (lf 792718200033984520) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107586587) (lf 14764703824) (lf 6107586587) (lf 6107586587)) (lf 3506473)) (node (node (lf 981886983952621714) (lf 7084324430306089467934) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 6493992581253686394892) (lf 1515577) (lf 1515577)) (lf 1974501) (lf 3195229)) (node (node (lf 53330676293661) (lf 806234502648332300) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971869) (lf 1071934784022298638) (lf 139100905971869) (lf 139100905971869)) (lf 2056371) (lf 116561319952468))) (node (node (node (lf 1597603) (lf 1144021519279570988) (lf 1597603) (lf 1597603)) (node (lf 3288703013) (lf 1466436) (lf 3288703013) (lf 3288703013)) (node (lf 1925315) (lf 990882084149657636) (lf 1925315) (lf 1925315)) (lf 3252619)) (node (node (lf 87970662170764) (lf 1144052856904466556) (lf 87970662170764) (lf 87970662170764)) (node (lf 106114751766673) (lf 90164517175304) (lf 106114751766673) (lf 106114751766673)) (lf 68725718556701) (lf 3473719)) (node (node (lf 51129505521677) (lf 8264979106917989695528) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 76971183210508) (lf 1531963) (lf 1531963)) (lf 7181475885) (lf 3424615)) (node (node (lf 8264866511433774596240) (lf 806234502782550030) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341871) (lf 90170288537626) (lf 8523341871) (lf 8523341871)) (lf 16443547861) (lf 878307490654584856))) (node (node (node (lf 2617319431) (lf 1135014320561684532) (lf 2617319431) (lf 2617319431)) (node (lf 846773498580074636) (lf 2023504) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 11811733552) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 10182981046451145162756) (lf 1135001673762045996) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1532083) (lf 5369282568) (lf 1532083) (lf 1532083)) (lf 53332555735073) (lf 3547567)) (node (node (lf 846764701413228684) (lf 9298239982621621616704) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860077) (lf 8117261024846317568014) (lf 68723570860077) (lf 68723570860077)) (lf 69826438291503) (lf 3391859)) (node (node (lf 55528894308389) (lf 12013748250) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010401) (lf 120956614574106) (lf 35738222010401) (lf 35738222010401)) (lf 8389615707) (lf 954870333855924252))) (node (node (node (lf 122891) (lf 105561169879104) (lf 122891) (lf 122891)) (node (lf 16040452263) (lf 76971182751752) (lf 16040452263) (lf 16040452263)) (node (lf 134155184283858) (lf 130854501072956) (lf 134155184283858) (lf 134155184283858)) (lf 3440927)) (node (node (lf 10330428900450345598984) (lf 7084261378811794538524) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516135) (lf 5903651734897633214476) (lf 516135) (lf 516135)) (lf 6778560549) (lf 3178833)) (node (node (lf 105014032031887) (lf 12013043720) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 90169483231246) (lf 106115557187757) (lf 106115557187757)) (lf 7584210993) (lf 3539325)) (node (node (lf 3154452519) (lf 135800692441124) (lf 3154452519) (lf 3154452519)) (node (lf 12953526433) (lf 8117414157129253093408) (lf 12953526433) (lf 12953526433)) (lf 139105067049149) (lf 1135014319085289502)))) (node (node (node (node (lf 286739) (lf 878300894926897196) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 1071955129416925232) (lf 11879653541) (lf 11879653541)) (node (lf 876623) (lf 8781442902787499622436) (lf 876623) (lf 876623)) (lf 16980517057)) (node (node (lf 96216999387271) (lf 125357412778084) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124835161333661736) (lf 990876586591076360) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16846135515) (lf 3522863)) (node (node (lf 33537319477275) (lf 7084324435803647606824) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543145) (lf 8117306059743079727116) (lf 4362543145) (lf 4362543145)) (lf 1925227) (lf 3375457)) (node (node (lf 10625756967207516209176) (lf 135799081828364) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697948) (lf 120955809267726) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 2007157) (lf 126456924602470))) (node (node (node (lf 73733) (lf 1026927929101942830) (lf 73733) (lf 73733)) (node (lf 3020201997) (lf 5369282611) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 8781641061171104284708) (lf 1695823) (lf 1695823)) (lf 3383707)) (node (node (lf 1204243) (lf 783718703803252776) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 11006148616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12839492374438441811996) (lf 3391803)) (node (node (lf 6241624093) (lf 864783495485456424) (lf 6241624093) (lf 6241624093)) (node (lf 12685107355) (lf 76971183226892) (lf 12685107355) (lf 12685107355)) (lf 8389435437) (lf 3178861)) (node (node (lf 1335331) (lf 98415820800014) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 96767358402586) (lf 12953575583) (lf 12953575583)) (lf 991351) (lf 1035935126880305176))) (node (node (node (lf 4764852231) (lf 963877535123947578) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 16577691740) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1071953475720052784) (lf 14295916691) (lf 14295916691)) (lf 3293455)) (node (node (lf 2080579607) (lf 1026926277821235264) (lf 2080579607) (lf 2080579607)) (node (lf 4094107701) (lf 120952453726216) (lf 4094107701) (lf 4094107701)) (lf 1843421) (lf 3260741)) (node (node (lf 1302559) (lf 98415686025224) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 6936696425724523053070) (lf 68723839311925) (lf 68723839311925)) (lf 110621361578709332299202606) (lf 3375481)) (node (node (lf 88255274414894044026257412) (lf 98417028661280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779502624) (lf 738678304382681120) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 8255135803) (lf 1080971123422527516))) (node (node (node (lf 1206988890263601156) (lf 1008922877850550356) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403384938639) (lf 693632409685573640) (lf 131403384938639) (lf 131403384938639)) (node (lf 135254360342678) (lf 130849266253892) (lf 135254360342678) (lf 135254360342678)) (lf 3211553)) (node (node (lf 1269787) (lf 7084306414808068325404) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 693631313797922828) (lf 1564857) (lf 1564857)) (lf 134155788370084) (lf 3293521)) (node (node (lf 855771900802187406) (lf 120952453488648) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916399665309) (lf 8117360104038119899150) (lf 103916399665309) (lf 103916399665309)) (lf 16175194289) (lf 3473791)) (node (node (lf 11745435815) (lf 90167940087844) (lf 11745435815) (lf 11745435815)) (node (lf 565315) (lf 990879885126303776) (lf 565315) (lf 565315)) (lf 139104664395965) (lf 878297596123529256)))) (node (node (node (node (lf 1204357) (lf 963877534184423468) (lf 1204357) (lf 1204357)) (node (lf 12550791341) (lf 1112510066856788028) (lf 12550791341) (lf 12550791341)) (node (lf 1695949) (lf 90164651655204) (lf 1695949) (lf 1695949)) (lf 139654890127552)) (node (node (lf 927828394321764486) (lf 126456924405862) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751783081) (lf 792721498568917000) (lf 106114751783081) (lf 106114751783081)) (lf 1810525) (lf 3309873)) (node (node (lf 6241361947) (lf 9297942731852075089960) (lf 6241361947) (lf 6241361947)) (node (lf 8120639529) (lf 8117360102938608271372) (lf 8120639529) (lf 8120639529)) (lf 16040943843) (lf 3539297)) (node (node (lf 88521357598865) (lf 1112510063635562508) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592315) (lf 6936696432321592819738) (lf 4362592315) (lf 4362592315)) (lf 8121131061) (lf 138551552508028))) (node (node (node (lf 2483134469) (lf 1144021519413788718) (lf 2483134469) (lf 2483134469)) (node (lf 12685025453) (lf 974918) (lf 12685025453) (lf 12685025453)) (node (lf 7449731143) (lf 103365904662576) (lf 7449731143) (lf 7449731143)) (lf 3260681)) (node (node (lf 14161240211) (lf 1134999474738790440) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497287824) (lf 11811553288) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 139103053652125) (lf 3195197)) (node (node (lf 121506840682651) (lf 1134999473396580392) (lf 121506840682651) (lf 121506840682651)) (node (lf 1548349) (lf 9395896332) (lf 1548349) (lf 1548349)) (lf 1639378441198141484) (lf 3309933)) (node (node (lf 1351843) (lf 806241100657721370) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 84667764604954) (lf 17114325179) (lf 17114325179)) (lf 2089207) (lf 1144021517937393688))) (node (node (node (lf 11208351879) (lf 107214866939962) (lf 11208351879) (lf 11208351879)) (node (lf 11879702695) (lf 16577839214) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 103358791188540) (lf 51132995625029) (lf 51132995625029)) (lf 3227925)) (node (node (lf 14429642899) (lf 6198808653873847435288) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 1071977664975962120) (lf 134702859460773) (lf 134702859460773)) (lf 6913040483) (lf 3211591)) (node (node (lf 17044242358287) (lf 87964353036296) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810925) (lf 87970459942926) (lf 68723570810925) (lf 68723570810925)) (lf 9372026984762366017742) (lf 3473785)) (node (node (lf 125906229502117) (lf 98417028759584) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 90170691190816) (lf 12953575601) (lf 12953575601)) (lf 9372081034554964132026) (lf 878296495940796446))) (node (node (node (lf 95118293082253) (lf 116561319755860) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 78069889089544) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843413) (lf 14764703812) (lf 1843413) (lf 1843413)) (lf 3457315)) (node (node (lf 85232590831888008332066826) (lf 9297942725255005323292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 6493974566855176880140) (lf 1564851) (lf 1564851)) (lf 13208400238163494748198) (lf 3408215)) (node (node (lf 18144022470681) (lf 1466376) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021021) (lf 103363622961166) (lf 139100906021021) (lf 139100906021021)) (lf 1007667) (lf 107212853870620)) (node (node (lf 8486285992611741450374) (lf 96761587064880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 10737991712) (lf 1728707) (lf 1728707)) (lf 1720444884832141374) (lf 878307491728326696)))) (node (node (node (node (lf 1335431) (lf 1080971124496269356) (lf 1335431) (lf 1335431)) (node (lf 128655344107682) (lf 12013142084) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695939) (lf 1071946878650187812) (lf 1695939) (lf 1695939)) (lf 138554573062336)) (node (node (lf 88520417992845) (lf 1135039060579942512) (lf 88520417992845) (lf 88520417992845)) (node (lf 132503030849681) (lf 10737680392) (lf 132503030849681) (lf 132503030849681)) (lf 51133398294557) (lf 3522869)) (node (node (lf 2214830093) (lf 810740299956912168) (lf 2214830093) (lf 2214830093)) (node (lf 12416622745) (lf 846753700457709580) (lf 12416622745) (lf 12416622745)) (lf 2056427) (lf 3506533)) (node (node (lf 106113677893777) (lf 16577036300) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341807) (lf 8781370839695903424538) (lf 4228341807) (lf 4228341807)) (lf 7852564565) (lf 878296495538143256))) (node (node (node (lf 4630814725) (lf 1026927929504596020) (lf 4630814725) (lf 4630814725)) (node (lf 12684992653) (lf 135804450734160) (lf 12684992653) (lf 12684992653)) (node (lf 184724396580942) (lf 990888681219326000) (lf 184724396580942) (lf 184724396580942)) (lf 3244301)) (node (node (lf 5704491033) (lf 954857688666898476) (lf 5704491033) (lf 5704491033)) (node (lf 483379) (lf 5369266184) (lf 483379) (lf 483379)) (lf 9298167940976811278492) (lf 3375425)) (node (node (lf 103914654638221) (lf 7822284272944942678060) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 6051225688587089690638) (lf 68723839311931) (lf 68723839311931)) (lf 69826572574823) (lf 3285391)) (node (node (lf 24741763391523) (lf 135800021352474) (lf 24741763391523) (lf 24741763391523)) (node (lf 1581121) (lf 1071941381092065306) (lf 1581121) (lf 1581121)) (lf 1693419988264583224) (lf 810733699330375708))) (node (node (node (lf 1188972292462395396) (lf 1008913531800387648) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 105015240155279) (lf 792710503452475400) (lf 105015240155279) (lf 105015240155279)) (node (lf 7852433477) (lf 12617039932) (lf 7852433477) (lf 7852433477)) (lf 3162395)) (node (node (lf 1677910025) (lf 8855148807692109463576) (lf 1677910025) (lf 1677910025)) (node (lf 1098979476296319140) (lf 6493893502061884063756) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1876069) (lf 3244363)) (node (node (lf 88521357615255) (lf 103358119960584) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919687708) (lf 738668408778031118) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 9372026984762097385646) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 1071944680231256096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559217) (lf 8117360113933724549152) (lf 12953559217) (lf 12953559217)) (lf 8389369917) (lf 954870333990141982))) (node (node (node (lf 918828891648401540) (lf 1026943873429831776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62126769446959) (lf 9529573384) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 130849266335814) (lf 1794139) (lf 1794139)) (lf 3375401)) (node (node (lf 837756402579759250) (lf 9298023790048298139676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564823) (lf 720652911562194956) (lf 1564823) (lf 1564823)) (lf 15504023721) (lf 3539287)) (node (node (lf 53328528793625) (lf 806229005090111500) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 1071934784022282254) (lf 106115557073053) (lf 106115557073053)) (lf 2056437) (lf 107214061830190)) (node (node (lf 31339370061861) (lf 98418102501424) (lf 31339370061861) (lf 31339370061861)) (node (lf 1459221259480481796) (lf 8781641058972081029152) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1148555360443678910) (lf 1026927928699289640))))) (node (node (node (node (node (lf 155655) (lf 1135014319756378152) (lf 155655) (lf 155655)) (node (lf 10920724719606218145800) (lf 12013928496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12027736550504384708614) (lf 792723699739787300) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17114734785)) (node (node (lf 9961593105863866925062) (lf 1135030264486920288) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91882494649641645491191848) (lf 84666958954504) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8255135771) (lf 1071977664975962192) (lf 8255135771) (lf 8255135771)) (lf 3522857)) (node (node (lf 1286173) (lf 6420241649148895789096) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 738667309266403340) (lf 4362543157) (lf 4362543157)) (lf 1876137) (lf 3277149)) (node (node (lf 53330676293657) (lf 806241099718197260) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905906333) (lf 990869989521752078) (lf 139100905906333) (lf 139100905906333)) (lf 1859763) (lf 117660831580246))) (node (node (node (lf 873787397950718084) (lf 878300895061114926) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4094042157) (lf 2023492) (lf 4094042157) (lf 4094042157)) (node (lf 1925339) (lf 11006509092) (lf 1925339) (lf 1925339)) (lf 3326211)) (node (node (lf 96766755192972) (lf 711652313672171544) (lf 96766755192972) (lf 96766755192972)) (node (lf 132503030833297) (lf 90164651393032) (lf 132503030833297) (lf 132503030833297)) (lf 12839366271999406669852) (lf 3506487)) (node (node (lf 51131384602653) (lf 837761897721184296) (lf 51131384602653) (lf 51131384602653)) (node (lf 11585104751533025091634) (lf 990868890010025996) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 8389533797) (lf 3457383)) (node (node (lf 8265006124671624773784) (lf 846775145766289422) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 792718201376342042) (lf 8523341855) (lf 8523341855)) (lf 16443547829) (lf 954870333587488792))) (node (node (node (lf 4764803079) (lf 1144021519816441908) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 130853897093200) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1071953475719970864) (lf 5839167571) (lf 5839167571)) (lf 3211535)) (node (node (lf 10182981059645553180690) (lf 1144008873016803372) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1466531) (lf 120952453644296) (lf 1466531) (lf 1466531)) (lf 193520556802128) (lf 3178821)) (node (node (lf 990895282853224602) (lf 1035945570093285462) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860061) (lf 84671925010446) (lf 68723570860061) (lf 68723570860061)) (lf 110621361578709332567834702) (lf 3424627)) (node (node (lf 55528894341157) (lf 806234503990509600) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221944865) (lf 130852219371546) (lf 35738221944865) (lf 35738221944865)) (lf 8389615675) (lf 1008913529384468508))) (node (node (node (lf 221195) (lf 107215269593152) (lf 221195) (lf 221195)) (node (lf 12819226767) (lf 990868890009567240) (lf 12819226767) (lf 12819226767)) (node (lf 1761367) (lf 5369282628) (lf 1761367) (lf 1761367)) (lf 3490079)) (node (node (lf 10805780631) (lf 9297870667660967264284) (lf 10805780631) (lf 10805780631)) (node (lf 516119) (lf 6936669403027247153164) (lf 516119) (lf 516119)) (lf 13134604253569890156580) (lf 3211601)) (node (node (lf 7010483411371519295630) (lf 16576446472) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187741) (lf 8781388847497343172622) (lf 106115557187741) (lf 106115557187741)) (lf 62129856716849) (lf 3359103)) (node (node (lf 6912548903) (lf 98417297113124) (lf 6912548903) (lf 6912548903)) (node (lf 12953460897) (lf 103364830920736) (lf 12953460897) (lf 12953460897)) (lf 16980549853) (lf 774711497837576203)))) (node (node (node (node (lf 548883) (lf 878304193461829676) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 1112519961656279088) (lf 12416524453) (lf 12416524453)) (node (lf 647179) (lf 846766894463025188) (lf 647179) (lf 647179)) (lf 16980385985)) (node (node (lf 96217938927759) (lf 1135032463510175844) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526761) (lf 10334978056) (lf 97318524526761) (lf 97318524526761)) (lf 14832853147) (lf 3178801)) (node (node (lf 51129505521691) (lf 6641611585233067819048) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 90169349013516) (lf 4362543129) (lf 4362543129)) (lf 909419) (lf 3440993)) (node (node (lf 88521357631641) (lf 76973800472588) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401632412) (lf 8781641049076476379150) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8389599349) (lf 131951059927051))) (node (node (node (lf 2483101701) (lf 1035935128356700206) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 7986610246) (lf 4094009357) (lf 4094009357)) (node (lf 5436465223) (lf 130852890460196) (lf 5436465223) (lf 5436465223)) (lf 3178761)) (node (node (lf 221203) (lf 810740301567524904) (lf 221203) (lf 221203)) (node (lf 8855301943827497320616) (lf 1071946878649925640) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 139103322218709) (lf 3440955)) (node (node (lf 51131384569869) (lf 9298023796645367906344) (lf 51131384569869) (lf 51131384569869)) (node (lf 16845873339) (lf 990868890010042380) (lf 16845873339) (lf 16845873339)) (lf 1639378441600843876) (lf 3195245)) (node (node (lf 2617548835) (lf 12013649934) (lf 2617548835) (lf 2617548835)) (node (lf 17114341567) (lf 8781442897289941483546) (lf 17114341567) (lf 17114341567)) (lf 1040503) (lf 1080971123154092056))) (node (node (node (lf 4764917767) (lf 1026927929907249210) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 1071977669606621276) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 120958090969136) (lf 14430134419) (lf 14430134419)) (lf 3326223)) (node (node (lf 5838675991) (lf 1080969473349779520) (lf 5838675991) (lf 5838675991)) (node (lf 4094074917) (lf 655368) (lf 4094074917) (lf 4094074917)) (lf 15101304993) (lf 3293509)) (node (node (lf 18144022454287) (lf 76973799997448) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221912093) (lf 720654010268516366) (lf 35738221912093) (lf 35738221912093)) (lf 140203773485287) (lf 3408249)) (node (node (lf 99517413531813) (lf 87968916733984) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238511067168) (lf 738678304516898848) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 17114833147) (lf 107212853674012))) (node (node (node (lf 1206988891270258698) (lf 1026937276360065108) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131404458745999) (lf 720654007852449800) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761493) (lf 120952453726276) (lf 1761493) (lf 1761493)) (lf 3277089)) (node (node (lf 32437673631771) (lf 756690507358601244) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 8117261023746805940236) (lf 1515687) (lf 1515687)) (lf 1892455) (lf 3342673)) (node (node (lf 855771900802154638) (lf 120958292295688) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100906021045) (lf 96766553096206) (lf 139100906021045) (lf 139100906021045)) (lf 1974449) (lf 3539327)) (node (node (lf 15503532199) (lf 990890335318802468) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 10737975328) (lf 581699) (lf 581699)) (lf 1139548161054572732) (lf 878300894658461736)))) (node (node (node (node (lf 1335429) (lf 1008913530458210348) (lf 1335429) (lf 1335429)) (node (lf 102266259734690) (lf 12617932860) (lf 102266259734690) (lf 102266259734690)) (node (lf 1679555) (lf 90165322743844) (lf 1679555) (lf 1679555)) (lf 139654889996480)) (node (node (lf 927837190414786694) (lf 1135033563021803622) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524493969) (lf 846764694902669320) (lf 97318524493969) (lf 97318524493969)) (lf 53332555817045) (lf 3326257)) (node (node (lf 33537051025421) (lf 6862999535715749363752) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639513) (lf 96766418878476) (lf 8120639513) (lf 8120639513)) (lf 16846282987) (lf 3375461)) (node (node (lf 106113677910161) (lf 9395658764) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592303) (lf 720660607338283034) (lf 4362592303) (lf 4362592303)) (lf 8389566565) (lf 139651064135806))) (node (node (node (lf 4630618117) (lf 878304193998700596) (lf 4630618117) (lf 4630618117)) (node (lf 11879686285) (lf 2023494) (lf 11879686285) (lf 11879686285)) (node (lf 5302181903) (lf 8781496952580097933360) (lf 5302181903) (lf 5302181903)) (lf 3326217)) (node (node (lf 945853788618670227) (lf 810742500590780460) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8855301943827363070096) (lf 103358656905224) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 9298167940976811344076) (lf 3277117)) (node (node (lf 103914386186381) (lf 1144006672785539112) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 120955675049996) (lf 35738222026805) (lf 35738222026805)) (lf 1639378441600794668) (lf 3342701)) (node (node (lf 15235063971) (lf 792718204798894106) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 10335322138) (lf 12819226783) (lf 12819226783)) (lf 2023655) (lf 878294296783290396))) (node (node (node (lf 91269532598407) (lf 1135014320964337722) (lf 91269532598407) (lf 91269532598407)) (node (lf 12819243183) (lf 639588113840177160) (lf 12819243183) (lf 12819243183)) (node (lf 5704933445) (lf 990895278289092668) (lf 5704933445) (lf 5704933445)) (lf 3277077)) (node (node (lf 14429708439) (lf 6346391613663047041048) (lf 14429708439) (lf 14429708439)) (node (lf 846777897163571364) (lf 15972810760) (lf 846777897163571364) (lf 846777897163571364)) (lf 6913024035) (lf 3227975)) (node (node (lf 34636696870927) (lf 98417028366344) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810909) (lf 8781370833098833657870) (lf 68723570810909) (lf 68723570810909)) (lf 9372026984762366017710) (lf 3506553)) (node (node (lf 6641602578041397330052) (lf 12013797408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575585) (lf 8781388857392947822624) (lf 12953575585) (lf 12953575585)) (lf 2072701) (lf 878297595452440606))) (node (node (node (lf 112710479126669) (lf 1135023667417153620) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695688749) (lf 78070023307272) (lf 62125695688749) (lf 62125695688749)) (node (lf 1745049) (lf 1071977664975962180) (lf 1745049) (lf 1745049)) (lf 3522851)) (node (node (lf 85232590957989897477251082) (lf 7822284264148849655836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 6936696424625011425292) (lf 1466535) (lf 1466535)) (lf 16040911075) (lf 3424599)) (node (node (lf 35736342749213) (lf 2023432) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 8781496933888400261134) (lf 106115557138605) (lf 106115557138605)) (lf 811091) (lf 107212988088350)) (node (node (lf 1384489) (lf 98418102403120) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 1071944679626948640) (lf 1859779) (lf 1859779)) (lf 1720444884563640382) (lf 954855485616971816)))) (node (node (node (node (lf 1597575) (lf 107213927415852) (lf 1597575) (lf 1597575)) (node (lf 128655344124066) (lf 16576544836) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794255) (lf 90165322760228) (lf 1794255) (lf 1794255)) (lf 3162371)) (node (node (lf 97316511015053) (lf 1144046259834699888) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766697) (lf 1071944679626637320) (lf 106114751766697) (lf 106114751766697)) (lf 68725987057749) (lf 3359031)) (node (node (lf 4093911069) (lf 9297969753449839362088) (lf 4093911069) (lf 4093911069)) (node (lf 12953526441) (lf 8117414146134136815628) (lf 12953526441) (lf 12953526441)) (lf 7584178277) (lf 3539301)) (node (node (lf 123705863938193) (lf 1071955127001006092) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341791) (lf 738675005847797786) (lf 4228341791) (lf 4228341791)) (lf 16980549861) (lf 878297595049787416))) (node (node (node (lf 11074117765) (lf 1080971125033140276) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 655411) (lf 97318390243469) (lf 97318390243469)) (node (lf 184725470322766) (lf 11811717168) (lf 184725470322766) (lf 184725470322766)) (lf 3260685)) (node (node (lf 5704687641) (lf 1026915282704957484) (lf 5704687641) (lf 5704687641)) (node (lf 417827) (lf 120952453627912) (lf 417827) (lf 417827)) (lf 9298154428528259072156) (lf 3408193)) (node (node (lf 121506840682637) (lf 7896071249239915102252) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504365) (lf 6493947546356924235790) (lf 33539064504365) (lf 33539064504365)) (lf 62129856897071) (lf 3309935)) (node (node (lf 55528088969251) (lf 98416626106394) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356260913) (lf 990876586591518746) (lf 35738356260913) (lf 35738356260913)) (lf 206716307161144) (lf 878300893853155356))) (node (node (node (lf 1188972293469052934) (lf 1026927930309902400) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131404458762415) (lf 846753699786227720) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308438262509879364) (lf 1071960072789737532) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3195163)) (node (node (lf 2214797321) (lf 6346436649659320827928) (lf 2214797321) (lf 2214797321)) (node (lf 1098981675319574692) (lf 639588117464072204) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 6778806341) (lf 3260747)) (node (node (lf 88521357615247) (lf 103366105989128) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919622172) (lf 738668408912248846) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9372022478413690945710) (lf 3375485)) (node (node (lf 8412526040113556504708) (lf 806241101328810020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559201) (lf 96767761055776) (lf 12953559201) (lf 12953559201)) (lf 14020088513050675216444) (lf 1026927928028200990))) (node (node (node (lf 918828892453732493) (lf 1035951072684589152) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416605737) (lf 1071934784021839880) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869907) (lf 14764703814) (lf 6241869907) (lf 6241869907)) (lf 3408169)) (node (node (lf 981871590655615122) (lf 9298113862040845713436) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023615) (lf 8117288045344570212364) (lf 2023615) (lf 2023615)) (lf 1974503) (lf 3391835)) (node (node (lf 53330676293663) (lf 720652909616037900) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 78070694854670) (lf 139101174472877) (lf 139101174472877)) (lf 2007219) (lf 107214464483380)) (node (node (lf 26940786647049) (lf 990888681219186736) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940565910645915652) (lf 130852622024736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17114833137) (lf 1035935127954047016))))))
set_option maxRecDepth 524288 in
private def p24370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ac01b8cbd0c82190c38586bb0e6a1b4429884e5184215ac6d8826b036a156c04c8d79043e0eec0af83329b63134420483fb08a612ec0ce8d449b5f326410f4dad98f6369c113854f0bae09cc216840d08662fd45c18b31078e331c09186410c761c2c3ae87350d2a19b4298828b051a137412381f71b52025c04c8013003a0534564818b03fe130c6108d4503ba0eb46d5c31907d136a613980aa9b4f31ec6d2c4311905368e05780c29b43116c2554d9f993e31fa6bdc03f1af536761fb858a9b3714646ccc23b19c1365e0da82169b1f04c46c7807a8d6b1d7435a4d9592520cdc48f4d9386420fa26c8cd430351363e20c80fe9afb1d6c32e8d7d01ed363659881171775362e1238d89877a0a2a6c3c0131a71153e2a78c7a9b0b00540814d83884e087a6c0c42d128935fe01f81b51ae1358635d86428a9f153c6adc43317053456207811700dd331e2078d608a9f153c0a68431081e102c663815f190631746ad8bbb0e5a1d6c32e8d7f1a2a2cc26bfc42d081e102c04e8d7d022603da6bec3251acf09ac28c821f003a025a663ccc718b93466207840b1a31331e5648bf51ab61ccc39e8707198e31fc1e38433086235ac397875d0d220a34336854f029a35940ff8b31184210ac01f8d67020e35ee11d80809af315ac2fc855a9aef1cf43374d4f8eb6197407b826b064a146410f8d4f0435345608b8d148e0b1d743824d6d8a32156a6b3c0df0311153e219854f1705331e2058d668a9f3174564854f086610c46b5842d19063594598809d128b09ac04c46cb813a357c00980948a9f2b2421984311ad635b4216840b17ea0f1c6ad872f0e621ccc3ae874b0e7a1a4437386cb0e0e0a2c146824703ee07fc04c809b1842004c00e801f00aa014c2a78d6718fd153e2218431190615ac5198a37085a130c663854f09ee109c245848d0ab611b42c585fb0bce118c1818945064211ea2a7c42b0852145c28a854f0c36184c2f3858b08c212e403a869903ad331e204850b09ba331c6354d67898a359a6bac01f1ae714642144d718476075a6b6c273085a2fd41e38d6d0eba1a4414582471adf02ac04c4d6d881a1cbc2994d6b9ad6089c5b94d6b8442089c62f8225182235a6135851919c1359e09384a8995b03446564d658056355a6b1c519043d3586091806e9ab710346ad8c5c9abf10ac04e8d5d827e01ea6adc2270a6535660158cbc9aaf10346a34d558142354e13080969aa300ac02e4d11821634d40578d108cc71cf43314d4f836a09126a6c1b5043d178e2f185e90b15352e11c8d49836a076a68ac72d0e6a1d6c385865d0c8234526a3cd3f1979327e2ee8c9e9a8b15ac30e4c9f845e04bc2998c9f00dd350e1eb83e50605350616482c7004d34fe64f85329a7b09ac04d4d3b8bae14ca69cc26b012d34de38586948e131bbc384843d0816129a687c0371a1d34d60318033023a01aa699c16102c60c0a646c1e7191934c626284429a5f00cc0388c9f0a6134b638587349a57170c2d785410be50c76161831d05b51916322875b0c5d1b8e37184129a531b243734d27806e349665e843d1a47190c35d86ee9a4332f431e805d0c671d2c3194d019a021d9a68fc75d0e5d0ca615e83289a3b1af468dc7690ecd346605780f49a2f342c65e4d1580d6000c07a4d138c8e1b263ae86c89a2303d465186389a1f01ac686c3fb1a17190c35d86d09a131b5c3a586489a0f16c464646c38d861b143b2469b8ea61a6a355c7690d553416230858a82db16b4185816c9a070ee42ac4cad8b5a164c64d85bd0de73404379469d84060ba4656867c8c5718ac34e46f18ec61bc21bdc2c306f60c642d182da9a031da43a64cf7862a16b467b4cff99ea081a341c7410d0533f636087518ea61d4267dc0e519f318a43ab42df85860b7a67bc2070b7a33d634187410ea91a66161831905b50bf618a85ad057616540e0816d8b7a0b4434c874e82d305a417e816c99e704545724cf18c561b0a3a1c6f90e4f1d04393462d8c5a1d0c2bc4cb38d7e1a663b186988d3f18b434f82e88d031d4c34047218ed21c8232dccb3193518a6314865a99df0b142da85d30b150b6616182d885bb0b0c16e4ced873a33ae2e38327857a0c9a674c1c30405339e39087690cf9339633e8ce38ed21bca670c1b50431337e1fd80c50d9a195e39e865699bb123c07f42d785860b5a476c8ed12320d044914cdb86220c2c48c4cd98b4217ba66bc3cf05d232b435e43e387c60f541814cd58e62334e3a586ca88d716cc2354cd1847e01f2667c0350446333665e8ccb851218ec3ae86909993096c2ac4cc780620ff2312ccbd0c7a189436583fc998b1cf43834cc387da13941fe4cc187da139401e83fc839b00f41f683fd039a19ee367870b0cf532fe1268cb6997b018c0364cbb807a32e60ff804700b932de0328086996b11a4659c5790dea32c63b187448da71d6c3694caf8aca14c2656c7690d3d32ae1238561056132a60268086994f18e4652c75b0c89328e3ad865c9943197c3ae8646993f1cd4385864085c70b8c17383ca993b127c2cc85de8e231c4c3884c9b888e11a264cc3b50ba60cca64bc43b013532561cc817f079d154e2da855303e707cc27c4c938a7e07ac1294c91854201d4122420b8422082c18149478b6216cc4a34c8f860e0cdc1e44c8d89aa13ca2ddc5ad0b75) (q (ReplayFast.packedGroup 6 0x31c46a6c0370c491a56207840b01ee0c9435b8694918f062c2b487690ac210b466f842b118e123c09c8cdd0202005400d8081042a026a463c769118710b46b68a410ed210b46c448bd831622e62b48c7a8ed335346d347679156231c45c84b30b5e0e842fb88bd0ece230c3b485930e9a16ea354c2e90d8a1aa232fc75d0cbd374611d8d68972b2e5457b8ae7021e2c7a5cacb95021604945d94b9597ca04645ca4dcf8c6228563ae863a9427284c50a830288530fd42144dcd81be016a6e5c2c5193137260cb861a9b8f00ec205840908b612ac1fd87078e0e1cf43664dc59b8a2cdc08d8af09b8b045c0978bc49b7317742994d9f84ce0c0a2fdc5fb04de156a399c3ad0e6605ba199c2c507660cca30cc26b0a3218626c4cc991b5d2b965728123021a049c5774d7d803635961358c9695cb3594097811b15c9359657f81171731353e3f5881104f2202a3a2c2c506651cce17883e88e5f35dc0c4454f878e0a2a0c5c54f085e31842a78437085e062c5c446cb847619560da821c8317062c2a78435085e10b432a872f0d96057c6448bc11b0e046c64246cb885a153c217818b0caa027436584350e5e0254009801b1b1e2514643811b17851cbe0c58655013a153c21a842f085a103c206840b0e5e05340af8c891782361c1138c850bba14cc6be872c8e5f062c32a809d0a9e10d4217842d013209ac39747258ea61c92397c42d013a025404c824700a60154365840d0816291c5248c87044e1774299872f0e661d7439e86910e0e12a426182670606362407481a88cab062c2a7842f1b7219540a6815f1782089c59a811704e6103c205806f1a9e18e234ac519043519562a7842f0d2a195234bc129025a2cca34ac1291669197635d86968cab153c2178acf0caa153c217818b044e19746428b350bba359232ec42f1b72089c216840f166a29045228d6500de175c320870b09a21a54145824701360154029856b1b6519562a7818b085e089c32a840f081a367a32ac42f159e0ef4217840f166a359401584d100de175c19e86390c7a1d6c3a5865d0caa1d145e08135091e12ec66e81a708a602b406d80c48e8b103c20587449b7310bc6a6c43519111d1605780f88317153c0c5842f18c11ade122826b0a323532336c7450af1062e2a78435086e10bc216840d0816062c6428c8917122fe42ee8127044e0f1c299872f0e661d7439e866d0d6e1c1c1b0835f095636e40a68dbd817e06226dcc3251b5f09ac28c8db89b3f321464f8b3499bf09cc216826b1add199e3898666831713340c547479af6309a0c5c54f086e10bc0c587471712103411385330e661cf435b872f0eba1a44336842f17f2047c66f4d719b3e162a66fc3c7085a0d841658cdf029a062406f8ace99bf0f1c567828b051a091c0fb81ff0136309c009801d1ae1331e086866a8e8f1034113818b0a661cd438586410a9e11162178b35198e2fe20c5c54f086e10bc5c4818b0bae153c2178c71085e2fe43a3814d0856337c1e38445091e2f04686c66b159d11162178445159d1d1e2178c71085e10ac66f8435191215ac3a34cdf820e043425e848f17811d1e217842d159e290421a8c89088a109c247826b0c33026c2ad801d1b5d1116215842f097a12dc09c8453178202bc01d840901be337a0c5c54f086e10bc5c4854f0e8e176c2ec85d7044e10d42178273085a322459a8bf9078e048c66386410c761c2c3ae86950cda0a2c1238d6f029a062c2b5842f166a1a541458247081a1cd42988c7109ba10d42178c8909be1254139842d081e10246868d0f084e123430c85590bf611123a3c437085e2e2420d85db0bb2175c1138495086a10bc139842d081e10342048c89166a31c45fc8037078e048c65e86410c761c2c3ae856b0e6a1a5433685310c320a2c26e84df0bf217ec1238d6f0ab205340c58d0f088b15ac5228a43147e114c263870f0ea636f43a384450af1153e2a78c5c9b871cbc3ae86e69b17109c2ad46198c32362c2ad4dc18c62194e3ae865280c3053404a405f80c2000402f4dbf80a636ca686c037081e102425e84b7020e114c68680709b7b13dc30e83e905d60c642d5858a9b771d2c32a4db78ea21c3a6dac65d0eb61b1a37bc7530ded36c60da81dc9b3f0fdc28d84289b1b14746b5c51b0b15153e2a78c7a8cd7037c68c81890cba1d6c335454f8a9e35ac2ee8c7e9adb09ac6b64d6b886636342168d6b1b4e2e0c6c3cd5f013a361a6b5cd8d085610cc2188d6b0a9e175c5fa8d9f029a36c41e3810d1a3219743ad866b0312037c5644d9f97ea10ac2eb8d9f1b632eec6d6c139091e133425e4d9f88662e0c6cf8da68ce31aec3384d9f821a10b456483c7081e103420580af01be00b46cf874b0caa030c1658343059e03e4610865d007e1d6c396868f0a620a2c14684dd048e07dc6db81dc9b3f1a4c33085191b7536362a78d8d1b5a103c2068d9e9b5b17745974d8d8a9e36b46d88c7b044e103c2198b83166213446da8427091e36345dd806f0c8218e4385875b0d2a19746ddc42d081e102c0578d1901f20534192833d0516091c6dcc21f1b6f007404d4db58bae103c20584bd096e041c09a845300de2eec01980af0c7218f43ad874b0cba195407c8343019136c66d684190836369c6d88c7a9b67350c30e4db1844e153c2eb842d081a10cc5c18b311466) (ReplayFast.packedGroup 6 0x337c00b807899bf08dc0f04cdb8ad61562330c6c709061a8a311c219043606b419286230cc203e2663c6cb19c2091c1928cb7194203e2658c8b907f913a60218cbe836f06dc2744ca98cda1c8a64dc533082212a264cc0170431323e22d83fe9287328c241894301e93236095806e928f328c24180f91287003c3514941890624fe05780f8927b00ac03548f79b66178447b490584b20ad247ec043010923ee1148d5889d313a427b84da91f30284130843b013123de2fe861a91eb010c65b48c3884208623b4ca15006632f23b1c1b30d411d8612688e68ebb143c126854a8eb7010c31c8ca5196d1d4e21d8dae8e9706cc2bc4491805612423a4c0631a1d1d060338d108cd70424335473980c634ba204c42f08111c6e217843e82db16540b647198466230a312c3ed0c49145e28b8d788e2716c464644f58b6213d2279c5b109e50fee1f683fa87ff0fb41ff43f987da0fe21fec3ed07f911a62d984688bef16cc64d45bf8b5a16fa2dec5ad0b7917d62d785f48be716bc2fb432b8b5e17ca15ec2bd065503ce03380f281f3019c07c40f780ce03da200c3ef0801101e1f78406880b0fbc20240f580ce03d2044c06501110b4615d82d0810b0194042440387de100a380c395191d01ae031806a80df018c037407180c601c235dc6bb0ed11b1621d8d6c8d7710bc6d246738d8a19ca359c6c50d651a36362868c8d0f1b1434346698d8a19a233bc7530ced189e35d86268cb31aec32c464f8d76193a353c75d0d4d00463ae80108cf31d7433c46fb8e261bea0d9c74103651bfe3a0871a8d131d04344466d8ec619b236dc7630db518863b186208dc31d8c3b046df8ec61c62356c7630d59188e3a586228daf1d2c36b46a38eb61a8a30fc75b0c3d1b763ad87388af31d242bc44898e02122236dc6ff0911104e36f84128db31b7420946a78db6104a352c6e108251a8e36c841285d31a9c17446a18d4a0ba233bc6a305d119d635082e8836719d40d946738cee06ca310c6730365004631080108c4f189c00846238c46004230fc61f0021239e21b8065195123961d28d2a91c30c5466d45fd8b6a17f2228c3f508a102de16480b685b70b0c16d41f38b6e07ca27cc5b709f1136e1fb84da88db16e4236405588760152463c5ad128d230e050825902be02642108ce0917b08cc67048b98d9218c23b3c23303b512362b7861a89171234245473f8bae12ea385c70b0e7d1cf611981d88e6b036c23d46b9846609640da821719c2108428e833301311a5e21d8d528d2b02f402d4637814610ac31b4087809a01941f786310c8e1b5402d805d010a021c20180cf074607942484625806e08b427286248cdf174410e464380ca18c4323805b010a036c0a681a48c77028c215813f0c6f08dc03f440980c6102230cc0a3085635722fdc50f0a9512466a8805b06261a72129c2e90d461d4c3458252888b339c101440f99aa14c2182c03706091026015830486c31aec31b4305860a10fa1afc13519b90c163738a1500d5078628c825b043101de0238d5080db01b403b8c6082470ba42bc8cb10d4101de2b4818a80db062c2b4876900ee01b46c0815f0ac2111208bc20f060501b603b809d060a062c2b48769044e09cc63d8acf008e045c2068227013a2cd42078acf005601b4320870b0e6a14d426e863b0eba18c435c82730246102434b805d03ee0a140ff836106be309c16583250d6e07660f0801703b11026216813519ba006c69e430580ee062c2b48769085a175c0b284d1060a01542b08a41148a10240b08db280ab015413680968813026404a826d1b7d0c162168273031615a43b4807702ca361c1138305022f0534047815f166a2f0468a81170c7e198c34a430580ee10b40c585690ed205946c384d10bae089c2078409166a2b3c293802b00da190c35d86d1024604d424784bb18e2114c1ff41239482158430c4077831615a43b4812311722fe464283c7024e01dc1828d80888b29042168c991acd10a62cf85ee80ef062c2b4812311722fe46428127078e01dc182c14d159e011c06f802d031219bc39e863500b501de0c5856902462fe46428127078e05943b482270ac209cc21688c319be0c14135809b003601dc47388e501fe180c6c54077959e01dc2228bf900ea24141f4832101be235a182c18b0ad2048c5fc83c7190a0594093876919be158411388c3148a2904139842d04d6026c00d805500a610a407f8427092612442fd855b08da0c0c47a8603060a336447c88fb195a23da214c09b00a601545678077085211162fd84271ae910a603a8077148a29041818429060a35d421384930922156c66c846d0c06250449e8cad127d10a65fc807512860fa419080df11c105962ee8c848247062c2b48769085a23f4463814d1b1222f45208a4517f20f1c091842b023e331c5e08165027210a413588f482472fe41e382270a7209cc59a84450246190438586b906be0c9435b88c51176180c3b34cc7823e0f1c68648fd831615a43b4842d1b12231c0a6808f148229145fc83c71b5210ac56788fd198e2f02245c48b0b1523f60b281390852047c47a4429891e179c2f08d710a3210a247ac27311fa23d41f4827b063e23c230cc42d0c31326664c8d6c9b13062c2b485d7118e05345fc85271b1210ac5678cc71b5a2f02663c3c7198d36261138409166a))) (q (ReplayFast.packedGroup 6 0x8dc45548c3846e230a0a8c04902a20212707ce0f00b53b8e326870b0a953b8621a8eb69dbf085c01081029dbb036c26181a89db710cc021843f1db3380c02e4ed78e36380c03b4ed5849a332e665806e82bb04f41208078816702cc0ae80fe998f08ec6634ed3847a3b4609e80789ca308e467046759ca219d2767c43118f13b360f38ecb89aa13d2764c15311f93b1e218856308813b16196821a9bdf10c421f4d878ed617d264cc04d194a1b4c6c38cb69187027c12c8c9900fa004c00b88c3012d326612c8415083632646f74ec3878e0a32760c483021e03d26e1cdc30a613afe01883fa9d7b00dc1fd4ebb89aa144c6548d069d7306d4196821c9d6f011c2024eb5845232f26abc2291aad3ace06885f69d6300cc0358d230e35386609c8e189d4f08ec7534eaf88ce1cd2756c0430866384e709805a9d5708340ec4ea9840633d42de4ea7836a077a6d8cdb104893a9614d82189d470a5c10b4ea18dbe1d3a74fc4310ace10fa721c4cf1c853a760a780f29caf10dc72b4e9b886610f274cc03f1d2f08ec03e407f885604fc03f4e958b2616f2749c42b02860202740c0431c1e017207cc0af00663a0407c49df859e277a67cc2c5058633e2748c5e70c390e3e0a0838e9d1f00c4746ccb11d151a36346872a9d1700c402d4e89806e32f2743c433196d3a164d2804312b109a6132826906053a0e0a085eb097533e60a083df0bd60e32072ccf901c9362601b8d889d03198c31f8070980308bc1168c009cff122c2f38463097539f6231848a9cf7346c386407380e6029a73cc433087d39de694843e9ceb00ec1fd4e738b2a378a3afc6ab0ebd345e01b8d1707f539c62db85b50aa939be021805c9cdb109c20c8081002e0872735c0471c5137f6145818b1a6e37f2734c50f08621a8a733c5690881399629086a29a1f010c68786389cc708a42b285329cc3381472fc6e70d9234aa260c04d080912ee25d8419098134660848d18824b00dc0924e5d998a12b272dc143048201fa69fcd3f00e1396612c83db0565395e02684029cab17742554d1189063442383c7070955394e1fd8707094d394669184409c9f00ac02188f5010a354402d83a3019a09d40f284908e7f00dc65e8a150dce18f4669841907f6110c21f845309861cfc6ab4e4d8836106419681030042087233ac033025601aa22cc0470805055601883ed0906019c37386e50dd21b243538ca50c660fec2888513010a016c02e845908aa19b40aa81570626079433a4e4b9a520fea2bcc6830af139262c885ba9c8f03340be80e49c8b0e94195426f84de058c04c4e43885604fc25c4d4d87da3532720c519117938fe1d487449c7b170c1954cf999f216f271dc39b079538e61cc83ca9c6f0e1418e4e358b26385a199c0fb066538ce1cc8e31862216f4717ccfd079538b6269847a881b1034374843e9c5715a438d4e29886610fc7038cb69987028c03f46d58c7a28546698cc30daa0ff2713c035045a32f238cc26b01511ae638c86b89bff37fc38d4e25847e0202711c3bb0bf9388625c84c108fa175c70fc6a30e5a14ca668c03f19a1387639286f71c3713cc2bb84689c1b38340ed46d5808e18c436a805b00ba10141898db28903011c24048f98ada23e270cc48f097136be6d781a687c7014c1f14e178b7a33f41e44dcd805a373270ace151a46381270ac02b024b04940354e139c0610f2708c0e901ce0c0a707cd0f0c5d38360d680109c170f9c0d54e0987ce0ada703c64f0ddd3816262843c9c070d843774e01808e136e01584da9bff1b5c3744dfd8dda10fa6fdcd23197937e624186a69bef32943474df58d920fea6f9c031086e23f4689cd1307f937ae2d38dea8013002402e4cbb806232ea352c5d10e8919ee112850f0d4a37620e5c67b039537be04f8dee9be307dc1584def846e096403e80970836007410c4cbb9976139465846a59a5a1a926f6c6a90eb10ffe01e84e507fd32d6026843701091206240847f0062100c02d80cf07f60ff4201840508b2135465a4deb83aa0b626f4c24d0111379e21286ca997f10e465f4de5885604e403d4de3861616f26f0c6cd0da2195c1b08ddf9bbe031245cc03b008e22e26efc00700b518ae31582d09173373445c8d2b807634aa68cc02d00863734318862f0cbe329468c4ddd829e23f26edc237010137662728caf8a1e32ba136c26d04de0c0a6cfc2631b3d375e3188a151279375626684b689b7047426d4dd388d2101a6dfc4f90a15136e26d806a9b67079c22287129a1b120c0a78d0d01e936be0a680849b5b35dc3254d19829e34640424da99b16191a6d3c04d086e053c0858085194e01aa3b3c1b50ecd3696021805a9b1336240354d8b942a34d226dc63d0c663732111c223197906e60dc84da9a7310ec69c4d55887635526c4cd0b07f9361e202824709de1562249c4930662040a6c0c22303fe35e66bc80769a13101468488e69aeb35646e78d509a670fb46ba48f9814223e4130805502c60584699820b07c20ad26bccdcf1ab135d6095845b0e911a5636486330d2a0fea6b8cca711cd35b6269861c9acf187430d85cf0bf935761da85d30bf91a8639386a089d310e42744d5386360b6a69ec3b10e8934be50a806a9a57116c1fd4d15807e08fc03c4d11815e045407a4d0f994a0212686c6630c960212673c0a3046e) (q (ReplayFast.packedGroup 6 0x138475f86e50da6347c2b489dd13b62fdc5f486711db2116475b82270a66111c38985d919513aee26e8eba9f2b15ac2854f938bee1d0c3894d319a6210347c98e2b184134ee1108d3a9f2735bc69886e90c66103406f8f331841072600481c89a6335bc2b48dd11f2a3e4c74f8d3119153e6620d8d989f2b15a43358f9500da10fa7a7c42b0476037c02f81f7007e02040ec81071e9d3abe22c8eaf1e653e5e75d8ed89f1b011c7c64671808e19c27cacd6f1f2700c437386c907fa137437486331f23037c75d805e9f1f179c25b4d6f9ade2a727c0c0671f0135be6b7840d155935be6e88d6f1d3e2b5a7c5c2270bba3da628785329adf1b9c6b786c91a562b4a6b7c03b1add3b0e26e8d489adf1b9c36483fd09ba1bb469b85691ade089c7618ebb83ee352601f823b1a9135be3358ab89937089c2ee812719352bee05c861e94b338ac0238f8a86b70d6c58b4671885e00c437386e50dd21b2436986331d7e0ff475b845900ba16740f384471d750d6e1ad8f6906b6103452d8671081a2c4474f86e90c663bb458449819e4225fe39387548ce3103452d8569015610ec1358097161201047c6440d8ad210321adcb0106b629a459d8e9f0dd218cc06f8f3316610d6e055835b14b209ac33846ef8cda1c8c3894671806226044bf843b0a7215a41f6809715f6004c00e8e2b085e3b6437386e503ee07ec68f86c90da63afc1fe8eb708b2167426e84df0e26111c0ed87231d76088433685330b8a1a9c2b5878e86b709ac055843b0ad2025c6b7801d008235a46b18221047201b421f86e90c66373437786710dce1b2435a8325029a0d6c52f4f8d8e363e2e37486331b993ba621d85b50b6e09ac7744f879f0e15946444f899eee309a7c3cc271eee143c6444f858a1e15947bb4f83870207727c0c4831cd13dfe0a68db49efb143c7bb4f7b8d9e34b429b4f79875a0df41f44e1f89ca387a7bbc03d09ca08942074f7585860b1c0ee4f738ac6314a7b8c47908ee12da7b7c42f188936f667a85be86b70f1c1ad465b880a10042a38005009e39a42e4865a86b739d408f8dbd06b5153e113854e9edb08e46b44f6b9aba087a7b4c56915e61036660803d09ca0894669840d081d387e287840e9b73089c6dc4cdd8a1e159470f408b9b0a318200dc01b085604e466e808b00f53bd62158ef48cf70fb433d4e6d836a39b27b3c06709061104104ce690dc9045e10481169ecb04e424784be9cdb0cb411c82169c9b34b429a4d85847a0cb409b8e4d1cda36140404e7d899a39f27b1ce7d097217b42454e7d897a39f425d425d84ba02641d682b29733044408e812b17313d86095812917c93d7e050825d02c6024a7aec483151d36d66958db51a210f86218842f159508461f08211056d3d6e2178ac89a17342c6954f59806e3d5e6fd843e9eab34ac5f94f53886210bc5fb4f51886a11627a7c2cb000f037c6e6800701853d362418bc09e970b241628102863b169c18e4d3d843a34f410c4f49803200940eb4f478b4e0b627a2c5b70a153d0e36e86e49e8300dc694871a839700f40e54e35862238d2686c10f1a19251e03389469287019c4a1446b8b2a11aa78cc2851e313cfe2178e0481f3044407c4e338b1e38ca3aec5650eb9327e0318c9e9e6f00b479b4f0f8b2216f2600c22918011ae605086b88ce70afc33941b3857e06ca310c2bf0c41323e01d8c8e82db0aec0b64ef986163c3a6c7c09d1b1d3ae61cd8f0a82bb028c0ae44c1886e1302741c2391d71396e2688e829c6f10ac72d426f887609ba4a0c1151281103e20783fc8cd710ac335437986f23be20dcc51b037114562d18e36836f14540db4f3d9a5210fa79dc2db03b134a669483fc9d8b096c7624d039a0615523a4c3ed0e913ce61238ce08c4f10cc1f6806505820afc0218031087e189c3774f3785820aec79ac0df01853cce0238e8a9e6310bc75b4dd9844a3762685cd0b19193cbe28f86a29e5b009410c4f2b81fe107c04a46438086190a6efc3a303ca03342484d9d87ea3672030c04100c11c2604f86968cb31314018845b01be048438483610cb2377a6e1cdc30e353ca677788e69e4f10c42b1843e9be3091c6f84e1981be23526f1c6c70da2334c65283610dd232dc02e827b087d1bce2158e188397072c1fe455d88663812235c0cf1bc61bcc23545578aba10842ab4e4184b639025cac5c70bbd2b965728b949e4b16a418e4f2383d614fc6834f218b223c7e18a85bc9e3b0c5c74a4eff87423bfa78dc6ab19d53c661868f178b2a385a78ac58f0b793c4e0f282029e2333c41e54f0f8b2a0b42786c5a305b13c2e2e185f49e1310cc687cd0f12793c1e68d85f49e0b16f4781c5df0dc21d3a771c4391dc538c62c78e309e0317ac25e4dd78056010c6eb805c9dff172c2fa4efd8092012c33b4c99886e326277dc24705693be62d486988db3334c36c47898f12009a6c7c15f0262363c03d801b082a025277bc289061a0a2a335c1430cd53bd609c8080844700d41114ef3844235a207ac23903b102c605880cd01e93bbe1238d9a9bef13a41268dac8313044c0a783c701be06226d6cdf7051119ae01f8eee831319ac0c48dad11f93bc611e8080888313142204eef84860202776c0471b993bae2f0858a9db3011c76c871a9b17362c3734ee98a32157a771cee3196d3b9e19286ca9dcb) (ReplayFast.packedGroup 6 0x1c6c22985d7098601b463f84bb0ad635141be88c082c710fc37386c91d7a00dc50a806b0dd2058631980e882bf057c21340e9817a3cca073c5630862030e6c5843e816300fc38a40959dd61192049c26f1b1d01fe0af8d7d06bd00a603f80c3099602740b080290126004c01f826f012a2e8c5d5843b198213941128bc30d9e34b465740938052030c265809d00fe363c6af8bab177e145c0b140298186132c04e816100fe05cc0418267002600a401f8093012a10ec62580e70162103a073c09d099e04fc0d28af101d2039c5238a491b3d099e03380c30996027403f83ed1abe145c133840f090619c47698c6100da046c2ee822719ba30a466086cd198a3682338c3ed180e31346218cc11f2e1b1a207cc25190e3e1462442678a2e030c265816100fe05cc0418267007602c2133c09d0e2a31846af8c87189228f451d850f0aca089c11d8acd00fa00c420a840f0132025426e826700a6045c6a445178186132c04e8161087625120b0c0c30996027403f815f0ce22eac0b08013007e2e8c66086cf1a5a376469c8bc282c3057c04e8d5f177e05840b1cbc30a1e15947bb8ba30e2a1b0a0b0c15f137e27040b08163013a10ec02a8e1104d6146469c8ed309a6350c00e81ab043e145c19946718996266c01f807f0ce23e1c6254af18a1e15947c446718026030c33884ca9337030c265807f1efe357c64246c59dce2502213ce83065a04cc21381008d873184334c5650a1e34ac66a8db8899701fc59a441f8a1e152203fc0c3083e01fc36240918ac6387a03fc031013a02442658669007e09bc1f68c0b18a62eb466084e50ac6143c363840f1f02088403f8c4e8cd3363c265809107da19a4629899b175919a66af8c4e89970244265803f04de10341f68c2f174a10c42878e9f00ce1b9c37286a70d923e0423e8ebf1856114c72144cb812202747698d8f0ad2132c3348e9f087e31945e385dd0236371a334ce5f0997132c218809d1da6357c2068569006210fc37386c907fa13746158c630476352411385091181132e6af8c8a84df004c00a809d02be04c47954091813a19a4265867100a600746c7809d00aa09bc5058a071c221b0c2b084d315e2350c04881ab0c36358c09e8dca8d87357c627809d1ba23b4c6058c351982139411586c28997103429c84cb1ba23082265c0470ad200c4217871b0dce1b9437486c90da618cc75f84cb07f9129e241845b022a129a578c4d31b211b16061841f0d8a2ad24cdcf81132f1b1c69546c58d8a2b2238ac2431da11b1621785690d8a1c5401f8aad1efa2b5a38ac09d07da363c6af8ed315722b5c5478ad3044e019c2418f4e8d8b027421d826b0a3234e404c8013003a057c7698d631b961b1427f855e8d8717747bd4671813a34e2334c0131a7117de7a185fa883f107c58b459d8d860f2a20fc59d083e17da31ac0db1c5917de2b4843f0dce1b246958b36890f011c265441f94d2030c20f859d00822cc42b4843f0dd218cc74580db0dce1b2475f84530dca1b4c2678486899700c4265805c883f107c2068b0e883f107c2cec42f166114d631986d31d5d121e22c846708f5107e2b4843f0dce1b2475f8535167606d42438457083d121e4cc899d04ce098c7088b31087e1b9c3648ebf08a61b94369845908ce19c220fc50f006210fc37386c907fa137c75f859d08a61ba43198d1f0dca133c243809b082a107c21084b71a760862243c99713361b4c1f6815f15e2019c73484870cda1bd459884591e66033c2fb4535806210fc37386c907fa3afc37486330dca1b4c29c8b31008e3b64265c459080a3ccc0678f9286bf057c1af4391872208541c6418d8b4e0b6a091c5eb0c39030e09180c31a610036115803101be0b3c08f800d0399043608680df059e368a061c0c31895056e1fe8cd50a69030e5fc8acf0012132c613815b18c200fc1e3803101be047c33486310c6a194c3648d7707f60ff40c6845309ba130c3798bc1015e3a9c06146699b9a011c63d44cb8012309c335815b9bc23212006c00d018502c669586cd198a195c3638ca308b6045405784831b6a250406284a701620e7c0ad84cb0cd21c527cdcec307f93a9e1658ea69dcf14347734f978a1e10d435141cb8a1e10d4353400980623304272822503fe1b440e583610011378601880df1a56116c0908de09e9f177466e4d3182462cd266dc1170a150d6e277851904d6336a091c35b024634c47a78f518862314a7a7c1231a623d3c7a886e70d9233046054f559cee33027a7c12317be048c6988ab51ea23d3c32c8c4e9ea33dcc21f4f4f82462ad401886e70dd2194c364863307fa13747a74e5d9cbe10fa698c1231a622f7c6e88c0b188a35be272804701be3a3a222c0310dce1b241fe86e90c661b9436980471d6e3ccc02e80e38e26079c07184449a63048c55a49d39a56116c0908e5d0d99048e091840d1a622f524e8c6e70d923afc37284530dd218cc3698f51088f3ccc23380db0ce1048e6b78d31024638ac74f8dd117ed048e37386c902463d540188f96824700c437386c907fa137c27084dd1d7e1ba431986ed1a6e347c2b4866b00da3744223850f1f36274c4e88be3044e14cc6a485d903ee017c02e828d0512115c07080dd008a0e5c0914f9b80621b9c3648f9787fa13742b48f968ce3133423d444780621b9c36483fd09be)))) (q (q (ReplayFast.packedGroup 6 0x145c12d8aae8113091c1178aa304b60f745578563119e39e404486e702ee34ba3adc6250086095426d8bd081a7034c07545f7806e10cc2fb875b1979095612a8aa10ade134c52483e70c3618742e780a11ace35747118acd9ebe026400e8421043d2b1e16282c7043d2aee106856f056d29462b18a509543096412a4a95862a3aa2036c06d0e161bb47934a5183ee3b5a524cd55003a098477488f9058a358a51ec0a10d720f6c12c82ac94771b3432b80ca94730dbc10e46618cc234aa517c0431c1d28b62da855693cf04445a140f3829a03ca4b0c22d045e2d6a4aec0630413082479344bf836a338410b841b06de12fa36ac6d5183d069626781a4811310cc73c8e07011123de11982b08e9708cc10e46d5806e10dc36a47159ab2373c6d24491892235622a8c5b50c3512d62198f56892310e402186390c7a32943198085196e124402d448b8a1e158c29944078a1e158c298425584aa101c3128aac84ab0834203856f07ce122c25a8255044208bc15782471c82154427a8c608aa3134409144f5886600dc03183ed12c2257455d850f0ac610fc71486e70dda012c02686c90d4e1c2c1fd83fd089201b42fd84e109be13d427bc5c91951095e725843e84ab12d472084d10ade0f9c748820d1a9a345c26e84531e8a396c11982af03b2095c12a82c305b60bc447b44b589160834203856f07ce12d411082af048e39046998acd15aa158c714804d158d12d624584071c8212d46858acc896b00dc03183ed086632f46a68d170a2e349c7ab863915aa125c797448b94fa101e245856f07ce101c27b8625096a266c6998c24896b1894021803707da35646a68d170c7218f450a86d30c661b9c02d80db096a114c71684671cae307a25ace9b096a125c61544f7880e18945b244079c82101a25ac06308663cbc73c4407841a122c2b783e7096a101c110899b055e091c269861b0be213dc6998c8689ef010c01b850f087215447714407896a010c0dd856f04e600dc6ac8d4d1a2e18f426e84530c66016c203805c896b0834245856f07ce13dc11082af048e1c54269861b0be212d46998b8e8e2b34cc5c344f784e600dc27b8517197a09bc5c244f7841a15bc01b8cbd1a9a18e426e86d30a1613bc3a5448b891608bc268856f07ce13dc38a899b8086088401b85f7048e0abc0fb8edb00ba14a46584715824631822fbc043006e10cc714855191ea14a468944f7891608bc11684d10ade0f9c27b8e4102462d6a27bc48b045e08b401b84f716c22d9c5ad8f271cb61b9c2298df489ef122c117822109a215bc1f3820d055e091c30d861d0be217ac6308b77096b3c9c21885630bed122e01b8cbd0c7a18cc31c86d3194a13442b783e71d2218946a68d1709ba1c54021805b00ba036c0fb8f45133639047ca8d450c3613bc27b85e10aa213044f38d9d183e122c6b98433096a36ba4cdc63d0c6600dc021805b00ba114c312856f04e6101e0fb80db008618e43698e2d0a16119c277840700862854373863d0c6618e4652874108663c9c04288f514a228e46ef4741808618f43198639194a28b45178c7d0872021447a8491819a0e8c12784908e2b189401b8cbd04e61c5429c874116c22d7c137c03704dd1d0672087158c4a00dc65e8a150dce1c54106856f07ce1d044a2c233055d1d2e5c58ee116fd1d062b784d107ce186c30e85cf077217f238acb611e4e2d9a361c1f71df519c62318d048a8f16bc2d885468a6b158c2188e768a2f158c2188f568367091c667406183ee0b2c0ec402980c200a4625407789a6186a014c06118f600a411485171a9a137c27080371d6a18f4319807703f6345c65d863907da06cc75a863d0c66011c31c86d30c8234b4031850f1f2e398c77084490b8a16c429a82bf0e9506ce0148d17006e011c02d86d300c60fb429a845701ba06cc31086f90e4613cc6e945f583d206ca29acafb00b5145e0308ace8887123c082442d9cca12a220fc59f09d9099e680832a81d317d473d84c880db10c420f40618052018413380e90ac2158c55a862500da3034269842d045e14a461b8d8902be0f7c5d7861d023217ac628442d9ea2110c623406d8c4a00dc03183ed1ede01b4294852307fa1b1c36886710da61a8c1b08f3100ee3ccc22c81e70626033c225820319ca11a2036c037197a158c03640e9805201841338517085a14d411786251ea210fc37386e9142a1b24319893d1d7a03a46028c3302be04445d445359ea23d62216c6250a7214d4338816188123d0438d842d0dd2058475e46719de6301229acf6f1eb1145e0308ab4899737ec38d4443806e32f468b86390c7a114c29a442d8d8e1b4436983611e6201dc7998313038636ca207c4ef1e61099e030802904ce3dcc014806104ce00dc2078f51087e1b9c3748a150d9218cc0358ebd01d234d45ed440f80c60f8454a835f823a0c12133c62504ce3bcc5508bc91c023012133c539006e099c65e426f885e1b52133c0371ede2ad4036c6d5188901860148569006e3ad450a86e7088608a468b843f1aae127c38d845300c2175c261806d18fe06960a084ba80c300a42b480371d6a285437384430452345c21f8d57093e175c261871b1d3e114c03480ab034a10b420583e100da3d4c64084bb02762ef426d80610e8106962b480371d6a285437384430452345c21f8d57093e) (q (ReplayFast.packedGroup 6 0x39c32d8a65005a011c57e80df164a050426e8e8c828305041198141117208340ec853904b206d410b8d5d0ade1334309837b055d058618481609173039c32d8a6515fa2ccc45c8b248cb702240738abd1c022fac073ca2f01ce0504468803b129e252c1068f270dce1bb437286c90e160fec1fe845d08ae137426f865b09de078232dc6d30ac6143c21a83ef0cb523464f680e711a2274479348d1945e23440734a2f8112039e0738a61145e2be4073c0e71532050401585630a2e08bc2048be1022209647368b96828329240a08a6f17a22aa47008b0a94df022452d89ed15e505065378140824715bc0914a79808e1b9c37286e90d921b4c31983fd1e62017426e8a7789de07dc2854a6f8a6a2922468c43515fe34ac66986e911a210f2528c02b0a2d27b602389ec94932b045948e0117dd28f611684ca945f011c7008b2513db158c6e68e031bdd050663889ed011205024f6c9ed0112230c58549ed918635bc0448a648caf0c54101414191862bf2006ccc10d9a195c272800c8277123c09d814093d3168c16f499b846628f24b0c80d038a20624aec1c502d923de0198039160d14d629a8cc0812300f404848d1898a2c02464c111176504960928f3e8eb708d410c45ed820a0522253c0431b99031669586cd198a195c22d8db5015e129c0a68edd01891796217843c82830cb476f4021891e0504196838f020617942f68021016a35ac10e47438cde34f2151c43117210a66151829904311b5601b8cbd0c7a334c1fe86390da6329468b86d509691d0665286d30da91cf61068e088dab1244292417982f2060c5174695898610f2342ce790ac239bc6f888f48bef010c73784331cf232dc0fb8caa8af3329447a45258982395c65a88e703d6341c3a18eb289eb0b0c16381d6897f1464664412387ba048a228c45308a104966918124893b239c137c24704dd1246473853f0981111610582b087c3096c6b141618af2080a030c0df00c103de47e80f382fa3a6a030c05f00c2001a044c0f3159e058404480f70c4a03cc61340898c4a03cc044820d184d022604480f3045e3184110825904dd0d7e369863884df15bc1af41e18ade142a0b0c0f304aa2fe2079c08901e605843128e41155905860b0803703c10586110816104de35a4117822d0442018c5518aa70a3210bc7628a8302163624294830484df058401b83e11a6a18f450a8cd30dce0ff4294843e82c308b412a8a931c8205820f0c51715ad058654f85630862095401b86250a2e10fc549822f0dce2a5c50a82591cda01ac0888a8081e703cc31280370a2e09cc65e826f02c203dc6104161806e03cc65e82730a2e09bc3128255179e39045fb40f79a9a13741068037197a18f46dd8633023a001c165873c81e702241398221045e03dc0f0825901ce05846b488bd036a317c21082171cda0c945de8d35023a136c05786390082328c079809a83c30834117822104b2078412a82731ad22fa45fb8e6d04de2e74088893c83c3095401b83ed12ba3c9c23e86e7142a1b2449e83fd07f6041c26e8453093a07642488be3097e2fca07bc08904b208bc312808904e613d40738161184603dc60841618c4a10bc023844504de058421e893d0a52060c74740f78442189428c81e11d8a086c00e8ba1064a325c085814d1b1224f42948639142a328c37380f7081610fa27ac22f0442189412a8273179e2f2c248826f17ae24f428c8ec502222e4a248c047006e158c79384090dce1a54374435f87ba0aba0f1c1e30c3d022627a835f04aa01a405280890c4a2aa4106852486bf13d40348255014a02241af875b092200dc0218d590c7a18cc02e81f70a4b15bc47b4491806e3564312827313d227b424886d489eb02240348255014a00dc27a86250a4a17dc6a68cbd096a137431c85610da62ab4106850b09de130456445f78c4a09541398037044217dc10682b1055a158473c86e70d920ff426e84e10a5a07641bd88c9116a079467b88d08bef08bc1108a93154617dc55785191d8a2a9c6d38a828bef158c6c58e788a4b29f427ac273006e018c1f6862509ea10cc02185f70a4a353438a8d591a2e12d46938d21062618e46b0851f03ca080c65286e30d0a021424b871102fa1322292c4f508661894044806904aa029401b82210e82083415885610ada39e431386e70dda1b9437481750d921c2c652863307fa393c292854713b91d0611782210866189412a80370ade266c15883dd03ee2f2c6eb8e8102ea05e474d417588661b9c37286e9142a3294319893d11fa05d46d244f5811201a412a80a504e600dc27a8517197a09bc5c144f5844213d411089610ade0f7415944f5841a15bc158408980d209540528247011213d453c8ac5153610dc0268da9196d13d61238273006e0d7c31284f50e2a356431c8ca511ce096c3a044f58eb60d7e12a8b511c022dfa044c24700d209540528037149218941af856f09ea022428b8cbd0c7232944738e4115950d7e53b835f0ac6096c53f435f885e0954537806306bd2926123806904aa029413980370bee292428b8cbd04de096c5c24a498ade189412385f704aa08841178a4915760f745b98e0116992926110896116be096c1ee8b6714a20ada3adc75b044208bc55d83dd18c113d601b82550ade18940448247044208bc55d83dd04b613d2044ca930112) (ReplayFast.packedGroup 6 0x1540048cc1186a1b1c3688cd30146027c65283610dd22f9c0798b748d2f131401680df11c512d612e8b2100aa12d45ba809f0052316225acc59157231842b1843104ba2c840188535087e3b6c60986e703ee1b247cd43e3887e380c6d2425d84ba08a41f1425d98c209742b483e3986a022462c425d98c22ae40158cbd142a1b9c48140559572015462c825d16ea318420d841507c62c842158c63096a15842b18c6518ba32644cb44b598c210cc72e444587c62c846308043001215a46098e29048e36621f1c03118c2022461a82290ad212d212ec3e311963162029c69700a609842b6825d08890f8e59083e318b11b0e37384991d8d0f8e044802880ab23c461a8ab918c224ec2b0856318ca3164630803101122c846688c1319821b1c3688cd3194a0d84374805507c6230c5ba43e38866010c65b86c31cdd01566308a19142e0f9c5f3805516ea10cc079c043010a03cc6d240558d2e01541f1493b91e230d462c8c6101122c846688c131982334c37489038e363172478cab918c209cc62c8031005200242b48b75182610cc0218edb1c52091c13a824d1eae31946cd8b20859307fc16448e3885e384a0ecc23b03b2162a46fc50f1cc523762298e20918310e46f4472f8e5e192a062c03b0189195611c8654917f23044628527117d236e0958cca91b33e0c0ed43b7876e09c246bc39b1c69235611682291805234e5898225160d23366d68cb69197230c01448bb8052029a220c567194a1b9422048b58a1e15946dc48b3864a2502458c4c50ad2110437387051a3e326a457c8f100ea22d2453c14f19691bbe2d884d50ddd1da658f811515cd1c0e2e58326889f10bc70a40d5889e035405b46eb807e389232dc237198518fe2668f008b0f37fc798455d848e115e16382c50466085a207c0471e663a3c31784dd0da6103c7ca44138dda37ba1f0ce9f1c0e13a209ac13500c1023616282c3048202321e3c50d158d02361ed83888017002c0468229078e1da437343c7801638ac51941619c52000425a408d811a26620a3c03114f1042e262803b1cc2116c2058e5281d720fc19b8852818710bc730408d811a08f4061408d811a030e00582730186059a046c00b011a03ac085827305ea0bac1f482f7042608840b0814703fe271c4f183c7005215a44d28e85119e38a42b5824d13e5051e16282c3115e22c419b814682c3284420689e0821709cc17a82eb07d20bdc10985870afe0b0c4ab895912be0f1c08584ed119903ae005808d04e602a40b08075005203aa0bac34b122d05860058273018602a2075c2f905d603ac17b8273042627344f1896503fe05d406f8a2311aa058408489ba81870bac17b800b04e6023410982f9005227344f18965044a07fc07580df11bd023601f84131a82030c11d808c8187002c13982f505d60f841f48457139a28441e382270185115e0058273005210b611d816688270b146f343e1807e0b1c161824303be0b4e28381d6811b002c13982c7058a0232164c5691db105d60908e1882cf0bdc17a82c7058a085c10e851904e1023610b808d0151051e16282c3121a23b403a88b2821722cc0e288ca8017281c16989d7001626ba07ec23f007e196a005c0fd029e002c0858f0912e903f60058a3302ea01341f789c50866019416282c901fa041c03786390c7e28546528cc50dce02140a68147020a059c5254175801608840ba808912c905d60348433005602940ba8457087a05e449e416788fa13142168440828f0b14164844280170f84219800b028e01340218968828f329416382c50592021465b814d048e360c082400b801626640b3841307c2329421982c7058a254c0218cb7048e051c1208216882703f44e189530cb226ea1f0c1670c5e1b942ae84a712dd059e4cc800b02c22712005c167029e10cc0328109015e229c26284831a1a3b04005866319461bac209870307c21102453cd1912dd12a6382843300ca1314087848308821a9c1f0c5210951059e17a82f901da059c4cc842b07c2053c45d8cd105d60be416180eb114e037c4af8959046e234a45dc109029e0bac16382f9058a03ac45d823f007e3a8c27a48bb858a0b0c45d807511ba234c4ac80df11b6235c19f88d891bb0b1c162895f19be085c06f8a1b053a158c46e48d3859e08ac48148bb8586238c46980df12be0b3c4ac43e1858e0b141618e37028609041c4829b042d05be16382c507c103f617a82f9058a0b240b780fc8d0b161c2bf82c303760b3c11584e509da24ea22bc02b086618e431e8a15194a18cc373868485a7275c1698a3312ea38044cc42d39186281a0b0c13900c104ee2cd8b94818708ec45d4061891e3d2a02fc07502950016002800b1cd101162d3858a800f039c0038ac10112298a003c9d10ac610c4073800701862c8a003c5630862143c13983ed0062022429a843f131e2c2437386e901be1964364863300b62cbc75f83fd000a117422b84dd09be1a9c003811f02122c7409d8aea800f158c218843f0dd218cc37386531a3e001c03085c50442122a003cdcd008a037c02f80071e6e058209dc259046a04ea0ecc2d309d607624e8c0e7165a0224633494f891634b4376871a92973e0437244898d52122245cc50f1171145e116851691a31bfc27348b98ac6370a0f0c1f703c1196e10684f482831d3c2dd40e79186))) (q (ReplayFast.packedGroup 6 0x2c09f8987006601c450a86e71bdd01062b585610b0a15fc1618a41001605cc15e80f5066a01040dd8073048a04fc2f78afd01322c1c2ee86070c22064c1678921123603a4480409995fa2c244974073858a0b0c4858909066e0d0c584890c80830cd4083800b0b0a15fc17b82f5008227cc514802904e201cc4cf813f007e17bc527874109e901ce1e382228083041c00582f705ea10c42878223013208e44c581b30052233413888ad0082241c3f680731a8108e619a85850afe04fc2f78afd050e1a4468f8db90a6227bc26e8af081330cd42c2857f05d60b1c1628247049a2b1c10b8421036604fc11d80750bde27bc4d2809915fa17744a9892e844701bc3208d2d1a6e14cc57d828c836725ec014898a81eb041c00582c7058a06cc1688247074204f411180f50a1a085c11c89848a1b041c0378a150dce3a7a07ac2c3133e27cc39c84dd01e9088e00582d1074233e40d98a53049a26bc21881bb001604cc09e857f0b1200a4511898b11ee26ec232848300c6088c33a8d470c72127c3fb8e688743286c12689a700522842168c10705ee0bd41688a1b142200a413889a7120e3b54456807513110b461d0800b02e60bdc17a82c5058633e409e813307be0b4413880290a1a08e45118a2913761fa43f3838b090610c42eb8cdc8a1b27bc46d898485a30b141618913120e24444878307070e0f2c48a86c10b361a6c16843a18742333c00582f705ea0bac17c8a1b131210c409f8131142626e424180670cf628421d0cccf0366041c0058cf9027a04cc1ef8993133e25f421880670906002c0b982890d221a3c68f86a7128614cc3f98e33100506ce00582c7058a14342878a1b027a195410f899f036627ca15ec56b0ac20b1c1628175057a14342878a1b0caa087c10e89f3048e08f4667899e82eb0b14161817511da2c241d08343068e23a21d0c2c50586245c1ab88ea857b0b1416186bd057a248c48b88eb0c0e1834308892b124e24a449285c30b2a39cc2518f02857b1af42b0875f0d661d94381839d073e0e8414386911a3e197c29982bd125a181c49b42bd8b8e39cc3a786e1057a344409d47658c1a24c2381c6bd0ebe1acc3818ceb125d1c0e303870319d624e2359c6af0d661d443b28e73125a183449688ef126a184409d84a312651d7e161891911d2181c30686111242247448f891b0b960e842c784a3064e1d7c2ef46bd801605cc16282c30d7a245c1ca891d06220f2c4acc6c10ea216fa35ec00b02e60c1c4ac839507961b0435e87510d56346c7398b0d0bfe2c82586cceb126925661de800b02e615ac17b82f505d60be416282c311d62564494838d161a2cb45094b0d877a0b14005817312b213442c282f516192cb6162800b0946134c4924959860e17fc495892712b238ea590ceff126d2c7671d8d1d1dfd05d616282c3163a0cec0ba4b1d858a0b0c474833711d52c362fe86169617128c2ef4931925a17fc2ca89d112612c2616282c30c0e183449c8929123e24d44e68e72960f0b1416189190686248a0e4c35703912bf616282c31b2a2bee16282c3067a0d3448b4af1807e3dd2577cca51d0d2bae2068ae79d0a38a44d2496f8062010c2198529087e38a41f18edb0dca07941898ca512de021433e8acb8746033434f4ac580863a3a55cc3f709d92aa61fa8417097a1192553c93b062a33fa551c5930b7528ee01d8c8f08b628ea54bcb99152e2bbc0848afe95432ba408a8b26953f2c9c2728b0c952f04846794a938eaa1d3c37f86f109ce15dc22f43e388660f8a541c7910efa09ec3bc40e98b860e9c0744a818e22132253cc7510b7929be1d38f0a94cb0d1c5ca4a639b6e1322525c7c10f8a1f4c3e7859313a129263e48026945f15047224205862a07941024a1984ea270a50bc3151d29275e3a68d1b1e1527564e68e4893a316ec4e6cd011dfd271e0968c6089b3136427c49c58f7607943db48c9882e108c25c47699b8a1da409588c88ed337143b449c383ca2a52221c2331b2d05160a584430289129625284a310d9266632b858f19ea16ea4cbc5d11c7d263e4c78c410ac630ea4c7c5690aca31ca4bac5591ab91c56016871491ff089c1148b1a91c71774096845b11fd0ede0f6808f076d14ee29d8eb6888b013421b84448953005c66f400f8866053c6868085001e191c65286e5095122be0e789688d2715041d285bd1a0217ca33cc1ed04e1031608a80c4839300bc34886930cf218cc0e445818afa160427647498a7207ca17dc2fb05da084a3a0c5dd115d05560218433087e05547144305808e238a035c43300c600ec03587491b120c143a0863892df079413a8ce892d30c6c78643cd8b620c340f38cd685c30f4417083cc92bf068c1f4495999fa39ca488c397072a24424abc02f197104ee1a1813a92a7064c7bc475d88721d72046c13d01191c0e1d087028e9706d43a545f589ae17d200dc013003524ee18a8f149207002c4ea4087886e021a311c0670c4523c62fc8554888310bc2208760896b32943698524888b156c2aa824709de3422207c3ef1f2d097601b84ca81e719940ac405580aa318412e8b2118b2103c5ba843301e5103e04f802881e72ae462c84b518ca03cc61a8519088903ce12e8b2100aa028c5f38c5918c22ae40798c13041a12d46328c5d01be103a079cab918b200c4630825d1642) (q (ReplayFast.packedGroup 6 0x1ac602380311a561b1c3688ca50da60d844738cb50982017402d83a3019a079c07082528d4b2bb408a8b328d371d847038e9e8cdb26544e989828cab19b408f86548d1f1c1c64740738aca08a4039824d000233321d6c58f0b862c2a0c9c3ad03260fa2342ccfd0b1119d61d5829b0ce919ee142820305ca0f3a33ac1a11b2500162b28005091519b67b08655025a2bfa333c5d10bdd0b9e2c78e310b7a0b9c67d46558caa04740908b1e8cab3d8457b4651819a0e6434f43c786263c3a14ac295078d191614283c88c873c6c3a6410f94ca043c1e545f7862216fa1d9c4b319b103ee07d83b302dd177e1c188ae88af39cc3ab8629030e0c2c15d8399019a115c723419b8336364a2e4c31f053e0fa22cac1c702d916261cb83c88b0b0c641bb83e88ae70c441e78cfd1e1d157613a8f12865308f405342238b8e088a077c0ef0651146e3cc87bf017e1f12268c0c1017a1e82230c7b70f7e07143e4441382222be40848ae8871f16c40f58aca865f1d4473942238946088a17bc03d04ad07ee2d783a702fa033472386a903f62f7a12ec6451cdd04a61ef8d6c822304740888b9b02522a2c54382f7150a15a4114825d15110bde12a8a8681af035c23641a59d6a348c73341298252069408e81111736279c17b8029176904a611a81a5023a04445cd80330252318417b8bab1cb6010c75a8639194a32fc5e1863d19a627044df845308c611845da83ff174606dc26842f784aa2ed212cceb5194e32fa0d2c1a5046b04440958bc4834b04a402a811d02222e6c26781a500d20444019811d173608d4053810704b208a44db89b3174e2cfc21986430d9225bc1fe425980d208d40538cbd142a1b9c20989a1167e2d044d18e9f1a2e15a42068b4908a61cfc59e81b71ec508d60148bb6834b04740888b9b006609cc06482350bd60f6c6b685610ada02241ed838f137a2ee476781a508c611846f785170dca2e7c652832f0b16146c670824704b223d45a0423b847606d417b8d488a3b0c6418f81dc8a1b0db410e44d18742162a25dc42507ee0fd420e84eb09f623c42c544998856020222fc1e504f6195a1cfc1eb0a8a341a0b3c6f10dc2059c22f4329873e0ca40ac86670d61115e2d684570d3e1d342df445783f625641e7442199a61ba436883610d8e32942fb44138866190a1f9c229195e1cb439b8ca51ac232fc0008eb4857b08940ff82bc87e3010c21980311bc50f1e18f81ed04250e8628e832f0ca90e262d182da85ef354c0ef42d1806232c473742c78932237a15ec5651bed0ae676d8e29087e0f8c0fc82010dca329404283a3019a094a029c43b00a50a1e1068d48847308b46ac4223862e163c7824217862205de0bb8e3883670c440c28e2f1d2905d60cf805e82d303ec047816882df0dd435241678ae6177a099c5dd091503e604f8cd08193001c512408d8a1e10e437140079482281c0058255000e04cc0058a0701fa02340b7823713e61a1450d4007940e059c00388c302ce281c0058255008203e44c280910442396406440f9940e03e40b3c563140e002c12a816712f6253402185351c5215744c241678ac6281c16382c501fa08dc10b82470a6a2b9a0b0c4750c39056e1f38904826705bc4cf40f984b2115a07ac04315dd01062b780f90082088407a89f681f303e42b78041044208940b3802913c503e602082290a1215bc0208221058e0b0c0eb803f131603d6014816681930324116822f13c103264c2822b1311026604c848a800f027c0508007120502666968412808315bc0204073849a10e446640418a120102038c02d1db50016218850f0e5a1b742a387370cba3294126875d197e0a2c77b839b000a3bf42e48d8680c310c42878547194a09343ae8cbf05163bdc2e1839b1dfa361a020c56b00e20184020856100e602644bc8951049a05844a6842d15d6259204cc1ff013227cc4d8843314523d64216899e813307fc5288f270dce1b9468f8ca5080e13a426e897b15e22692039c029144901c603080410ad6291c4b581ff13d62874014896b135a13a43238a151ab210b44c840618ac215ac02089fd01320cd450685850afe16240398061140217bc4fb846511c50186287800b08620b0c03084d1136a019c057811300e210ac4ad802d01ea122c3988dbb01f2277c3de88dd019103e657889f709ba056a07ac95b005a10ac03089b5022602bc28782c30bae12ec25e845308fa03d439686510a62032426e8af113bd03d60898067194639a449f83430f7901c603089b50226261c0198d3f00e2175c31e84bb19a6114c4fb8ebf12b501ce2b0856b008227f404c8a0d01ea01cc50040f5866a002c2c2857f058612542ee85ef09161cb439b8d61191a261c09889b51f02210c410823b13bd026650689fd0a1e002c0b989490572015467c83df14020264083813d0266261c4da8483191a1ce401980f90c7234fc7c085970b8e0fcc1f8866d0d7e1d3c1708f2110c9026650689fd058a0b0c0ba40418ad6158416282c3008228344fe800b0132015467c83df140203d40bac38d0712175c24587371ac208f4646898681eb0154287800b02e6252415c8107027a04cc4c389b50906323439c803301f218e469f8f810b2e171c1f983f10fe619b435f82e0813315ac0208a0d0ac216142bf833502ea01cc50085ef0bba0262039c10713fa) (ReplayFast.packedGroup 6 0x6143be8775042a0db43bd81c10efd0e7e20b80190ba60dac199807b048904ee0dd879501a6158414786110c0a1e0c3cb839b07921b741a8833d0f421dec3c0878b123a22bc10a877d073e161a069c1d107ee0fd4069813b0ef21e543c88783061a18543c985bf0eb233c4322878119de169c498438f83aa1e820cdc92f0fa104ee069813b06ee246c3ca413b81a60e3c18c813b05ae0b6c0cd81bb0b1a1df44e18792871f034c18c828f07560fa409d80d303a20fdc3bc879509a6184c3c989170aa6266428581bb1e8d0d0e293892f068e213a0cdc1d10ef104ee0e887790f2a034c0e8834506321e44140877b06ee37ac48c40d381a61e542cd81d1068a108c01187790f221e4c3bf8f1f05021d3c3bd86e103361cfc1ef837d06ca1dd40818781152e125409d419b81a6066c3c8856918c1066e06981d10ef21e44140877b15061dfc3ca8343042a1e02069c1d1051e24c44a481bb0ef21e543c9877f03820e3c3b980d3066a1d9436e834303360ea43c040d3926225240dd879303a21de43bf81c1071e1dcc02a81d10ef21e543c9893b0e9a338c23c861d07b20f7c069438f83a21de43ca893b0e9a346c1ea8aa70eb233c43bd831509f60e3c02a890501be0f443c1438f8f1a1dfc15d8795066a1d941a187810b020ccc10a8777071e1df24a4c1d10ef21e543c9877f1ce61d3468d83d51331250e0f38656927f00a458949398ac62c623b2c7950efe0d5c3ba434d913a20fc1a688628d7b1d9435e4937900e149c40049358ef21dfc0e2878a926324643ca43458ef21e44142878283a314243ca834503a224c2499c9330a4e22340b6883c926720fc0b6889a92631e54284891a83a3074448c434592620a541a2493192621e5448a892092630d142848795042a246e48d8790925f009400c801f0046292429387cc808b0fdc1fa82c300892376408834d10191d9646e8764924324843c1492d8b6a1852472c029131d1c962e5826784ce39ca1a2c509083a10941a2855b03de1e543cb877d0f221e34472876b0e4a1d44791878b0f2639cc3bf81d30f43169c55c43458a120d141d7892d0f290d1628487950efa1e443c983450f22109420e855909fa1e821a2c58f07ee17f46ae857d0f0207bc3c685bb0e9a1c843558f230f160d143bd81d109d907be1fb81ee925b1e0c3be879104fa0e5c212841d0f2624b42ac84fd123124b6188858f1aba1e0419e8e1692570fdc1fa85b90b1611bc2d5459b8b36163c420492986ce1dd2493c5451c8924960128019003e008c3c18789030e1dca491c5c7072a0cf419349218f261e0418885bd072a0cf4321491f91423c3c447491d89ca30ea46dc311079e1b043a885bd0b1e164444748af89ca30e214fc3f501ad0a66148882311b62072148c8af0a5614a4447428f852209cc1fb879505321e4410687930b1e16ec3ac8cf1123214ac276877b0b4e0a7c147877f0f061df4183834d0b1124663d0879085331094012829887ab0fdc17281e503ce245c3be878d0f2e07cc29c8e3c85231e543bc856f0f221e4c49d874d1a360f5448c86150f2e23943be8291123714ac3bd49198ef215bc3c8879312761d6467883f707ea18243c182b50c8a154c3c0850b19de11e423a85a70ee61e1405f877e87ab1e542b7879107aa13ec3d0c5270f150f563ca856f0c3a184c3c9858f04e61de448b8a950f4210740dd83d5084a142c2ac85810bf91e860dd856f0ef20fdc14885530ef6142c0e087a109d9245e1fb81e503ce1df42a9878c81a711dc23987850f0e3acc0698776922b0fdc2c685970b1e13b444649138a7e2262488c53d105d243e783874c91bb0d3419e88368c8b0c341ca833d0c8913661ca833d079106460dd88dc82d306440b44481806e0ff21a2c34519d907c60f884d8876f0a5c1db440b800e27da09ac40b0901021e01580868243158c7b34021826a0082085c121021524360168f348a2f00d428b410d805e04320e5c3ef0395242e01480a8921310940128907854a0862482c77f0ef60df405d8774838f21943fe87ef038e1faa480c0c110e523de0f5877c8ca30c3c328838f03ca1e34280877891e30fd42d4846489a3134441d80bb0f4d23be10f823d1b9508d6083841700323bc411a48eb84f2270a474c1c51071238e29681c510220e0441c48df870e00941ba48dd87ee07040e18845111e169c27647bd804a00642cf87bc91b7149c40c48d5884a3cb2456c417003222b2209c235099e104a469c8d511a523363b48774915f222c296889c846b08d4550436386c60872456c081033a01f2432c9610382070c41e484398622adc0ff8c0e904333bc10e436986d20dfc10e480390020c7c4314097803e107404b819701351fde2da85cf1b391fce24f87c68bdb20040e2883e831f108c011818f0bd91fa665286d3092107be0f784f88fcf1e3429e87968f7b168c0ee437586ea0872359c28304fe141c400434190921f0c3598341115e20e23d0c5a70efd1d9641c834310911d7e3af8339067a208a3afc811068a21a219fc74110220cfc41c474186720cdc406473f882e006403e837d00f51ce64c087128e0719bc6ce46f185022042371c77f066e1e0236ec7830f2a0d343bf448780620fc41fd83fd086638ac37286e90da618cc24346bf959619f410146bd90d2211419b88568d671f0c424834710d1))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc2d183f707ea0b0c2c585d1031e1704082874d1a361e5c517832b0e921df2082c5f7040d01ee09d878300f6034c18c84b30f0a0fdc1fa85e70bc204143bf830706ea0cdc3c082c501f6162c3bb85b90f0e32b43c9437581a601ec2f58054863301ec06987750bd6041418c41ab8692203a082c0d300f617842f385eb07ee0fd4161858b05e60e2203dc0d30032105c082807d00f60e1c09d878303561e4c2ff85ad06ea1dfc1d682bb1ce6174407d82150e9a0ecc3bb877d19c61e1475986510f0e11cc3b94375820a06ac0698417003201ec03e85ff0f2e04ec3c183870f26168c28a82e50bde1dcc3c285c107ba3c720d5c0250046006400f87890276034c0d5877f05860c3e2d187f70c3506ae09d87830356034c00c841700fa01ec1c381a904f90416187810486b30e3c3c5430f804a008c00c801f0f1204ec13980d303561dfc16185a30fee12320d5c13b0f061e4c18880d31ce61d646788c950e021ddc3c080fb0eea06141a582e083530cdc02a4105827604143c141498cce0872082c1ab01a605241c3805503560524082839f02e606a413e80d3070e1e042e880fb08521ddc3c583990ae61e4a13ec7810f22085413e877c8367085442941a9866e06cc08280d3035605241c385ef0b9e1e4406981ab02920e1c12281bb066e0e7c0b987970efe3bfc28a85df0ed61dbc3b987790d0233c4187867a829304ec082855101a60fdc1fa82830816178c0a485a30cce0f420a4c105073e05cc0d5828307ea04ec2a880d307ee102c2f180550e82186c3fb859f02920d6440c81a9073215ca1acc349107e074e294883c8353203c07d87d4829321041a4881e820b0e7c0d580d30bfe081c08281490276034c1d680fb03520d6423987930eee1e141ba8786829304ec06983850a2a25a40d481d301f605220c7c39b072a21620a4c7930f2e1e044ea878a820b0f64069839f035604ec2128025020a14540d480fb043904161ec80d307ee009400c81d7020a107c0e3410583560e7c10383d908ca009400c81d701a604ec0c781490afa041419981a908e6124c60083d500a9124e40f88130faa20541bac3111959063e012842506e905260d5846501a6199c082c1ab02920e7c2118023031e041414f847a88cb0d6406943d98a0a034c0d58387048a081c2ff83d90f7a17bc2e082e50f260c442328f0f07ba1e5a232c8910ffa21bc50b83dd8736243a1ecc0d30bbe14040d58387048a06ec10385ff073e04ec1ec85d10666199c10a8cd9035216343c98473062216f43a68d1b0f0e1e5c188839b07ba17cc438854510550f7665685f30fc215143eb43d982e60f7418883d9107a213c44883371c7632cc77c43dd9082228c42a8307066e2c721ecc31102e63c3c3a687591a3633c41ec883706b2063c42580bf0f450f661ca83cb066e3bfc42343d5844e2c12141c77b05061e421e8c0550ef60ce43c0439f8356034c0a5842511bd0da61c383748367034c2d1877e835704ec06981b303560da42d085e90b46195428d4369827606cc49281ab1206034c3ba89d905ff0fdc1fa85e307a2162a103c13b0f0506ce17f84230eea06cc020840b1e961e442b481110d4906ce01280230032007c3c4836902761e0c3ba833501a61fdc3cb8793073606cc103878486d317a406942ff8276108c01188cd1e96124c3c1877505fe0c663bf834b00a90bfe01280230032007c3c480d307ee0fd479285a30f0a162c2508a4c83a31da43e2413b81a60dec01280230032007c06981d10f0a168409d8207095e1e2424a877f02e6298c18c420787ea119209dc0d303a21e142d0839f0eea081c20b801900f61094012836907ee0fd41e882ff0b160bac09d42ff85e60bfc1f44207882e00641cf807b03a2034c21283f707ea1074139860d0c060f9c1ee80c90f0a1dd43c885a107a2162c2db8e71040d0f4621180230ba217840818ae4875b1e5c3bf8781139a0c621d4c5a10fed0e7e06981d10f0a0d662d082e4863339cc3c942e587ea12cc232428f9082071444641d183a2034c1fb83f50c1a180c3c887970f260c542c9869313a21df43c082c50ba208543bd828f0b16167c294878a851f1e44212841d1ce20fdc0f982078fce29520e8c0d30ef2074430181ef040e1e443f387930b2616ec3a687211a360a3c283878a851f07bc3c680d30c061e5c68382e50be5081e30680d283a3034c3068779084a10740e885030aa9074630180d28327064c489889e832715042a2889282770bd41f440d383a21de409d80d30f2a081c3be81930f0609fc3bd82150f26163c49041938f261e542c781d10ef20c542de874d1a36034c14780250032007c01186070c221e5c3c48a6f0eee3bfc3c082150ef60e7c1ac833506aa1dd40c983190efd0e7e2e1858f062a16f43a786e105fa32741d6877f0f0a0de43ba420784f21e0c30387970f260e9418a858f13ae16f20e0c21512461fc209dc79503a21de406980250032007c0118793062a16fc3a687550e9e1d643908d1b0d061b8467883d5040e266409d87890382181c3cb8a6f0eee0e7c77f8780873f1e5406986070f2e0e7c02a83ad12510e7e0dd81d1066a0e7c49a87650b020cca1cfc31905ad070601280230032007c3c481bb03a21de43c983150f2a0a3c3c18617192a1ddc26c878103821b741a8839f0ef5070602a82e10b12) (q (ReplayFast.packedGroup 6 0x15ac35d825700620ca455a415585ba108c0e8807b02de028c04e8417003202042eb802301fe0bfc2b084ff118e0cfc5028bad156a313c0aa8b6e867f105c00c8081044201ec04e8329067e31fc5c6894f090d0cfe1978bbb170628c40aa432f806210bc38d82570dd2114c3198e2d01b63cca194c417081a35ec55642ff81f6107411085d7084a0fac17f832915a62b245478f5b14fa3d740338cdd088a2b5a194c0fb083a08842eb8425065231fc5c68569088a253c645432986522e0c5188a350ad205545dd4329828e38aa17fc425083a28145048bad156a31146278b6f02aa11147b942f39b9201ea16ec07b02de028c625816f082e2b3c004874683a301ec0b780a3013a05240e888c885b337f455a8c451cd62dba0e8c4530bc2074401d8a4514160fec66986e912ee0fc471589aa83a3114c1fb8671000e00ec1fd8cd3148228cc3748e2a82df05bc0bac07b0ade22ea0b7c14901f605bc1f3861a8293134c16c817502920e0c2d182df082e35ec211802305b205d40a483830b4611d416d82f303de174408185e10bbe182c16f82c30376183c03d82ff015607443e787b708160a4c2c989c515290b660ba814900f6067c03a82d905e60d240f742d980f605d40a480750706067c2ef85a300320b646f587670155052607d817502920ca43058023003211d41bd84170102168c21182dd05b60bcc18d81ef0ba2178408181d10ed21f4c3dc840b0f9e1f0419c88d685bb05d4011814900320b7420b80810586130c2eb842307ee0fd41b785eb0bc6040c19784dd09a62a5c6c4866c865f01ec012801903b6134c10680aa85bb168c16183f707ea0b7c16e82f30bc50ca60ba814908f211d41bd87a50f8602f442d414982ea168c2588385084a00940a442f990ce09fc402417580f60be419484b1070e05d2194c60f0c160be403d819f084a0094194831912150ca61fb8f49083e01ec1fb850b121607ce157825b03e50be623c84750357134428d416f917601ea07dc329003203ec2da85cf03de009417c850703be01ec20b832f0052015445d80a905f6020409888ad02de06aa197c07b084a009418c41ab867e21240d58836865303ec2da83f707ea0ca413980070bc50ca603d8417003200a445d80a9027a020217cc0fb0b6a173c0f78f49035217fc21283f7004a0cbc28541a987ee107a07dc5ff01f505c641c87ef04f2209a083c07b00320e1c03a8db081f716d42e781ef0bae01ec2128025003e1074301832902e2041c1d98075117609cc1508293000e36740ea85e70f7a142c277821f01f6026c0528089033206a436386cd0da6331417c845b095a20ec3d3887510b61f7422b87f885f32cbc2608ae0835300ec1fe8d2b153d05c619486030c0216d42e781ef02e216342d0859f0bce01ec0d482f51216027c13982a10526195423087b70f76270c3e742f580f612cc0544217842e1efc19d8836842f0d2c19b87c08353008c03d842301ae11cc0ca80ff1b960bd40d4845f108106a6551874d0eb2338c67882f903521efc41c87d90676085a0d4c1a908c90be63ed8eb310990bd641d884b0352216a06bc3f508f6035c0d341718c0618042e7807b0846105c1fb83f5004633bc3fb85ef02060be417a8007097209cc23b8029121605c40d343298b6a0fdc1fa85e3000e09cc0148273065201ea259c237014912be2f6888a89270c040b8448d884a00944104285913a21a41428806869301ec21280250ba202ac149821e868b0d24434834510710d2624688450692208a246c35111b90dd61b2837488cb03043e1445f81821f3a214c2850de1102e3db87c3050a1f3218fc6150c260c7c4af43dd8a56201a1ecc27b050a20a21eac4d301510a0e14188a087a31f043e287d108b62e5204ac5a107ee0fd404a43ad8ade0d621cfc8a31122211c4ae880887331e7c41380bb0f750dd61b3808086b3242c03d435585420a620f7c3f707ea07ba141c28311350d16165835511b90cbe2a9821886330a5c10c42838a56207a103c423040d09f633a80bf0f39099e2c783110d0a16f2103c5a5155107562cf87f6820b041403d413b8536241a082c29b121201ea069c3110b1e16f43a68d1b1d7101ee03d813b01a610941fb83f5083a182c3008207020a13bc2aa87930622099c16185a304fa1e443cb87e707360a0c1e4833503aa162c2e085d106561e043b583390ea21dec787835883ab0bcc5078f0d041a2aec0ea850a85071b043a882070bee1e4a13ec267040e034c03d860b02760c62133c07b01a618043cb8793020a13bc103807b01a61804305839b065e0a0c13e85cb0f221dfc3f38266865f1e4c1a2877f06ea0cbc3b54375840e0e6c3c98311020a13bc03d80d30c02182c3c887e70f020cac7398f170ae21d341a487210ef613cc10a88f6868b081c1cd87930efe0c4419b8f16820b04143c941ef8586168c2c54105820a034c03d860b0f2104163c685b7020a07bc103807b01a618041fb83f50f2e1dfc3bc839b1ce63c643aa83490dc61a0c3bd82c50ba208542c5877d0b3e24d422f41ef820a0d142db820700f6034c300860b084a0fdc1fa841d03de13f42ad80c90bc60dd43bf878b0ef60d242ca4375840e08543718054868b081c03d80d30c02182c09d8345050607bc13e87970efe14e41ca872486330d142ef8282820b01ec0698601040e) (ReplayFast.packedGroup 6 0x79c1fb81a909da1e842c682d91e3e1d5434181c5044e08ac32b41c585b2071416b42d984420a0a0e2c2fd03890b5e44d82fd107d0b4e1fb80190afe13d427642bb8a0a141c15d83dd10010aee11084ef000e10940128019083a14140d4859f0a0e13d440081d50aaa202429e8a2b0e050aa60038a1f008210943de8d9d0ba21b2a142cf8d150d081e13c8866840b0e840224095827e02520fdc0070ad62ee20fac0070ad6310204ac423082e12f404a88c883a736145cd41d1800e31c20e2c52b108906ae0038beb0ad22f620cdc3d90336218a0d0c007187d060e14f821e82f7064c4188193122220d20b4c00718d5059618383090fe903ee0ee84af182903be17f87b28177001c50e85690191001e07780fb000e18740b480bb01f603bc03d835502c905a607780bb01f6001c1fb861d0c2a142c23c85530342217c447888d0f561ff4416839704f2099c46d833506a60cf40bd8183109e05a43ef41a187ee03bc07d80070c2a02ec28585530342165c49b84e50a4e218c41888eb1135069e2178147087906861fb80ef01f6001c30a80bb0a16154c40388a1050a20cc2c881e509ca2a520cdc2791061060e07780bb01f6066a0bac183030e1f0a0b4c5d3066503be2b780ef02cb134c1ac40ef81f6001c2b586bb02d215bc01485610c2e17c46ae835902ea03bc21f86ed0dd21c2c319816501f6108c20b84b700f6036c0cc82d703422e047998a7a834306840d1c03107c5068656a875d156503be00380ef0342035a077c07b00ea04f40778c60834303ec2118417096e01ec0cc82d7190905a607d80070ade00a42b5847706b211d430b817502cb01ec2128423004a008c6ae821d043e01d41dc8271034e040c24941058062095a05dc50501760e3c08241459002250c449410587ee03ec003861507ea02ec2d3848c81df001c07d875f1092215c1a8880e817703ec003861d0c2a11e427d8507064602ec08280ef042a0d1402a4105884a10744ba40ef876a174c07d8471000e24b403d8425083a17f42ac80ef02d20e42077c2c508f2007c01180d904d102ee05d80fb000e187403d8425004a01541c5838d00ea067c05582930eb502ee00380fb0d79001e0828007017601ec23b8509055601042b081a3077a03ec2118417004a006400f802309fe00a40e984bd01de0204110846f06b2065c1eb83e507be036402a8145060607d412382d902c9051605d810508de01ec15583590ac225dc522832f146d03be0ba80bb8346041407d807b084a009430983af01de06741bc814501763a941ac4145820a01ec0778379033a05141528075032302ac03d41458b4a0fdc012801905a613b2077c105034603ec1038105034611dc23780fb000e184c03d842300460bfc497814502e6065c1ef80ff1b960644293887910a61f8c06785c7068e03ba0c8c92f10fa222c446884f0686088a0a2c07b01f60a641528358817701ec0ce8019054a0df403a85c91b61001e07d88a101f6041422980070ac2142423b88070f6602ec282888f078e1d343aa87210d0613fc44b81e71d961c4c21a88f101f6201c4478025003221140ee81c502da195c01d866904ae309205dc0fb034604142118417097a0de44228e73020a11bc07d887b0eae1c4431487550d061d3468d8759020a108c0d18417097a0de442282bb00f6067424a8887000e11dc3d98509100e0c54155856108a6181c45281fb08d63bfc26384c90fca215c21782f701be05a41028832800f16b40d1810501f601ec211841707ee0fd401186130b6a0ebc237847710f61ecc18b80cf0b7e1d543ac80bb0d0612f4231819d06f233bc4228857057606844038191054a0df403a800707d2051433882ef0bf213e43998897011e079c419839d0d5102ee07d81050eaa02ec478884481771a0c07d810508ee1ecc18b807b01761f440ce81a100be064607d880700f6208c0c8855d06b20a6c41941a180f603ec08284770f6602ec3e8819d05520d62082c1d10c1203ec08281d305ae068443b887510da1e9c3e2858f0b76060c53141a183a20bac07d810503a60b5c0d083f707ea11740d587d10f9e1f34551874f0a4e1b843e485a719de1a6419a83d0835702f43d887af15461ecc3a786e107ee0fd42cc85270f5629942d38cef0f4506860e981ab020b01ec08281a106b1017e1be805e85ff1ebc29387aa85e7009475242eb8c0e074216bc2d710ee1f44250888685af12943f987c483a30b5c0d1c07b0346074216ec299050613ec16e82eb106214ac40542eb85e614ac41288130f3a170c1758a2e85e7227c43987af1126170c49382eb9a023c7216ec80710ee20cc41181910b26286216bc0fb00f60b5c0d083ad0c250b5e07d86130a120b741ef83e50a0a05d41758d4905ad0bae03d82dd033a06aa16ec07b01f6184c155890a853f105c00c837482ab218c19d88528293218419d885081f7052407d829f0c360554212802506d2055403d8425004a05d41d6807502621d0a14fc15503a701ec0ce81d1820a242a0cac83f03a620320aac14901f601ec2128025032a186c09d815506b106560aa83ac82df1f1c3d4818110b9001e175800704e60fa20aac02302de0554239801908de105c040814901f6108c0ca80ff034e0dfc1bd899709a2292a0cac29f02ab0b740a480fb00f605bc0518155032a0bcc2b0847b08a6))) (q (ReplayFast.packedGroup 6 0x263c1508297103e20644058e4912fe3c8a069c56109de01bc05d850b00f6040c212802500320fd420e85550bf2156468186010752180c0f781ed052e034c0d58e1108f6035c23682f10426077c10a80750d6e029a069c07b02e61c6204dc217068101be1fb83f500de020404d80d3020602ec2f14103800e109420e8e711455034e1fb83f50aca158c06980c90bc5034e0038a1e8137001c2f580450846008c40e838706e61f3408182348103001c1fb83f50082289c2f1406f89de01bc0dd809b0a120594040856f03ea039408781190a1206ec022831101a61d3439086ab02ce201c3f581c10fd9059e389888f105a20644918215109d043e277806f0376026c040856f03ea05942848335008a108c011888d100a219c450881f09c61c4c0fe828f0e461cac1c0836b0dc233c43e7810310aa07ec1ca810e81cb0394103880481cb039408cc85f0e721fd2072c1eb04f20c443fe8f0f12fe341a040c16509de01bc0dd809b0a120cd40228081048e1514072881f1022208c6a7826681cb091c0728517047a158429c81370dca142419a8007084a108c20b83eb004a087c196836b06e22ba41cf8f810c0a12f459340e5848e142419a8007084a108c20b8025047a087c1968b2506d60dc45da839f08c2046430284bd18dd0206277806f0376026c0b7850f02ca14242b08335008a02042f8860501ca152c23b816b02cd05be0038431086a319a0b5c0070e761c2c50a86ed1c4e3c9c11e8b2482cf06ec00387eb103e2064411881710260c5406984e3093e059c3a740e58c0a14240dd833501ca1fac40f88111046205c3ce831501a6061c3ac82e719e207fc17040e58c0a142403d82a701ca0dac1b882150731039619a807b084a00940b5838100ea087c0b780e50ffa201440387f50382138c4708a790d5d039619a828f01ca21a4471885e82df05cc0c8416b8302063c0b5816f02ea06143cc418f900a201c3f887b70ff6088c3cd418190d2219c42487c30f4a088c42e416b861a0394446888511421f3c42a84e309460e542ce8a6481cb0c340dd80d30eb233c41e582e105c60e540ff88570f46245407240d3923e24542de408182ca13bc03781bb0136142419a80450c2e11e4040882510120e7c43588a311221ed4186838106d6063c79087d30eb20604788408182ca13bc03781bb013614242b08045084a105c012801902d6034c0e2823d038e143404041c5800e15845928ccf033f07fc55e40d38a72011400381370a2e1b9c3768d1f1a6e122c14480d303fe08f4530416b8306145c0b54183800e15bc61d416b8a721584003807b026e1b9c68f848b01a60a9c11e8b1281a7207c069881082cb13bc03781bb0136142403d8561008a001c21280250556181c2b5816b02ca07d461d851703062c4a0b2c3bd000e067c63981370dce1bb450a8d371c4e0594145419f877a001c21280250a8a0a2c3488d37142a1bb47138f27164a060e11e829f043905ae19a882506ee0e7a0b2c247000e10940128183165504de0038f27087e10bc636409b85320fdc1fa809b026e0d9430e861519de11d42d541378532026c03d850b054210940128137052a087a09bc07b0c3a0e3403a819f0155026e03d850b05420bec211801f083a008c1bb831b07020dac1098103060207b46b680a902d6026a037c33509de01ec212802500de0a640b2850b054204dc18d836b042607b410f416580de0a6419a84ef0a16073c09bc933114205b4422406f8ade14242b08335008a001c212802500de04dc60a8c17180615ac217843f183a1b9c2788d1f080e122c10c821f0b2e0d941b584e702e21c7c0b2862a826f142400c8d4a80df14240228423004a00640118247026e076c0ee88d904860ddc16a836b020601bc2b58561000e31b45958c7302223ac2037c56103a210c46f780410ac2001c21284230dce1bb450a870b0bf617c430b85d508263674037898c826f15840038c15182e300c2b5842f183a10fc27886e70dda347c69b870b080e122c14585fb0b2e170c1cd84e71e0e1c5a022c00700f6109420b83eb004a00641108045038a0a4428481db0432087414e88d30102083c749813d026e0db40e3856b182a305c60c8bcd173e30742178120841f001c16b8c03044e303a0e2c04509de07142858221084a009410782eb05b20b1410e42d980f60884212802506320b62175c20f0442001c21280250032077c10689fb057719bc0f7420f8442009400c8227044a09fc0ef820f0b460a0c16d427f800e0fdc1fa89e3181e27942f141c5808a08840128019008214242ff860d0ade076c0e282d905f209fc15d885e85b3001c1fb83f513f6300c2f182d78456015215dc0070b22070c102cf2109aa3a8427341c5808a001c3fe880510121fd42c884d506220e6c2de87550eb21bfc67884e7045608941e44045857607dc1108505038a3d2402282d7050608141108425004a0d8c4964283844210940128a38808b011411082bb03ee0b4c28284ef000e10941fb83f5083a226c14181d50aaa228c29e8a2b0bc6316a022c2210a0a0cd416b82830442141419a82d711360aec0fb81c51e920b4c2778007084a009420e81d50aaa228c29e8a2b0cde011216bc221057607dc0e28f490376079c18a8dbd0442141400382030aba09cc359828111fe20c443188ad075636aa0e2c5050576) (q (ReplayFast.packedGroup 6 0x167c140889510c2011423a887111ae0d3c19c87cb10a212c43334023803e0a6400f8f45004a109415d801f1e8a006401281db000e10940e389e30e06007c00c802503b6071c13f8335032a142c1fb85a1004607cc00f807b084a0bca011c00700f6300c107881d0fd6204c13d842904fa202a00fc1d1003e088400281690046001c56040239e620d7c6ac401f83a2007c002800700f6008c591805f0ad2014461c405f800e009400c88930a0613ec07d402383a2007c002800700f6009400c80230dca1b4c79884c114c229d404f8ab10ad2224c28184fb03ba12bc552402383a210bc21f85690046068403d80518146027c17a4023800e2ca200fc1d104420014003807b0046007c1528045098631ac003842f087a1b943698f31080a29840008d24803f008c1c7807b07ee007c05380ab09a601141ef8197012e091413181cf1aca36fa011c38f02d20014003807b085e008c0d082a5013e0114261843d0dca1b4c79884c114e90116161830f0c39008e2178005000e01ec13985691136222c4498587087e16b4724850312c61b943a688010da60c54260840514ea0144027809d0d3e2a641c983c10b0a218a002c0050a0a0014022807b0846105c1fb8023103a0e3c41f8061035213b42d28873017e03043d787cd08f23dc40cc805f0c39018627780050046226c022881d071e141c40081e7107e39cc3aa86830e9a346c39084dd037605b40a2827300c2175c29b87370cba01bc431819b066e06ca037c4ef077a180c145889f0326249c2b884f280c320fc03d889d069a0d5c3e6819d00ea02aa011c0050a0e00142778007084a1074011806100de02ec0ea406f8aaa263a030c005004606a40dd804500f609cc030829b0526207c3f582d303ce075432b861b0d0e11d423c875910263c743ce4061800a008c0d484251179008e011807b084a0094030813b0c3901860118273000a0114277807b08f211d40308293103e208c3f5879d1026079c4cc81bb017e1e84406406188ea11e4212841d0ab2018416e8609055d018603d8425004a0a947b58614804700142778007084a0fdc20e806109da1e842bd857f0b4a263c2aa855900de11e430484710646008c1ea807a804701ec00f802304da023c06c406f800e30fc2118417096e001c2b48abd182e31bc0ff88070ff6127c3fc4061800a001c212841d0176263c73884ba800b13bc037809b000a158428580610ac20a6403d82a1000e109420e898f0ab209ac14a8d6d015101862b0829900f60a840038425003e107401181cf0176263c73885551a0617e466d8d9d125616ac0b084770b92065c06c4005800e001444d888b0b22135403084e70dbe0502030c00509de142c002807b01360a6403781bb00c209cc12280750f9a227402280070846105c0fb82fb063e025430e8881097a0ef42518c57157e0724146409588f218240778161017a21ca030c09b000a227414c806f09de001c03d8423082e035c285805503ee32442ee87cd187a0d4c25e886310060bec4af4005813601bc02280070a12035c2b580eb000a02540308c390306253c0fa40958bba0152030c007100e07fc56180991579001607580d300f6001c2b580d70a12010404d806f008a074409b86e7142a389c04a810301ca02740308c77144200145bc41038376001c1228a6103fe1faa04ac00709a627ec61e8095162503ae06984d302e615ac06b8509013601bc08780550bba176c0e8813702061b9c07581f4820701bc04d8509021e001c2b580d300aa176c2ee84d302e604dc3738a1500c203ac56188fb165503ae68f8045000e101c26a84e70e3a1b7c388874f0b7613244424061800e15ac09b86ed0e1634dc372804500de01ec06980550bba142404d80e5013a31dc510806116f1034e03d856b01ae142404d806f008a02ac06980e501d63524081410f800e228444788070b220812081c18b000e040c6078c1711622f32081c07b0156001c0818c61156e210c0178ed918a9040e003807b0bba208c403807503fe1f440938a9881d701ec055800718de2afc09b86e90c66352460c895718d10396022800700f6108c20b8025003213346ea84bd08c601d440f88190fd6076c2c88f1f09aa0b7c3aa886511a1034e0038c3903062ac47c68bd88137034c04d80d7808a13bc03d856f0206207204dc06f00aa035c06985d700de011427780eb013614242ff860d03ea03940c58dfd087e0f0c1df86e70dda347c69b85330a6e0a2428987130e421c9c3a6876d1e1e0cac451409b808a001c03d889b1116207426a85910b761d343aa87210dfe1c4c68384e7100207ac0dd85df1062324414a8215013503ae0038425083a287c639856b0aaa17e42ac881d0c0608540f780eb10c5035e06985d700de011400380d70a12183404c818318c2046460b810f033e1faa08cc007143e1424020850f0f7a36742f08c6f193e0aa4592410f98c2001c03d824500ea27a460b810f042a0b3c0b8410f842e217c47488ec81af034c037804509de226c445881d09aa142c2c88539000e01ec21285df107e0c2c73987550eb21bfc67884e7037632443e680d702f62b1c1d4890081af01ec14a8215076e055443181770fc5034e003856101a614e429f898f09de01ec06b81038542142a06bc04509de01ec40582970a15034e2778561008a001c03d850b01a6) (ReplayFast.packedGroup 6 0x397c38d409589ba0a1a048ce7d1cfe178433884b8811f0934714407d809a10cc21f8e290dca091c65286d3196a13040a684ef01fe04042ab80b519dd01ee3728ca51e5101d62ee8db9082204b402f40618ad2397202fc42f087e1b9c37287051a3e12ac25a8536804b2a7402f8025160202245f7404f848212a4749402580be013c0128bf500c201d41208b55012a2fba03ac05519be06b45f7822b09ca0b3c0e640538b6e28b2009c709002610ec04f856d00a601f420d8e70809f0094017805f17ea011c21783ef00ea1254030808f009e02442b18f27129e22e476c85870dce1b9437481bf03f208042d88ca50da618cc22c805b019e2d3c0328e29196a072c011861f04a2112c07885c50911013e24a827313b627745ab804f16ae27744ed802f008e10bc5f88cc109ca3a3c16886c700f607e41008ca5087a239c65a84c915961c32047c0970a6a3c9c0478b4e812f08ac1108b5717d202545f84075804a00bc02f8bf500c201d45ff88b909ba158c2c384ef03c23b6204accc109ca0b4436381f7194a127203ac02f008e10bc1f7822b012a158c2878f271db2161c37386e50dd207e410081c3037a16c468f8ca50da618cc297845900b6033c04b809900ca38a465a81cb0022008c128844b01e2171403a848881332d4c7c081d2812f2f944e48075169902561158221005e09cc023842f07de2ff44ed89dd16ae2fa4032804f1b0a148c5cd84830d4e18c4323805d11ce07dc137408f80ca00bc023842f07de1b9c37286e90d92329436980230c66239c65a8f3108b201740f583a301a216c410082e90d521bec395808f0a861a8c2258468811f2fc438983fc80eb0194017842f07de1b9c3728ca50da61fa44738cb51e62116476c824f0a860944068820100e901ee37386e50d92329436983fd17e212445a740758d4e19dc24180f280c3230c02f40518b0e07ac76c83e306261afa020c07502b1009602f807b179a018403d804115f22f344e589cf00a2017c5fa842f0e36132c37286e9194a18cc7278e41169e00945f8407b8082014402f827317ea10bc03d80e701122b64032856304ae0f8c05c808e80f7010403d805f01123904581407b8082017c0448af2808301ec215805f04e62fd45ea823f007e334477a809f1736019c0208b4f005a02bc030808f808e0fbc38d85871db20f8c37381e70626004410184d70c4219fa020c07b00be2f5411f803f1dea2e6c2158cd1013e083424a8bf5008215842b18e410062019c02f827317ea011c21783ef16ae02bc0a3843d011e132426e870f1d1e0ff4168868106261b1c0f1820280c3158c030407b97ea017c03d856300be2f547208bfe811f08340ed81f10a1501ee217871b0dca1b4c22c8ca517aa011c1f7820d00822fb47208bf101ce143c7c08b4f00ca38a465a86a304a203440ac847f00eb199437b8468808310bc018804080c339045f8405f97be15a45fa806100be01bc03a405f80a2017c57c8e2b00521b9456c8ca50ec2121a03ac495085e01d403d89cf13962f34715850f0cd6161c37386e517c213c468f86d3044e14c422c894f0b2e176427387170e3a1b7c31687110e9e112c2dd84c903961334441407b885e00c412b871b08a61b9437486d30c66111c22c4075811e01d4023807b179901d621780311e7a3b6426e81f71a9201d2047cbf10052121c5ab4081808e10bc1f7871b1db23cf437381f709ba3832030cbf500c2020457a8bdd1a662f62040ce2b0dce285436488fb15fe34ac57c406197ea01845ef806f805e0b22030c06117bd01160228ed880c3018403785690a72011c38d86e70d9201d4695807b9ba2366c5a782471c5101d65e68029090e2d2a037c02d0ad201841f78ed90e3607dc37386e51a3e1b24652806f1a9213741fe8bf11f023e2c5cd8d8517c101be5e68bd700521d845a54061885e2fb45ee85690062103476c8f3d1d762f4a02fc22909950146015803115f1013e0218433005e0ae2022c1f700833b0c79e402581ce2fd2011c2bf0582187a00fcc3f003300a45b740038196000c063400780c60b1c7344005803e13fc003801f00f61584002802310360a9c00c8c391876161c5584019800a225402088970b1e007c01185090ffe0c542d680070ac2108c20b8045077a1844303887f113200643e584bd094631a46378a21085e10fc37686e51a6e1b4c14584050b7a07941d2804f1bd900663038899112e163c03d802310360a9c28487ff062a009400c807506fa09142de874d1a3629bc3f089530a0a1472022c005112a010444b858f003e008c40d85090ffe218413c882f042a214419e83950c863c7a020c07b003e0014011881b054e225428487ff062a1dc4003856107d6175c28285ff0c1a182c444889910c221fc2c88f2101020e6c3a687550eb2346c37f8cf100821f2c03a81070a2a09142d187ad03760b940c384e710e20f3c2b88a9303160cac24b8cdc808321841cd81851c760f3c0a48279042a20ba011c5090ffe001c020807b084a0fdc012801907ea088428281db1112070c296821913ca225c14e85e3041d007e002801f0046141c2818893103614a44444023803e0014003807b084a107401184fb05a6224c40d852b112e07542aa88d5008a0a6c4c74045803e008c169800509f6206c44987ff0a56225c01280190352075c14181d51132)))) (q (q (ReplayFast.packedGroup 6 0x15842b1856901f6179406484c3175a040c1f38551168e23e45e3410d82e610bc1f7803b1a56116c3638cd304ae329436986e90ac2158c2b485e50192130c07d8bad02060f9c2a88b4711f22a42081ccb511ce130472b83a303d603440ac8e1d0cc903ee22d80670906198408a85210a3e1a3a07cc067085e0fbc66080e30d8e329436986a3196a239c260851102ae07ac079cc930d1a13ca072c8c3168903161f380c481af01a400940d59c8231da065cd9b1771030e0148ab314f61a6c0228ad4818329d42068a70808b14e406180c10ad20112061c40d00de2afa060c0cb183102f60548aae817705cc01340b7806210bc06c40a99f3235ea03dcf270dca32942748119187900f6335803f085610bc012803d047e083407c8ef500f606d43b38d7f09d60c7416d82f105de0bb402b800501aa02dc2c1844d0e8a110c12388e7194a1b9434a847a80f710ac07c807b16fa27b453a407b885603e401f823f1dea3344106866b036a1d9c6bf84eb063a0b6c17882ef05da015c00280d5016e160c226874508860a7423d84c3034e29f201ec03f0856009401e80a91d2d01067c68a72807b00a401e88e5017500f60148a591581006e7c68ab68017009401e80130016006c53484c5008100f6009800b166e006e00d8025007a01ec79f403d9c82006c012842f1c0a030c01e8dd116d100f6373865f085e0fbc458803d009f1b1405c403d9ba22dc45a085191d05006e012803d003501160268044807b39040268539007a15a4022ceef1c5100f661e81071565006e720800f1ba22de2007c42f005229ec5b680310ad20112005c013004a006c005800f007a013c4f680c314c1013e0618b2a807b2ce4593811914cd003e57080c315bd002e012803d009a002c262800f009e110476386e5194a239c12380c30ac602ec10682851a9235fc6c284eb0d3215bc4a240bb9f1a2ac2027c03d0016013406186971585002e01e800b1916158c0278f8d157d013e2b1804d00ca1a6c08c871b1c522acc4b886e70dca091c11f820d0d92072c65286d31a92338423e88a71cae13742758d8d151a119c1fc80b508a100f601e804f098a3b1c374863301863bb453a404f81862df201ecb8f1e4e1ba431980c08037004c012801b009e00f405e80bb14c101060208b28809f2cdc00dc025003610bc1f780bb15ae039c09080bd009d034e0728a86809f30fc07d8bb68037009464580e7017a006c55f403d898a06ec5958f3f00521b9c37286e904e629ac36486d30c66034a00dc029131e3e32009c02500262ca45878cc10da20d847768a688033004c0128b290032006c08c853514b5006e0798b108033006405e853515b500665888cc10da204dc5354013807a040c001c025003204ec215801b0272123c31f8013004a006409d801b091e04e42158ac1085e035c21e80550986129c06f811f059e12e431884530005006e012810d009e006c560410d821a2b0200dc06f187d004e012800b003204ec560806f187e2dec009801b0482043200dc01b0e1104360238bb700aa37346e0810c8277306c00cc01901e6006429c8107155904ce2b480d98e363cf406c8256803304cc20680191ade230c53e413786c23bb2099c8cb16c9046634d850f085e158c79386ed0e16151c29a80310c4e0142081c103004a31e44f68ac0820700f424a842f004a040c032804d0232158c287869b1e4e14d471486e70dda1b94128824f1a3e1ad40e5870b194a1b4c2a388a702a2395c22584690df21bd437e86890db615d42e285cd0d5214cc11883c5059a047c1ae411981e630ba083c04d1b9a037c318862f1d1e1b2425a8e748207040c29a80bd16c9040e0818d6f119629fa081c8cb16cd02f607380288007194c0014041806202f201ec0250206010401e8106821f15a449c403d807a2ca2083c041161d040e0208b3681f722c407d403d89ca00f2080cd8516e103ce20680f301c503ee6c2805481e7158c2178cc10d8e32943698cb511ce05442608e5702a607ac6498e1d0d15038e2178f5481b312d43724041804a010406c80e31582013434b40e3804a036402080bb01c503be115813281d716c42d9840081c710bc1f7802514ea038c56180e702422ac454388b101cb361455b40e3804a131421788c31562399c373865f085e22c455b851904d6361411e8a871166086a06cc04118e9035e026802f00ca10bc1f786e50dd2329436980230c66239c0a88ec91e62116473785b103d60804354872b0dfa11a42bb844b081e13ca020c02501860102069c04700620c14798805d01c60ff2020c0250082035c61580d30bca13945698df302fa2b12028c04d1e4e158c3728e29194a014465a40d791862e32020c0c3008214e406580d31c56313a065c029155630242438b62808300a405f80c7009a034c38d85e500823bb406586310c5e05f43648ca50da61fa474785251d7d034e37386c91981032e2728df2818f00a42068b6c807b3cfc01e8d2881833bb453d40bf985a302434d8b62817b037c18240bb808e1a5a05cc0671bf1010656a85671565009e2b1804d00ca10bc1f78f27013238a437386e504a2072c65286d308fe32d420180d10081001600280268157143c2b18063006a08b47138d470c722854361840e814f08bc02a409f8ad23d5a04dc6c90901023e2b3808e8133252c79340978ad2) (q (ReplayFast.packedGroup 6 0x4c4027400580d2002c00b801d0262024c6bd8d850152106c36583b1000a19e41388d7f1a920bbc0c64005826235ec20d86cb0662106405980a9036a024c013803f085e099402b8005016a01d422d803b04ae15a400f4075815235ec20d86cb076210b44d48117036e07641344027826210bc0268027196e38a432385690d9234ac61f4027848e02a200bc075004e005c00d80690016024c098807916f214d46738b8e80f3006c034800b0126009c00b8a7b002e006c034800b0126009c5b6806f00e9009e03a8027002e01a400580a3003604c4049807919821b4466983610dd217942618e0b01b63ccc53e40798036024c0518131020208ac0968ee480eb005c00d80690016024c5b24027804e006c034800b0126005c00f8061881a0362013c01b00d2002c0498017085e2d740308b58802f01a40058099004e005c55f8aab0a6a2b5200bc075003600b400b40278132006c03a817301da01e4013809d0a6a024204ec01b01da2b0c79386e71a3e03bc069402780ea026403c8173004e2aba03cc01b02e603b404e802f0036005e026842f0262028c11b8cc300f2106420d8015002e03fc10c814d048e3a0471481f70241027604e8119016d02760138c1c8133006c0988ce700e9024604e8cc080eb05cc00d80ed00ea024404c80c300f63142061c027188202de695809d80821b1a04ccc4f0a7230fc5048a050d61024600d8e2b0dca3294369804d011e05cc076810280eb2ad403a804d011e024463b840d185902462178569087e1b9c364804d011e006c6c280911a563072048c04d011e1034112805118b501d6022842f0ad210fc37386c90036361403a8d2b181e089c0284075844a103400d8d85156e01462178569087e1b9c68f804d011e01d2020cca50da6040a00dc041007e017400d803d8c3200f2020c0d7003618ec02e401b8082006c5d640418082014404881bb008e019c1f780af1f1a373401685630c6218bc00886d31e6207a426b80e480830104028817300ba00f4048c17301ad00f6720803c80a301742158025027e196c028801b003d014602680af00ce006c21783ef008200b4048809913f2263c4fa8c41087e3b6402886e7002206f40df88b881330244020802d015e0174012813f003610ac08c80811af63032048c05d004a04fc00d80c9085602642678a0b036e024204cc539008200b4057801b187e302c040c0c701c5010655a801b8ad202040128f8d00ba02642178569087e1b9465286ed1a6e020401f82730856006c543890b1d2d006e3358569004a09cc453801b013a00f200dc01b0052010204ec5691dde153a04cc0d70103017409f842b013a02646bd804704e6030c0148081011e121a04ec099007301bc01c409980ba04fc139842b1af60264060802915810266560804d011e02da01cc02d008e02bc033842f07de00e202ec05d003a31d201cce2b0ad21b9c37286e90b0e0044369863308b2016c06e84d703d2019c2fa86730df21cac27981cb090a11a200ec069001601745db801d00ba00e4027c0a319a2106c058823f007e06d469e857d047608346bf82db0a0a084201cc115015e120c1f78039008e00b411b88c3009e027404c8b7c813b0fbc24180af022a013c051809d02ba04f400b8cc30836188c10e8247064a239c6508940813b026462d8c1d0456177416788b713d2231201cc115015e120c13980c907de2a944b3803901322b0c47c8a75009a08dc027c25b0a32188a00ec01d00ba01a4005804f174e02bc08a8483085e0fbc04c8c411562011c6e88519198e2da2027c04f085e15a421f86e71a3e02745a0804d0195027604e8dd101622ee47c58bb0819715a40478e29048e032a027c42f07de013c37380f2809f197c02740e58ce61cac279401d80ba30fc02e801d0185020659e806f14d9007604080690016017408a80af09060fbc0728aa516ba011c0168569013202742c38c1d09de146421d8d3904d6157c00e88ef0c45039621780e501e715a421f40e581b20fbc37386e90cbe18cc688894112ae0534192875301322b0a06cc06f14e90206034800b010210bc2b4843f0dca1b4c652804d011e05cc08140c3950e01bc5cf4081822a120c026808f085e0fbc2b4843f1c521b9c372824904961c1432f80b90da634444a085130a22130472b84f30e461ca435686fb064e3acc72a405d80d2002c07d805d01860364072803f047e019c0798563007602bc0408ad281e7019c07e823f007e00ec057810d010203ca086c0a3047e04ca06cc05d0186028c11f80d9009a028c668841b047e158c08640d9885e00ec06c81338ac21cf2061c05d01f6003e00781370232030a05bc42f007604ca02ec0fb178a03ec05b805d017f14d4615405d817e09cc06480f300ba2d8c61689f111f10176023803b015e019c0b983ef19821b1c3688cd30da60d8437485e51e62017430f81e7036213cc540872881e725c456a88f914f502de07d80b7023214d455540b781f602fc01d80af01e602dc13980c7185503ce07d80f301c62aaa079c0fb017e00ec05782731556031e026806707de33043638ca50da6187c65a88e7098206c40d7815701e502fe01480bf026e031c5b140bf805214e429a80be826f10bc01d8133189d04862b08e08821b3ce471440fb82e610bc1f7810d006234ac22d86c719a6095c65286d30dd2) (ReplayFast.packedGroup 6 0x19f43908ce31c35002e001801b003a007c009842f1ab208bc00586330dd210fc79380211c8231e2010cb6900aa3db44c7400b8006006c6ac822f127a007c009800b004e008435c8b708043009c00980030036007c49e8d59008e35440fb800b044200441ed899b1352008408840278006009c00d400b845e00740238b6900aa136c005402380063564015804700c6004c0dd842f07de1b943748ca50da6008c31980eb1c9d007e001801b085e004400f86e71c0210fc0128561002e029c02b401f800610bc50a86c91d121204294816280372b040018089156a013c00140118036007c0088c75005a1a6c243402d8006022400981bb140627fc36a808712de026a008c0030036007c0958003127a102401a80111bad007e001801f157e02240018037085e0014559401f80362b04001806b003e329465a814d02220494012812f0026109c02a401f80061b1c3728ebd0942179200dc0130036007c0168b79005e007c0168b790036004c07380d4805b000c016801b04e604ac01ac0030056011c0318013037610bc49e84090c7218f4369863308b23adc6a8805b03ce0c4c06782030cfa1c8467184690aee11fc01e84f2805b2b0400fc01b0112000a00dc01b00062b0400e801e8037000c2178037005200146998b6c801704440af80248007006c005800313da29a200dc0350026000c00d8b291c82000c29c8b17090e29a200dc0131c82006c0018039000615a40058f8d14c1006e001801980522b8a005c00b00263904016400b80062c5c01685390032006c243800a8033000c00c8039927e2b7200cc03b085e38ac37286d308b2119c37486330dce1b2400c80250006133c01c8adf1d7e3ccc2298734807300a4016803b00320094001803900fe2ba200cc02d0a72000c022805300322c542438b26803300640018045009a00b40098569012e38a412385191ca22c6c47f805080a7000c53380450006297401685190ad2013429c8013000610bc714843f048e1b9c3728e5119c2347c65286d314be08842ee8db90822017c08d8102808b000c0228add15c2025c56f4045807600b4001843b00522c4c2b4835b0b0d00ee0018a57000600a4530402d805a00d60018b3a805b009401680351e4e1ba431986e50dce1b24001800b00760464594403b8da610bc22c846700062b7c75f8f3308a618d201ac013005f08344cd402d804a000c0168035021e000c017803b15ba0464589403b80060094217843f005e1b9c37286e9008e1b243698633011e100c56f84671d7e3ccc22980db099e11ea01ac003005a00d458a80bb15b900d679386e5194a1b9c36480030ec22b846958ade805f000c52b869b14b900b6014801a8027000c01a8b0f008a00d40098173005a09cc01d80530a6a00bc66086c7194a1b4c65a810301f203c40404053806a006a01dc035002600b40018053007614d402e4053805a00d4009800300a600ec02ec2730192267447c8b3a80a701140178047006a004c0b9802d04e6000c21783ef0ac63c9c2c38ed90dda1b9437481f70e161b4c319845900b6033c2b783e715be02843c782b5119e008c12383cd073617ea022c00b006b00d4044802c806b306c01a805d005900d602980351582113c63a403580a600b4012822d008a011c01a842f197a18e450a86d30dce35d475b843f03ee13bc2b0851700c212fc21d8b7a80c32df4050815a808b09cc0648abf14ea259c055804480a7014c0128e011581014e016805300bb09cc560822d009a00d4031842f07de32f47ab87151aea18e43f4820103f23294369802311ce32d426083a3019a16c4129405396f600b413980c900ba1584030826100a623e2030c561099e02841f380771ace0ee41dd83b51599017601a8a3c808b23e4561402d808a00b400c403d87de00f2016c02d008a302a02bce890c7a334c24084dd0c721b4c6bc8a771d6d00b6312802c808b000c0228b0f081a00b2027c42f00810116217802d008300dc002403d8d461b4c29d403b80062b8a016c01b187e306c6c08ac0804f3804012401d885e00ac002401b80062ca200cc003162d005e2f58128802309ec6b8400b800629a2002c229013d000e0028003001600fc01e400b80d2004400540158952376a008c00500d204fc009400b8026000c31b80048007002c00f8005003604e42158d7b0006006c034801101260062001c005003604e42158d7b000a006c0088093000500460058005003604e4247842b00d2004422984b9099e004a008c569085e0184060810516b9002e002842b003604e46bd800b00d2004c0b98005003604e424780ed0856133c25c8453002230fc29a8c0a802330fc02086c71ce9002e0268005003604e4247842f0ad2023c714843f048e1b9c37286c9194a02140a680ff015a002c0088ac3198202f2008c5690021002e217804d0ad210fc3728ca5010a1b4c72b80d109821ba431986e71c52092412583ef00de002a008c005003604e4247842f009a10fc3728ca5010a053407f80150932088436984c109de1b9c68f8069002610ac26784b9097a118c2eb853709ba06e42b5807c801716c4032802d1b4a008c00880e109ae1d8a002c01700d20174002800b001f028c0988d14800b0074002800f002d0076034800b00ba024c0028b79000a2afc61e807b008a31da002c005002e01a400580a31a2a))) (q (ReplayFast.packedGroup 6 0x34b46b0811d01060fb402b8069014a10e428780131a1e23d423e82470022000c11780551cda0132001c233055a365c00183671155000e11988bd11560ac445482ad0836052c2b08321000614c426e8f3a80af00bc12a8031007300b4021803304b20092016c0050055002e0168005805e001402b8255007100160028057007600f401c80a300160314010400b8016003c029805480af001401880371bc200f2002c057000a02240124057800a00c401d802500ae18ec01b40578856346425380210c6204e436486eb19820042029c0070021014605781091d39013e0268036801704c413980c9014615b412083db00160adc66184150832106c0598e71041501360a78020809736140004003899a000a024c3ed0872019428786d907fd011e21582df0b4616a47b2400180023d32022c001138d01060008bfa807b0004642403b80022cd201bc00117f100c60008ace805f0004638402d800231ca015c0011911009e0008ad0804b0004625402380022ed2010c001178100760008a8a8033000463e401580022a6a008c001184d00360008b888013133409140078456116c096803c8007118c7c74001804e0114000800d04e6001c004800300e207fc0084009801209cc01c8b3a802300e42198021185d00260218433006200b40084007801a09cc000802900722e42002c2730071000e139800880030014012824d0ace000c03685b112e60002002c02504e600a453e8003800a00341398003121600a4003842b1d3200341398029081a0f845b24007881a00c4218856704ae3a7c3748633003a13741f0845b16a63e445b14003806210c42b3825708a609cc01483e1081a000c09f842b1c8611f424783ed0412019c6bd8b3c800700c4218856704ae0f8422d8b8c800309340328567000610c41f68e9f011e082403686ed0002012c3858f3d04ae1d7427084df1d96112427b4005800a29a401282730052159c0028007086200dc114850f1d6a069432086391a6e1c2c652854714fa093401188c1051605fc4aa4005800a0032003c015000e001453484950ace05cc2188037003208a42878eb5034a351c32086390e1632943ae80e911810066139802914f900161f08273003200c42188004800f005401d8a69002a09cc01d80290ace10c41f6803714fa093475a81a50c8218e46968d370e163294003802b12da00ba01dc273005200c41f08e9f0dce28542188eb500a22b82016c031086600b473c80710dca09d42bc402d84ee0a0412e88f4805716bc2d8854c804b00340224015801a29a40138255005500360068039001a009c014800316d6011c623400d801a230c01d400d804e010401d8025001a39040168b910ac60122006c04d08562d94006853500aa2e440a18014809b08dc0268b54804b00ec0208027004a08dc001804f007e3bd468c8bba809f00c406f84a71a323ab431884c30d920fec22986f3009e2e92012c03b046e010401d8025009b10ac09f8cc28093025400e40478a1e158c2188f270dda1c2c2a386e5194a14d402180710346189c71488fd019a0c4c128824f0d39010601d88c30082000c5c14041804e014c0248047004e00ec05180430062015c0518003008201340628ba080af08fc058842107fa13742b6820d04223aac1588389048e22fc2948e2880a7000c63f404f886613946608ac50d8e334c65286e901ed01260248027009e2e4401680518062116c2b18256809f012401d802700a2013c32c8bfe809f013c0134051814600c411b84211a5501360518031009a3302027c43300ca00c41f6850f0ac63c9c1048257003a189c37386ed0936347c385848b0a8e25ba024cb8d004e00ec645804f009202fa027c43308622e3a026c237084101262b180208077009c044803a808f042c01240098ac20022022c003159101060988ce6807b177427283ff007a1b3c2088e4c807b1c1c1ff403b80062cc2011c641004618e201cc56b001100d62eb8f68805b10cc15140239a6e1c2c652802e804300c400e8ebb1db5006e1f6802109d10026011802b005a006c011800900062b245c183e119050026001856915922e0c6358043001238a47778c2080330064594402d8052009c011402b8006311200dc0230056000c635801b00822cc2015c029004f000c635402398e200ac0118027027e10ac0168746805f08a42b2850f049a10e41f98073197e1d743b088c11dee15240f38ecd00920e9c3504023805631c40148b8918962fe4013890b159e008c0178c26804719ac01f80551bca008a017ccbb18f5009e62580291712009c59a402b990a00ac638802917120fb4625802f1912143c21c8acf09d2191c68f80b9116a022c5e0402f98e200a45c48c85005600bc6138acf006214e403283ed147e290c63d84371e52191c32486c90c661b5c09a83fd07f639bc75b86a709c2115428986ee805f31c4016cacf0012312a015cb3518e200a45c48c4b004f08a45678c7b086e015a011c189178100863278012803f10e46ee401d80623cf200dc42f1ab5005e01f823a8027019404640119ab235d47ab863904f603d2005c25f07a60aca001c0110036000c0098d59045e002c011842f087e1584015893d087a05e4012801700a9004e001801b003a00ac0238013037610bc31c863d142a1b4c31986e708b23adc6a8805b1e4e0c4c0f380cf0406) (q (ReplayFast.packedGroup 4 0x4001803b006200240028055044e00b42878565049a13a400986470c9a17c468f8d370a9e0a2c1de8037099e001a002c005005619ac00482bd00210026012800f000218ec11b8009002a0044000800f006e0154005811f04560b3c09c804711e50056000800f007e19ac77a80550017002c01b80310042044c05780df003e005432386530cbe243419b8050802b053c397801e801f000c01d400b800a000c59d800518a600040028019001600140138005020e18ec0204007806a185a000c03d000600ec0008011000e0154025802f006600b2003c01b000300b42878001000e028c21c80b1001e01542ee8cd10836011411f803f0e9606d41928d3d0afa005c26e820d03ae1a6415b85610a5e1cb4398894719a600e2003c007009e00b421c801d17363444331864b11fa005200ec007009e00b40108d110cc6192c00f80308037014c01740078062361402a8037000208dc093802f000e037c008803f036a010a000c00100aa009401688b50e5a32942748030800300946c2802d00920074000801b0045012601684830062006c0174043841a075c0ed82cb09ba28ea01ccc8f004500ce22d80488027010c1268ee2800700c401c802f000608e431e8cd31981000e02b8037000a00ac06f8043006634d431e863300b207dc31c8ca50c82) (ReplayFast.packedGroup 0 0x1780010052000c01780890075000e4618001801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24370 : (runProg 6 (evenMask 217) (s24370,get4 s24370 0) p24370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h74 h85 h100 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4300,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,Z6470,Z1003,Z1003⟩,⟨(R Z1786 u36 36),Z7501,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z298 u69 69),Z4660,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1214,(R Z6764 u68 68),Z1214,Z1214⟩,⟨(R u37 Z2284 37),(R Z7785 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3510⟩,⟨⟨(R Z668 u69 69),Z5195,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),(R (R Z6941 u47 47) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u116 Z2680 116),Z3741⟩,⟨⟨Z789,Z6043,Z789,Z789⟩,⟨Z1543,(R Z7139 u99 99),Z1543,Z1543⟩,(R u121 Z2939 121),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4363,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R Z6545 u98 98),Z1095,Z1095⟩,⟨(R u101 Z1896 101),(R (R (R Z7534 u47 47) u99 99) u111 111),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3319⟩,⟨⟨Z387,(R Z4724 u124 124),Z387,Z387⟩,⟨Z1239,(R Z6794 u68 68),Z1239,Z1239⟩,Z2342,Z3574⟩,⟨⟨(R u10 Z684 10),Z5351,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1426 91),(R (R Z6987 u47 47) u111 111),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u54 Z2755 54),Z3784⟩,⟨⟨Z820,Z6106,Z820,Z820⟩,⟨(R u27 Z1566 27),(R Z7311 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2978 121),Z4072⟩⟩,⟨⟨⟨Z88,(R Z4460 u124 124),Z88,Z88⟩,⟨Z1135,(R (R (R Z6610 u47 47) u104 104) u111 111),Z1135,Z1135⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7650 u98 98),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3378⟩,⟨⟨(R u10 Z478 10),(R Z4809 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R (R Z6843 u47 47) u68 68) u98 98) u111 111),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2381,Z3616⟩,⟨⟨Z713,(R Z5461 u124 124),Z713,Z713⟩,⟨Z1506,(R Z7058 u98 98),Z1506,Z1506⟩,Z2815,Z3830⟩,⟨⟨Z894,(R Z6264 u104 104),Z894,Z894⟩,⟨Z1614,(R (R (R Z7372 u47 47) u104 104) u111 111),Z1614,Z1614⟩,Z3105,Z4144⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4536,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1184,(R (R Z6721 u68 68) u98 98),Z1184,Z1184⟩,⟨(R u108 Z2144 108),(R (R (R Z7707 u47 47) u104 104) u111 111),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3445⟩,⟨⟨(R u10 Z579 10),Z4964,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1363 27),Z6895,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u54 Z2558 54),Z3668⟩,⟨⟨Z755,(R Z5987 u68 68),Z755,Z755⟩,⟨Z1526,(R Z7087 u104 104),Z1526,Z1526⟩,Z2859,Z3874⟩,⟨⟨Z935,Z6358,Z935,Z935⟩,⟨Z1649,(R Z7434 u98 98),Z1649,Z1649⟩,(R u128 Z3187 128),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4312,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1019 116),(R (R Z6475 u47 47) u111 111),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1878 37),Z7506,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z324 u8 8),Z4676,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z6770 u68 68) u99 99),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2299 u47 47),(R (R (R Z7810 u47 47) u104 104) u111 111),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3531⟩,⟨⟨(R u10 Z672 10),Z5314,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1396 27),(R Z6950 u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u116 (R u100 Z2692 100) 116),Z3749⟩,⟨⟨(R Z798 u8 8),Z6058,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1547,(R (R (R Z7147 u47 47) u104 104) u111 111),Z1547,Z1547⟩,(R u121 Z2944 121),(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z35,Z4380,Z35,Z35⟩,⟨(R u54 Z1111 54),(R Z6562 u98 98),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7544 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z3337⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z4736 u8 8),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1244,(R (R Z6798 u68 68) u104 104),Z1244,Z1244⟩,(R Z2353 u38 38),Z3579⟩,⟨⟨(R u10 Z688 10),Z5361,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1470,(R (R (R Z6996 u47 47) u98 98) u111 111),Z1470,Z1470⟩,(R u54 Z2766 54),Z3791⟩,⟨⟨Z828,(R Z6132 u98 98),Z828,Z828⟩,⟨(R u91 Z1580 91),(R Z7334 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2982 121),Z4096⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4472,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1154,(R Z6624 u104 104),Z1154,Z1154⟩,⟨(R u57 Z2070 57),(R Z7661 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3385⟩,⟨⟨(R u10 Z484 10),(R Z4824 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R (R Z6851 u47 47) u68 68) u99 99) u111 111),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3633⟩,⟨⟨(R Z722 u74 74),Z5907,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1511,Z7066,Z1511,Z1511⟩,Z2829,Z3839⟩,⟨⟨Z904,Z6305,Z904,Z904⟩,⟨(R Z1628 u64 64),Z7399,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 Z3117 57),Z4168⟩⟩,⟨⟨⟨Z247,Z4548,Z247,Z247⟩,⟨(R u85 Z1189 85),(R (R (R Z6726 u47 47) u68 68) u111 111),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z7735 u98 98) u99 99),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3467⟩,⟨⟨(R u108 Z610 108),Z5075,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),(R Z6922 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u116 Z2571 116),Z3691⟩,⟨⟨(R Z772 u111 111),(R (R Z5994 u68 68) u99 99),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1530,(R Z7108 u98 98),Z1530,Z1530⟩,(R u54 Z2875 54),Z3881⟩,⟨⟨(R u27 Z951 27),(R Z6369 u104 104),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1653,Z7442,Z1653,Z1653⟩,(R u128 Z3197 128),Z4255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4328,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1033 116),(R Z6494 u98 98),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1885 37),(R Z7513 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u128 Z3310 128)⟩,⟨⟨Z343,Z4692,Z343,Z343⟩,⟨Z1229,(R Z6777 u68 68),Z1229,Z1229⟩,(R u101 Z2320 101),Z3546⟩,⟨⟨(R u10 Z676 10),Z5328,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1401 27),Z6957,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u54 (R u37 Z2706 37) 54),Z3762⟩,⟨⟨Z805,(R Z6070 u104 104),Z805,Z805⟩,⟨Z1552,(R (R Z7165 u47 47) u111 111),Z1552,Z1552⟩,(R u57 Z2948 57),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4408,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1116 u21 21),(R (R (R Z6581 u47 47) u99 99) u111 111),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1961 37),(R Z7633 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3352⟩,⟨⟨(R u1 Z417 1),(R Z4787 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1250,(R (R Z6819 u68 68) u98 98),Z1250,Z1250⟩,Z2371,Z3595⟩,⟨⟨Z699,Z5372,Z699,Z699⟩,⟨(R u85 Z1493 85),(R (R (R Z7004 u47 47) u99 99) u111 111),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u54 (R Z2776 u38 38) 54),Z3813⟩,⟨⟨(R u1 Z840 1),Z6162,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1590 91),(R Z7343 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4496,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,(R (R Z6681 u47 47) u111 111),Z1168,Z1168⟩,⟨Z2112,Z7676,Z2112,Z2112⟩,Z3412⟩,⟨⟨(R u27 Z531 27),(R (R Z4901 u8 8) u124 124),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1329,(R (R Z6861 u68 68) u104 104),Z1329,Z1329⟩,(R u128 Z2477 128),Z3641⟩,⟨⟨Z729,(R Z5958 u68 68),Z729,Z729⟩,⟨Z1515,(R Z7074 u104 104),Z1515,Z1515⟩,Z2849,Z3860⟩,⟨⟨Z922,(R Z6313 u99 99),Z922,Z922⟩,⟨(R Z1632 u64 64),(R Z7403 u104 104),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u121 Z3138 121),Z4184⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4604,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1199,(R Z6734 u68 68),Z1199,Z1199⟩,⟨(R u108 (R u100 Z2254 100) 108),(R (R (R (R Z7743 u47 47) u98 98) u104 104) u111 111),(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩,Z3475⟩,⟨⟨Z631,Z5086,Z631,Z631⟩,⟨(R u91 Z1381 91),(R (R Z6927 u47 47) u111 111),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2606,Z3708⟩,⟨⟨(R Z776 u111 111),(R Z6008 u68 68),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1534,(R Z7118 u98 98),Z1534,Z1534⟩,(R u57 Z2923 57),Z3954⟩,⟨⟨(R u91 Z977 91),Z6380,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7451 u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z3211,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6516 u47 47) u111 111),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1891 101),(R Z7525 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 Z3314 128)⟩,⟨⟨(R Z350 u69 69),Z4708,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1234,(R (R Z6783 u68 68) u98 98),Z1234,Z1234⟩,Z2332,Z3564⟩,⟨⟨Z680,Z5341,Z680,Z680⟩,⟨(R u91 Z1421 91),Z6980,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨⟨Z814,(R (R Z6082 u47 47) u111 111),Z814,Z814⟩,⟨(R u27 Z1559 27),Z7301,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2952 57),Z4052⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4428,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 Z1126 85),(R Z6595 u99 99),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1974 37),(R (R Z7643 u98 98) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3372⟩,⟨⟨(R u10 Z463 10),(R Z4801 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1254,(R (R (R Z6834 u47 47) u68 68) u111 111),Z1254,Z1254⟩,Z2377,Z3603⟩,⟨⟨Z706,Z5417,Z706,Z706⟩,⟨Z1502,Z7025,Z1502,Z1502⟩,Z2806,Z3818⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6250,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1597 91),(R Z7360 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 (R u91 Z3041 91) 121),Z4132⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4512,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1177 85),(R Z6716 u68 68),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2134,(R (R (R Z7692 u47 47) u98 98) u111 111),Z2134,Z2134⟩,Z3420⟩,⟨⟨Z560,Z4924,Z560,Z560⟩,⟨Z1355,Z6886,Z1355,Z1355⟩,(R u121 Z2529 121),Z3661⟩,⟨⟨(R Z747 u47 47),(R Z5974 u68 68),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1520,Z7083,Z1520,Z1520⟩,Z2855,Z3864⟩,⟨⟨Z931,(R (R Z6332 u47 47) u111 111),Z931,Z931⟩,⟨(R u128 Z1645 128),(R Z7424 u98 98),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u54 Z3167 54),Z4204⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4636,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1206,(R (R Z6740 u68 68) u104 104),Z1206,Z1206⟩,⟨(R u108 (R u100 Z2267 100) 108),(R (R (R Z7761 u47 47) u98 98) u111 111),(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,Z3489⟩,⟨⟨Z643,Z5140,Z643,Z643⟩,⟨(R u91 Z1385 91),(R Z6936 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2646 u99 99),Z3721⟩,⟨⟨Z781,(R Z6022 u68 68),Z781,Z781⟩,⟨Z1538,(R Z7131 u98 98),Z1538,Z1538⟩,(R u57 Z2929 57),(R Z3988 u8 8)⟩,⟨⟨Z992,(R Z6455 u98 98),Z992,Z992⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z7463 u47 47) u104 104) u111 111),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u128 Z3239 128),Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4303 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1011 u52 52),Z6471,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1787 u36 36),(R Z7502 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u128 Z3294 128)⟩,⟨⟨Z300,(R Z4661 u124 124),Z300,Z300⟩,⟨Z1216,(R Z6765 u68 68),Z1216,Z1216⟩,⟨(R u37 Z2285 37),(R (R (R Z7789 u47 47) u99 99) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3512⟩,⟨⟨(R Z669 u69 69),Z5209,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1393 91),Z6944,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 (R u100 Z2683 100) 116),Z3742⟩,⟨⟨Z790,Z6044,Z790,Z790⟩,⟨Z1544,(R (R (R Z7140 u47 47) u99 99) u111 111),Z1544,Z1544⟩,(R u121 Z2940 121),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4364,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R Z6546 u98 98),Z1107,Z1107⟩,⟨(R u101 Z1898 101),(R Z7537 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3321⟩,⟨⟨Z393,(R Z4728 u124 124),Z393,Z393⟩,⟨Z1240,(R Z6795 u68 68),Z1240,Z1240⟩,Z2345,Z3575⟩,⟨⟨Z685,Z5352,Z685,Z685⟩,⟨(R Z1446 u124 124),(R (R Z6992 u98 98) u99 99),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u54 Z2757 54),Z3786⟩,⟨⟨Z823,Z6108,Z823,Z823⟩,⟨(R u27 Z1570 27),(R Z7312 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2979 121),Z4076⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4463,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,(R (R (R Z6611 u47 47) u104 104) u111 111),Z1138,Z1138⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7652 u99 99) u104 104),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z3380⟩,⟨⟨(R u10 Z480 10),(R (R Z4810 u8 8) u124 124),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6846 u68 68) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2435,Z3619⟩,⟨⟨Z717,Z5462,Z717,Z717⟩,⟨Z1507,(R Z7060 u104 104),Z1507,Z1507⟩,Z2819,Z3833⟩,⟨⟨Z896,Z6270,Z896,Z896⟩,⟨Z1617,(R Z7375 u104 104),Z1617,Z1617⟩,(R u57 Z3106 57),Z4148⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4540,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1186 85),(R (R Z6722 u68 68) u99 99),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2155 108),(R (R Z7718 u47 47) u111 111),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3446⟩,⟨⟨Z582,Z5060,Z582,Z582⟩,⟨(R u27 Z1365 27),(R (R Z6896 u47 47) u111 111),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u54 Z2559 54),Z3670⟩,⟨⟨Z758,(R (R Z5989 u68 68) u98 98),Z758,Z758⟩,⟨Z1527,Z7089,Z1527,Z1527⟩,(R u54 Z2862 54),Z3875⟩,⟨⟨(R u27 Z938 27),(R Z6362 u98 98),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u128 Z1650 128),(R Z7435 u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u128 Z3188 128),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4316,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1022 116),(R (R Z6476 u47 47) u111 111),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1879 37),(R (R Z7507 u47 47) u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u128 Z3304 128)⟩,⟨⟨Z331,Z4680,Z331,Z331⟩,⟨(R Z1225 u8 8),(R (R Z6771 u68 68) u104 104),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2307 101),(R (R Z7835 u47 47) u111 111),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3539⟩,⟨⟨Z673,Z5315,Z673,Z673⟩,⟨(R u27 Z1398 27),(R Z6951 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R u116 Z2695 116) u124 124),Z3756⟩,⟨⟨(R Z801 u8 8),(R Z6062 u98 98),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,(R Z7150 u104 104),Z1548,Z1548⟩,(R u121 Z2945 121),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4388,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 Z1113 54),(R Z6564 u98 98),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u101 Z1940 101),(R (R Z7552 u47 47) u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3339⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z4753 u8 8),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1247,(R Z6800 u68 68),Z1247,Z1247⟩,(R Z2354 u38 38),Z3589⟩,⟨⟨(R u10 Z689 10),Z5362,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1472 u21 21),(R Z6999 u98 98),(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R u54 Z2768 54),Z3792⟩,⟨⟨Z829,(R Z6136 u99 99),Z829,Z829⟩,⟨(R u91 Z1584 91),(R Z7335 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2998 u124 124),Z4100⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4480,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1156,(R (R Z6654 u47 47) u111 111),Z1156,Z1156⟩,⟨(R u57 Z2076 57),(R (R (R Z7662 u47 47) u104 104) u111 111),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3386⟩,⟨⟨(R u10 Z485 10),(R Z4827 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1307,(R (R Z6854 u68 68) u99 99),Z1307,Z1307⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3635⟩,⟨⟨(R Z723 u74 74),(R Z5953 u68 68),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1512,Z7068,Z1512,Z1512⟩,Z2830,Z3854⟩,⟨⟨Z906,(R Z6309 u98 98),Z906,Z906⟩,⟨(R Z1629 u64 64),Z7400,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 Z3118 57),Z4172⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4552,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),(R Z6729 u68 68),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2195 u44 44) u47 47),(R (R (R (R Z7736 u47 47) u98 98) u99 99) u111 111),(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,Z3469⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5076,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u91 Z1378 91),(R Z6923 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u116 Z2582 116),Z3692⟩,⟨⟨(R Z773 u111 111),(R (R Z5998 u68 68) u104 104),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1531,(R Z7109 u99 99),Z1531,Z1531⟩,(R u128 (R u116 Z2890 116) 128),Z3883⟩,⟨⟨(R u27 Z954 27),(R Z6370 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1659,(R (R Z7445 u98 98) u104 104),Z1659,Z1659⟩,(R u128 Z3200 128),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4336,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u68 68),Z6510,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7517 u47 47) u111 111),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z347 u69 69),Z4696,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1230,(R Z6779 u68 68),Z1230,Z1230⟩,(R u101 Z2322 101),Z3547⟩,⟨⟨(R u10 Z677 10),Z5329,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1402 27),(R Z6972 u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u54 (R u37 Z2708 37) 54),Z3763⟩,⟨⟨Z806,Z6078,Z806,Z806⟩,⟨Z1553,Z7293,Z1553,Z1553⟩,(R u57 Z2949 57),(R (R Z4040 u8 8) u124 124)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4416,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1122 85),(R (R (R Z6582 u47 47) u99 99) u111 111),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1962 37),(R Z7634 u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3353⟩,⟨⟨(R u65 Z443 65),(R Z4788 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1251,(R Z6823 u68 68),Z1251,Z1251⟩,Z2374,Z3596⟩,⟨⟨Z700,(R Z5400 u124 124),Z700,Z700⟩,⟨Z1496,(R Z7010 u104 104),Z1496,Z1496⟩,(R u54 (R Z2777 u38 38) 54),Z3814⟩,⟨⟨(R Z852 u21 21),Z6245,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1591 91),Z7347,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 (R u27 Z3015 27) 57),Z4116⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4500,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1170 u21 21),(R (R Z6682 u47 47) u111 111),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2117,(R (R Z7680 u47 47) u111 111),Z2117,Z2117⟩,Z3413⟩,⟨⟨(R u91 Z544 91),Z4904,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1348,(R (R (R Z6869 u47 47) u68 68) u111 111),Z1348,Z1348⟩,(R u128 (R u108 Z2480 108) 128),Z3642⟩,⟨⟨Z732,(R Z5966 u68 68),Z732,Z732⟩,⟨Z1516,Z7076,Z1516,Z1516⟩,Z2850,Z3861⟩,⟨⟨Z924,(R Z6315 u99 99),Z924,Z924⟩,⟨Z1640,Z7405,Z1640,Z1640⟩,(R u121 Z3144 121),Z4188⟩⟩,⟨⟨⟨Z285,Z4608,Z285,Z285⟩,⟨Z1201,(R Z6737 u68 68),Z1201,Z1201⟩,⟨(R u108 (R u100 Z2258 100) 108),(R (R Z7746 u98 98) u104 104),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,Z3479⟩,⟨⟨Z639,Z5089,Z639,Z639⟩,⟨(R u91 Z1382 91),Z6932,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2616 u52 52),Z3716⟩,⟨⟨Z777,(R (R (R Z6009 u47 47) u68 68) u111 111),Z777,Z777⟩,⟨Z1535,(R Z7119 u99 99),Z1535,Z1535⟩,(R u57 Z2924 57),(R Z3976 u8 8)⟩,⟨⟨(R u91 Z980 91),Z6394,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7455 u99 99),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z3233 u64 64),Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6526,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R (R (R Z7526 u47 47) u98 98) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R Z352 u69 69),(R Z4712 u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1235,(R (R Z6785 u68 68) u104 104),Z1235,Z1235⟩,Z2335,Z3566⟩,⟨⟨Z681,Z5345,Z681,Z681⟩,⟨(R u91 Z1422 91),(R Z6982 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3780⟩,⟨⟨Z815,(R (R Z6083 u47 47) u111 111),Z815,Z815⟩,⟨(R u27 Z1560 27),(R (R Z7302 u47 47) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2953 57),Z4060⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4436,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 Z1127 85),(R Z6606 u104 104),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2000 101),(R (R Z7644 u98 98) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3373⟩,⟨⟨(R u10 Z471 10),(R Z4802 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6837 u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2378,Z3613⟩,⟨⟨Z707,Z5437,Z707,Z707⟩,⟨Z1503,(R (R Z7029 u47 47) u111 111),Z1503,Z1503⟩,Z2807,Z3820⟩,⟨⟨Z883,(R Z6254 u98 98),Z883,Z883⟩,⟨(R u91 Z1598 91),(R (R (R Z7365 u47 47) u99 99) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4136⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4520,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1178 85),(R Z6717 u68 68),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u10 Z2135 10),(R Z7695 u98 98),(R u10 Z2135 10),(R u10 Z2135 10)⟩,Z3437⟩,⟨⟨Z565,Z4925,Z565,Z565⟩,⟨(R Z1356 u74 74),Z6887,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2537,Z3663⟩,⟨⟨(R Z749 u47 47),(R Z5982 u68 68),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1521,Z7084,Z1521,Z1521⟩,Z2856,Z3866⟩,⟨⟨Z932,Z6341,Z932,Z932⟩,⟨Z1646,(R Z7425 u99 99),Z1646,Z1646⟩,(R u54 Z3176 54),Z4208⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4644,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1208,(R Z6742 u68 68),Z1208,Z1208⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R (R (R Z7771 u47 47) u99 99) u104 104) u111 111),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3495⟩,⟨⟨Z647,(R Z5145 u124 124),Z647,Z647⟩,⟨(R u91 Z1387 91),(R Z6937 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 (R u100 Z2676 100) 116),Z3722⟩,⟨⟨Z783,Z6030,Z783,Z783⟩,⟨Z1539,(R (R (R Z7132 u47 47) u98 98) u111 111),Z1539,Z1539⟩,(R u121 Z2930 121),(R Z3992 u8 8)⟩,⟨⟨Z995,(R Z6456 u98 98),Z995,Z995⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7466 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u128 Z3246 128),Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4304 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1013 u52 52),(R (R Z6473 u47 47) u111 111),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1788 u36 36),(R Z7503 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u128 Z3298 128)⟩,⟨⟨(R Z322 u8 8),(R Z4664 u124 124),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1219,(R Z6767 u68 68),Z1219,Z1219⟩,⟨(R u37 Z2294 37),(R (R (R Z7803 u47 47) u104 104) u111 111),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3514⟩,⟨⟨(R Z670 u69 69),Z5211,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1394,Z6947,Z1394,Z1394⟩,(R u116 (R u100 Z2685 100) 116),Z3743⟩,⟨⟨Z793,Z6046,Z793,Z793⟩,⟨Z1545,(R Z7143 u99 99),Z1545,Z1545⟩,(R u121 Z2941 121),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4368,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1108 54),(R (R (R Z6550 u47 47) u98 98) u111 111),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1899 101),(R Z7540 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3322⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4732,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1241,(R (R Z6796 u68 68) u98 98),Z1241,Z1241⟩,Z2348,Z3577⟩,⟨⟨Z686,Z5356,Z686,Z686⟩,⟨Z1447,(R (R Z6993 u98 98) u104 104),Z1447,Z1447⟩,(R u54 Z2760 54),Z3787⟩,⟨⟨Z825,Z6114,Z825,Z825⟩,⟨(R u27 Z1571 27),(R (R Z7315 u47 47) u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2980 121),Z4080⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4464,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u118 118),(R (R (R Z6612 u47 47) u104 104) u111 111),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2064,(R (R (R Z7655 u47 47) u99 99) u111 111),Z2064,Z2064⟩,Z3382⟩,⟨⟨(R u10 Z481 10),(R Z4811 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6848 u68 68) u99 99) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2450,Z3620⟩,⟨⟨(R Z718 u74 74),Z5748,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1509,Z7062,Z1509,Z1509⟩,Z2824,Z3835⟩,⟨⟨Z898,(R (R Z6274 u47 47) u111 111),Z898,Z898⟩,⟨Z1618,(R (R Z7383 u47 47) u111 111),Z1618,Z1618⟩,(R u57 Z3111 57),Z4156⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4543 u124 124),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1187 85),(R (R Z6723 u68 68) u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7725 u47 47) u111 111),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z3463⟩,⟨⟨(R Z590 u44 44),Z5062,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1371 27),Z6917,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u54 Z2560 54),Z3689⟩,⟨⟨Z764,(R (R Z5990 u68 68) u98 98),Z764,Z764⟩,⟨Z1528,(R (R Z7090 u47 47) u111 111),Z1528,Z1528⟩,(R u54 Z2863 54),Z3879⟩,⟨⟨(R u27 Z941 27),(R Z6364 u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1651 128),Z7438,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z3194,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1028 116),Z6486,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1880 37),Z7510,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u128 Z3305 128)⟩,⟨⟨Z332,(R Z4684 u124 124),Z332,Z332⟩,⟨(R Z1227 u8 8),(R Z6773 u68 68),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u101 Z2310 101),Z3543⟩,⟨⟨Z674,Z5316,Z674,Z674⟩,⟨(R u27 Z1399 27),Z6953,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2700,Z3758⟩,⟨⟨(R Z803 u8 8),(R Z6064 u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1549,(R (R Z7158 u47 47) u111 111),Z1549,Z1549⟩,Z2946,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4400,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u54 Z1114 54),(R (R Z6569 u99 99) u104 104),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1958,Z7555,Z1958,Z1958⟩,Z3341⟩,⟨⟨Z406,(R Z4785 u8 8),Z406,Z406⟩,⟨Z1248,(R (R (R Z6801 u47 47) u68 68) u111 111),Z1248,Z1248⟩,(R Z2355 u38 38),Z3591⟩,⟨⟨(R u10 Z690 10),(R Z5370 u124 124),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u85 Z1481 85),(R (R Z7001 u99 99) u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u54 Z2771 54),Z3810⟩,⟨⟨Z830,(R Z6138 u104 104),Z830,Z830⟩,⟨(R u91 Z1585 91),(R (R Z7338 u47 47) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 (R u27 Z3003 27) 57),Z4104⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4484,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R (R Z6656 u47 47) u111 111),Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R Z7665 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3388⟩,⟨⟨(R u27 Z518 27),(R Z4853 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u10 Z1319 10),(R (R Z6857 u68 68) u104 104),(R u10 Z1319 10),(R u10 Z1319 10)⟩,(R u128 (R u108 Z2473 108) 128),Z3637⟩,⟨⟨Z724,(R Z5954 u68 68),Z724,Z724⟩,⟨Z1513,Z7071,Z1513,Z1513⟩,Z2831,Z3858⟩,⟨⟨Z908,(R Z6310 u98 98),Z908,Z908⟩,⟨(R Z1630 u64 64),(R Z7401 u98 98),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 Z3124 57),Z4176⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4596,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1193,(R Z6732 u68 68),Z1193,Z1193⟩,⟨(R (R Z2222 u99 99) u111 111),(R (R Z7739 u98 98) u99 99),(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,Z3470⟩,⟨⟨Z618,Z5077,Z618,Z618⟩,⟨(R u91 Z1379 91),(R Z6924 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2592 u98 98) u118 118),Z3694⟩,⟨⟨(R Z774 u111 111),(R Z6005 u68 68),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1532,Z7112,Z1532,Z1532⟩,(R u116 Z2892 116),Z3884⟩,⟨⟨(R u91 Z967 91),(R Z6371 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7447 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z3203,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1070 85),Z6512,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1889 101),(R (R Z7522 u98 98) u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z348 u69 69),(R Z4700 u124 124),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1232,(R Z6781 u68 68),Z1232,Z1232⟩,Z2329,Z3550⟩,⟨⟨(R u10 Z678 10),Z5338,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1403 27),Z6976,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2738 101),Z3764⟩,⟨⟨Z808,Z6080,Z808,Z808⟩,⟨(R u27 Z1554 27),Z7296,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2950 57),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4420,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1123 85),(R (R (R Z6583 u47 47) u99 99) u111 111),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1970 37),(R (R Z7638 u47 47) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3355⟩,⟨⟨(R u65 Z450 65),(R Z4797 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1252,(R (R (R Z6824 u47 47) u68 68) u111 111),Z1252,Z1252⟩,Z2375,Z3599⟩,⟨⟨Z701,(R Z5415 u124 124),Z701,Z701⟩,⟨Z1500,(R (R (R Z7011 u47 47) u104 104) u111 111),Z1500,Z1500⟩,(R u54 (R Z2778 u38 38) 54),Z3816⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6246,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),(R (R Z7354 u98 98) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 (R u91 Z3038 91) 121),Z4120⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4504 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1175 85),(R (R Z6684 u47 47) u111 111),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2122,(R (R Z7688 u98 98) u99 99),Z2122,Z2122⟩,Z3415⟩,⟨⟨(R u91 Z554 91),Z4905,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,(R Z6872 u68 68),Z1351,Z1351⟩,(R u57 Z2490 57),Z3644⟩,⟨⟨Z735,(R Z5969 u68 68),Z735,Z735⟩,⟨Z1518,(R (R Z7077 u47 47) u111 111),Z1518,Z1518⟩,Z2853,Z3862⟩,⟨⟨Z927,(R Z6318 u104 104),Z927,Z927⟩,⟨(R u128 Z1641 128),(R (R Z7406 u47 47) u111 111),(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z3155,Z4196⟩⟩,⟨⟨⟨Z287,(R Z4612 u124 124),Z287,Z287⟩,⟨Z1202,(R (R Z6738 u68 68) u98 98),Z1202,Z1202⟩,⟨(R u108 (R u100 Z2260 100) 108),(R (R (R Z7754 u47 47) u98 98) u111 111),(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,Z3483⟩,⟨⟨Z640,Z5113,Z640,Z640⟩,⟨(R u91 Z1383 91),Z6934,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2618 u52 52),Z3718⟩,⟨⟨Z778,(R (R (R Z6010 u47 47) u68 68) u111 111),Z778,Z778⟩,⟨Z1536,(R (R Z7123 u47 47) u111 111),Z1536,Z1536⟩,(R u57 Z2925 57),(R Z3980 u8 8)⟩,⟨⟨Z985,(R Z6453 u98 98),Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z7456 u47 47) u99 99) u111 111),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z3234 u47 47) u64 64),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4356,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6538 u98 98) u104 104),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R Z7529 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z381,Z4716,Z381,Z381⟩,⟨Z1237,(R (R (R Z6788 u47 47) u68 68) u111 111),Z1237,Z1237⟩,Z2336,Z3570⟩,⟨⟨(R u10 Z682 10),(R Z5349 u124 124),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1423 91),(R Z6983 u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3782⟩,⟨⟨Z817,(R (R Z6084 u47 47) u111 111),Z817,Z817⟩,⟨(R u27 Z1564 27),Z7305,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2954 57),Z4064⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4448,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1129 85),(R Z6608 u104 104),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7646 u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3375⟩,⟨⟨(R u10 Z472 10),(R Z4804 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6840 u68 68) u98 98) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2379,Z3614⟩,⟨⟨Z711,Z5455,Z711,Z711⟩,⟨Z1504,Z7054,Z1504,Z1504⟩,Z2811,Z3823⟩,⟨⟨Z884,(R Z6256 u98 98),Z884,Z884⟩,⟨Z1606,(R Z7368 u99 99),Z1606,Z1606⟩,(R (R Z3076 u44 44) u52 52),Z4139⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4528,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1182,(R Z6719 u68 68),Z1182,Z1182⟩,⟨(R u10 Z2137 10),(R (R (R Z7700 u47 47) u99 99) u111 111),(R u10 Z2137 10),(R u10 Z2137 10)⟩,Z3441⟩,⟨⟨(R u10 Z567 10),Z4933,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1357 u74 74),Z6889,(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2541,Z3665⟩,⟨⟨Z751,(R Z5985 u68 68),Z751,Z751⟩,⟨Z1523,(R Z7085 u98 98),Z1523,Z1523⟩,Z2857,Z3868⟩,⟨⟨Z933,Z6343,Z933,Z933⟩,⟨(R u128 Z1647 128),Z7428,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u54 Z3178 54),Z4220⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4652,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1210,(R (R (R Z6743 u47 47) u68 68) u111 111),Z1210,Z1210⟩,⟨Z2276,(R (R Z7774 u99 99) u104 104),Z2276,Z2276⟩,Z3508⟩,⟨⟨(R Z665 u69 69),Z5146,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1388 91),(R Z6938 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2677 116),Z3724⟩,⟨⟨Z784,Z6038,Z784,Z784⟩,⟨Z1540,(R Z7135 u98 98),Z1540,Z1540⟩,(R u121 Z2931 121),(R Z3996 u8 8)⟩,⟨⟨Z1000,(R Z6462 u104 104),Z1000,Z1000⟩,⟨(R (R Z1735 u36 36) u38 38),Z7477,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z3263 u111 111),Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4308,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1014 u52 52),(R (R Z6474 u47 47) u111 111),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1789 u36 36),(R Z7504 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z323 u8 8),Z4668,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1223,(R (R Z6769 u68 68) u98 98),Z1223,Z1223⟩,⟨(R u37 Z2296 37),(R Z7806 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3515⟩,⟨⟨Z671,Z5313,Z671,Z671⟩,⟨(R u27 Z1395 27),(R Z6949 u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 (R u100 Z2689 100) 116),Z3746⟩,⟨⟨Z796,Z6054,Z796,Z796⟩,⟨Z1546,(R Z7146 u104 104),Z1546,Z1546⟩,(R u121 Z2943 121),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u54 Z1110 54),(R (R (R Z6552 u47 47) u98 98) u111 111),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 Z1901 101),(R (R (R Z7541 u47 47) u104 104) u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3327⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R Z4734 u8 8),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1243,(R (R Z6797 u68 68) u99 99),Z1243,Z1243⟩,(R Z2351 u38 38),Z3578⟩,⟨⟨Z687,(R Z5360 u124 124),Z687,Z687⟩,⟨(R Z1469 u21 21),(R Z6995 u98 98),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u54 Z2764 54),Z3789⟩,⟨⟨Z826,Z6126,Z826,Z826⟩,⟨(R u27 Z1572 27),(R Z7333 u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2981 121),Z4088⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4468,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R Z6622 u104 104),Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R Z7658 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3384⟩,⟨⟨(R u10 Z482 10),(R Z4812 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6850 u68 68) u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3632⟩,⟨⟨(R Z720 u74 74),(R Z5829 u124 124),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1510,(R (R Z7063 u47 47) u111 111),Z1510,Z1510⟩,Z2827,Z3837⟩,⟨⟨Z901,Z6294,Z901,Z901⟩,⟨Z1620,(R (R Z7390 u47 47) u111 111),Z1620,Z1620⟩,(R u57 Z3112 57),Z4164⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4544 u124 124),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),(R Z6725 u68 68),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2170,(R (R (R Z7733 u98 98) u99 99) u104 104),Z2170,Z2170⟩,Z3465⟩,⟨⟨(R u108 Z598 108),Z5071,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1372 27),Z6921,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R Z2565 u52 52),Z3690⟩,⟨⟨Z771,(R (R Z5992 u68 68) u98 98),Z771,Z771⟩,⟨Z1529,Z7093,Z1529,Z1529⟩,Z2869,Z3880⟩,⟨⟨(R u27 Z945 27),(R Z6366 u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1652 128),(R (R Z7439 u47 47) u111 111),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u128 Z3196 128),Z4253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1030 116),Z6488,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1881 37),(R Z7512 u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u128 Z3306 128)⟩,⟨⟨Z334,Z4688,Z334,Z334⟩,⟨Z1228,(R (R (R Z6774 u47 47) u68 68) u111 111),Z1228,Z1228⟩,(R u101 Z2311 101),Z3545⟩,⟨⟨Z675,Z5327,Z675,Z675⟩,⟨(R u27 Z1400 27),(R (R Z6954 u47 47) u111 111),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u54 (R u37 Z2703 37) 54),Z3760⟩,⟨⟨Z804,(R Z6067 u99 99),Z804,Z804⟩,⟨Z1550,Z7161,Z1550,Z1550⟩,(R u57 Z2947 57),(R Z4033 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4404,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u54 Z1115 54),(R (R Z6571 u99 99) u104 104),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u37 Z1959 37),(R (R Z7559 u47 47) u111 111),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3351⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4786 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1249,(R Z6804 u68 68),Z1249,Z1249⟩,Z2367,Z3593⟩,⟨⟨Z691,Z5371,Z691,Z691⟩,⟨(R u85 Z1482 85),(R Z7003 u99 99),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u54 (R Z2774 u38 38) 54),Z3811⟩,⟨⟨(R u1 Z833 1),(R (R Z6150 u47 47) u111 111),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1586 91),Z7341,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 (R u27 Z3012 27) 57),Z4108⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4492,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z6666,Z1167,Z1167⟩,⟨(R u121 Z2106 121),(R (R Z7673 u47 47) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3390⟩,⟨⟨(R u27 Z522 27),(R Z4855 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u10 Z1324 10),(R (R (R (R Z6858 u47 47) u68 68) u104 104) u111 111),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u108 Z2474 108),Z3639⟩,⟨⟨Z726,(R Z5955 u68 68),Z726,Z726⟩,⟨Z1514,(R Z7072 u98 98),Z1514,Z1514⟩,Z2843,Z3859⟩,⟨⟨Z920,(R Z6311 u98 98),Z920,Z920⟩,⟨(R Z1631 u64 64),(R Z7402 u99 99),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u121 Z3132 121),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4600,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1194,(R Z6733 u68 68),Z1194,Z1194⟩,⟨(R u108 (R u100 Z2251 100) 108),(R (R Z7742 u98 98) u104 104),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,Z3472⟩,⟨⟨Z621,(R Z5085 u124 124),Z621,Z621⟩,⟨(R u91 Z1380 91),Z6926,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2594,Z3696⟩,⟨⟨(R Z775 u111 111),(R Z6006 u68 68),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1533,(R (R Z7113 u47 47) u111 111),Z1533,Z1533⟩,(R u128 (R u116 Z2903 116) 128),Z3886⟩,⟨⟨(R u91 Z971 91),Z6378,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7448 u47 47) u98 98) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z3209 u118 118),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4344,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6514 u47 47) u111 111),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1890 101),(R (R Z7523 u98 98) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z349 u69 69),Z4704,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1233,(R Z6782 u68 68),Z1233,Z1233⟩,Z2330,Z3551⟩,⟨⟨Z679,Z5340,Z679,Z679⟩,⟨(R u27 Z1404 27),(R (R Z6977 u47 47) u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2740 101),Z3775⟩,⟨⟨Z811,(R (R Z6081 u47 47) u111 111),Z811,Z811⟩,⟨(R u27 Z1558 27),(R Z7297 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2951 57),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4424,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1124 85),(R (R (R Z6584 u47 47) u99 99) u111 111),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1971 37),Z7641,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3359⟩,⟨⟨(R Z455 u74 74),(R Z4800 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1253,(R (R Z6829 u68 68) u98 98),Z1253,Z1253⟩,Z2376,Z3602⟩,⟨⟨Z705,(R Z5416 u124 124),Z705,Z705⟩,⟨Z1501,(R (R Z7022 u47 47) u111 111),Z1501,Z1501⟩,(R u54 (R Z2779 u38 38) 54),Z3817⟩,⟨⟨(R u65 Z866 65),Z6247,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R (R (R Z7357 u47 47) u98 98) u111 111),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 (R u91 Z3040 91) 121),Z4128⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4508,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u85 Z1176 85),(R Z6713 u68 68),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u10 Z2126 10),(R Z7691 u98 98),(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3417⟩,⟨⟨(R u91 Z557 91),Z4922,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1354 u74 74),(R (R (R Z6876 u47 47) u68 68) u111 111),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u57 Z2503 57),Z3645⟩,⟨⟨Z738,(R Z5970 u68 68),Z738,Z738⟩,⟨Z1519,Z7080,Z1519,Z1519⟩,Z2854,Z3863⟩,⟨⟨Z930,(R (R Z6330 u47 47) u111 111),Z930,Z930⟩,⟨(R u128 Z1642 128),Z7409,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z3158,Z4200⟩⟩,⟨⟨⟨Z288,Z4616,Z288,Z288⟩,⟨Z1205,(R (R Z6739 u68 68) u99 99),Z1205,Z1205⟩,⟨(R u108 (R u100 Z2264 100) 108),(R Z7757 u98 98),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,Z3486⟩,⟨⟨Z642,Z5139,Z642,Z642⟩,⟨(R u91 Z1384 91),Z6935,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u116 Z2621 116),Z3719⟩,⟨⟨Z780,(R (R (R Z6012 u47 47) u68 68) u111 111),Z780,Z780⟩,⟨Z1537,Z7126,Z1537,Z1537⟩,(R u57 Z2926 57),(R Z3984 u8 8)⟩,⟨⟨Z989,(R Z6454 u98 98),Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7459 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z3236 u47 47) u64 64),Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4360 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6540 u98 98) u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R (R Z7531 u99 99) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3317⟩,⟨⟨Z382,Z4720,Z382,Z382⟩,⟨Z1238,(R Z6791 u68 68),Z1238,Z1238⟩,Z2341,Z3572⟩,⟨⟨(R u10 Z683 10),Z5350,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1425 91),Z6986,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u54 Z2754 54),Z3783⟩,⟨⟨Z818,Z6094,Z818,Z818⟩,⟨(R u27 Z1565 27),(R Z7310 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2977 121),Z4068⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R (R (R Z6609 u47 47) u104 104) u111 111),Z1133,Z1133⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z7647 u47 47) u98 98) u111 111),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z3376⟩,⟨⟨(R u10 Z475 10),(R Z4807 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6842 u68 68) u98 98),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2380,Z3615⟩,⟨⟨Z712,Z5456,Z712,Z712⟩,⟨Z1505,Z7056,Z1505,Z1505⟩,Z2813,Z3824⟩,⟨⟨Z887,(R Z6262 u104 104),Z887,Z887⟩,⟨Z1608,(R Z7371 u104 104),Z1608,Z1608⟩,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4140⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4532,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1183,(R Z6720 u68 68),Z1183,Z1183⟩,⟨(R Z2138 u44 44),(R Z7703 u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3443⟩,⟨⟨(R u10 Z576 10),Z4937,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1358 u74 74),(R Z6891 u98 98),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u54 Z2547 54),Z3666⟩,⟨⟨Z752,(R Z5986 u68 68),Z752,Z752⟩,⟨Z1524,(R Z7086 u99 99),Z1524,Z1524⟩,Z2858,Z3873⟩,⟨⟨Z934,Z6354,Z934,Z934⟩,⟨(R u128 Z1648 128),(R (R Z7429 u47 47) u111 111),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R Z3181 u64 64),Z4232⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4656,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1212,(R Z6746 u68 68),Z1212,Z1212⟩,⟨(R u37 Z2281 37),(R (R (R Z7782 u47 47) u99 99) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3509⟩,⟨⟨(R Z666 u69 69),Z5163,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1389 91),Z6940,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 (R u100 Z2679 100) 116),Z3735⟩,⟨⟨Z787,Z6041,Z787,Z787⟩,⟨Z1541,(R (R Z7137 u99 99) u104 104),Z1541,Z1541⟩,(R u121 Z2934 121),(R Z4000 u8 8)⟩,⟨⟨Z1001,Z6469,Z1001,Z1001⟩,⟨(R Z1737 u38 38),(R (R Z7481 u47 47) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u128 Z3292 128),Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24370 ok24370)
