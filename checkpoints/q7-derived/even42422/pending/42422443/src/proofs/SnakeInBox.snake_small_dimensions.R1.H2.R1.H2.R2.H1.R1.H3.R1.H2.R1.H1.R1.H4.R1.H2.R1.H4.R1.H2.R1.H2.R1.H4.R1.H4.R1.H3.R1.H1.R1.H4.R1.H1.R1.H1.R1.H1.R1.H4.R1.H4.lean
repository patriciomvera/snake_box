import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19350 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9372080983420424912926) (lf 155655) (lf 155655)) (node (lf 61026184060943) (lf 81373390077966) (lf 61026184060943) (lf 61026184060943)) (node (lf 1135030266232471708) (lf 8781532972581023940640) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141303956119745)) (node (node (lf 46732801187861) (lf 1035922479812231212) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 129754184122416) (lf 3825639449) (lf 3825639449)) (node (lf 134706081079461) (lf 9445795923012080205892) (lf 134706081079461) (lf 134706081079461)) (lf 3293535)) (node (node (lf 88521223348365) (lf 1116994970223247418) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 7305703363693911605260) (lf 141300197744801) (lf 141300197744801)) (lf 1648386740367253550) (lf 8412471988117571960860)) (node (node (lf 99517413499043) (lf 1135043453861691504) (lf 99517413499043) (lf 99517413499043)) (node (lf 6510223433) (lf 8781343814799604269076) (lf 6510223433) (lf 6510223433)) (lf 13872528070710259515496) (lf 9371909845535072895004))) (node (node (node (lf 10000375941) (lf 8412580081105698816040) (lf 10000375941) (lf 10000375941)) (node (lf 3288719401) (lf 90169885884436) (lf 3288719401) (lf 3288719401)) (node (lf 53332689952801) (lf 8707863089876363362336) (lf 53332689952801) (lf 53332689952801)) (lf 3178773)) (node (node (lf 5838725143) (lf 1026916380069101614) (lf 5838725143) (lf 5838725143)) (node (lf 137451705688242) (lf 130855172161606) (lf 137451705688242) (lf 137451705688242)) (node (lf 9076870068535266164902) (lf 9445804943405474496604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023)) (node (node (lf 88521357615255) (lf 9150611986836148224064) (lf 88521357615255) (lf 88521357615255)) (node (lf 1026937276696404100) (lf 9445669791436188024844) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 111225898279995991999184944) (lf 9297933718055750565916)) (node (node (lf 6912548903) (lf 13960110160) (lf 6912548903) (lf 6912548903)) (node (lf 16443482325) (lf 7674566195271317061658) (lf 16443482325) (lf 16443482325)) (lf 8389501021) (lf 9298275991627431346204))) (node (node (node (lf 94568470126724) (lf 9150611973642008690728) (lf 94568470126724) (lf 94568470126724)) (node (lf 105564995961000) (lf 122056126218266) (lf 105564995961000) (lf 105564995961000)) (node (lf 141302345474257) (lf 8707863092075386617892) (lf 141302345474257) (lf 141302345474257)) (lf 3162411)) (node (node (lf 1270031589472165906) (lf 8486403092794760036404) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4362444829) (lf 140752387571806) (lf 4362444829) (lf 4362444829)) (lf 66527500738633) (lf 3383707)) (node (node (lf 6509830175) (lf 9150593976835685220424) (lf 6509830175) (lf 6509830175)) (node (lf 13490512069) (lf 7674566188674247294990) (lf 13490512069) (lf 13490512069)) (lf 1859795) (lf 7084387479601361141788)) (node (node (lf 101716705222821) (lf 936847138179645452) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430150857) (lf 8707745992987516633114) (lf 14430150857) (lf 14430150857)) (lf 9445881521099734106302) (lf 6862999530218191224862))) (node (node (node (lf 5436219407) (lf 837764096207568940) (lf 5436219407) (lf 5436219407)) (node (lf 1515699) (lf 96768029491236) (lf 1515699) (lf 1515699)) (node (lf 59930430971973) (lf 8781695110963702595632) (lf 59930430971973) (lf 59930430971973)) (lf 3440961)) (node (node (lf 51129237069837) (lf 9298023806540972556346) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575583) (lf 7674539165976971395084) (lf 12953575583) (lf 12953575583)) (lf 1117020815994978472) (lf 7084261378811794538524)) (node (node (lf 1008911880453079192) (lf 1026943867859796064) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 761869) (lf 7674728318260832927758) (lf 761869) (lf 761869)) (lf 16712114357) (lf 8265042150715703230492)) (node (node (lf 7315234853) (lf 1153057309863182440) (lf 7315234853) (lf 7315234853)) (node (lf 1117015867253227720) (lf 8781713113267584204826) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889590881) (lf 8412580075608140677150)))) (node (node (node (node (lf 1106053) (lf 9150359772062875484200) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 96766553096206) (lf 131403519221927) (lf 131403519221927)) (node (lf 69825498701855) (lf 8707755003485306273824) (lf 69825498701855) (lf 69825498701855)) (lf 1157563659344150720)) (node (node (lf 99516071190675) (lf 1144008871808729132) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 114362363281476) (lf 12416622761) (lf 12416622761)) (node (lf 9003056068993060733092) (lf 8560280156475442823248) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490145)) (node (node (lf 720662262378037388) (lf 9372080998813587701818) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197630113) (lf 8117450174931155845132) (lf 141300197630113) (lf 141300197630113)) (lf 70926084202605) (lf 9297915703657241051164)) (node (node (lf 125906229469349) (lf 12013633548) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728595) (lf 7674638249566820237332) (lf 1728595) (lf 1728595)) (lf 16712016057) (lf 9298167905236374257692))) (node (node (node (lf 13221666949) (lf 9298023796645367906344) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 114359142055956) (lf 35737416605737) (lf 35737416605737)) (node (lf 70925010313249) (lf 8781713116566119088160) (lf 70925010313249) (lf 70925010313249)) (lf 3375385)) (node (node (lf 10671546515) (lf 1144009971320356910) (lf 10671546515) (lf 10671546515)) (node (lf 4362559533) (lf 127557308317776) (lf 4362559533) (lf 4362559533)) (node (lf 66527500755045) (lf 9445804952201567518828) (lf 66527500755045) (lf 66527500755045)) (lf 3252619)) (node (node (lf 105014166282383) (lf 9298194946625347829824) (lf 105014166282383) (lf 105014166282383)) (node (lf 1468229559387750471) (lf 8560289126291302236172) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1007733) (lf 7822203199355556839452)) (node (node (lf 15503532199) (lf 14899634270) (lf 15503532199) (lf 15503532199)) (node (lf 134705007206597) (lf 8707583863400931000346) (lf 134705007206597) (lf 134705007206597)) (lf 141304224653533) (lf 7084306415907579953182))) (node (node (node (lf 94568470126724) (lf 1144006672785473576) (lf 94568470126724) (lf 94568470126724)) (node (lf 1482931) (lf 140747824168986) (lf 1482931) (lf 1482931)) (node (lf 15101206689) (lf 8117450194722365145136) (lf 15101206689) (lf 15101206689)) (lf 3309867)) (node (node (lf 837756402579759250) (lf 9371909858729212428340) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658630516849915559964) (lf 130857722298476) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 66528037642281) (lf 3506559)) (node (node (lf 6509830169) (lf 9298185943824139583560) (lf 6509830169) (lf 6509830169)) (node (lf 128107132035269) (lf 8781370833098833657870) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 8412553052910864777244)) (node (node (lf 1044936279962468516) (lf 1112516660705427468) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16711868617) (lf 8117504225823265783834) (lf 16711868617) (lf 16711868617)) (lf 2105473) (lf 810734801861902366))) (node (node (node (lf 5436219425) (lf 8265042159511796252716) (lf 5436219425) (lf 5436219425)) (node (lf 2023609) (lf 120957285662756) (lf 2023609) (lf 2023609)) (node (lf 59930162274341) (lf 8560226106682844512324) (lf 59930162274341) (lf 59930162274341)) (lf 3227975)) (node (node (lf 51129505521685) (lf 9150548933142830039098) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325179) (lf 8781343810401557757964) (lf 17114325179) (lf 17114325179)) (lf 139104127590573) (lf 8264852999531353325596)) (node (node (lf 15235063971) (lf 1135030259722092640) (lf 15235063971) (lf 15235063971)) (node (lf 1958097) (lf 8781532962685419290638) (lf 1958097) (lf 1958097)) (lf 16443547861) (lf 9150485866255372320796)) (node (node (lf 3020201997) (lf 87970325725196) (lf 3020201997) (lf 3020201997)) (node (lf 1117015867118911640) (lf 8560027928508030550048) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926621089889) (lf 9298023791147809767454)))) (node (node (node (node (lf 1335431) (lf 8264952085320225423400) (lf 1335431) (lf 1335431)) (node (lf 1071953480082833550) (lf 120955809267726) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 140202833862815) (lf 8707800039481580060704) (lf 140202833862815) (lf 140202833862815)) (lf 3318163)) (node (node (lf 117110136316053) (lf 9150422825756193669166) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 129755526299716) (lf 12953526425) (lf 12953526425)) (node (lf 61029942616135) (lf 8781650092559614853200) (lf 61029942616135) (lf 61029942616135)) (lf 3162479)) (node (node (lf 990879889489035404) (lf 9298122889031309770816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231053472) (lf 8191246158425383026700) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 62129856913489) (lf 6862963500321660567580)) (node (node (lf 125906229436549) (lf 12013699092) (lf 125906229436549) (lf 125906229436549)) (node (lf 51132995510293) (lf 7674737328758622568468) (lf 51132995510293) (lf 51132995510293)) (lf 8523833403) (lf 9150611967044938924060))) (node (node (node (lf 4764917767) (lf 8486403086197690269736) (lf 4764917767) (lf 4764917767)) (node (lf 91882494649641645491191848) (lf 129752305074196) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12987084341976316379168) (lf 7674728330355460833316) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3277083)) (node (node (lf 1261038683667218452) (lf 9150422829054728552500) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3959857181) (lf 122060555403356) (lf 3959857181) (lf 3959857181)) (lf 62129454243913) (lf 3449251)) (node (node (lf 8191210140627843104910) (lf 9298276011418640646208) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007083520135) (lf 8781695091172493295628) (lf 127007083520135) (lf 127007083520135)) (lf 2056437) (lf 783712104586002460)) (node (node (lf 15503581351) (lf 15839158380) (lf 15503581351) (lf 15503581351)) (node (lf 1761367) (lf 8707601877799440515098) (lf 1761367) (lf 1761367)) (lf 1139548161054703836) (lf 8264916051025648255006))) (node (node (node (lf 96217938911367) (lf 7084360466799689891884) (lf 96217938911367) (lf 96217938911367)) (node (lf 3557072917) (lf 108862389141536) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 8117504237917893689392) (lf 6913040483) (lf 6913040483)) (lf 3473717)) (node (node (lf 102265185853586) (lf 1035926877858742324) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564735) (lf 5682263784414951669772) (lf 1564735) (lf 1564735)) (lf 128108608659625) (lf 864774698855563288)) (node (node (lf 106113677910169) (lf 1117002666804641864) (lf 106113677910169) (lf 106113677910169)) (node (lf 663621) (lf 8707601871202370748430) (lf 663621) (lf 663621)) (lf 8389566565) (lf 9371783744745506291740)) (node (node (lf 163830319906850) (lf 1112497969141694478) (lf 163830319906850) (lf 163830319906850)) (node (lf 16711950549) (lf 8191345245313766752282) (lf 16711950549) (lf 16711950549)) (lf 70927023841345) (lf 7084387480700872769566))) (node (node (node (lf 5570207763) (lf 8265105209906579554348) (lf 5570207763) (lf 5570207763)) (node (lf 1564839) (lf 130852890460196) (lf 1564839) (lf 1564839)) (node (lf 130307497681093) (lf 8707854102468317904964) (lf 130307497681093) (lf 130307497681093)) (lf 3359063)) (node (node (lf 51129237020685) (lf 9298167921729048674362) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 8191075021639542636556) (lf 1581121) (lf 1581121)) (lf 138554371768492) (lf 9297870667660967264284)) (node (node (lf 55528357437477) (lf 1035953266137808996) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630351) (lf 8560280120191559106574) (lf 1630351) (lf 1630351)) (lf 1040503) (lf 8412670146501176623132)) (node (node (lf 130304007577741) (lf 108861046964236) (lf 130304007577741) (lf 130304007577741)) (node (lf 139103322218709) (lf 7231916398394055458848) (lf 139103322218709) (lf 139103322218709)) (lf 116061638510497148122693696) (lf 1008893185466564638)))) (node (node (node (node (lf 2483134469) (lf 9150422822457658785832) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 130851414065166) (lf 1450033) (lf 1450033)) (node (lf 53332690051153) (lf 8707854082677108604960) (lf 53332690051153) (lf 53332690051153)) (lf 3211535)) (node (node (lf 7822230220957885309074) (lf 8486367060699206123566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516155) (lf 120959567364166) (lf 516155) (lf 516155)) (node (lf 131407277777063) (lf 8781695135152958406748) (lf 131407277777063) (lf 131407277777063)) (lf 3285391)) (node (node (lf 52229017165847) (lf 9298167925027583557696) (lf 52229017165847) (lf 52229017165847)) (node (lf 125908377215173) (lf 8191291194421656813580) (lf 125908377215173) (lf 125908377215173)) (lf 62129856716849) (lf 8264916049926136627228)) (node (node (lf 8412526040113556504708) (lf 12013928496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832804051) (lf 9445669795834234535956) (lf 14832804051) (lf 14832804051)) (lf 139654890217658) (lf 9150620974244193681436))) (node (node (node (lf 13356032135) (lf 9298167911833444024360) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766697) (lf 107762474844186) (lf 106114751766697) (lf 106114751766697)) (node (lf 141302345490641) (lf 8707755005684329529380) (lf 141302345490641) (lf 141302345490641)) (lf 3195173)) (node (node (lf 12416458905) (lf 864790092018352180) (lf 12416458905) (lf 12416458905)) (node (lf 8389091357) (lf 140752253354076) (lf 8389091357) (lf 8389091357)) (lf 57731273269289) (lf 3219847)) (node (node (lf 2214846493) (lf 8412679177889687191624) (lf 2214846493) (lf 2214846493)) (node (lf 44535120453701) (lf 7674539167076483022862) (lf 44535120453701) (lf 44535120453701)) (lf 2056439) (lf 6862999529118679597084)) (node (node (lf 57728185999397) (lf 806229005090111500) (lf 57728185999397) (lf 57728185999397)) (node (lf 12618104419007622332438) (lf 8191147086930162090010) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 115457138711704186634747966) (lf 8486285987109820284958))) (node (node (node (lf 3288457229) (lf 810742498443296812) (lf 3288457229) (lf 3288457229)) (node (lf 1098979476296319140) (lf 127554087092256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 126459139874978) (lf 8560280138883256778800) (lf 126459139874978) (lf 126459139874978)) (lf 3244349)) (node (node (lf 2214830107) (lf 9372080995515052818484) (lf 2214830107) (lf 2214830107)) (node (lf 8523341883) (lf 8191020978444014092300) (lf 8523341883) (lf 8523341883)) (lf 1117020816129425608) (lf 9298185917435860516888)) (node (node (lf 123708011454617) (lf 1008923971792142422) (lf 123708011454617) (lf 123708011454617)) (node (lf 761925) (lf 8117360104038119899150) (lf 761925) (lf 761925)) (lf 7852564533) (lf 9298023790048298139676)) (node (node (lf 3288703013) (lf 1112516665268830288) (lf 3288703013) (lf 3288703013)) (node (lf 16711950537) (lf 8560289133987883630618) (lf 16711950537) (lf 16711950537)) (lf 70927023743073) (lf 9150422816960100646942))) (node (node (node (lf 7748434236364146507923) (lf 9371954890327439704108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023591) (lf 114361021104176) (lf 2023591) (lf 2023591)) (node (lf 130307766132901) (lf 9445732872617296904260) (lf 130307766132901) (lf 130307766132901)) (lf 3178845)) (node (node (lf 121506840682651) (lf 9298185936127558189114) (lf 121506840682651) (lf 121506840682651)) (node (lf 70922862469153) (lf 7674584201973245181964) (lf 70922862469153) (lf 70922862469153)) (lf 62129856897071) (lf 6862945485923151052828)) (node (node (lf 88255274414894044026257412) (lf 9298276031209849946212) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712209) (lf 8707908115977032499214) (lf 1712209) (lf 1712209)) (lf 2089207) (lf 9371900838335818137628)) (node (node (lf 129754184654988) (lf 127552744914956) (lf 129754184654988) (lf 129754184654988)) (node (lf 138553499295956) (lf 8117450185926272122912) (lf 138553499295956) (lf 138553499295956)) (lf 141304358772929) (lf 1026907583976079390))))) (node (node (node (node (node (lf 286727) (lf 6641602578033813061672) (lf 286727) (lf 286727)) (node (lf 7449600047) (lf 84671925010446) (lf 7449600047) (lf 7449600047)) (node (lf 1826911) (lf 9445615759235775758368) (lf 1826911) (lf 1826911)) (lf 1157564759124410592)) (node (node (lf 83417800140907063963435012) (lf 9150620983040286703660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120705081) (lf 130853695766576) (lf 8120705081) (lf 8120705081)) (node (lf 130307497435301) (lf 9445669823322025230406) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 121506840682645) (lf 1135009369001164858) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115288670369) (lf 8117360102938608271372) (lf 106115288670369) (lf 106115288670369)) (lf 17114718383) (lf 8486258964412544385052)) (node (node (lf 125906229436579) (lf 1144050653250650224) (lf 125906229436579) (lf 125906229436579)) (node (lf 7583965257) (lf 6493974571253223391252) (lf 7583965257) (lf 7583965257)) (lf 113643749955258445950943288) (lf 8412724189696705167388))) (node (node (node (lf 11074117765) (lf 8486367057400671240232) (lf 11074117765) (lf 11074117765)) (node (lf 62125695688745) (lf 96766955749396) (lf 62125695688745) (lf 62125695688745)) (node (lf 70925010329633) (lf 9445732852826087604256) (lf 70925010329633) (lf 70925010329633)) (lf 3195157)) (node (node (lf 84023517438318590189256710) (lf 9298185929530488422446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004372998078618) (lf 140750776959046) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870067985174806694) (lf 8781713150650979549278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539313)) (node (node (lf 88521357615247) (lf 9298185939426093072448) (lf 88521357615247) (lf 88521357615247)) (node (lf 125358554259588) (lf 8191345237617185357836) (lf 125358554259588) (lf 125358554259588)) (lf 111225344864161882050265136) (lf 9371720694350722990108)) (node (node (lf 11342766243) (lf 13959618640) (lf 11342766243) (lf 11342766243)) (node (lf 14832803989) (lf 8117288053041151606810) (lf 14832803989) (lf 14832803989)) (lf 114852675792889672658419804) (lf 9372062967922403770396))) (node (node (node (lf 10470137988) (lf 1035920280788975656) (lf 10470137988) (lf 10470137988)) (node (lf 105564995944616) (lf 127553684439066) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709890896033) (lf 8781713118765142343716) (lf 123709890896033) (lf 123709890896033)) (lf 3195179)) (node (node (lf 1270046982769180699) (lf 9150485879449511854132) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3557138461) (lf 129757942218856) (lf 3557138461) (lf 3557138461)) (lf 66527500738601) (lf 3408255)) (node (node (lf 53330676293663) (lf 8486529204579442917448) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027399367) (lf 8117288046444081840142) (lf 14027399367) (lf 14027399367)) (lf 1859763) (lf 7379535384781250838556)) (node (node (lf 128104984289445) (lf 1112503466565697548) (lf 128104984289445) (lf 128104984289445)) (node (lf 15101255881) (lf 7674737332057157451802) (lf 15101255881) (lf 15101255881)) (lf 9445881521099733975230) (lf 7084360459103108497438))) (node (node (node (lf 3288604685) (lf 7379562415175108132908) (lf 3288604685) (lf 3288604685)) (node (lf 1564857) (lf 107763145932836) (lf 1564857) (lf 1564857)) (node (lf 59930430971941) (lf 8560181070686570725444) (lf 59930430971941) (lf 59930430971941)) (lf 3473729)) (node (node (lf 6241361947) (lf 900822187572265018) (lf 6241361947) (lf 6241361947)) (node (lf 17114341567) (lf 8117261023746805940236) (lf 17114341567) (lf 17114341567)) (lf 1941613) (lf 7379409283991684235292)) (node (node (lf 1008911880453062808) (lf 9298185957018279116896) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 892941) (lf 8117450176030667472910) (lf 892941) (lf 892941)) (lf 16980549861) (lf 8412616103305648078876)) (node (node (lf 368653) (lf 78074720927756) (lf 368653) (lf 368653)) (node (lf 1117015867253227672) (lf 7231862355198526914592) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889590849) (lf 8486367051903113101342)))) (node (node (node (node (lf 1204357) (lf 6641611585233067819048) (lf 1204357) (lf 1204357)) (node (lf 131404458762415) (lf 107761669537806) (lf 131404458762415) (lf 131404458762415)) (node (lf 69825364418591) (lf 8117504229121800667168) (lf 69825364418591) (lf 69825364418591)) (lf 3195139)) (node (node (lf 99516339658901) (lf 9372062976718496792620) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 120959433146436) (lf 12416622745) (lf 12416622745)) (node (lf 9003074083391570215076) (lf 8707854109065387671632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 8265042170506912530496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194036617376) (lf 8560172032700990390284) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129856946257) (lf 9371702679952213475356)) (node (node (lf 125905424130181) (lf 16577036300) (lf 125905424130181) (lf 125905424130181)) (node (lf 5839167571) (lf 8117360107336654782484) (lf 5839167571) (lf 5839167571)) (lf 9445854497302812360888) (lf 9371954881531346681884))) (node (node (node (lf 13221798021) (lf 9371810772940340330536) (lf 13221798021) (lf 13221798021)) (node (lf 4362477609) (lf 120956211920916) (lf 4362477609) (lf 4362477609)) (node (lf 70925010214945) (lf 9445795903220870905888) (lf 70925010214945) (lf 70925010214945)) (lf 3408153)) (node (node (lf 10671546503) (lf 7084387492795500675124) (lf 10671546503) (lf 10671546503)) (node (lf 4362559517) (lf 129756331606096) (lf 4362559517) (lf 4362559517)) (lf 57731273498697) (lf 3375481)) (node (node (lf 7010483411371519295630) (lf 1116998268758130752) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468229558448218118) (lf 8781650055176219508748) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 958563) (lf 7895990175650529263644)) (node (node (lf 11745419427) (lf 16577708126) (lf 11745419427) (lf 11745419427)) (node (lf 121510330671253) (lf 9445453626350655242266) (lf 121510330671253) (lf 121510330671253)) (lf 139104664527069) (lf 6420241643651337650206))) (node (node (node (lf 1171471) (lf 8264925065921484406828) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 90170691190816) (lf 1532083) (lf 1532083)) (node (lf 17248821409) (lf 8191237171017337569328) (lf 17248821409) (lf 17248821409)) (lf 3326251)) (node (node (lf 86871888846994) (lf 1008905280094470196) (lf 86871888846994) (lf 86871888846994)) (node (lf 11658900736126495326236) (lf 7305550241306580729868) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 62129453998121) (lf 3178881)) (node (node (lf 6510092321) (lf 9371972920119112007752) (lf 6510092321) (lf 6510092321)) (node (lf 15638012101) (lf 7231862345302922264590) (lf 15638012101) (lf 15638012101)) (lf 8389599349) (lf 837755300114546716)) (node (node (lf 1044936280432255142) (lf 1071955127001006092) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14430052505) (lf 8191291202118238208026) (lf 14430052505) (lf 14430052505)) (lf 70927023841401) (lf 9150395795362336374814))) (node (node (node (lf 10035389090458612383756) (lf 8412616112101741101100) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 1564851) (lf 122056797306916) (lf 1564851) (lf 1564851)) (node (lf 107598678076773038304280644) (lf 8781587035567761784900) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511)) (node (node (lf 2214830093) (lf 8486511182484352008250) (lf 2214830093) (lf 2214830093)) (node (lf 12819226783) (lf 7231844329804901122060) (lf 12819226783) (lf 12819226783)) (lf 16913375460) (lf 8412426952121298173980)) (node (node (lf 1017911383462019235) (lf 1144037459111051360) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1712271) (lf 9445615749340171108366) (lf 1712271) (lf 1712271)) (lf 16443547829) (lf 9298059818845317169180)) (node (node (lf 7315234829) (lf 90169349013516) (lf 7315234829) (lf 7315234829)) (node (lf 1810525) (lf 8707601881097975398432) (lf 1810525) (lf 1810525)) (lf 70926621089857) (lf 8412616104405159706654)))) (node (node (node (node (lf 1335443) (lf 810740299420041256) (lf 1335443) (lf 1335443)) (node (lf 1071961176731410574) (lf 122055320911886) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038111) (lf 9445669802431304302624) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 117110136348821) (lf 9371783754641110941742) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 130855037943876) (lf 16711688377) (lf 16711688377)) (node (lf 108203214782563847118798886) (lf 9445732879214366670928) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211631)) (node (node (lf 1302559) (lf 8412724209487914467392) (lf 1302559) (lf 1302559)) (node (lf 1153027619828400288) (lf 8560181039900245147660) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 62129856913457) (lf 7084324429206577840156)) (node (node (lf 6641602578041397330052) (lf 12013748250) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12544308438262509879364) (lf 8117504222524730900500) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114833147) (lf 9298185919634883772444))) (node (node (node (lf 10134610055) (lf 900812291967615016) (lf 10134610055) (lf 10134610055)) (node (lf 97318524526761) (lf 130851816718356) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101321437) (lf 8117450188125295378468) (lf 15101321437) (lf 15101321437)) (lf 3293467)) (node (node (lf 88520954929301) (lf 9297996781644673400884) (lf 88520954929301) (lf 88520954929301)) (node (lf 8389091381) (lf 127558113624156) (lf 8389091381) (lf 8389091381)) (lf 62129454243881) (lf 3473785)) (node (node (lf 8191210140627843072142) (lf 9372062987713613070400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503909063) (lf 9445804899425009385484) (lf 15503909063) (lf 15503909063)) (lf 2007267) (lf 9150368772665060474908)) (node (node (lf 15503515783) (lf 15973376110) (lf 15503515783) (lf 15503515783)) (node (lf 52232641470535) (lf 7231916395095520575514) (lf 52232641470535) (lf 52232641470535)) (lf 1153060609204256988) (lf 9371720695450234617886))) (node (node (node (lf 10671480967) (lf 7379508371979579588652) (lf 10671480967) (lf 10671480967)) (node (lf 93091568007182266614972436) (lf 114359947362336) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15504023779) (lf 8191291214212866113584) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 1286173) (lf 1116991671688364084) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 6493920523659648335884) (lf 4362592303) (lf 4362592303)) (lf 136904835915977) (lf 9298023787849274884120)) (node (node (lf 123708011454623) (lf 1135017065582559304) (lf 123708011454623) (lf 123708011454623)) (node (lf 761937) (lf 7231916388498450808846) (lf 761937) (lf 761937)) (lf 8389566549) (lf 7379562406379015110684)) (node (node (lf 163831125229612) (lf 1112516661644951578) (lf 163831125229612) (lf 163831125229612)) (node (lf 15101239449) (lf 8560280126788628873242) (lf 15101239449) (lf 15101239449)) (lf 70927023808625) (lf 8264979101420431556638))) (node (node (node (lf 10403094675) (lf 9371909854331165917228) (lf 10403094675) (lf 10403094675)) (node (lf 1564823) (lf 140748495257636) (lf 1564823) (lf 1564823)) (node (lf 130307497681061) (lf 8781641078763290329156) (lf 130307497681061) (lf 130307497681061)) (lf 3408215)) (node (node (lf 6241361941) (lf 8486529196882861523002) (lf 6241361941) (lf 6241361941)) (node (lf 4362477601) (lf 8560009903114404757516) (lf 4362477601) (lf 4362477601)) (lf 138554371768492) (lf 9371657643955939688476)) (node (node (lf 55528894308389) (lf 9150621013826612281444) (lf 55528894308389) (lf 55528894308389)) (node (lf 1958111) (lf 8707854072781503954958) (lf 1958111) (lf 1958111)) (lf 974951) (lf 954848890426392604)) (node (node (lf 130303739076749) (lf 114358605185036) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709890928797) (lf 7674638256163890004000) (lf 123709890928797) (lf 123709890928797)) (lf 141304359002361) (lf 9150593953745941037086)))) (node (node (node (node (lf 2483200005) (lf 9297996775047603634216) (lf 2483200005) (lf 2483200005)) (node (lf 26941189365801) (lf 140747018862606) (lf 26941189365801) (lf 26941189365801)) (node (lf 70925010329693) (lf 8781641058972081029152) (lf 70925010329693) (lf 70925010329693)) (lf 3293455)) (node (node (lf 7822230220957683957892) (lf 864786793483468846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483355) (lf 122059079008326) (lf 483355) (lf 483355)) (node (lf 9076870068535266394310) (lf 9445777921807710224476) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309935)) (node (node (lf 52229017165839) (lf 9371954901322555981888) (lf 52229017165839) (lf 52229017165839)) (node (lf 125358554284229) (lf 8560226075896518934540) (lf 125358554284229) (lf 125358554284229)) (lf 62129722499121) (lf 8412490002516081475612)) (node (node (lf 8412526040113757855876) (lf 13154803780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14295916741) (lf 8781641052375011262484) (lf 14295916741) (lf 14295916741)) (lf 2072701) (lf 1116978477548830748))) (node (node (node (lf 891803995751956615) (lf 9371954888128416448552) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 864788446912544936) (lf 108861986488346) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101305041) (lf 8117504231320823922724) (lf 15101305041) (lf 15101305041)) (lf 3227941)) (node (node (lf 828750302635278484) (lf 9150449850652492824628) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362510381) (lf 127558247841886) (lf 4362510381) (lf 4362510381)) (lf 66528037642341) (lf 3391869)) (node (node (lf 2214846489) (lf 8412724213885960978504) (lf 2214846489) (lf 2214846489)) (node (lf 57729259987013) (lf 8117261024846317568014) (lf 57729259987013) (lf 57729259987013)) (lf 2056419) (lf 7084360458003596869660)) (node (node (lf 89464347826477860678582308) (lf 1112473779751305228) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14967038163) (lf 7674728324857902694426) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186634616894) (lf 783713204097630238))) (node (node (node (lf 5435940877) (lf 9150395803058917769260) (lf 5435940877) (lf 5435940877)) (node (lf 1098979476296319124) (lf 129753110380576) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876069) (lf 8707854091473201627184) (lf 1876069) (lf 1876069)) (lf 3277117)) (node (node (lf 1946378261) (lf 7379562422871689527354) (lf 1946378261) (lf 1946378261)) (node (lf 8523341871) (lf 8781316788803793485836) (lf 8523341871) (lf 8523341871)) (lf 1117020816129425576) (lf 1143997876692451352)) (node (node (lf 1008894837821505688) (lf 1026938370301657174) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 892997) (lf 8191147080333092323342) (lf 892997) (lf 892997)) (lf 16980582645) (lf 9371810766343270563868)) (node (node (lf 401453) (lf 1112516666074136668) (lf 401453) (lf 401453)) (node (lf 15101141145) (lf 8707863086577828479002) (lf 15101141145) (lf 15101141145)) (lf 70927023743041) (lf 9297996769550045495326))) (node (node (node (lf 1220629) (lf 8486529189186280128556) (lf 1220629) (lf 1220629)) (node (lf 9076653869361316282518) (lf 120958090969136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134705812644005) (lf 8707908145663846449220) (lf 134705812644005) (lf 134705812644005)) (lf 3162463)) (node (node (lf 86322065875085) (lf 9371972912422530613306) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268019740704) (lf 8191093036038052151308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 69826572574767) (lf 7379454319987958022172)) (node (node (lf 88255274414894044227608580) (lf 1117019159479058534) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 663625) (lf 8781695092272004923406) (lf 663625) (lf 663625)) (lf 2023655) (lf 8265105201110486532124)) (node (node (lf 1433647) (lf 129751768203276) (lf 1433647) (lf 1433647)) (node (lf 123160135106716) (lf 8191237162221244547104) (lf 123160135106716) (lf 123160135106716)) (lf 141304224751841) (lf 9298185920734395400222))))) (node (node (node (node (node (lf 286739) (lf 8486276985408123666472) (lf 286739) (lf 286739)) (node (lf 7449468943) (lf 87970459942926) (lf 7449468943) (lf 7449468943)) (node (lf 69825498701911) (lf 8117459193125526880288) (lf 69825498701911) (lf 69825498701911)) (lf 1157564759124213952)) (node (node (lf 83418980840616371454885892) (lf 1116987273641852972) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639529) (lf 140749300564016) (lf 8120639529) (lf 8120639529)) (node (lf 9003074085041039229092) (lf 9445777909713082318918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342687)) (node (node (lf 121506840682637) (lf 1144016568390123578) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695665) (lf 8707655913298387664908) (lf 141300197695665) (lf 141300197695665)) (lf 139654017630382) (lf 756690506821730332)) (node (node (lf 99517413531813) (lf 1144052852273938544) (lf 99517413531813) (lf 99517413531813)) (node (lf 7584096337) (lf 7674566191972782178324) (lf 7584096337) (lf 7584096337)) (lf 13872496543863466164280) (lf 1008892085954936860))) (node (node (node (lf 13221601413) (lf 864783494948585512) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 107762072190996) (lf 4362477615) (lf 4362477615)) (node (lf 70925010313297) (lf 8707908125872637149216) (lf 70925010313297) (lf 70925010313297)) (lf 3227925)) (node (node (lf 10671562903) (lf 1116988373153480750) (lf 10671562903) (lf 10671562903)) (node (lf 137451504287898) (lf 120960238452816) (lf 137451504287898) (lf 137451504287898)) (node (lf 1908841) (lf 8781713156148537688168) (lf 1908841) (lf 1908841)) (lf 3359091)) (node (node (lf 105014166282395) (lf 9371972915721065496640) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 8560280119092047478796) (lf 1630279) (lf 1630279)) (lf 111225898279995991730552880) (lf 6862972507520915324956)) (node (node (lf 11745435815) (lf 16577593424) (lf 11745435815) (lf 11745435815)) (node (lf 16443416773) (lf 8191075029336124031002) (lf 16443416773) (lf 16443416773)) (lf 141304224768237) (lf 9372080982320913285148))) (node (node (node (lf 11543879812) (lf 9150620980841263448104) (lf 11543879812) (lf 11543879812)) (node (lf 434227) (lf 129752707727386) (lf 434227) (lf 434227)) (node (lf 141302345474209) (lf 9445795905419894161444) (lf 141302345474209) (lf 141302345474209)) (lf 3244331)) (node (node (lf 1270046982634954770) (lf 8265105214304626065460) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8389042205) (lf 130857453863016) (lf 8389042205) (lf 8389042205)) (lf 57731139051561) (lf 3441023)) (node (node (lf 6509830173) (lf 1026930673720262728) (lf 6509830173) (lf 6509830173)) (node (lf 128107132035271) (lf 8191075022739054264334) (lf 128107132035271) (lf 128107132035271)) (lf 1728691) (lf 7822257242551085383708)) (node (node (lf 128105521225897) (lf 999897532962947084) (lf 128105521225897) (lf 128105521225897)) (node (lf 16711950551) (lf 8117459189826991996954) (lf 16711950551) (lf 16711950551)) (lf 9445881518900173848766) (lf 8412526032412612132894))) (node (node (node (lf 5436088333) (lf 864785693971841068) (lf 5436088333) (lf 5436088333)) (node (lf 1515687) (lf 108862657576996) (lf 1515687) (lf 1515687)) (node (lf 64328477483045) (lf 9445624786226239815748) (lf 64328477483045) (lf 64328477483045)) (lf 3522881)) (node (node (lf 18143888187405) (lf 9150485882748046737466) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 8191048000041778364428) (lf 12819325103) (lf 12819325103)) (lf 68727060930661) (lf 7822131141761518780444)) (node (node (lf 303139) (lf 1035951067114553440) (lf 303139) (lf 303139)) (node (lf 1712327) (lf 8560172033800502018062) (lf 1712327) (lf 1712327)) (lf 16980549845) (lf 8486403079600620503068)) (node (node (lf 3288703013) (lf 81373255860236) (lf 3288703013) (lf 3288703013)) (node (lf 1117010369560772760) (lf 8117306070738196004896) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889525345) (lf 864777997390446622)))) (node (node (node (node (lf 1335429) (lf 7084333443002902364200) (lf 1335429) (lf 1335429)) (node (lf 131403519221903) (lf 108861181181966) (lf 131403519221903) (lf 131403519221903)) (node (lf 1576329145255452702) (lf 8191291205416773091360) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 3227907)) (node (node (lf 117108525703317) (lf 9150395804158429397038) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622837) (lf 122058944790596) (lf 16711622837) (lf 16711622837)) (node (lf 9003074085041038983332) (lf 8781641085360360095824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391845)) (node (node (lf 990879889489084564) (lf 900825486107148352) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119024) (lf 9445615748240659480588) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129856946225) (lf 6420241642551826022428)) (node (node (lf 99517413499013) (lf 12013649934) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661972979858) (lf 8191147083631627206676) (lf 117661972979858) (lf 117661972979858)) (lf 2056315) (lf 8486529180390187106332))) (node (node (node (lf 1105927) (lf 8265042157312772997160) (lf 1105927) (lf 1105927)) (node (lf 7583703081) (lf 122055723565076) (lf 7583703081) (lf 7583703081)) (node (lf 12987084341976450695200) (lf 7674638258362913259556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3195163)) (node (node (lf 18143619768341) (lf 7822257255745224917044) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389140539) (lf 130855843250256) (lf 8389140539) (lf 8389140539)) (lf 57731273498665) (lf 3408249)) (node (node (lf 8191075032088930599054) (lf 1135012667536048192) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468229559387742214) (lf 9445732841830971326476) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 111830139851395718072385586) (lf 8264925057125391384604)) (node (node (lf 15503515811) (lf 15570722920) (lf 15503515811) (lf 15503515811)) (node (lf 134705007206549) (lf 7674584209669826576410) (lf 134705007206549) (lf 134705007206549)) (lf 1153060609606975708) (lf 6862963501421172195358))) (node (node (node (lf 3154370575) (lf 9371729710346070769708) (lf 3154370575) (lf 3154370575)) (node (lf 1466531) (lf 96767761055776) (lf 1466531) (lf 1466531)) (node (lf 141302345375905) (lf 8781532981377116962864) (lf 141302345375905) (lf 141302345375905)) (lf 3178801)) (node (node (lf 102265185861787) (lf 9150593965840568942644) (lf 102265185861787) (lf 102265185861787)) (node (lf 11658900732827557789724) (lf 7674485122781442850828) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 66527500509225) (lf 7084333434206809341976)) (node (node (lf 106113677910173) (lf 1035937872975020104) (lf 106113677910173) (lf 106113677910173)) (node (lf 15638077641) (lf 7674584203072756809742) (lf 15638077641) (lf 15638077641)) (lf 8121131109) (lf 9150422815860589019164)) (node (node (lf 1044936280432255140) (lf 1153019920293822476) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 16711868569) (lf 8781587012478017601562) (lf 16711868569) (lf 16711868569)) (lf 70927023841393) (lf 9297969747952281223198))) (node (node (node (lf 1543675923) (lf 900814490990870572) (lf 1543675923) (lf 1543675923)) (node (lf 1466535) (lf 127554355527716) (lf 1466535) (lf 1466535)) (node (lf 130307766132963) (lf 8191345268403510935620) (lf 130307766132963) (lf 130307766132963)) (lf 3375445)) (node (node (lf 6241394717) (lf 1008908578629353530) (lf 6241394717) (lf 6241394717)) (node (lf 17114325167) (lf 7674566187574735667212) (lf 17114325167) (lf 17114325167)) (lf 15906668716) (lf 711654510547943452)) (node (node (lf 1351717) (lf 9298276029010826690656) (lf 1351717) (lf 1351717)) (node (lf 1827015) (lf 7674737325460087685134) (lf 1827015) (lf 1827015)) (lf 16443416757) (lf 9371846795140289593372)) (node (node (lf 97318390243469) (lf 96766418878476) (lf 97318390243469) (lf 97318390243469)) (node (lf 68725987057749) (lf 8781388857392947822624) (lf 68725987057749) (lf 68725987057749)) (lf 70926620958785) (lf 900806794409476126)))) (node (node (node (node (lf 89070240841860) (lf 8486340035802906968104) (lf 89070240841860) (lf 89070240841860)) (node (lf 8781505959783715618958) (lf 127552879132686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1144037465621446814) (lf 8191345248612301635616) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 8265006131814288850990) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416524441) (lf 140750642741316) (lf 12416524441) (lf 12416524441)) (node (lf 131407277777123) (lf 9445777915210640457808) (lf 131407277777123) (lf 131407277777123)) (lf 3244399)) (node (node (lf 18144022454287) (lf 1008911877164236864) (lf 18144022454287) (lf 18144022454287)) (node (lf 1613893) (lf 9445624755439914237964) (lf 1613893) (lf 1613893)) (lf 70926084202577) (lf 7379472334386467536924)) (node (node (lf 8412526040113757855906) (lf 12013797408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12544308438262509879316) (lf 8191291198819703324692) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980598971) (lf 9371972895929856196636))) (node (node (node (lf 11208351879) (lf 9150485872852442087464) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 87971265249306) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025212065) (lf 8781532974780047196196) (lf 123710025212065) (lf 123710025212065)) (lf 3326235)) (node (node (lf 10805780631) (lf 7379562419573154644020) (lf 10805780631) (lf 10805780631)) (node (lf 3959791645) (lf 129757136912476) (lf 3959791645) (lf 3959791645)) (lf 66527500755017) (lf 3506553)) (node (node (lf 8191210140077751713934) (lf 9372081002112122585152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023044231) (lf 7674512145478718750734) (lf 127008023044231) (lf 127008023044231)) (lf 2007251) (lf 9297942725255005323292)) (node (node (lf 57727112241189) (lf 17181335680) (lf 57727112241189) (lf 57727112241189)) (node (lf 52232641372183) (lf 7674638252865355120666) (lf 52232641372183) (lf 52232641372183)) (lf 2089087) (lf 6862972508620426952734))) (node (node (node (lf 95668115988614) (lf 7822230229749414133804) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 120957017227296) (lf 134702322458773) (lf 134702322458773)) (node (lf 15369789603) (lf 8707800048277673082928) (lf 15369789603) (lf 15369789603)) (lf 3408183)) (node (node (lf 18143888236565) (lf 1135006070466281524) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592287) (lf 7674512144379207122956) (lf 4362592287) (lf 4362592287)) (lf 136904835899593) (lf 9371810764144247308312)) (node (node (lf 106113677893785) (lf 1144024264971518024) (lf 106113677893785) (lf 106113677893785)) (node (lf 893009) (lf 7305703364793423233038) (lf 893009) (lf 893009)) (lf 8389566517) (lf 864776897878818844)) (node (node (lf 163831125213218) (lf 936857586157355078) (lf 163831125213218) (lf 163831125213218)) (node (lf 16711852233) (lf 8707854079378573721626) (lf 16711852233) (lf 16711852233)) (lf 70927023808609) (lf 8412553054010376405022))) (node (node (node (lf 14161191059) (lf 1008900882047959084) (lf 14161191059) (lf 14161191059)) (node (lf 2023615) (lf 107763951239216) (lf 2023615) (lf 2023615)) (node (lf 134706081112293) (lf 9445723865418042146884) (lf 134706081112293) (lf 134706081112293)) (lf 3424599)) (node (node (lf 6241361933) (lf 1026922977138868282) (lf 6241361933) (lf 6241361933)) (node (lf 8657575985) (lf 8781370831999322030092) (lf 8657575985) (lf 8657575985)) (lf 1957999) (lf 6346436651858344083484)) (node (node (lf 88253503491431971867082756) (lf 1117018059967430756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1826959) (lf 9445723835731228196878) (lf 1826959) (lf 1826959)) (lf 974935) (lf 9150539909450900865052)) (node (node (lf 96768634421388) (lf 120955675049996) (lf 96768634421388) (lf 96768634421388)) (node (lf 139103322218653) (lf 8117360113933724549152) (lf 139103322218653) (lf 139103322218653)) (lf 141304359002337) (lf 9298167906335885885470)))) (node (node (node (node (lf 4630683653) (lf 9371783751342576058408) (lf 4630683653) (lf 4630683653)) (node (lf 3288719405) (lf 84672327663636) (lf 3288719405) (lf 3288719405)) (node (lf 53332690051105) (lf 9445723845626832846880) (lf 53332690051105) (lf 53332690051105)) (lf 3326223)) (node (node (lf 7822230220957885309060) (lf 9150449847353957941294) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1007675) (lf 127556637229126) (lf 1007675) (lf 1007675)) (node (lf 9076870068535266394278) (lf 8781713149551467921500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342703)) (node (node (lf 52228882915351) (lf 8486529200181396406336) (lf 52228882915351) (lf 52228882915351)) (node (lf 116561655931012) (lf 8707800028486463782924) (lf 116561655931012) (lf 116561655931012)) (lf 70926084153425) (lf 774704905331245084)) (node (node (lf 1368103) (lf 13289021510) (lf 1368103) (lf 1368103)) (node (lf 121510330785941) (lf 9445777882225291624468) (lf 121510330785941) (lf 121510330785941)) (lf 8658067565) (lf 1134992876326748188))) (node (node (node (lf 1155085) (lf 8486529186987256873000) (lf 1155085) (lf 1155085)) (node (lf 97318457409704) (lf 114359544709146) (lf 97318457409704) (lf 97318457409704)) (node (lf 17248821469) (lf 8781587017975575740452) (lf 17248821469) (lf 17248821469)) (lf 3260709)) (node (node (lf 32437673631771) (lf 9298023803242437673012) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362510365) (lf 129757271130206) (lf 4362510365) (lf 4362510365)) (lf 62129454227529) (lf 3416479)) (node (node (lf 35736342749209) (lf 8486511190180933402696) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729796874311) (lf 8707556835206096961550) (lf 57729796874311) (lf 57729796874311)) (lf 2056403) (lf 7379508363183486566428)) (node (node (lf 97318121824421) (lf 806232303625043980) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430134471) (lf 8117450182627737239578) (lf 14430134471) (lf 14430134471)) (lf 141304358756543) (lf 9297942726354516951070))) (node (node (node (lf 3288604687) (lf 7084387488397454164012) (lf 3288604687) (lf 3288604687)) (node (lf 1098977826827436180) (lf 130852622024736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 57731139264549) (lf 8781641067768174051376) (lf 57731139264549) (lf 57731139264549)) (lf 3350935)) (node (node (lf 51129237069845) (lf 864793390553235514) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953575611) (lf 5903651734897633214476) (lf 12953575611) (lf 12953575611)) (lf 1049465172316979368) (lf 6420178592157042720796)) (node (node (lf 8265006124671624773784) (lf 1144031961552912470) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 565261) (lf 8560081961807954444302) (lf 565261) (lf 565261)) (lf 16712114405) (lf 7822320292945868685340)) (node (node (lf 7315267629) (lf 1112516666208354398) (lf 7315267629) (lf 7315267629)) (node (lf 16711950489) (lf 9445732849527552720922) (lf 16711950489) (lf 16711950489)) (lf 70927023611969) (lf 9371783745845017919518))) (node (node (node (lf 29139004497941) (lf 1026915280557473836) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 122057602613296) (lf 4362543157) (lf 4362543157)) (node (lf 128108474179749) (lf 9445777908613570691140) (lf 128108474179749) (lf 128108474179749)) (lf 3211615)) (node (node (lf 121506572230805) (lf 1035930176393625658) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691323553) (lf 8781388846397831544844) (lf 106115691323553) (lf 106115691323553)) (lf 1648386740367253606) (lf 7822176177757792567324)) (node (node (lf 99517145063587) (lf 1135033558256975974) (lf 99517145063587) (lf 99517145063587)) (node (lf 794705) (lf 7674539170375017906196) (lf 794705) (lf 794705)) (lf 2023639) (lf 963856089681149980)) (node (node (lf 3288719375) (lf 130851279847436) (lf 3288719375) (lf 3288719375)) (node (lf 138553499295900) (lf 8560172043696106668064) (lf 138553499295900) (lf 138553499295900)) (lf 141304224751809) (lf 1035914783230836766))))) (node (node (node (node (node (lf 1161947396767268868) (lf 774711502401011752) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 97318524477583) (lf 90169483231246) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332690001951) (lf 8560181050895361425440) (lf 53332690001951) (lf 53332690001951)) (lf 1157564758855778496)) (node (node (lf 83418980840616371656237060) (lf 1135001672419770412) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526453) (lf 108864805060676) (lf 12953526453) (lf 12953526453)) (node (lf 8707908163813707907236) (lf 8191345275000580702288) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440993)) (node (node (lf 121506572181645) (lf 9372062984415078187066) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695649) (lf 7674728317161321299980) (lf 141300197695649) (lf 141300197695649)) (lf 62129856946281) (lf 9150341751067296202780)) (node (node (lf 99517145063557) (lf 9372081032898448162936) (lf 99517145063557) (lf 99517145063557)) (node (lf 15034097864) (lf 7674584206371291693076) (lf 15034097864) (lf 15034097864)) (lf 17249018089) (lf 9150593952646429409308))) (node (node (node (lf 11074183301) (lf 9150449844055423057960) (lf 11074183301) (lf 11074183301)) (node (lf 7583703087) (lf 108861583835156) (lf 7583703087) (lf 7583703087)) (node (lf 53332555735073) (lf 8781695102167609573408) (lf 53332555735073) (lf 53332555735073)) (lf 3227927)) (node (node (lf 14429659287) (lf 1135002771931398190) (lf 14429659287) (lf 14429659287)) (node (lf 4362559541) (lf 122059750096976) (lf 4362559541) (lf 4362559541)) (node (lf 62129454243941) (lf 9445795942803289505896) (lf 62129454243941) (lf 62129454243941)) (lf 3391859)) (node (node (lf 122606352326811) (lf 1035933474928508992) (lf 122606352326811) (lf 122606352326811)) (node (lf 56630687899719) (lf 8781641047976964751372) (lf 56630687899719) (lf 56630687899719)) (lf 111225898279994892218925104) (lf 7379481341585722294300)) (node (node (lf 11342766215) (lf 14765416540) (lf 11342766215) (lf 11342766215)) (node (lf 14295802005) (lf 8560009910810986151962) (lf 14295802005) (lf 14295802005)) (lf 139105067180253) (lf 6862945487022662680606))) (node (node (node (lf 11544002701) (lf 1116985074618597416) (lf 11544002701) (lf 11544002701)) (node (lf 483379) (lf 130852219371546) (lf 483379) (lf 483379)) (node (lf 17248821457) (lf 7674728336952530599984) (lf 17248821457) (lf 17248821457)) (lf 3260715)) (node (node (lf 102815008776339) (lf 9150548929844295155764) (lf 102815008776339) (lf 102815008776339)) (node (lf 8388976669) (lf 140753058660456) (lf 8388976669) (lf 8388976669)) (lf 66528037642313) (lf 3473791)) (node (node (lf 4362346521) (lf 9150611991234194735176) (lf 4362346521) (lf 4362346521)) (node (lf 14027399365) (lf 8707583856803861233678) (lf 14027399365) (lf 14027399365)) (lf 9224480056518695862450) (lf 8264979100320919928860)) (node (node (lf 1044931881915957412) (lf 1112511163147206668) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15101255833) (lf 8707755000186771390490) (lf 15101255833) (lf 15101255833)) (lf 9408965512754617893054) (lf 8486313008707584557086))) (node (node (node (lf 5436219405) (lf 9371810775139363586092) (lf 5436219405) (lf 5436219405)) (node (lf 1515671) (lf 114360215797796) (lf 1515671) (lf 1515671)) (node (lf 57731139018789) (lf 8117504248913009967172) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 2214830101) (lf 9298059835337991585850) (lf 2214830101) (lf 2214830101)) (node (lf 12819325087) (lf 8559982881516640485388) (lf 12819325087) (lf 12819325087)) (lf 68726792429613) (lf 7895918118056491204636)) (node (node (lf 11208532131) (lf 1117015860944175200) (lf 11208532131) (lf 11208532131)) (node (lf 1827025) (lf 8707745986390446866446) (lf 1827025) (lf 1827025)) (lf 16980549813) (lf 900805694897848348)) (node (node (lf 59926672416805) (lf 84671790792716) (lf 59926672416805) (lf 59926672416805)) (node (lf 1117015867253129368) (lf 8191093047033168429088) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889525313) (lf 9150449838557864919070)))) (node (node (node (node (lf 1204359) (lf 783718701655769128) (lf 1204359) (lf 1204359)) (node (lf 1071961176731410598) (lf 114358739402766) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 17114603743) (lf 8560226086891635212320) (lf 17114603743) (lf 17114603743)) (lf 3260675)) (node (node (lf 99516071190661) (lf 8264979110216524578862) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526441) (lf 127556503011396) (lf 12953526441) (lf 12953526441)) (node (lf 1892455) (lf 9445723872015111913552) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 990878240020267148) (lf 9298059838636526469184) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231119008) (lf 7674737324360576057356) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 70926084202601) (lf 6641602571436743295004)) (node (node (lf 125906229502117) (lf 16577052686) (lf 125906229502117) (lf 125906229502117)) (node (lf 1744981) (lf 7674728321559367811092) (lf 1744981) (lf 1744981)) (lf 8523849851) (lf 1026906484464451612))) (node (node (node (lf 4764852231) (lf 8412616109902717845544) (lf 4764852231) (lf 4764852231)) (node (lf 7583834161) (lf 127553281785876) (lf 7583834161) (lf 7583834161)) (node (lf 12987084341976450596896) (lf 8117360116132747804708) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3244315)) (node (node (lf 31338296188949) (lf 837768494254080052) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959857197) (lf 140751448047696) (lf 3959857197) (lf 3959857197)) (lf 66528037642343) (lf 3424633)) (node (node (lf 8191210140627843104918) (lf 1144019866925006912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430052551) (lf 8707908114877520871436) (lf 14430052551) (lf 14430052551)) (lf 2023669) (lf 8412499009715336232988)) (node (node (lf 11745419399) (lf 16577790056) (lf 11745419399) (lf 11745419399)) (node (lf 9003002017000365523092) (lf 8117306067439661121562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153060609606910172) (lf 7895981169550786134046))) (node (node (node (lf 1215997190170861574) (lf 6862999537914772619308) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466515) (lf 107762877497376) (lf 1466515) (lf 1466515)) (node (lf 9445746397716005126304) (lf 7674737344151785357360) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424565)) (node (node (lf 102265051635858) (lf 9371954894725486215220) (lf 102265051635858) (lf 102265051635858)) (node (lf 11658900736126092673052) (lf 8559928838321111941132) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 128108608659657) (lf 9297996766251510611992)) (node (node (lf 123705863954589) (lf 9150620998433449492552) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044949476249747652) (lf 8560027918612425900046) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8121131093) (lf 9297996768450533867548)) (node (node (lf 3959808045) (lf 1153057303689166860) (lf 3959808045) (lf 3959808045)) (node (lf 15101239497) (lf 9445669799132769419290) (lf 15101239497) (lf 15101239497)) (lf 70927023841377) (lf 9371756724247253647390))) (node (node (node (lf 1812111379) (lf 9150485875051465343020) (lf 1812111379) (lf 1812111379)) (node (lf 1466519) (lf 129753378816036) (lf 1466519) (lf 1466519)) (node (lf 128108474425509) (lf 8560280149878373056580) (lf 128108474425509) (lf 128108474425509)) (lf 3391829)) (node (node (lf 1946329101) (lf 9150593969139103825978) (lf 1946329101) (lf 1946329101)) (node (lf 17114325151) (lf 8117288045344570212364) (lf 17114325151) (lf 17114325151)) (lf 16913375404) (lf 9150296715071022415900)) (node (node (lf 55528088969251) (lf 9372063005305799114848) (lf 55528088969251) (lf 55528088969251)) (node (lf 1958087) (lf 9445624756539425865742) (lf 1958087) (lf 1958087)) (lf 991351) (lf 8265096193911231774748)) (node (node (lf 130304007577765) (lf 107761535320076) (lf 130304007577765) (lf 130304007577765)) (node (lf 12839492374438441811996) (lf 9445471644047699640352) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926084087873) (lf 8486511167091189219358)))) (node (node (node (node (lf 1089541) (lf 837761897184313384) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 129751902421006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843297) (lf 8560280130087163756576) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 7822122132367603810436) (lf 8412580084404233699374) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622825) (lf 114362497499206) (lf 16711622825) (lf 16711622825)) (node (lf 128108608643271) (lf 9445732885811436437596) (lf 128108608643271) (lf 128108608643271)) (lf 3260783)) (node (node (lf 52229017165851) (lf 9150593972437638709312) (lf 52229017165851) (lf 52229017165851)) (node (lf 55531042054213) (lf 8117504218126684389388) (lf 55531042054213) (lf 55531042054213)) (lf 70926084202545) (lf 7822194192156302082076)) (node (node (lf 8412490009117514285188) (lf 12013830180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12544308434414017740820) (lf 8781587009179482718228) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114816699) (lf 1035913683719208988))) (node (node (node (lf 13355835527) (lf 1008898683024703528) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783081) (lf 96767358402586) (lf 106114751783081) (lf 106114751783081)) (node (lf 17248821471) (lf 9445615761434799013924) (lf 17248821471) (lf 17248821471)) (lf 3178789)) (node (node (lf 10805780629) (lf 8486367063997741006900) (lf 10805780629) (lf 10805780629)) (node (lf 8389091373) (lf 130856648556636) (lf 8389091373) (lf 8389091373)) (lf 66527500754985) (lf 3187075)) (node (node (lf 1318945) (lf 8412670170690432434248) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 5903651735997144842254) (lf 1646665) (lf 1646665)) (lf 2007219) (lf 9371729701549977747484)) (node (node (lf 57727649128485) (lf 806225706555179020) (lf 57727649128485) (lf 57727649128485)) (node (lf 12618104422856248672278) (lf 8117360110635189665818) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023726687) (lf 7084333437505344225310))) (node (node (node (lf 2214715405) (lf 8264952087519248678956) (lf 2214715405) (lf 2214715405)) (node (lf 828761849185206420) (lf 122056528871456) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15504007331) (lf 8781587024572645507120) (lf 15504007331) (lf 15504007331)) (lf 3178813)) (node (node (lf 18143888236557) (lf 1144013269855240244) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523358271) (lf 8117234002149041668108) (lf 8523358271) (lf 8523358271)) (lf 136904835899561) (lf 1026904285441196056)) (node (node (lf 123708011454621) (lf 1144030862041284692) (lf 123708011454621) (lf 123708011454621)) (node (lf 663565) (lf 7674638246268285353998) (lf 663565) (lf 663565)) (lf 7852564565) (lf 9150449837458353291292)) (node (node (lf 1417261) (lf 1112503470458011718) (lf 1417261) (lf 1417261)) (node (lf 14295834777) (lf 8781641055673546145818) (lf 14295834777) (lf 14295834777)) (lf 70927023808577) (lf 837756399626174494))) (node (node (node (lf 14161240211) (lf 9150593961442522431532) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 108863462883376) (lf 1368215) (lf 1368215)) (node (lf 130307766132933) (lf 8781650085962545086532) (lf 130307766132933) (lf 130307766132933)) (lf 3490135)) (node (node (lf 88521223397517) (lf 9150611983537613340730) (lf 88521223397517) (lf 88521223397517)) (node (lf 8657575969) (lf 6493992581253686394892) (lf 8657575969) (lf 8657575969)) (lf 69826572574823) (lf 6420223628153316507676)) (node (node (lf 88255274378863047984037892) (lf 1144039658134306916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1958031) (lf 8707863079980758712334) (lf 1958031) (lf 1958031)) (lf 2040055) (lf 9298113862040845713436)) (node (node (lf 129754184655012) (lf 122055186694156) (lf 129754184655012) (lf 129754184655012)) (node (lf 139103053717661) (lf 8560081971703559094304) (lf 139103053717661) (lf 139103053717661)) (lf 141304359002305) (lf 9371954882630858309662)))) (node (node (node (node (lf 4630814725) (lf 8265006128515753967656) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688749) (lf 87970862596116) (lf 62125695688749) (lf 62125695688749)) (node (lf 70925010329681) (lf 8560289137286418513952) (lf 70925010329681) (lf 70925010329681)) (lf 3457297)) (node (node (lf 5838675991) (lf 8486511175887282241582) (lf 5838675991) (lf 5838675991)) (node (lf 104466155454618) (lf 129755660517446) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076843046387410583718) (lf 9445795936206219739228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457393)) (node (node (lf 52228882915343) (lf 1026926275673751616) (lf 52228882915343) (lf 52228882915343)) (node (lf 125357748953220) (lf 8781587004781436207116) (lf 125357748953220) (lf 125357748953220)) (lf 70926083956785) (lf 9150359765465805717532)) (node (node (lf 3154452519) (lf 13959299123) (lf 3154452519) (lf 3154452519)) (node (lf 14832804037) (lf 6493974574551758274586) (lf 14832804037) (lf 14832804037)) (lf 8658067549) (lf 1144000075715706908))) (node (node (node (lf 3020136461) (lf 1026913081534218280) (lf 3020136461) (lf 3020136461)) (node (lf 105564995961004) (lf 120956614574106) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101304993) (lf 8191345250811324891172) (lf 15101304993) (lf 15101304993)) (lf 3457321)) (node (node (lf 10404224882845128286226) (lf 9371810779537410097204) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8389140533) (lf 130856782774366) (lf 8389140533) (lf 8389140533)) (lf 62129454227497) (lf 3359103)) (node (node (lf 4362346527) (lf 1008916275210747976) (lf 4362346527) (lf 4362346527)) (node (lf 57729796874309) (lf 7231844330904412749838) (lf 57729796874309) (lf 57729796874309)) (lf 2056371) (lf 810733702350274588)) (node (node (lf 128104984289447) (lf 1112497969007476748) (lf 128104984289447) (lf 128104984289447)) (node (lf 9076798001593970114710) (lf 8560172040397571784730) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099734106334) (lf 9371729702649489375262))) (node (node (node (lf 5436088335) (lf 7379535393577343860780) (lf 5436088335) (lf 5436088335)) (node (lf 93696104730989123072213014) (lf 140748226822176) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 55531981545509) (lf 8781650074967428808752) (lf 55531981545509) (lf 55531981545509)) (lf 3375425)) (node (node (lf 1946378253) (lf 9150449853951027707962) (lf 1946378253) (lf 1946378253)) (node (lf 12953575599) (lf 7231817308207136849932) (lf 12953575599) (lf 12953575599)) (lf 1117020816129196200) (lf 6862900449926877265948)) (node (node (lf 1008911880453079196) (lf 8486529217773582450784) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 893021) (lf 7305793436785970806798) (lf 893021) (lf 893021)) (lf 16712114389) (lf 7896107269240841109532)) (node (node (lf 368677) (lf 1112518865902731368) (lf 368677) (lf 368677)) (node (lf 16711753881) (lf 9445777885523826507802) (lf 16711753881) (lf 16711753881)) (lf 70926889590897) (lf 8265006123018195828766))) (node (node (node (lf 46732801155093) (lf 9150611975841031946284) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 127555160834096) (lf 3825639465) (lf 3825639465)) (node (lf 134706081079493) (lf 8781713136357328388164) (lf 134706081079493) (lf 134706081079493)) (lf 3277151)) (node (node (lf 121506572230797) (lf 9150620990736868098106) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744817) (lf 7231916387398939181068) (lf 141300197744817) (lf 141300197744817)) (lf 1648379043718676526) (lf 8264898035527627112476)) (node (node (lf 125905424130211) (lf 1144040757645934694) (lf 125905424130211) (lf 125905424130211)) (node (lf 925777) (lf 8117261028144852451348) (lf 925777) (lf 925777)) (lf 2039929) (lf 9150548916650155622428)) (node (node (lf 7449485359) (lf 140746884644876) (lf 7449485359) (lf 7449485359)) (node (lf 138553297895580) (lf 8707745996286051516448) (lf 138553297895580) (lf 138553297895580)) (lf 141304224555201) (lf 1134993975838375966))))))
set_option maxRecDepth 524288 in
private def p19350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3021dbc38b076e0e5468686729afb0ba42cb82a09af700a46bcc3a7063915ce07e857287770eec1c643ad8b560eb41ff4d479a8e151a6bbc483197d35d623b8cce9ae707cc6b8c023008135be0f880469adb0e8c04c4d6b888a0ff2194c491065135a62748242812b025404b8d678ada09626b2c56b04b9358e0c981970902096a6b0c5a909dd1af60b286bc9a8f01d41c6452d8906351a04ec52d04b5026604e800b01310cae2408473065511b623a846d06570ff41fd85a71a29000e001832a9abf16a42754d5d83e233326adc02b09060c8a6acc5930b8d355e17485970b8d3556229849c9aa700cc13d4d51874e0c8a1cdc39b074a151a6a7c2fd02ce085a6a6c47909d934fe23b84ec9a53008c0f68040997709ec055c0a90156005265cc125019e19746944caf809e32ec0e84cad820a011a2b4c569075d05ee0b281d0810b006c0bd808508b60e3c19146bd840a074235dc16700291ae601483228d6f01bc06246a989220caa353c32b09fe1a86341866a8d2300a41d58322892b125422c457380e6025a249c57309250ede2ba83b68b7715d465c45838ade160a2c2c56f0b090ee62ba83b88ae315c42dd45b98ae216e2345c4a9195d094e2548cac848b0914129465d849634fa325c65d0c9518d632e86348c3b197430e460b8d72182a31cc6b90c7119de34586768c3f1a8430f468d8d7a1a9a33dc6bd0d7519a635e868c81471aa4051460d8d52183232ac6a90cd1189e35b86908c1f1adc33d425f8caa097a051c6270145001e30780068c17182c003460d8c1a001a696c0f70085346616d8d2c99cf15e46734cff852e3462664c57b19fd33062bd8cc8839b15ec0e645bf8af216fa2e3c5790b8d17062bc85c08b1715dc2c545c58af2171203cc24f00f1096e124825a893f15ec24f4cb38af632ca251c57b0945126e2bd849a995715ec655449d8af61272250c57b094105ae126816a877f15f41df4699881a1a5c33fc6990cfd1a6e21f8d3c8d071a0c34d4ba1873e0c8a5bec5b70a0114b601381968337097c2968cc10ca906560cd800d03292bb657680eb16f92bb657680df1741352e30886329a8318146a086068c5b1ae43164cc787d2138466384d89a93138426f84530945351e015831e964700ec00a4aef95de2c8c0718ae495df037c07a8bd095c70d341c34add95ba03ac06c80ed15c52b7657780f501c62b72577caef01be2e8a151c24b05451ac61d183f88543092c150468f8d621a3a69dc4331a751a9e353852c979f0a6c5e74d458022065a5bec0d915c11a1e06c80e716f9188e35c86228c4b1aa431246758d5e1a1a337c6b10ce918ae315866e96db040c1fd4b0f961e01645b64d438a6614ec2d84d418ab616c269fc59505410b2e16586418c821adc32b465b8d32196a69ec39f07f534ee1d183fa9a73009423e831e9a6f01cc0654d35820a010a318c6990c610c1e180830704f534ce127824d0029012600580489a6300a41d5831c9a5f00ac1904cfd8af20ba467e45c38af2170a696c58f0ae2173427d85b89a570924045828b04b50a7e125829e9a5310fc1fe4d0784ce098c09a429f85ce0a7a35fcd070d7d349e32f86c18d821afa692c577052e162a691c11f018134860ab83108c9f1ac43274d1f830a07d268ec40b0276295a68dc30f04e602ea67dc577052e33ea68cc57709ae162a68bc57719f534561cc85469a2702dc04a4d11834a085a4d6c9ad04f5343e2bc85930b7d343635e866e9a1727d406e89e69a130b8418745658aca16b2683c6c10d5518fe350863e8d5f1ac43574d058ac616b2681c56717490976124825c99e318fc35086b2974b0924143825a82630194678412d825a09cc098466585362e92309c6130cc9340602d8a288d4b10ec1fd40d7948627e406b8a588ce315dc2b0828d0b1518ae35e862a8c2b1854352852c8c5319c43144cff88a6127a193c4b9064e2a7267ec5970b85194e30a865304bd33ee2ad858a99f32a5c19d8aa88d3f1a8434f4cf794ba01944fe4cf58a7e09ea679c29b147933c602d8a0499df047c51a4ced840a284a12cc24904b133ae02d89ec99d327cc02c8a788ce31b043384ce78b261702109c05b1419084610882710425339621f80b70206058a2d9c24b054214e413d42578492095a2d7c5b30a6216ba152c24b0b2a0a92242c5630b6214ec242482b84960a7a246c5650b61121e2bd81ad08ae1272189c4870a661232188c31304c60c42413c82b103e17544134ce3923625ac2f5896e99c3098c13881c8930324ac4c085d11305337e0828cdd804a010a66dc295039533660808cd6811b023466bc02100850c1618282ff04f533560f980230089334e138830c99a300840838042999f009418f4ccd804a0112169c2d305b61b52665c1ed008907360d484a0838f071c13281cc999306c4229849c998f0a5465b46498d6e1902308c6110c9133161b4836b042d190e35c8642997732ec3214cc383fe074200fc01f036e119c0bb4cc18d7a1a9a65fc1ef09d9185e35b8616997b18b465dc6b90c3118ee354863a8d131a2c3444cb987160eda65bc57b035209ea65ac17f031600520a1c2d502860bea659c1b1094532c6657897b097e2112657c4a7095a211a656c4a709562542655c1a90939257e655895f095e2582655c4bb095225920dfc1c5037e09ea2c0c56f0b01) (ReplayFast.packedGroup 6 0x32ce65984de981f016c02b8c0e9ccf0afc39e4d4780b6399a1d6c3ad07fe169c6a3421784f2085a70dc1031c3539ee08b8b389cf319742754e7785ba09026e3c117167920ee08f8dc6903f20dc41d85db103d064e0c9823d04860b7c18282909ce708247394e758af615dc26f4193849209340c94e73841609ea738c34d1c4139be1a68de49caf092472b4e6d87b61002735c05b143539a65078e6780ae294a551caaf06722a8a64ac53104b9142e2858c949ccb093c12580d09cc70c2411f4e618b6e2ab268dc2851a35397e02d8a18992b141c2848c94935b26bc4d6446988d211845364e4b816e040c1d18e4b02b938b60058e2c8c0b0d346e1444d889a0e1a23dc65d1afa18120cac47b0ace065268ac3a11a2939762c384e08d6310ec358415d887e0e8c2004099816e10fc081840102ba382404c4e5b81f238ca33dc06314a5168e0b4801484bf168c33d825e9cb301945264e57850e09ea72acd2d0016048c07b80ca9ca715f42bc84148b13162413d4e5186ea27da6e2c1231b89393e048825b0ace1002726c2df06190f9e2bb83e69c97381c04c4e4985be083a720c3511c81391e17a8c129c8b0b8c2e24e31822e10325f4c0d9053638c230ac58709b50ed630a86aa814711a42308be8806301b401880ad076a028a578c37515e10b9e248894c815302a41734e399c722962721c069132939061ad8aaa81f70e8c07d4e3f80d229da71ec0ff07fd38ee07f80cc99f310f41fe42e785ce031c097433f99f20cfc19c8a9c9c7301a453f4e3787fe0f3c1fe41838322060a71ac875109613ec43c434599660d1424e4e338246033250ec0df01de28720e2c303038a090a611c33914a1106620c8425184538c608b80c29c5f093c12580ce992f10842158c969c5b19740674e2b85ba1972714c56b04b1389e298853b091136862bd8da0851f08f411f828f039137de24888458a1e16dc4bf471383b637da155c713055520d642288349c4b07bc6a64d8185c236026fcc2d91bf1365e0148d969c47037435b4cff804a0c722aec55d19fd027604e81949c4310ec1c34e1f85be0852221c443070d387620d8dc682bf049417e815e9c3710d41fd4e19804a010270bc0fd1a6d385631d86449b53022400a40fb820e01cc6d480fa8b2f03542cb44f183e613c2709c347199d35460148d509bcf11dc6f3469b81f21a6a708c34908ee0c7a707c025073e0c72706c06f197936060a882908d7701cc064403980721aea2ddc4070b7502462b680911b01160e14285829c170bac10b4d279a4e15c2704c2871c0f159c12c4e0581160422701c29b14692cde14d8b369c030bb42e24dff8b1e15c26fec64903a537ee13b82169bf316442b84dd7851a158412c4d2385ca20aa65ec11f1a4632f46eb4df7853603146a58db88be30bd42cf85f09beb03fc0204cc382ca330a6f9c28b04ad04f601786a8817f02fc09e82c89a8b00246a24df189fe192e325869c8c67114c24d46118c6618440ea40c58536038c0624def8512095a6f6c48108e6151a6f5c05f142d37a623c81f309d9379e1a5839f0635379622383869bc711e427945bb814216ea6f0c36506ce0efa6efc5b709f9217614d885c8e1f09440f2870e9ba300941914d1b8376161667885848ca306ec328824496cf102c05083b685230a4418746698b0a19a4356417182e205cc1674b4f8522346a5a5c115017d104620888ab85de1712437c86f16962d3c2308b5090df21bc233846916f121be5b3846316c9214601583228e270b0416182b511550af615e82ab0e1e0a9c38942ab857a0aac1588850906b374441a84af106121ae0f784ee909f21b443584bb10dd0af6388884f057a2172434cddf10ea0e0c4344ddf87020e144364dd59baa2a226eec02f13e136ee6dd8ce999d633a26edca0b1bb3018453a4b1b9bb22c6c1a88b0a9bb30d741ab8c689baf00bc0274dd5867e0cf45434dcf927620b425f893e99d701846754dcd9b9e37326e9c4b70f2d374626484b3129d211625884c7099621123f6c0db0e0102f64718767017a1fb26e7cdcf1ba2132c25e88409ba3373c42384c512e9373e26384cd098220fa6e6cdcd1b9e251426189509b9f12fc26489469b9b20cc41a84bb105d372e07f804307fa37260058da7819e369c0654dc78b6e103214ac2950391371607c80ca9b8711241c34cb99972032a6e0c54d0b0136fe0d8849c9b7b005469981ab04f50b6e16d85b89b77278c5048067141d36e60ff81d29b6f04141fd4db58b1e16e26d9c5671a5536c62c985c29b5f169c1fc4ba180562e826d6c2ef0b8d366621e8d989b5703fc0234ccb8046332a328c63f0ca136466c88d369b53033c1ff8da785ce19726d2c0f907f5368e0108107008103ee07d8d36817304146b740b5817202d413d4da18aee136a6cfc4770d2136760e181ef048511f6015847d0645182e0b2860a9b370c241214d998b520fe25d0c483174105de0b281769b2715ac6c94d97874e0d2c18e4d95804203ec0214d3b820e34ea6c9c18f04b119e60fe81d08ce703fc021460f8c1e19e22cbc06f0ce50ba62cb82e90b81364617380ce9b1f07c40224d8d840a32ba6c5c47108fe151a30dc6830c3536261cf83410639361e07f8cdc800f18c40034d85804a332a6c1c43307f13606145825a9aff03f403980ce8307060c00a4673822e)) (q (ReplayFast.packedGroup 6 0x6662d48cf882bb339408181991c1205722f7cdd11c3213a41ff448d890a1234191445d853637f432b82c8857b1e7c3cd85d50f090aae15e82ab08ba1ce4154873a88bb0aec1578740845f08bc22e89170bb625ba22ec5d90bde24ca117c5eb0bd2174c48d415f81fe10fc69a83fd02be38b2080c101045e089c4064101901e08944124007800e266c1ae8100875f0dc41a74199820602dc6b641019312001c4cd81710202117403083af033226c21d7c1010a6e15141d789b1132233541248999132e18344d3445d8a8a14dc0b88007020226c40cc83af19aa11744cd460d83e2077c128839110a911761258249132226344cb89a71caa09441c88993053622b20ccc17119aa092c124845d020a265c4c8899304a20a6c06d87388203008408086ae800f05c40038357131233644c8400786ae26c40b88989049a066466f8cdd005a265c07b81650036269c4c9829b000d031603781650c1a18bc062400780de001c71146af8492093c68946a981f238ba34bc34b1a7102be23b80ae8d23171c301468588ee13aa33fc02f195d05c67218170857f0afc15688ae833300940f9819882e305c44c6805f132919b631d817482e326641bc899506ee0dc40b8424d804a34ca0ccc24d0492120c0cc466b84a2077c42944fd85361eb2238c34b1ae905c64d981711339117607f8e2e88430d841ae8c66872700041c9440d991e107464943b1853a00041d6c371072701944f8429d80020dc454b4001800205c414e80211b1e294c194c35514b50a760b889e906ae294a0b8c00102e233440108d8f03730a741aa862282e300043368171066e35ea0b8c66d000205c40dc806501ca27e434883ab0a2212444c4898b06aa27ec238837513ee3a1c21089ff0b6e0e4c335868106520ec41d6840d01fa045c4f343938d06377a0dcc065037203920b8c66d000227cc1c980711552124419284f507561a44319817114ce0d8c5558375154e07a46cc8aaf0a1e108c2db84fd0d2a1a5c32a867f0d521034016811308ba01520b8c691090605c21c9c9f300da0e4c336ce9100ca3a442cbc35113dd13761ad89ee874f00a41d3834b06410e4e00081b9869634c2056c35d162d000600081b9015a0e4c52d81f1199a11961a88a4e815b02b40dc8001072611941a884dd0b2e33740128ccd01a6075c0f880bf148a19cc311c3531569165e54881f1008e165c310c3531515165e06980ff1d2628e2232c35108c913765188d5d144911965318d5d14dd0e4e1aa81b884bf006c0b289ba837328a4056800107262a940dc8ccd03e2097a1c9ca53015a0e4c00043b382ca3a321c9ca6703723a5466e429d954a097e1af8aaa84070e7c1a58cfe83731ff453340ad99960006056800113e505e61458e4e800302b40008179036b0d74544417986c22a945d0817186c62aaa056c35100020d5c4f780ad01e3356c1cf80e586a627d2000c0e500020c543fe835100030004072ca67149601944f540af86961372043c39f1b31020e3578dc08033045c744859680033a6400c800101ca021c50f89e914aa03c419284f50222094404180af14b10396043806513ea2794074832509ea0444128808313f202be24885110f2e1cfc250826504ad020e1a5847701ca1cf41c1873e80033a6400c8087015e0e7c01889e513d239444fc833d0a22124419284f508420ecc4ff85b70d0a13f409d86930d2a188c32a8001010503966eb825d04ae0a2426d853304ca128a057c3570031021e0568363010d02b61aa89fa810f019452d40199d3227cc74d801900e327cc036c361154900c61a58477063500665558a5311a20e7c5558a2904a23a741a58df114520394554849103d22aac00c806d145202bc056849104a207a41f58aab01ca00644cf89a302ca3a0431b865702f205d409d814708ca12fc0da803102e20b246ef8299053a097a036caa9145209441f5899f1346059474086210c6e021c041817902ea155c038806d097e06d40dc839302f619b410186529d03189c6cc8e81155d3a7619284f5063611dc23f86331552097424888c091a328a419284f5066e0e7c18d847708fe18cc55484911b322abc287825d04a2234274dc36313e53a665448a4f00ca27ba3fec7fd15123a647484e8d80de0a6c30686451d193a3e0ef8e8e9d33294c55581f1008e01140108a291d2a3a5e1ac8aa49d2b034c07f8a3d1d27077c05fc25100de0a6c74686450c8e1894318865b017e020a748ca8906ba27ca747c29b1d191ff61ad87fc9be30dd455347fd86d62a220ddc285037507462b3825c800713fc34986950c86195400181d08d6f352c35b469987ea13ba342c4210b6e1a6231ac6350d09000600086a888bb22043fe8235027e249a1d9c5a9087a13ac319896482f737c40bd419b897e05d2018c25102ca1a4c34a86390c861954018817902ea05ec0ea832908ca11740dc81b504060a741d9819a8107006c073825101053a360b281d49d17036c14d816503be184435b49bb84a205e20bbc1e102ed26e64dd89b904f53a26316867d08191a6634c84fc962f0d441ac8b1696ff16dc28a841f087e25aa07ac309088a058a06fc0df01ea2dfa743c3a31b313a1615080d09d0714441734e818a1e377a64bc427192d321e2148c8699eb14e467a4e7f873a01d404b4951906a25444a684b7106539f60e081bd04f5) (ReplayFast.packedGroup 6 0x297a16bc8b30f9a04fc43942d585aa23542ed88d885ab0b4c2ed82a712110b4e153890284ff00840228233046a09fa122c021008a08cc11a824504ff0d341b2836909c20b6422984de848b0d9c0358021008a08d4119882900f608646658dd7117a09141b5838706d2365466c812d0fd239bc700893507ba0f143698d1d1221091613f84a509aa134c49189290ab21942035c0211b2a01146688d8f199633642d7836700d60b541228e6f009604b46a185af03ae121416b82d306d20d9424d848d0bee08e42fe8345196225ca246c7e3009a2262169c369091e16bc6a1848505ae075c16985f7047217f41b283450d1612321a2c04b025a198c53642d3890a012c09682190cfe0d142538a6d05a6227402687e685a7012c09685af0b920de42f985fb070e35041b283df0b1a0b4c30f81490cae1f7a1a2c897009a1f8216bc5c9054a075c10c8379046a08cc1b487b3068a0b5c6eb836509f216c448f84ad104913e6025812d14da198430f42d7925624cc46f85b105ad0d16025812d1b7e249c411891d0fc612fc32b8a6d06ca187a122c0211b1e33446a182d500d6011466584f9046a08cc1228485068a1b341b48dbf1046247425f865e8d9b12141a285b10cbf0dac2b842d789ee0b5a2d8c4b3094e20821a2cd430b5e24ac48f88250bf60e1c1b4836b068a15c4256892689f30b540358cd10042363c12280211b1e33446a184f906ca0da424d44f986d60da46658cd10042363c24285af06ce01146ca8cd9025a15c427c873910dd13e624685f30bfa17ec49288970fc2247c48984fb02822d22246c975124225cc11c848b8966210216ac06b19a200846c78367008a36546658cd905aa12141b4848b0b621234299856706ca126c27c836b10de15c421c8239123e12bc48e44f9890a012c09684f904661b4421c865e89f3012c09684850d9a13e432fcc2506b62ff227cc6cd09f2197a368c235046610e453686618cae1ea43f081730f8513e62d786cd0cae19842fb867f0f6e13e43f146cd887208e433f84af0976247233fc7e5009a226a245c369199633440108d8f05aa12141b3804503ae365466c853b0b26122c11a823906d60d94096849b087229b42b886638c3e198632b864f0cbf32941af8c988c9f08143274657823604545ec464f8f7e1ee427b87ba8c3f307c5d38c27180e047c0b28607840a19fa2b8cb7106be2de221cc4390ae220fc25488428ae3130c25b89708917164c66880211b1e15fc3eb44618986264221cc4c9095e12ec41e42d38daa1b3436882d313450b66659824085af0b642c8852480d701ac16accd10042363c122ce6f0b5d01ae035857f05e233440108d8f0b5e09142d885930f950916035857f05e233440108d8f0b5e332c298824506ce181c1b485c70f6609f6138826303920902122c0211b1e334422385ae828711845f5846717fd01ae66880211b1e16bc2e48d95054a010c069804503ae332c66c807b007a050c21c85b10a7616342c987d90bf6375c1b3838706d20dac245806b048a04fc16a827d119e102c1e488c485ab2d14332804d1bfa195c166427d8792295c20484071191091601e807b19b200840228d95054a33446c785af0b9216c429d858d0b2617ec1b3838706d20dac1b28ccb091601ac0968dd704320de43e787c10f8a0b642c3849b0f8e129c58b406b825a01ac153827d04321f543e987dd0ab2052c16b82fb0cc2197c32786c1048a16e40b984fb0f4e08cc3da406b84fa08641bc82d5027e0bec15386610cbe198c32786c10c3e01ac026857111f6224c2ac8233048a05cc40e45718b7215c427b8409111e0d1447547d98b260bc466880211b1e1f5e2d787cb888e181a2fac36b025910e615285af0a6a152429885630ab6159c3e588b111ee10e40a5844711dd10e613e82f10b5e172410c8379007a17d46a0890708720b5c17d86610cc6193c30f824500d605cc0258819025a08cc3ec804d112117d62fa836711de0da41b585c70f6636b413988910fb237840268bab11d11f2e2b3855b0a6214d42d782a70fae17d41b388cd06d20dac0a585c70f6636b4139888d0f96378402688c71757101c5a247d785e2111c6a047c99752047c610446188c2118c5f14143854a050c2ad856712020a9c46941438b5e111c2d885930b1a0bc42d782a519960d9c303836b1bae04b40a188af11ae232c3e4814b081219920a1c5c9043209f415387d7120a23b416a81430812349a245c5b10a7612141a4848a962f13dc29249bb8b22268e27d85258b7214944cfc69f0d8d267614d8bde932f20ac1728e7688af06b422b816a932305cc536465182e60684328498785c20c324c0c2891c0d21ce14d8baa90e30924144827a8f670bb46ac47b18bae176c42347af8f5e21c43d8840b10f11ebe43987af080a1eca439c407081221ca3a0c7ad13021d0449747ad8b6a1eb233dc0670cf5109e0338e5881330e8c04c4419884e10621a2c1b1068910d621a8db692df0764661407380e63642210c357084124c61028cbc91a307dc66648ad804a384239cc0290e7121561a38e0e8d4304f435084ff8a0e124427f480d8e8226043fec7410ff91eb640689810e821eb2406c5d30bb6173449847fd8bce261a3a0c5eb0bae1d023d6c5d30b9624b23a0c5e313091ce61a38d788d5f0e8c21d862f81fa0fea306c5a91ad5))) (q (q (ReplayFast.packedGroup 6 0x5160a0866482732bb409889e9028a04e43f844ad88b612b426084bb109e238c15a8766895b116c25684bd110a24040e788a4895b213c3b482b511c9073614580bb011212942fa8253039a0ddc591425384a612b44a784bb129917d614580bb01120d3c1b58b228ae3116c22b809110a217d422d8457094a17ec0c084370ae2069c1a2833100760dac1a745718ae211522fdc57108ae17ec01384548bf7115c22d819702ce15c42fd829104ea064a2fdc45b04920c142bd84368beb116c6e640df81be342c56880e315ad037e07780de8be7115c1458181031a10dc2bd8e5703660d1427c8014858f0b1c2d9c6f90e120adc37a42c7882a2bbc3d782c7056a206a2b8c15502a20bf422d845701520a2c21b857b1cae06c40b381b3047a06341a28015019a13e612d853500f1123e15e850f0a3a324222bc48f08ad135626a84f912e2131c4b944f9896a12c44ba44d5928e250c2578944895b12f4260897a88af0a2c25281c91be60a2c12c85331bae38a42528437093e37341988457034d123e1458df30112023c6eb8e2903460d1421b448d8f3212b4383448b8e8e1d342ea875088731e4c3a482b70e350d160d6834481530a2c16e80a9091a096221bc439196225d42458972868b06cc0d34327867e2a3a063c35d151d02a616e828b0492123c148830b09f2135432e8d7d054220ac29c853119ea031c73e825b011e00e42b88345006a06cc0548437064e180c2c383671a5216c64fc85a1981e28522c6c1bb0a961632255cb2506ba31ba193c4370c060f341ef823d031e12fc19384c5108612ac41944c5895a13144a64327897e12944ad883f128a0c9c4b844bf897e168425984cb1285168625f882f096220f225fc4a7097e12f4418434585160b74150853104b60d140d3458d99e216022b8c28b05ba0a8467a853104b60d142acc1af034d13e62468d2a89ab0a2c16e82a1105614c469b825a83d707ac2d08720891f02dc24744d389a613543bd840b0f15135620484070f01134e37486e7080a1bca103c035040e0152247c28b05ba096c246c5310541121601a80548723168407983910eed115614580ba81530b741a28151026602a401a8015004e02ea1a2c1670b650b660c18e28834f023c6d441a3834e068a16bc02300850b261d18e1a853f008c69a427f81fe07c40248da709dd07560c289808347068c00a416f82ca0a6c22e82c9044219b432c414794d22acc0db8a7a80d70754035816f0b4233640108d8f19a2365402281d70086034c0a38ccb06ce09fc1ad8739186509fe558824585362fa40b2861083ab01ac0b785a119b200846c78cd11b2a01140eb804301a6051c6658baf06ce2f440ea836b167507560b2811b06d20d945eb8607178905be0108d8f19a2365402180d300d6336402281d7028e332c0eb836506d60d9c1b4816f000a05945d88c4316a230e44988c4082df0dac1b381d5048a05bc08a8b76848b2f6c08d8b3c83ab0d941b5836903aa2f1c5f08607167907561b5836706d20a6c0b78c4119462ddc0618d4b0d7905be14d861117d1051e665814717d62ea40b2836718420da41b5836518522d1c604802f040a047c6574147999616845f28ba306ce059414d8c1503aa191c31880c3023e0dac5a14143840a1a82046c26704e60c3a035c08d05b201aa09dc29b177d028e0518919027e1fd2051c14b02821fa2046c2451b2a0232049ca91151e118c531408d9056332c670899680d704ec05182450042363c6658cd900d61ce40a18bfc80d704ec22d80a3048a01ac010804301a601140eb8cd11b1e332c0468dd11206024c40d823911c2051c0a586cf11e20f6c48188e7097a31ec1af8c6e812712fc536816f02e6075432082cc811b0084021808d01261b3c459814711c208e4481881b097e264209dc24500d600846ca8d8f199604ec16c82d711f220ac14f82dd04fd0b6605180211b2a33446c7873905b20a6c5de42d985360d7c5e0416b88aa05aa09dc2450042363c665813b05af1ce4189413b80d600846ca8cd11b1e336409d88f910560a7c17287fb11460dac16c804d06be2d0a09dcd9519b2380a051ccd9199600846c782450276028c18a831300d6365416b87fb06b60b665d4829b11f220ac17288a306d601345a340a3862a028c0a18c2485af365466c8344827709140108d8f19960c54189806b1b2a336416b82d9129204ec1a287fa8277050409d896307b61b621a2c3670be90b6612280211b1e332c16c42d7848a00846c78ccb062a0c4c0358d9519a2336416b82d988d229bc2338ac285af0cdc0228d8f06d60d9c09687fb027e050409d892312c61b6411a823907ba228c6e6804d0ae109fe491813f0ff509161b3824500d600846ca8cd11b1e336413f42d585c60da42e3427f9cde1ce41b4836b025a09fc16a82d7068a16dc16c85090ffe261409f85c505c624b216cc2f705b2046c6e34345868a14245bb8bdb040a04543de434599da229a16cc8011c8a1fa216bc2d7193a0d6463f42d786be0d6c63942d585aa30a41af8c1a85ab04b416a8b3f06b22d0a16ac2050f7a229c28487c884ff04b413f8c0306b630aa13fc27f05aa2dac1ac8b7485ab08143de811b022a2f7213fcca906be3282122c06b1b2a00840228ccb19b208cc4cb824504fe375c2c3836706d20dac700812d05aa0b5c15387db027e) (ReplayFast.packedGroup 6 0xe61c385c1041208f40c68038817b092414580a901ae14bc2b582550ace15842b88091007e063c0cb80bb02a2032417e8e571cfa0c241c38533001206bc19a8d4503de00e405e4331973a329c1c88c9a831f0a2c2b881790273056405d40d78516096c05b80d6807334a41248579039a39f401c823d031e34bc06384ab15ce038c32c40bd8b5e065c28280bd0072395c4f089db13a6038c15e4039837a00e411e8327031e0c8205ecd29049202f409c8e7d047a063c69780c6827327641aa89de817b2b9c5978b310a1602f206bc28b04b204e406b819707ba0cc20cbc1c309c2137c0c781968663024469583fa81af0244695813905161a9412d8d31015235fc1f5807b04b200fc19883dd078e10f46c0829105c634a406b859d0ed21d7c371876d0eba153c5b3459d892e0c9a198c0911a5604e414586a504b634c40548259007e0cc41938d29092f0dc42d843319afe34a406b87670ec20e14554413b977e2ff45b2813b0c21065e0d8823c8273065c09c829105be0a2c12c85fb066213840c7823c88df125c15b874d0e4a11bc37c44978dea1c3438f846f833e16320f5c5af03d611642cf859d18e111663ce87a10ba61e920f5c5af18ea32040f58b0c857b0af422c85e50b9a1e2a22cc7a10bd21e22198c0a91a56065c148828b04b60b8c16f81390bf6190415c8d810112023c12c8091079a0f742698415066207bc11e433185c609c413a82490b5e0c74198816908de168c22c849700760dac55886590cae31e43288bfa8cb31d743b583ed0ec1195e551865118463032328c59f08521e22320c28b1a5634a412c45fb851634ac12c8d290bf512c62588ba701c6305a2fdc28b0b160a4417180a904b634ac6c086bb007e0ae456385fb0536290a2fdc74b0e9a174c3a84457974e2bcc1c1c29b0bf504e614882df05c60b44054828b04b634ac6c086bb04b200fc10c8091047206240e188511a4a34a415c860702720c5c3b387430ed2115c3b64317862e1dd439487730ef21d141c185d3137504e609c878f0e921e5422bc5d31339065e1458259007e092417f81970386115c73e419785fe0a2c01f81971cea115e13c89ac832f0a2c12d825904920c140b38197006a069a0cbc0a90516096c0448d2b0256115c12c808f04920c1401c803f012234a40cb818f046a34bc72e8de5064e1c9c37185a1009a2b3a0cbc167047a065c0d782d88c3f0a6c308c1150dbd181e585813b0bf7078c38844578516096412d80891a5602a422b45f3977e038c63744b181da03645e944579a52166201fc0a901220a2c12484a508ae00fc2bb85610ce20f7c1ee825b1a560bfc18483050bfa10040448e7d1a5212c42ccc0cf15b912c625887670df612cc1a28764896312c4382834509721e5a258c4cb09620d1438144c78ed61d0c15b8714897b12f44a88835096a133442144c18982131c38184af0e09131e2648dd289831c1c3cd84b30f3104ae170812a866b06cc24f833507c10cc61c685990a8d07362bc82e31cad00fe0e6803f08ae0a2c11e8181031e373421b83310366069c26384c10ae3055405d44c782a202ea260c03f08ae073411e818f086e06046e6833104e217cc05480cc866315ec25282491cae0c1417e8331034e2d3a0e6c1cd007e02a411a81b1086e15ac69584c1099212dc47e8881056a1e5a260c4c1095e1c0c40282b5102913063828817056a201a0e6c03f039a06c421b856b1a5613020d8c2df0af606c472b44c1839a08d401f84a501520a2c12484c1098e220c40484b31109131e2638571096617ec3cc45718f360ad448044c78e0e0ad440c44c18af639cc66044bd92a220d44bd84b9108d073601f817d039a08f2095c0cf02550ae617082fd0d762b7209cc8f7027221fa0e6c03f039a115c2528181031e1e446e6843705720d14256c1a706630cc4250837700750ae60e680a911ee340c15c897882fb0a2c0be403f839a115c054828b0472062401f88f710fe04e40bec155011602ea09cc2b50f2100fe22b81bd02fa061c0c48239039a129405480910516092425e80bb10a2022c69481391b020b841828cb709aa0f6c2fa895f06ca00fa09cc457051612f405d808b1a5202440548189046e08e4428817d037a061c0e68249027215ec65b830505c612b443e88a1039e23d2256c28b0176022c35d807b094a024426384ad07b60f1c3b1893712721fac4a58add0a9e028420583eb076d12b614580bb095a24ec0d383310be912b614580bb011617a41c284ad0bea0e1c5768762895b0d9455741398152115c14584bd0176022c35d8d290122062411c885102fa06f40c381cd094a092426a83db079617d44af837106ca00fc73e830505c60dbc09c84af098217a45e788f2807f12b4257838510f61e3401f89c2897b115c0de818904720734054828b0492056417e8155061232dc4388d2912be12b425785e910f61e3401f89ce895b21f447a82b50f1d073622b828b0ae206f40e682fd10e2129e297848f816e096a0e6c571047202a411b845702fa06f40c3845b01220a2c12480bb0112022c6948851039a0dc425683db07960d0c2478cb710e2033c2bc812b097a04e42538799110617ee15a88fe891f0d0c1b882e105c60bfc35d836f082a04e42608aed09a6123c64944c18a2214740988b32897b12ec09cc41502721bb426987850e96)) (q (ReplayFast.packedGroup 6 0x35c415c4145802203b40ac8311087a05141458d93002203b40ac83110c0206141ed8178828b138c0fb413b81a60ffc56e40ed81a6014c17080a9012204ec0a286bb03020c5a071c18301da038c5d44183983203645ea418181a6335c0a241799b9a1384258414588aa04ee02982e1015202dc069812b9be60b5c06980cd02f1035e5088061154902f651e80611405014e145801100a50226008828b05be014e18584a71cad01462698aba807f0a2c04484f880730adc38c40378b961e2a008c28b0022096401b82ff0a620cd40488e290d7238246eb803907b6180c01f80510b8e0dbc16a834e80a30cd41458011007e00e40488e290d720d9c1b6834e807f00dc008828b04b214bc124830505fe38a419a81bf068a185201bc335002238246eb839104aa00e46c083db079602dc14882e3057a134c20a8ac0806b11642ef85cb0f3d004619a80890722033c05480b700220b840958375025d00460088335016e00e41e583db028a15fc0b6808907220cc40678255007e08640548091049200d401b8051034e06040b381a1039a134c20a81e315ca271c14d830509162cb2028c1b10306136a01bc01100720f6c01b82df046a0cd4044808f07220cc401f828b017a0b7c13c8dbc806f024410c803f04aa0e440b68145015200e40678331066a02dc008803507960f6c0d3818102ce06840e684d3082a078c5944035846e08e40c481c300aa1ae422b80510c0d004619a80b70112023c1c88331019e095401c803f015202440088035047206240e181bd0d72115c30385f5006e04ac028c35d01ad00d619a80b7028a15fc0448391015201446a281ef006a014c0954035866a024435c80b707220cc40678255007200fc0548193039a00d40d984db02760d7406b8af283270f2c1ed824909a610540c98abb09b60d1418283fb0b5e0af456041939b422772028c335016e00e41e583db0112023c1c8825501520a2c6c982d9035e064c0e683b500a204aa1dace5309a626aa16cc28b1b2608f20d0c6f50e2e065c3864145866a0e440678255007200fc054809107b60f2c05b83df0f0e1dfc3ba874d076a07343d1840505b214ac2ab879103121c1c0a282911cae17242bd8df90f361e6436284f703421a3c24941458f0e1dfc3d184050e9a0b84377841502890b661c8825500720f7c1ed878707961dfc1da81cd0f461014054874d01221dd405b807b019e0b6417086ef082a02842dd8665076e19dc21486c91bf10b6612a80a9072200e41ef874d076a07343d1859107b61e1c1e5877f080a091c0488775071615d405b808905160a4472b85c90af637e43cc86c30d8a1a3433784510b761e443778d9305b20624095805104790ed612a80a9072200e41ef874d01221dd41e5877f07b61e1c05b808900f609c40b38291034e172401a812b0dde02842dd84070cee1b246fc87a30bee1e842a983ed076d0cd61c88255007200fc10c80a901220a2c1248df304b6340c19a816d0a5e15242b0856b07b602ec17e8151061202d473e819d040e0ed422f87a10e3e0adc3a6445f9a3616ca1dac16d043208d40f783b50eea1ca40f586fc876b0ed43cd87330f421bbc3c88787009a13941f68b72876b0ed40f587310e6a177c2c643b58e0a1c0438486ff09ca177c1f68c9e8723033c0aa808b0212332c6f940cf81520e44044808b019d0e4614580bb015205440aa80cc82f3034c0bc80de866b0f6c0bc42b98082023c6f9425581a60ae40ac833504aa02dc0bc43359a520c8605b8df284ab02a415c815104aa034c06642b981a60c8419882b915b90cc66948cd71be50ae615c80d3007202447364321851602ec06980a90112033a15cc0d30152340c04480cf01a60a2c7038d290572024418bc3fb15b90ae61ed803884ab02dc06f41eb833e346a0cbc19f03760a142a78584826304c4734418f800229420c6c9e313e6017c4f440d7959e187c57340bd839a395c2be8e5313ba27240f187ae8073024406b8567007237cc04583ff017904e638b8745056e1dda05ec0391be602dc05e40c9837e138205ec0bd007237cc0458089011e035c2b585610ace00fc05480910492032417f8cc70272033c258413981ae15ac2b08091049202a401f8567007237cc047808b017a032417f8cc706420e1c09c83870ec219643b38385191104e619383710b42335c4fc40c98522032411c84e119ae0a4417182b9057a2b1a064c2df05c60b44190821909e6010406440bd81ae15ac04880391be6023c190808b0ac2159c297803f043202a412480bd09c208dc11c81bf09e6010416882e305fe032615c81eb08720c5c26340bd807237cc0458cd7007200fc06b856b012237cc0478321151e00e401f8a6d01ae15ac6f985610ace152429780bd05be395c0d58558817b056404880a9007e02240458599078e056405e82910b9217e46f280c90ebe1db43b487630eba1d0c3b585750716163c2c0845f048e0ed2064c497067d02f610c82d105c60bfc5638459017a0c5c3c8878f0ba61e5205ec76d0b961da201cc0d70516095409c80d704aa0a2c05485710a6a02ec0a88039019a01e201cc24905160244054803f01ae14bc2b385610ad609540c781970176054417e8e571cfa0c242b88d291a5e14c406480bd0072063411a84f3066a0af41988606866b17cc1ae89f8831b059c11e818d0029) (q (ReplayFast.packedGroup 6 0x5540a88159061a02a4048804d0f3a17dc3b9879b0e961bb43c2879f0a9e10240bc404d80a200e41458011006e09c41858155009a014c0ce80910e6a1ddc3d08709035e06ac15c81a7045a37cc0b68d1a809b0a2c138830b02aa05440ac81fb090a014c37887090f120134110838516ba18145ab40518516004401b827100a20c2a01cc28b002200dc138830b007201462b0848e807300e41458011006e09c4185815502a205640488089036212140288053816e340a028c14508020284047870109761c1201cc28b002200dc138830b0ad6123a01bc0110152024414581cd00a60b84071813b011605f401b84a5007215846eb8671079a18042fe83df0802072c0288d93098e0b1c26582b70e39014625281cb010601440b4809d09d607e2041c255097e13143824039806e00440418038811f130c3c9872f0dd61dc41f6804d011d02863ba87a10e66094c38383ed011f08845ac4089811212343c8408981121c042548702811312dc261878c807300dc09d808b02fa038c1458089007238a2044c0e30276022c0be80371b9a130425280110516022412d8533093e0dc41b28dba811302240e6801107b6180c111408981c604ec045817d006e0a2c7038d03002200e40418dcd0982129402881690959020e2528cda80a312741b7849e807312940c484c11992114c1b7849c806f04ec045817d01c6014c1688089039a004404880371a06020c0288039011e1724050876f0a9e1e1a050c529023a153c3d1873301421e6a08ec7290ef21dcc050c4fb044e065a028c5fd044500e600880370106340c09d808b02fa038c02982e104ea02240e680a9049200e404783070b920244028807b0b021aac35686c11a1a028420184d31b760dc41df83890232047439687470f161e142c884fb05b5047620e8141072a1b9208cc9e90cf6109c5f940a18b021ad43448181014236ec217842715e101461c383cb1cde0142050c1410dbe05e4379408f802200dc1118d02810705642ff83108073038c09d808b02fa00dc68180110f0e00e42e482228073038c02982e10276022c0be81cd0f4602a43a6859101121ccc01b82d1007206843cd40398e9a1ccc01c871f043e1e6a01cc6ef0f46102439981d5032500de09d808b02fa038c02982e1039a02a4048828b0072364c0418119006e1d2437587950ee21e443c18409057205e201bc119010604ec045817d01c6014c17081cd015202440c280a10916047404780370f0d06162a685570ee9028600881cd0106046405086030621028604880a90022073402982d105c2038c09d808b02fa00e404180890516364c0508301016e2a146f98185044e0884382419384421c2c0bc8706823b1e9412c878902f21e8208cc083051604ec045817d01c6014c17081cd0022158412d821b0445028639486dd0e4a1cdc39a872f0e5a155c20485cf1bfe05e436287330cde16ec1e6872a81070a2c01c8d930276022c0be80e300a60b841688089039a0044054809102b20c442e486010106028439486dd0e6e1ccc39785571a3e1bdc2c186ab0d8237fc20583c70e550286145809105a2364c04180a10f2a1dc43c787911a320ae40f540a185160b446c980830aa202843cd874b0dda1e7c08c8d1f0e090466123856f033e0a142c186ab0d82194c6ff8db5023204740ff8b9e81430a2c1688d93010602840c9875081431544168824703261e8c379856f1a3e1c2c0cf82850b061aac32980a1078e1e020c9c4e509f63464363869f044e1482041c74f0f4a1cd43c9879d0f42164427d85b901061b1201cc13b011605f40718089039a0044054819308b60af410e803902b20c4427985c9039e0b5427381e316090b56391871d09f63464272899f0a4100e60488139057a100401c81cf07da2c0c1c18bb6839f1d3c0e78720843b02a404480e30276022c0be82bd043a0b520bcc5d502f10ade3ce82b70e950b5605480e30276022c0be8089057a089c38e4223816e0c420c9c13b011605f407180a9051610e42b5825b016e0a2c714818901c604ec045817d00a60b840e680110622064c300821b8b0e0f34028c41500a1064e008831102da024405480e30276022c0be813901120ae415e821b0f421c240c9872084371724237821b0dea088c38e421b856e086c37c42bd8e4a1cd415b870c8573153c2a987a083d71afc2c0417d82aa3812045c17d0115064e10d81ea8117022c6688192852313242c1408b8116340c6d98cd6834313ec0cbc3850a49022e0718089039a0044045831102aa056404881970ede1ca43bb87790b9e2a141138772832f0c440aa8159051602dc6f9825b02da008c2b0856b008206140cb873503421cb20cbc29103421e8438487930986065a148c1450dfe1e1c0cbc221032d06861f68ab9011f17842e787a2811709240298275060e068409d808f0116010a12cc7890de210243d240398e8e00e43c442558e021d8c265878e84a71bbc026873283430a2c124805304ea0c1c05d419385ae37ca045c08b021904ee0be813a8307076c0fe87ab109a102442541818f0e1d1c3c581798b021afc6fc41458f0e1e0c26186fe827702a402982e10199038e02982e10152034c06680e281db094c26a40e38516024400880ed02b20c442ff813b028a05e46c984eb087a038a0a2c091002203b40ac83110bfe04ec0a2817981a6) (ReplayFast.packedGroup 6 0x20e00583bd071901662fe8144809b11e402c81910316069c02684bd036215ec06385a7004e008c23984e90106345419583e907c2029c199849f04ca02ec0aa812683630d941b48632809b11e40d381910b52013401184e9158e06c40c1c183037621e42e98876834f064406380590316008c23c84e90ac6069a0d8c1e313f1069e2d48145070e049a0cecc4d03fa2da20c8c43b018e008c21f803e821f15dc1f040c780b20dac2d3818b08e611e41bb83710c66020c0638d150aee12f44d740c786ee11e41b88633090601641b5803906ea169c2d4818b0046002c2b180c7097a15dc68b8ded04ca0e341e2819d021e06445908b151d062cca0c8c19116322c44595851d05cd0646045841f163d043e1b5856306ba2a3454a808b083e31aa063c4790906008c58d4059890611e40d384e908f2120c01381b10b4e16a40c5800b00b2043c06383f1087e0f0c1c68ded04d209d413c830f04860852063c4790906043c23980591b7e002c2748023004e06c40e785a70b5201340c581911bda34541dd838d077a0734063835d150d031e063835d151a2a546fb8a9283ab0d745b241cd93fa27e40e68b151622143c2db8845109212dc4c141cd892227fc287897f030e17544b2419184ea085a02cc4e9031608f42d48191001601641fa843f1b4e0c4415282aa80b311e4241810f00b216a4274818b047a2a14011800b004e06c40e7804d13da078c0c181bb1c6a2a0a0ddc5d90bd2222a0c1c8851112175443a4059801613a423c84830046009c0d881cf0b5201340c582190306069c6d383f501f20c4402c41a786d60eba02cc1a713fe016450d41838432002c27484790906008c01381b1039e169c2d4804d001211cc0e682a504ea098c0dd8ded06223934170843f1a2a0eec0c141cf8b4e15dc1ea8ded07920e320e6c5a7054613a410c84790906008c01381b10b520134004800b08e606ec188830d04d209946f6810f087e34541dd820f065605340c1c055039a278c0c189f6839b01640e5c35d141506ee2748483004606442d4804d0375069e11781a7039608a449589150baa24ba0e5c88510ca17b443a41a7845e069c41341bb85560fd40ed81bb13fe0d7454a41bb845e0bd443241b18b52092c130826b1a2e06c401d821903b60c344da899305ea21720d8c2610a8a09bc7328e2f0d520fdc1fa80bb07c6104c19783be835f016453a410f86de0da41a7404d821e06440c584e90099043e1b9818b004613a40878ce705c60bb41ba823b06ce36ea087c5bd0bee16a4207859308f6043a093c2431b75043e0c880270046002c27482ab021e04440938e84809b164c0138023001601346878dad1aae16a42fb80d1036101360118369009a17dc0d741b1821e0aaa0d7c503035d06ae1bb8dba809b164c0d5804d05da06be1bb823b1b7506ae6d883730b81069e17888490f6217741ec881e8347230c25788c0833b12946e78cc9033906862678632813f0e2c04f862b072d02ce2af8144802302cc008419f890613b20cec93f105a12cc49e41978b5221aa0c9c57d07cd06364b389690bc6245203dc07b143904ce13382630265061e19284910c6625ea0b8c1d902e10616170813283033714091800f00a901060f8804080e703f470b8073026505f601b89ec82f70d1c2964179892205c60ff817a82d31244001c1ff00050516149858a82770c3c68482dd019904e61758cba81630fcc227409f813e02c2095c09f071601fc1dc86290161047668784ee821735cc2418d5b07ee13c2071c00b0195022e25284f50b92143c2db8d0f12aa25fc25a84b913063494424403b8116266c1ad800704d609bc4d0803b06ce0dac4d4898d0c0a2654099811b0a8614fc136826b06ca0da466284a31366171c327403b93320d6c4d880071342022c2a1853704da09ac137824f01c612240f7836b06ca331401d8cb50479038e1ad89b11332023c1ae8988811f07c4276408b811e02a4047836b01c6022a047c08f1341038e4c680571329033e1ea83cf0c110246248817a8117022c04889c1068e022c04889c11c42022c04889c104da09ac130826f06d20e1c4e58367082e27140678e2f137211242238739137a27344db85b70031033e045809113820d9c1b5838704d609bc125824f08921ce409980d1021502461268091134209b4137836b007502a622480a1868e0e1a048c3651341023e1aa80068117022c0128988811726240b880071a6a0d7c4d340898f5a203449a408389c6001c4d040538b6e108c3fb40518d2e07da026c2e30b8500fe098818c80730c9c19f8dd4806f109c33d8a7880230044145803704e20c2c01c80b71be6061c067803f034500e601c8011051600dc138830b016e02a4008828b006e09c4185815102aa056409540398516004401b8271061a1724185815502b202a4048803900a201342cd80530ede1dd437e854b0b061acc34f8773045a0e14293813909ca364c3b840538516004401b8271061605540ac8091009a166c200805100720c342e48151026e0ae404183ed00a602243cd8707045a0e1462c860518a102261f685810d6a1a24218838507021bb43b3840707961df2041c19d0f0e1e1437f8291045a1acc31f81bb02da0c82029c59b0572172409b83ed00a61e6c383822d14f5014e2c086750859013602880390516004401b82710616))))) (q (q (q (ReplayFast.packedGroup 6 0x299c51482bd017a0462077c0711b76337407b8cd903f600bc0308a3714c20af4511407181de33640388e9100e203bc0ae82e681df00341928071069e03bc0f880b909da13bc71385630b5a12241848d9b0a8208fc2b4820903920a54133829706e60efc1f240ef801a0c94038834f007206ac0be80ef13e506ae006832500e20d3c01c81ab00b6072a0d5c37d06fe069c07cc43f127d01c607c8d5d0356057403841ab81f235741ab815d01c903e66ae80f913e6283c0178a2914ce0af451e83610d362a9207cc3571aba27ac4f18d5d005e279415e89e70d360392077c02f145203bc5338251057a28f41b08aa501f20cbc39e419b82ca077c128801b033505f6566835d16c1049607c8cb882432e2c092801b05b504666168b89057a2ed2021c02f008601841a98b8b024a0074624404380860d640904043987631445c98215179100361bb804319aa00346dd8d7700a1010e021817d04d60ddc006811903230d44505417d8522010c00684f506ee05f413580b903220d64505417d82320ddc006835713c501460e589e28087010c01b800d064a0464028806906ee282208cc00d06ee283a01bc037023205f403489f28087010c66c81aa8087003413c81ab1caa03dc0218cdd001632e45078ddb05320d645ac429986b2035a142ca2300ce279213cc00d06ee07ea137c1e504a2006c137425f8bae1e7a10ac1d9050907ee50481bf861e06fc503801b140104465a68b35061a006c08841bf817a281c13c8a0082232d345ab8b3904f22cd200bc069031d00360068cd5009638946dd400d864a005c02f818f0222003413580b905cd00360fd8111002e0c9402f818f00b606fc27189ef1316001c006898b05d907ee00b805b005e06fc4f589e713de0af46cb89e4837f0d4400b4111802e0c9402f818f00c204440df80f7008633740058dd919720d6453d41bf837e11c46ec41bf80c20c9402f818f19b200bc5118a61146e007410a4125976e085416d411199d6005a036c04b007d005e01784e309ea01b400b81f11b1e011c27684ef0042034c23a859b04ba28a4533845b0432129412881df04be216431b863d0a46185c32d86a3059a0b3c309829905e208fc12181fb09ae013c42d813f0bd60a0c17d4017802e031653c805d14a5005e036802f19b204446c7826b1ade02e400b80f7018a299c0178a2906b208545e4411180da04442388a8882432e3c618801b01890446036804b015e0d64064c0d718a102be66c8cad020a34d40eb800b002e28a465c8a6704a229e41378a3c80db02bc674804b019201b45838d971386086401d82d9001a2b82036c0af00d903166338c31171e03145dd40c9815a02be025803f02ba02bc6f38a88815f33a4025835d13860bb416c8ae0801b1a1423b834b022200340908125037e032419380ae82231a1423b8d97069604446e4831e801b11dc018834b063e002c0068495073616540684331863e0c6c00583f71b4d0b6657c8ad5159a006c16c432f84ba15b42d583fe8653046c677432789321622190c1b713d50c5e18b8aa886330b1c7238bf2862f29e40db8a66861f0794503430d83b62d5a185c51d10d90c1e29683cf1ab5069e1a881a681330e8c3178098860b17b445c43019b4e0fc4005832285db086401d843f01f2369423683fd07320e8417642ff88ee357a176c5a71b4e151c009849485d72a0423b8a7e85cf0d4c1a88a8a85bb077c53842db98b6335461742d9805e0852042ca6308c62a42002c01b01e60794128800503ca094404242c98ad63742083c01b0c15010608380210082096c53a4099859202646838e4a85ab32542df40c38c5a030a168c1ff08b90b1e17982f715090af600d82148573192c5be42b7942e000456442a18632357a145c02f05150a4e20c8c1c85230ddc01f428b840a1a9a001c1db000508ae0ef86bc831f0a2c1158379031e00fa115c22b0517014423280251b1e0ca20cdc19b04bd01460288288812308140484289940a0184526405180a20de40c7c377031d01461bb8291199a0a245268a5d14a2146c1458a5909c60142148c3790512138c7208a4e8517077419e81688513119466681d7149a29745288a5b0a323354525817908e22962142c01b04a205ba13cc25104df036c0b7426d83be097a135c1f11a7d09a666783cf1ba109861cf8dd084b70eac08385ee831f063c52e41a983521344664425985d20dcc67e42558a7e14e402a84851aa506ce04f8e1e835b06b40d9801484a7373466484bc849f2b140db8a70849b016c5aa410f8afa043a125cdeb14b5092655383391535091e0308a0c841f0994144820e84770a6c5da422b86f20462114c1e303be2bf210dc21b1499089e1bc8dba844b29dc19c8a7884470b7415042219556087e0308a16843b08140ff8b568437017c50440a5814a061210bc5db0ff901662ad8058842b077c1d940bf81aa02fa107ce751a9107e609b83b083d719a4235419d833a08140ff8b52813f0994669407f850201fc04f41cf8352128a0bac56d04b90016002817482df0a6c0b2816f045608940ba8dfd0c6d07361cf8341063506c623c89f880ef093c03b8dec809b06c40268023090627d40ddc35913dd06c61b0804d09060d7454541a786a62c220c8cab706ee28420c5ce971511031e1ab89f4817715ec2bb84bc814f27d402d83711421) (ReplayFast.packedGroup 6 0x37bc15d88d682fb05bc0be89f282ff095c6eb8287045d05f60b780ad02fa27dc00685c9043200ec00889fd013216dc28a841f0b92279421f825112d60b54465417d82de172410c803b002227aa0b7c35d02dd026621f809882f30034556416f86ae2a220b0c64b0a0105564448243125e0aec4c088d68273003409a829507a20f6418e40df8b96221a04ec953121a17444aa401199aa004204dc96b0fe2102c4ac408b81161c7442c82b110c1022e04582c3056a22ba045c74b055e1cfa03bc8850bae219203ac22f042601d42f685dd130501d6109822f125e1754495404d81be0582008cdbb001a04e4687817d009a003404e81ef03f6022c27680270b56169c0f7829700ee37b40aa81031cfe01d41ce801101350556121818902dd022e4d2898b00b6263a026c1ef09da003409c809d02fa2e840fd85ab0b4e07bc687804d08e60a5c0ea807702de0c0c0bc8155036a06c458f8b191386022a0aac00d03de02740268473060605e45d085970b56169c006805b131e28645098a1501170554045409d83de11e40e181c51b3a065411e8d4f013905f60f7819f015905e62438cab1ac505566f68473069e10fc68a832b077a05541f1416f85560fd40c1822f02dd01de2d382a500ee19720b7c26b042e086a0b4cdbf086d03865cd80e11701059e212841f18d905863cd825f0ea9054628e8515158902b621080ad034e2c1a03bc27500ed00d601a879a8273335427781ef1b7504d62e285bf04c614c42c5412b88f213aa006c3770019049e146820e8193077406440bf83b202fa052c151014903e60ed816e81df13d40c3408b8806022a064c50d02d102fe28981788177077c05f40b5850204aa01ac57f006902ae0f08244807302ac09a400d801a0dbc01c817d1bd202ea01cc17d19aa0dbc00682cd02fa33540be81ef09da00e4064800d06de0aa42fb805902fa07bc6bb85a5009a03bc05a40c982fa07bc064820d047d0326006836f0177046454b403982fa33541bb800d06de05f401c8d77019102d627182db069e0a6405d8253097a37b4132816705a606b201cc37706e600341b780c902fa07bc276803906de0aa407c8db1016a03be0d482370a0902d61b7800d055200e40be8299069e07bc02c820904a500e60be8cd5001a0dbc1668039197e05f2021c5330a7616b201cc37302fa0dbc006803906ee0b6201cc00d06de0aa40be803909060d3c02180ef19f606a40938377016a0fd415940b586de0aa40be803909060d3c0778cfb09d202d4105823e816b0ddc0be8cd50169049e22781cb121624f449f8941095e17ac64240ef9ad20aa205ac36f02fa0624274800d1b6219741678291045e0a4a021c36f024e06a40be8189001a0aa467d848319aa00e414c834f09d21204021843f0b5a1654148829303460abc15d88da80870aa409384e9008603bc6d8404382fa06f41b781a902fe0704006848319aa0ddc1a784e305b60aa40268505041604e402180b48273064c09c8160824f05f466a8377055213a409342db800e2752104c20904790b6666a80c881f309c417182df01f10b4e03a8d6284f30bd413c42cf99062c5402d8b6e80730cdc2968038855305f466a800d06de0aa4166c37701910aa6435817c852f051414b429996260d7463141cb83960a641548c8718190afe1948e7b16810a264b3828912d10ace6b9803e8397072c2068c128553108c20d8c0a853310ac20c841f18290a5e2ae824283f707ec557429592d625a42e889148527085c486429190c6214c153885e8513172c4b5427991ba22e4159892c849b1d6c3ac85cb0ead06360c6824d12da17ac48c426b91a60c14465424d8bce17942ef8916848f1dac733875282c7056c4c3816284370abc46e421785760aa44574215857e0b4c46a41ab835627e20d3c357034d084e1178ce312ce175c48a41fb9cd627fa044c7ad01121d0410b85df126507560f7848103122e9412141cb992e0a4a0bec17d001a0dbc54b417d86de0034532836f02fa075400681cb14ee0ddc12341cb86e602e41bb827f03e213bc0968a9b1476283408f81ca83c700946c441d5801a0dbc1a98a98839728ec0ef82a509f9072610d8069051105f61b7817d001a2a5a0d5c06714fd05f61b7837702f906460338a7682fb003408cc21313e1044612880e70e75010e02189d681f3332428240c981922c3c62740c981922b2c0308b008193019c1264043937e016c4e8400d86ee010c0068cd5007d0036021803f019200340628a0e801b0034021803f01920c946c781f10042009427684ef00720d3c2b1825d145219ac53340c9864a063c034805f0436363c012819080870ddc021407780ee0492021c0f9008633546dd8d77019206d207cc04319aa03244f940ef84160bf411f40c986ee010c66a800d064a36ec6bb81ef00720d3c0648d6101de016c0ea8a1b03c60c2a077c04319aa36ec0648cbf036207bc6b0800d064a35dc1a7803913fe14741b989f7083e03e2064c00d064a010c66a8dbb1aee0d3c01c81ef0192016c0ea805b03c621b4434851d0896286a064c04319aa36ec0218d7719aa069a057c26f147101c619089f880870ddc03880ef0222283c038800d1b76336407783250072044418b834f038e138c0578a29019203cc37d80f7008504461a88dda81df01c46dd8cd919ba03dc0778111005e)) (q (ReplayFast.packedGroup 6 0x25742aa807e80ab17244b58e451a1e02b2004c1350ce20f741e883c511ae1b6c4ab80b512b9001e0088d5d001a0dfc003807b001200cc6f3804d802211dc2e4800d008600c41a583d109b213841b881ce80671a140084009883e0d2c1bd893e800f0dfc20f85c9001a01940038d0f006610fc274800d0b92343c0088d5d008601ec0248ac50012054c11c8371040e128421b4009809235740068095046632ac0768d51079e0c8c00480550246053c026409582d20902024c3d107b20c6a019c4e903de17244b080330ce233ec465883702e629c2019c96700ea08e4704883708c2232a003c41f06fe004400680c3087e001a007c5c9001a032a003c00d0022107c1bf80c300ca07bc6ae84e3000e172404e8e4506060bf40a9815702b208d403d825500aa081c111800f001200cc719809504f601242bb8034813b17240068011083e0dfc061806503de0274065c0890b8a380413e409d8b92003409a83d906f60272061c5c901163914144814508fe13aa045c5c90185019606e843f002200346ae819f045213b46ae80cb0b9211fc14b8d0500ca16540ab8e0901150376008800d1aba067c114887481971724279848308fe0a5c114888501be05f2061c295015b04d40c6407b9cbe27f203bcd0f0d0901962e4807702f9012602480e115b5012603d8b2701ba2ba2008c5c9001a004402480c300ca02b46488c0d18a6145c17c80fb0622032c07f875519a2039c5ca40cb801a32445e581ff0536032a07dcc0d0396113c0c140ad80ca030c02480110b9202b40888311058e04a428a813f01fe03ec3aa80e700d22e3209fc0ad00d204442e48011018602b421581290a2a060c1638311009200345dc8c4b01b20a6c3aa805f11ba0fd45ad82e901120f641b88225121904a605680c3009200340348c5e822302b421580c3009200442e4800d089e2afc28a818281972374691889a8187019406181f1009202b46d581f11b4633545208a2d017629aa061c049151a0d64558406580922a9c024806513ed02b60088a57009300442e4800d0252061c0568049027e0c4416380c301fe35cc6d58cd1065e059c2db80cb185a04445c44167987a04445cb40c38b920b1c211800d02ce07cc0c485b701962ed411d80d9022e38c4061867c8313315c5e68c3d04de33445cb416788461724006811d1b462ab42db892f0a2e2ed400c8b88827f012400880368197172428b892f0b8a355c0c44049815a061c21181290022172400682f702ce07c46d18aad0b6e0124000804701fe0dc45c880191785012600681f1023a368c09f80ff1a52012419780cb026634243ad8867058622fa09fc00d0d0e0afc09681a7027d059e0948011001a2ab414e81668353088c48241a7823a1a64379413f857e04b409f8e450fbd04fe15f812d0fed02b60c38423025200442e4800d089e0bdc0568183062204fc2cf89191a1e398448d413f991a145c62840ad834e061c09480110b92113c211800d015a07c41ac8c8d0b6e04fc66581df1875069e0948a88830f00440948a52827f047443c4129827e01a4008818f06e2069c2db8011030e04fc28f841f0b920034094844f05ea0864188892f1aae38042088e3b11ba226c1008b36834f00440068a5c830f04fc008817f843200da09fc351027d059e008803e827f059c09f8065002217240068a930b6e05fc57f8bf1030e0c44163892f1aae10443f28e3b022e2eca0bfc00d0022019409f8167030e27bc0f88699008d059e09f8065001a14545418515083e00340b381f11b46011c34c81f1199614545198a7105ba09440bf4167801a27f209fc06500221724006844f035a059c09f818683070c441638914827f107c2e481a9027e060a0c3c41f0b92069c5f88c4d0b6e0b1c0c341a7883e17240d38a93027f16dc4b581870b8a0bbc09f87f0834f17246008aeb0b6e07c408e896a82cf107c2e481a70b6e059a0d3c1a714b906b600681ad0a2a060a0d6c5151525069e02f8a1880cb00440d3806503530dc40c741a7802204c20bfc5c9023a05fc42b416792d6061c6ab8d0f11da0ab44b4409f80ca2812008c011154e00441a88a8c8023059c00885170b6e172400682f5013d0626687826304f2364c275409f843207fc0c48e01125e027c0d3416183fe05820d3c21903fe392445440118022069c0d48a79017227ca0d3c1a700223a5a0d4c35d034f2a24008c351002104a62e482f5030d00460d380110b92003431081a90b8a3804094806700aa27bc0048d34835318845bf8166834f0d4453a86210172068e1ab89ee832b0dc4543418b9a1e13aa0bec11d111105e603389fc82cf0034556800d06a22a4a008c011154e00440b3817902fa145c2db821d0b92003417a81891c0206cc49741899152391444d417d8022059c53c4179802205e20b0c16112dd00460088a1300c2059c53e801182fa172427180070022062c0c480611a6a33640058125037d06260b38a0902ce172427180070022062428a819314c1062e0c5806106a20d4c5b1418b82ce28240c485150b92138c003801102ce062c0c9c205057208aa0c5c353185d06260b3800d143200340308a82830f25ac722891482fb36ec0b3c17d0172062c0be85c9001a07c408e8d6f19b202e410c803b00220d440b3418386b22ada0b3c167151a2a4c28a85b712d622240ab8243125e) (q (ReplayFast.packedGroup 6 0x335410c800f1bb6298c5128e55015d00ce00b847105cd005e1a8800700ce27bc0788351000e00140338379001a005c4f58033017e27e2019c351000e019c0198de713dd00ce1a8800700ce0392002c03319aa00b41a88a870066001c1bc800d1542146410c8a6500722a740e381b7000a2a6412d8a2701060944409400586a2001c0168039153a06dc5438033004a0de40068aa112de191403486250c76063c66c8005144d00e60168351150e11c4019c07b005b0d440038371043e0dc41a88007043200b401d803319be0722016c03b06f20dc41a880070092035c1bc800d06a2001c01c8351000e0864016404986e200ca01cc061143100b60e4806119ba336407b802c80670d4400382191bb5009e0fe8032802710fc0818ce5074602dc0ae8027012e056c2b9801305c200e2020ca3f14d209bc515402d940200b4501403b8076086403c403f8c36140201dc351000f001c01d803f19aa0d54540403f800e29841a98a7b007629d466f8a4d004a00fc5408041144619cc05d8a36807f001c01d8a7509c6234201dc00706ae27b201ac20518c1001e1a98379000e2a2c01d803f006a332c5318cd1144a3a2c51c815f00a900fe0038a0b06a62a2c01d804901720d54548403b8346001e1a98379007600fc0038cdf00b600341bb805e80cb0af4521405f86aa092a02dccdf031e00941bc805b009636146ae867306ea017c00082b714e2291c0558abe80bf299454f8a3b01562a6a02dccdf031e33446c2805a800f001c1bb8379001a0d54032400786a600ec01f837900be001c0c7839319ed001e003801786ae27f2003c35300760d5401f805f06ae01ec4fd8ba113d60dd44fb8077000e27e42888491067a0df400b89ff1bbe1a4c3218e8e800f0de417f837513fe001c4fb407b86ae27c203bc69b13cd017e03d835500ca04646f3835700ee278a01fc03f018d00ee01d835303c600fa02dc02500be19cc5038a010176280a01fcd5d06aa2ad201dc03b06a6029c01f807f06e2027c02d407f80fe016c1b88363142d016e1b889e2807f0de401d8353014e012c1aa803f00b601fc4fd408980de047c06086351075020e12e83a90591020656c8afb057a2b9200bc5a9088a005a03fc39f1b120d040e6843f01060e7c0878daf1b1501e61b8822680ef27e42888491067a0a2a03ac35f14610056194801480cb285c02d89fa80b33384688405580020652026c1f11b1e011c010810c8093017c527403586ee2a4a019c1ff16f500c62db8160805b01bc389401787f20a8449f401180221a4200aca05022e280a008c60905c6180a007ccdf002d0026052891e800f00442e4800d000e003c00a8d0f001200b401880351b7616dc0268d9f0b560fd41f882850f3e356c4ab808104ba235a016c011001200342e480151a1e003c003802c8013001c00a803300aa17240088015006600c400381ab0b6e0034687800f060e071c4248009130612dc26184cd12fe25dc4aa83410c6500262db85c90012012419286331bed0156008803100b100ce00685c9002a343c0078007083e00440198025199a33742748323199e0f5403a8311029a0f0404d4033801a107c00780550b6e001c01a403184d213a4666401580221a1400a402d883e25ac2db8471006900560078007083e00442e4800d006216dc02a8033004a33746908015089e02c47078d891ba206840c782c71c7e249c2488e38802b17240088cdd1a42009466a800d09c6337c66c80f7027202242e28d570b7e09cc138826309d614f40b5825700f200540168279042a24b42cf8120806700dc0068055087e003402a80110b920c1c01981c700ca39144c288490b3e051a032cdbb0356172400680890b8a062c13883711aaa01940778491124e178c4be4065832227c2019c13500ca2612018c00f000e107c00885c9001a00c41888037011600942278d89031e01a45414031883e001c00780110b92003402c802519be335466e80771a42071c01880891c0200cc1a98c5c80ef172402a808b0b6a0534144809b01660f2418e4059801a00d2021c1f509e500d60bc8a828067093c080403187a20f6467f400f800e003428f85151505001e20f80110b920034003800f00ee00d4019896b0b6e00c2019c011000e003401940359bce113a019c5150061003e003841f00221724006800f006616dc02a844f060e00d468785a707ea1e7c0218e0911ae0ac40d44043801a17246878011125e010c0be84e9039a0bdc0c74043858224ba01ac4ef03e200fc1b88001075a063a019c00700220034018cd5d19ed003e0068150800f107c00885c9001a001c2db8515001e11dc03b896b006600c46cf85ab07ea0fc43cf83011ab60a9412e89050562235a018c033001a1724008807708ee0c1c018834b074e0e941e8856509c234fc12e85950472235c48282a7125d003e00385150b6e107c0068055087e001c2db8515001a172420f8055001e343c0088043060e00d40ab8e090f3e235c1588e2b120900d62db85150b9200d44c18315001a138c497828300b225dc03f897f1b7e32ac120407f8a9a114425481ea80b314542db84e902a900d667d8059048613a4024400f8b92003401a8e45023a04d40f7800e806b261400885c9060e0194044830302ae00d416288d71c52359c35c825680cb0c5433883dd07a20f1446b86db12ae) (ReplayFast.packedGroup 6 0x4cc684823f0486069470540f3817a024401a808f08b60d9c0358083001e28b2048c06500ba02f41b38a7d00ca0174025806d0422019408d841d010602f401a835914ea0d1c667820501222a142238e6f06ca29fc3198a770922227a048c5b71c3a0d7c34082eb0d06143c2804083810601b4541803500da0d645498d5d06be2b22041c05d00cb02440328035017a0d9466c844900da0fac025808319aa016407980a106b2050e53a8a87017e298a079c04b042212940e38035146629c454181b704a20d640fe880b029e2a4a041c0bd00da020c1ac80a91525020e04180bd06ca03cc1af8a9e81e700d466c8075006a0d64079835f152200946968a4500de24c2041c0bd01060d640548a8c80cb024401a80bd06ca33640a18cd50c0a29b454e8a2f005e01941ac8d2d004a2a3a0a1c35f031202f202cc60519aa35740f884ed09de158c71385ad1b360164731409186be024401a8a5b149a35740a64091806a024466a8a5a8123292c0a18219038e0244100814300da012c52c81b70a260864108880e82c70d6c5274143828602f401a88ad029b0d64527414386be296a06fc5b7115102460368a5c80e3010c4fd4035808600d41af89fa806b01b401a8083008627da01ac359006a010c4ff814d008627bc04880bc806b050c01a85170402106c2db85f10d96189c28040358836050c2db85c9029a100c06f80bd0086167c01a835915fd00d6224873902f62b4c57b8251006a071c038881103a220e201ac17b068e11241b28477006a13ac68788ce829b037c0a6804313d90536021816a8287010c4fe40df81be04e6021806d13f9037e05e8367008627dc06f811b017a010c4f480a90375037e06f820500863774027861906b2190c4f78d77045627aa06fc365017b049c1ac80cb017a35740a640bd817a336406240bd818a012c05e835f027102f666a8069017a02bc06f80f701373a2c04d40df99ba0d6406f40bd817a03dc66e813d86b2032a05eccd500d202d40258e8b017904c616581d2824f010c020412380860d9c020410386ce062a041c35906ce05dc03680430082029c1b6809506be03b4091805788e2025c2898491199a07cc0b88068807f00fc027404380860d9c02b404380ae0d84021808b08660e8c5b68d468087020c6804035824e381c7148042804f012c013803480af015c0258083016a04c4009818c810f0d1c22140578206021c025835d00ae293c00983611515040e043808306ba2892043c0830e720d1c6e181628107015c041808706ba293a043c08701060d1c1c3843b06c22952043cd470107021c0414091868e1132041c35d02d22a4c0a18083040a06bc3028dc306ca2a3c19b8a87027a00bc248866706c21a9c31c8a8b0a1e066c54a819714c5021e054808386ba032c0a180831ab60e7c0c6408380d2050c1ae80cb001a029c0c6839f0106040c18d40839bce025c00680a7010e020c28781e90682024404a418d86c2022a0a1c363028603b20c5c06d014d050e1ae814300da062c549414382860d74548818b868e062a0a1c18d06ba18140c58343068e2a1c0a18a8e831b0cdc0c5c44306ba0d840548a8a83131814561418780da2b220c1c1f9014d00060538001012905f61b8809480db0da400680ed06c601b20bcc39f086901b60bc806d02d2337c020406d86e60da40368179801a06e2036c16900da361c0b4800d015701fc07680c51b0a02aa038c07113d905261af808a822b25840a486d681b3012c0968179058e045406c86e082f3012c0968a41146e2924194842305f21f7a0b4c11902d105de1b380ca82e7017452d416986d205a206ac06f01aa2d2a0b7c05d149d05ae02e89e882d33904065416780ba01fa070c05d01c1058e02b8a1e82c30d9c4fb40858432071c1898a8f010a28e451281b70fd9031e23480c708c601e20afc1e702ca05dc70a867882b3158c229848882af0174511415580ba2a0a0a9c05713f902ae06b806901560272014c0291c210546668808a829f359412e856d1ba105361af80ec827f341c0b1413984420382094c16f0081048e0658d5d00f5048654c8ab502862aca08cc3690019044612e85670ada38f2087c11b022a2b92080c1df0201043628381e10121040e22d800e807707c401d8046820305946c64005800a0c5a062c005018903ee002831881e3001467940ef800a2c72076c005155503960028c1081c3001462a40df800a311a06ec0051915035e0028aa68197001454440c7800a31a2061c005171d03060028b94817700145cb40b7800a2e4a05ac005145102ce0028b98816300145c240af800a2e22056c0051921029e0028aac814b0014605409f800a2eb204ec0051479026e0028bb4812f00145544095800a2a5a045c0051549020e0028aae80ff0014529407b800a29e203cc005186101de0028c2c80d300145334067800a30ea030c005170d017e0028c3c80b7001450740558486016411f4049800a337c5444041800a27ca01dc699070d00e6287828a8067119c007402d81fe0ff200bc2731bf5003e1158e1504d9001e3f888ab12d500161aa8351000e00b40028a9100ce27ec0078622800b00b41a8800700d2063c00b8cd519b200e40028cdd01ee0d4c0204005800a005c66a8351000e00e40198379001a2a4c53180bf151d00e60168351000e01a40c7801719b2)))) (q (q (ReplayFast.packedGroup 6 0x44c08f8a3f01ee038c696401b8092005c52a40138072004c00b8e6f1565004e0378013009e013400884630036129400b8a7b028e057a027c06d002e2adc01c804f094a0d9400884e3002e0482027c007004600e4223806f0026005c1b2804f05ae34b453d8a9901a628fc0fe8e0c809f005c003803900920d94252806f002201b40258bf5180a0804017849109fe0cec10886950d3a2fe432a861d1c260cb40278633080e227a037c039000e332c037801100da005c55b8ab914d201c62848192809300e4024806f8022005c6f2834706b62a2a026c01714d10126024806d002e2ada024c0390236004400b836515322ae401785b70a12081401f4039802e022c008835b0072001c20180cb0022138c6c380aa8073001c01a801106b6012201ac0170115001e0938017008627d40038de50022010c1a384dc800f01b402189fd000e004402189e906b6021c4f74007808627fc08d843b0806004403685090b6e108c00340338846100c0298e451a1e04d43ef80a30bc61fca009c0b50026005c515402786b60042009c013002221541ad8a248027010c4f2401180de00e421d8075006604dc037804d0072004c01a816d0096015401a816d0072004c026806f00ea004401981370622009a008cae310aa16a41b38de509d6366471383d50021009e009806f00e203fc0268033026e00e40258081058e009c1b3812c810316a46f280cf1b31009e01c8ae3006a012c03a801300de21541088cd1006602040138157001e0552040c7b702822252013c04b004e119c0ce40718072004c026806f1b9635bc019813700e216a4188836701b101c601c806f1c6e0e1a019c06f009a004c01c804b087600cc05c8367020a372c30680711b6e0f5c1c34071827e056a019c083010201bc01c804b006a05b4038843b09ea01340098cd115c601545fb80331705015621d8ae319a221540f88d6f1ac213bc27680550b560fdc0a28b4f09120f8c2a0808d1bc1020e0408071006a05940378039087625bc0ec86450c76007c5718a588103004c037803910aa293c0408071006a01bc01c816d0026215402680b906ca050a040c01300de00e442a80810c0a2a3a040c06f007210ec009885515c62ff203ac119009901c603780390876004c036804d006a33446e58a5d0172291c519826f150501be038806d007200d400b8ab714aa18141b2806f156602fc54c4071802e00e41b28a99005e0d9c558811b00da2adc080803480df13d40268013007200d400b804b0892336402c8b8b01422b8c624803318b1013600b8ab5009a0d9401c404d809a2a0401c8013153e05cc66c83671a6a061c5188abd001608040378125148901be0178035023e01bc02781070c31013600b8ab50072004c035803510aa10ec571818714622a440198ac2802701c400b804313ea01b402189fd007210ec57180390876028401c80130d5e00d402189f913ca00cc4f7401380720d9421d806d006a012c1b38083009a004c74386b11a1e01d2026c03500720d941b3843b0086013457180831bba010c040808915a22b9c0198ade810305b40404089823e0402041c0431bba01b40b6804b15d2054c57a8099057a2b6a03ac04b025a010c4f489f713fe043c029404d88761ce41cf80a902120fea01cc127006a005c076808b007201ec0268cd1087e372c032c0b504de0272026c039018900ee188873a807302e403f806d014e07c46d180b503e2011c07f822b0c8e0274078863101a900d601a80390076010c0778023008a00e401a803b009a039402180ef03da0382026c039006a010c01d80ef002e0a7c06e403b99aa049a01cc0350072335401c8ccb002e2ad4540829f02e500e602189fb002e010c4fa8039008627b40bd89ef02720d944f8804d1abe06c4289803a809b010c025806d007208441b289f1027227b4100817b13de27fc28b803b13f20d9c09589f71a1e037a01dc49106760a2a01cc13902f6010c0f783651a9a35844f789f113f227fc248833b007100d601a836700d100d6034804313d600d401d88550076005c61780a10892013201dc017007629a2026c05d17c900ee0b48a7114c210ec1b28ae314da144c5318a6500070cec2488002806b29bc0368017009600d401d805917c900ee00b8035007635bc0f8806d0096358405c80ff09de04745f78bed146a04b415283290b6e0a6c3ee403b97ce02e461f403594d604dc6b781f11aba01b400b804b023629c4534843b1ac200ec07f84ef14e604741a6812d011e0564211804c802f02f401a809100d6332c00b8a2106be005c01a80bd0122332c041806501d201d41a38d5d06ce33fc6f28c41071e311420e811b0b3e387430783ee80eb005c01a809119960d64531402586b62a32004c9610282052c08a80090ff1005e00b80bd006a02241a38025063e116c0078082802f024405e803500d6005c03a40d198fa32040868c648113005c1ac835f1521005e01a809103e213bc04480bd006a02440368065026e0fac0258016809b1fc43fb84f70fdd005e6c7800b03e20d9c66580551c56013400b828f04ee034200bc367002e03460c280d0811302f401a80911b1e002c0f8836700da019409b83eb00960d347378387011e13bc20b80f30266024401a80bd1ade034c6ae806b010605341ac8a95011228920a6c359147104ce682859501a2) (ReplayFast.packedGroup 6 0x14006800f02da057434d80b51d160272002c005004a0d7400e801506c2002200ac4410b520e7c1fc4005804a001400980a9004500161b4802506d600cc1b383610012001409b80eb05ee005401380731afe03f41338d5702761d6a013c36b00660d9c17b8369006a01b41b2805b0922143c002816d0072094401388d71aca074427540278b7e3914298853b04ba126c45b4015826e010c0368033003e04b400a80190d6210ec6878052804b000c025836b008100861b5804a801701ac1b5807a8007002c0018030801700940058021003a0dac720402199be00840094025801e0dac001800e801700f400b836b0015008e1ae801c800b00cc02185b700d9000e0028002803300cc0368043003200e2001c00300dd00861b58000803f00041b5805c803b032c1b580488037018c00940178006012a009c07f06d60132008c00306ba012a005c011001633640658cd100020d64052400b99aa002a006c00100fd002e000807f0026004400b807900160d64033400b8016027c14d80db001a017c65680b903ae01dc35b8db8802f004c005800f0172019404d40138002004405880c300c2004c00680bb002e02bc001810506ea183406080270165005e00880c30172004e1ac80b68017003c13f80ff0026369c00586728027000c72a801719a203fc6b9832f0022032c71e80130059005e1ba800280270f4c0068199079e0f4407d831106e2004c12c88ab0199004e0098017116a22f445f88bb0b962a8a00bc2c5121e24d43698aa3049201f42db80ba8027091c1268aa28023000c1b58010800704640368031000607c427a8013195a0162009c003002600c466584f500a9004e0018d5d00920d6402b4003802e006c00f806b002e00e400e8003009a3354023804f01a603dc12880f900b9000e00f800306b20022001c06b003e00c400980350a260d94001805a802701ac00b82f30072039c01080231bc637d42cd805d03fe076c009402180d6005c179803901ce013c0388251005e03fc168805c803f005c666804880370084022401780d600c400b81f303ae181422483650142013c0b2896f0c8a18ec01a80bf003e00fa00bc1f3009e01ac27a82110062005c0db8035009a0bcc0ff822d113639bc188401783fe075c018804d05e625bc324864d0462145c28980331cde00d2002c35f06b6002442a8048800300c40008069000a01ec6658024800b04dc00280cb1c8200040348cd502fd00160188377000201a401880051996060a002c00f000201a403d80050216005a002c0a7000201a401580ed000a11f418e8097066e01ec01880c902f900161cf800e800304dc018801b00020014020836301d9006e01b8005801e3344007816d026e014400d807b05e6001408881d104ae09741438175013a099c13185311b060a8c09780d7022e03c43e84005803601ec17981e500a202d412880e7001e04dc01d809d000a003416880a6800b05b472080cb0406071c00281f7100500ee07f873b00760c44720843d1a7a032a00dc031026e006a028c13700a100de09b803680a3014401b4001801a0002028c025006100ee0cc80fb0075001e003805080e3001c187406f800e285a036c007143101ae0038a0880bb001c501405b800e283202bc0071421013e0038a06809b001c502404b800e278a024c0071415010e0038a12807f001c5af4039800e280201ac007142900ce0038a1a8063001c02d402f82da0cbc38740278a2e00c200cc5b708460062012c3770305006e1bb800186e2000200bc0630081003e045813d029203b4045800f0023001c00680a700b635741b8807b00ae0252007c361008100260038a1106d6022a003c00f0012001c00b83671561003e01a80098012001c02189f702460026013800f002200240bc80ca801300440b3800880230d9c007c02f10aa001c0138a8c8013006c004800f000e00440198855004900ce007802f800e035a007c367001e01ea009c29b0261003e00d8ccb00d200bc0098009003634ec00780b48027006c004801108b60984063400f801e004a017c01b0012080c01380ca8037049c003804302c1004e09c8009000e00440368103015a21541ad8c768013001c00b8ab106ce022a003c039000e00246688007001201ac009801714f5004e004804300261ce40208739002e0542009c01100861374009800919b2005c02e8a5480273344004c0070026002401780388013001c01c801310aa00240088033000e00e4009801b001200fc42a801100ba058a01fc8550022138c14f81051cde00fc1ad808514c500fe008803386b629d2004c0390026006c2208007070e004442a800902c6041407a83d71b6d002600380390026215400884e31996006c2208ae30626100c01380490126004402580090a0e2a3a017c43b1b95006e008835b005e00fc00d80130072001c201806d0096332c21d88551b962b8c61b8be3186a04b4019403f802600e4738803e805f004c01c800710aa006c017403f8036004c01c80070806012c21d885506ca372c0968049007e00cc527404980da2a4a01fc01109c60342019c11b00da00ca017c16f000e00e4009885514e9006e0098007053e337c008801b004e2a540388a628037337c008806d06b62a4a009c0070072006c1b2801300de00440368017156e2ae453d8a990b6e1424100802f007e)) (q (ReplayFast.packedGroup 2 0x140348ba1000604a2003c0a9003a0dac0084005800e0004009800f00620014004801d1b3e11dc05a8e8b013a396c0c082e51cf10026003800306ba0102003c36b0012000c0034009800a04641b580170152004c23b802906921a1400483671abe0cc400c801e80130d8402b4005800a00741ae8024800b) (q (ReplayFast.packedGroup 1 0x141b18040800b0dac001836300950006003801300020024002836b002e013c6bb80228013002400380130002000c01040098016006c003c007001e) (ReplayFast.packedGroup 0 0x800300de0dac07640038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19350 : (runProg 6 (evenMask 217) (s19350,get4 s19350 0) p19350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h38 h68 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19350 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1158,(R (R Z6731 u4 4) u68 68),Z1158,Z1158⟩,⟨(R Z2381 u102 102),Z7451,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3309⟩,⟨⟨Z478,(R Z5499 u120 120),Z478,Z478⟩,⟨(R u27 Z1397 27),(R (R Z6826 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2585,Z7767,Z2585,Z2585⟩,Z3755⟩,⟨⟨Z708,(R Z5702 u120 120),Z708,Z708⟩,⟨Z1642,Z6973,Z1642,Z1642⟩,(R (R Z2830 u39 39) u53 53),Z5082⟩,⟨⟨Z914,(R Z5869 u120 120),Z914,Z914⟩,⟨(R u8 Z2029 8),Z7186,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R Z3073 u44 44),Z5171⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5367,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1207 8),(R (R Z6750 u4 4) u68 68),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2444,Z7480,Z2444,Z2444⟩,Z3412⟩,⟨⟨(R u27 Z531 27),(R Z5573 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6854 u4 4) u68 68),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2645,Z7842,Z2645,Z2645⟩,Z3830⟩,⟨⟨Z751,Z5740,Z751,Z751⟩,⟨(R Z1762 u97 97),Z7015,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2881,Z5100⟩,⟨⟨(R u27 Z945 27),(R (R Z5998 u4 4) u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z2155 108),Z7299,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u30 Z3178 30),Z5190⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5405,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6774 u4 4) u68 68),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2475,Z7558,Z2475,Z2475⟩,Z3517⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5612,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u30 Z1514 30),(R (R Z6877 u4 4) u68 68),(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2661,Z3881⟩,⟨⟨(R u8 Z786 8),Z5771,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u108 Z1846 108),Z7074,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2942 121),Z5127⟩,⟨⟨Z1026,Z6070,Z1026,Z1026⟩,⟨(R u108 Z2251 108),Z7359,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3259,Z5235⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z5450 u120 120),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1378 91),(R (R Z6794 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2553,Z7683,Z2553,Z2553⟩,Z3616⟩,⟨⟨Z680,Z5661,Z680,Z680⟩,⟨(R u91 Z1585 91),Z6924,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2699 u120 120),Z5062⟩,⟨⟨(R Z828 u72 72),(R Z5839 u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z7129,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R u121 Z2976 121),Z5150⟩,⟨⟨(R u21 Z1102 21),Z6700,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2270 108),Z7395,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3276,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5324,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,(R (R Z6736 u4 4) u68 68),Z1181,Z1181⟩,⟨Z2392,Z7458,Z2392,Z2392⟩,(R Z3316 u120 120)⟩,⟨⟨Z488,(R Z5505 u120 120),Z488,Z488⟩,⟨(R u91 Z1422 91),(R (R Z6840 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2591,Z7804,Z2591,Z2591⟩,Z3762⟩,⟨⟨(R Z718 u94 94),Z5707,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1652,Z6995,Z1652,Z1652⟩,Z2861,Z5086⟩,⟨⟨Z924,(R (R Z5954 u4 4) u68 68),Z924,Z924⟩,⟨Z2064,Z7230,Z2064,Z2064⟩,(R u108 Z3098 108),Z5176⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5371,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,(R (R Z6756 u4 4) u68 68),Z1212,Z1212⟩,⟨Z2451,Z7486,Z2451,Z2451⟩,Z3432⟩,⟨⟨(R u91 Z550 91),(R Z5583 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1502 30),(R (R Z6859 u4 4) u68 68),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2649,Z7852,Z2649,Z2649⟩,Z3854⟩,⟨⟨Z758,Z5745,Z758,Z758⟩,⟨(R (R Z1786 u33 33) u39 39),Z7027,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u57 Z2915 57),Z5106⟩,⟨⟨(R u91 Z971 91),(R (R Z6010 u4 4) u68 68),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2160,Z7304,Z2160,Z2160⟩,Z3198,Z5197⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5414 u120 120),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6778 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2479 108),Z7646,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3524⟩,⟨⟨(R Z665 u69 69),Z5631,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1521 30),(R (R Z6881 u4 4) u68 68),(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2665,Z3885⟩,⟨⟨(R u8 Z795 8),Z5777,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1856,Z7080,Z1856,Z1856⟩,Z2946,Z5132⟩,⟨⟨(R Z1039 u68 68),Z6088,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u108 Z2257 108),Z7371,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3264,(R Z5243 u120 120)⟩⟩,⟨⟨⟨(R u8 Z373 8),Z5466,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1382 91),(R (R Z6800 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2560,Z7744,Z2560,Z2560⟩,Z3645⟩,⟨⟨Z684,Z5684,Z684,Z684⟩,⟨(R u91 Z1592 91),Z6930,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2797,Z5066⟩,⟨⟨(R u65 Z866 65),(R Z5848 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7135,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R u121 Z2980 121),Z5154⟩,⟨⟨(R u30 Z1112 30),(R (R Z6716 u4 4) u68 68),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u108 Z2275 108),Z7407,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3281,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5345,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1197 u85 85),(R (R Z6742 u4 4) u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2418,Z7465,Z2418,Z2418⟩,Z3326⟩,⟨⟨Z501,Z5529,Z501,Z501⟩,⟨(R u91 Z1426 91),(R (R Z6845 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2600,Z7810,Z2600,Z2600⟩,Z3818⟩,⟨⟨(R Z723 u94 94),Z5730,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1656 u94 94),Z7004,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2865,Z5090⟩,⟨⟨Z929,(R (R Z5962 u4 4) u68 68),Z929,Z929⟩,⟨Z2135,Z7257,Z2135,Z2135⟩,(R u57 Z3118 57),Z5180⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5377,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1223,(R (R Z6761 u4 4) u68 68),Z1223,Z1223⟩,⟨(R Z2461 u44 44),Z7523,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3446⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5595,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u30 Z1506 30),(R (R Z6869 u4 4) u68 68),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2653,Z3861⟩,⟨⟨Z774,Z5750,Z774,Z774⟩,⟨Z1801,Z7032,Z1801,Z1801⟩,(R u121 Z2931 121),(R Z5111 u120 120)⟩,⟨⟨(R u91 Z980 91),(R (R Z6018 u4 4) u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2170,Z7317,Z2170,Z2170⟩,(R Z3209 u94 94),Z5215⟩⟩,⟨⟨⟨Z343,Z5432,Z343,Z343⟩,⟨(R u30 Z1324 30),(R (R Z6784 u4 4) u68 68),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u57 Z2490 57),Z7661,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3568⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5643 u120 120),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1553,Z6901,Z1553,Z1553⟩,Z2677,(R Z5008 u120 120)⟩,⟨⟨Z809,(R Z5783 u120 120),Z809,Z809⟩,⟨(R u38 (R u37 Z1906 37) 38),Z7092,(R u38 (R u37 Z1906 37) 38),(R u38 (R u37 Z1906 37) 38)⟩,(R u57 Z2951 57),Z5137⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z6136,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u108 Z2261 108),Z7383,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3268,Z5247⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5481,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1387 91),(R (R Z6804 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2573,Z7756,Z2573,Z2573⟩,Z3716⟩,⟨⟨Z689,Z5691,Z689,Z689⟩,⟨Z1606,Z6941,Z1606,Z1606⟩,(R (R Z2804 u102 102) u117 117),Z5071⟩,⟨⟨Z896,(R Z5853 u120 120),Z896,Z896⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7159,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R u57 (R u27 Z3012 27) 57),Z5159⟩,⟨⟨Z1137,(R (R Z6722 u4 4) u68 68),Z1137,Z1137⟩,⟨Z2367,Z7424,Z2367,Z2367⟩,Z3288,(R Z5294 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5360,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R (R Z6746 u4 4) u68 68),Z1201,Z1201⟩,⟨Z2437,Z7476,Z2437,Z2437⟩,Z3384⟩,⟨⟨Z508,Z5537,Z508,Z508⟩,⟨(R u30 (R u21 Z1449 21) 30),(R (R Z6850 u4 4) u68 68),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2627,Z7838,Z2627,Z2627⟩,Z3823⟩,⟨⟨Z731,Z5736,Z731,Z731⟩,⟨Z1752,Z7011,Z1752,Z1752⟩,Z2869,Z5095⟩,⟨⟨Z934,(R (R Z5982 u4 4) u68 68),Z934,Z934⟩,⟨(R u108 Z2144 108),Z7271,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3155 u109 109) u117 117),Z5184⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5401,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,(R (R Z6769 u4 4) u68 68),Z1238,Z1238⟩,⟨Z2469,Z7536,Z2469,Z2469⟩,Z3489⟩,⟨⟨(R u108 Z610 108),(R Z5604 u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1510 30),(R (R Z6873 u4 4) u68 68),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2657,Z3868⟩,⟨⟨(R u8 Z779 8),Z5762,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1819,Z7060,Z1819,Z1819⟩,(R u121 Z2935 121),Z5115⟩,⟨⟨Z1004,Z6038,Z1004,Z1004⟩,⟨(R Z2194 u44 44),Z7338,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3233,Z5230⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z5439 u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1355 u94 94),(R (R Z6789 u4 4) u68 68),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7674,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3601⟩,⟨⟨(R u30 Z674 30),Z5652,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1566 27),Z6912,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2694 u120 120),Z5045⟩,⟨⟨Z822,(R Z5819 u120 120),Z822,Z822⟩,⟨(R u38 (R u37 Z1910 37) 38),Z7112,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,(R u57 Z2955 57),Z5146⟩,⟨⟨(R u21 Z1096 21),Z6616,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u108 Z2266 108),Z7388,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3272,Z5255⟩⟩,⟨⟨⟨Z455,Z5493,Z455,Z455⟩,⟨(R u91 Z1391 91),(R (R Z6821 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2580,Z7762,Z2580,Z2580⟩,Z3742⟩,⟨⟨Z701,Z5696,Z701,Z701⟩,⟨Z1626,Z6951,Z1626,Z1626⟩,Z2813,Z5076⟩,⟨⟨Z908,Z5860,Z908,Z908⟩,⟨Z2011,Z7167,Z2011,Z2011⟩,(R u121 (R u91 Z3038 91) 121),Z5164⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R (R Z6727 u4 4) u68 68),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2376 u102 102) u109 109),Z7447,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3300,(R Z5299 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5314,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1163 21),(R (R Z6732 u4 4) u68 68),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2382,Z7452,Z2382,Z2382⟩,(R Z3311 u120 120)⟩,⟨⟨Z480,Z5500,Z480,Z480⟩,⟨(R u27 Z1401 27),(R (R Z6827 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2586,Z7775,Z2586,Z2586⟩,Z3756⟩,⟨⟨Z710,(R Z5703 u120 120),Z710,Z710⟩,⟨Z1649,Z6976,Z1649,Z1649⟩,(R u103 Z2852 103),Z5083⟩,⟨⟨Z918,(R Z5870 u120 120),Z918,Z918⟩,⟨(R u8 Z2030 8),Z7190,(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z3074,Z5172⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5368,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1208,(R (R Z6752 u4 4) u68 68),Z1208,Z1208⟩,⟨Z2445,Z7482,Z2445,Z2445⟩,Z3413⟩,⟨⟨Z534,Z5575,Z534,Z534⟩,⟨(R Z1496 u94 94),(R (R Z6855 u4 4) u68 68),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2646,Z7846,Z2646,Z2646⟩,Z3832⟩,⟨⟨Z752,Z5741,Z752,Z752⟩,⟨(R (R Z1763 u97 97) u102 102),Z7022,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2882,Z5101⟩,⟨⟨(R u91 Z964 91),(R (R Z5999 u4 4) u68 68),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z2156 108),Z7301,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3179,Z5191⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5408 u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6775 u4 4) u68 68),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2476,Z7564,Z2476,Z2476⟩,Z3519⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5614,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u30 Z1517 30),(R (R Z6878 u4 4) u68 68),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2662,Z3882⟩,⟨⟨Z787,Z5774,Z787,Z787⟩,⟨(R u108 Z1849 108),Z7076,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2943 121),Z5128⟩,⟨⟨Z1028,Z6072,Z1028,Z1028⟩,⟨(R u108 Z2254 108),Z7362,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3260,Z5236⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5454,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1379 91),(R (R Z6796 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2554,Z7737,Z2554,Z2554⟩,Z3617⟩,⟨⟨(R u30 Z681 30),(R Z5668 u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1586 91),Z6926,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2753,Z5063⟩,⟨⟨(R Z829 u72 72),Z5841,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z7131,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R u121 Z2977 121),Z5151⟩,⟨⟨(R u30 (R u21 Z1103 21) 30),(R (R Z6713 u4 4) u68 68),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u108 Z2272 108),Z7401,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3277,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1183,(R (R Z6738 u4 4) u68 68),Z1183,Z1183⟩,⟨Z2401,Z7462,Z2401,Z2401⟩,Z3319⟩,⟨⟨Z497,Z5507,Z497,Z497⟩,⟨(R u91 Z1423 91),(R (R Z6842 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2592,Z7805,Z2592,Z2592⟩,Z3763⟩,⟨⟨Z719,Z5710,Z719,Z719⟩,⟨(R Z1653 u94 94),Z6997,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2862,Z5087⟩,⟨⟨Z925,(R (R Z5956 u4 4) u68 68),Z925,Z925⟩,⟨(R u57 Z2067 57),Z7232,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3100,Z5177⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5372,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1218 8),(R (R Z6758 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2455,Z7487,Z2455,Z2455⟩,Z3433⟩,⟨⟨(R u91 Z555 91),Z5587,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1503 30),(R (R Z6860 u4 4) u68 68),(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2650,Z3858⟩,⟨⟨Z771,(R Z5747 u120 120),Z771,Z771⟩,⟨(R (R Z1788 u33 33) u39 39),Z7029,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u57 Z2916 57),Z5107⟩,⟨⟨(R u91 Z973 91),(R (R Z6012 u4 4) u68 68),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2161,Z7306,Z2161,Z2161⟩,Z3201,Z5208⟩⟩,⟨⟨⟨Z300,Z5424,Z300,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6779 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2480 108),Z7647,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3525⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5634 u120 120),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u30 Z1524 30),Z6892,(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2666,Z3887⟩,⟨⟨(R u8 Z797 8),Z5778,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u108 Z1858 108),Z7085,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u57 Z2947 57),(R Z5134 u120 120)⟩,⟨⟨(R Z1040 u68 68),Z6094,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u108 Z2258 108),Z7372,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3265,Z5244⟩⟩,⟨⟨⟨(R u8 Z377 8),Z5467,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R u91 Z1383 91),(R (R Z6801 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2562,Z7746,Z2562,Z2562⟩,Z3649⟩,⟨⟨(R u30 Z685 30),Z5688,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1596 91),Z6936,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z5067⟩,⟨⟨(R Z878 u85 85),(R Z5849 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7136,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,(R u121 Z2981 121),Z5155⟩,⟨⟨(R u30 Z1115 30),(R (R Z6717 u4 4) u68 68),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2329,Z7408,Z2329,Z2329⟩,Z3282,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5348 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1198 u85 85),(R (R Z6743 u4 4) u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u103 Z2426 103),Z7467,(R u103 Z2426 103),(R u103 Z2426 103)⟩,Z3339⟩,⟨⟨Z504,Z5531,Z504,Z504⟩,⟨(R u91 Z1427 91),(R (R Z6846 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2616,Z7811,Z2616,Z2616⟩,Z3820⟩,⟨⟨Z724,Z5732,Z724,Z724⟩,⟨(R Z1658 u94 94),Z7005,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2866,Z5091⟩,⟨⟨Z930,(R (R Z5966 u4 4) u68 68),Z930,Z930⟩,⟨(R Z2138 u44 44),Z7266,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z3132 121),Z5181⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5378 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1228,(R (R Z6762 u4 4) u68 68),Z1228,Z1228⟩,⟨(R u108 Z2462 108),Z7525,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3447⟩,⟨⟨Z592,Z5596,Z592,Z592⟩,⟨(R u30 Z1507 30),(R (R Z6870 u4 4) u68 68),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2654,Z3862⟩,⟨⟨Z775,Z5751,Z775,Z775⟩,⟨(R u103 Z1808 103),Z7036,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2932 121),Z5112⟩,⟨⟨(R u91 Z982 91),(R (R Z6022 u4 4) u68 68),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2181,Z7333,Z2181,Z2181⟩,(R Z3210 u94 94),Z5221⟩⟩,⟨⟨⟨(R u103 Z344 103),Z5433,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1331,(R (R Z6785 u4 4) u68 68),Z1331,Z1331⟩,⟨(R u121 Z2516 121),Z7662,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3572⟩,⟨⟨Z671,(R Z5647 u120 120),Z671,Z671⟩,⟨(R u27 Z1558 27),Z6905,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2681,Z5010⟩,⟨⟨Z813,(R Z5784 u120 120),Z813,Z813⟩,⟨(R u38 (R u37 Z1907 37) 38),Z7108,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u57 Z2952 57),Z5138⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z6280,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u108 Z2262 108),Z7384,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3269,Z5251⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5487,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1388 91),(R (R Z6805 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2574,Z7757,Z2574,Z2574⟩,Z3718⟩,⟨⟨(R u30 Z690 30),Z5693,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1620 30),Z6942,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R (R Z2805 u102 102) u120 120),Z5072⟩,⟨⟨Z898,Z5854,Z898,Z898⟩,⟨(R u103 (R u101 Z1998 101) 103),Z7160,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,(R u57 (R u27 Z3014 27) 57),(R Z5161 u120 120)⟩,⟨⟨Z1140,(R (R Z6723 u4 4) u68 68),Z1140,Z1140⟩,⟨Z2368,Z7426,Z2368,Z2368⟩,Z3291,Z5295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5361,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1202,(R (R Z6747 u4 4) u68 68),Z1202,Z1202⟩,⟨Z2438,Z7477,Z2438,Z2438⟩,Z3388⟩,⟨⟨Z510,(R Z5538 u120 120),Z510,Z510⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R Z6851 u4 4) u68 68),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2641,Z7839,Z2641,Z2641⟩,Z3824⟩,⟨⟨Z733,Z5737,Z733,Z733⟩,⟨(R (R Z1759 u97 97) u102 102),Z7012,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2875,Z5096⟩,⟨⟨Z935,(R (R Z5990 u4 4) u68 68),Z935,Z935⟩,⟨(R u108 Z2145 108),Z7281,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3158,(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5402,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1249 u120 120),(R (R Z6770 u4 4) u68 68),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2472 108),Z7540,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3491⟩,⟨⟨(R Z612 u68 68),Z5605,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u30 Z1511 30),(R (R Z6874 u4 4) u68 68),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2658,Z3874⟩,⟨⟨(R u8 Z782 8),Z5768,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1821,Z7062,Z1821,Z1821⟩,(R u121 Z2939 121),Z5116⟩,⟨⟨Z1011,Z6040,Z1011,Z1011⟩,⟨(R u108 Z2197 108),Z7354,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3234,(R Z5231 u120 120)⟩⟩,⟨⟨⟨(R u8 Z357 8),Z5440,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1356 u94 94),(R (R Z6790 u4 4) u68 68),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2541,Z7675,Z2541,Z2541⟩,Z3602⟩,⟨⟨(R u30 Z677 30),Z5653,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1571 27),Z6915,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2695 u120 120),(R Z5053 u120 120)⟩,⟨⟨(R Z825 u72 72),(R Z5824 u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u38 (R u37 Z1911 37) 38),Z7113,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,(R u121 Z2973 121),Z5147⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),Z6660,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u108 Z2267 108),Z7389,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3273,Z5256⟩⟩,⟨⟨⟨Z459,Z5494,Z459,Z459⟩,⟨(R u91 Z1393 91),(R (R Z6823 u4 4) u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2582,Z7763,Z2582,Z2582⟩,Z3750⟩,⟨⟨Z702,Z5697,Z702,Z702⟩,⟨Z1631,Z6954,Z1631,Z1631⟩,Z2815,Z5078⟩,⟨⟨Z909,(R Z5863 u120 120),Z909,Z909⟩,⟨(R u38 (R u8 Z2024 8) 38),Z7168,(R u38 (R u8 Z2024 8) 38),(R u38 (R u8 Z2024 8) 38)⟩,(R u121 (R u91 Z3040 91) 121),Z5165⟩,⟨⟨Z1148,(R (R Z6728 u4 4) u68 68),Z1148,Z1148⟩,⟨(R (R Z2377 u102 102) u109 109),Z7448,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3302,Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5322,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1164 21),(R (R Z6733 u4 4) u68 68),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2388,Z7455,Z2388,Z2388⟩,(R Z3314 u120 120)⟩,⟨⟨Z484,(R Z5503 u120 120),Z484,Z484⟩,⟨(R u27 Z1403 27),(R (R Z6828 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2589,Z7793,Z2589,Z2589⟩,Z3757⟩,⟨⟨Z712,(R Z5704 u120 120),Z712,Z712⟩,⟨Z1650,Z6979,Z1650,Z1650⟩,(R (R Z2854 u117 117) u120 120),(R Z5084 u120 120)⟩,⟨⟨Z920,(R Z5871 u120 120),Z920,Z920⟩,⟨(R u8 Z2031 8),Z7194,(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R Z3076 u44 44),(R Z5174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5369 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1209 8),(R (R Z6754 u4 4) u68 68),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2449,Z7483,Z2449,Z2449⟩,Z3415⟩,⟨⟨(R u91 Z544 91),(R Z5581 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z6857 u4 4) u68 68),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2647,Z7849,Z2647,Z2647⟩,Z3833⟩,⟨⟨Z753,Z5742,Z753,Z753⟩,⟨Z1765,Z7023,Z1765,Z1765⟩,Z2884,Z5103⟩,⟨⟨(R u91 Z967 91),(R (R Z6000 u4 4) u68 68),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2157 108),Z7302,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3186,Z5192⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5409,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6776 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2477,Z7565,Z2477,Z2477⟩,Z3521⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5625,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u30 Z1519 30),(R (R Z6879 u4 4) u68 68),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2663,Z3883⟩,⟨⟨(R u8 Z792 8),(R Z5775 u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1850,Z7077,Z1850,Z1850⟩,(R u121 Z2944 121),Z5129⟩,⟨⟨Z1033,Z6082,Z1033,Z1033⟩,⟨(R u108 Z2255 108),Z7364,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3262,Z5241⟩⟩,⟨⟨⟨(R u8 Z368 8),(R Z5460 u120 120),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1380 91),(R (R Z6797 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2556,Z7740,Z2556,Z2556⟩,Z3619⟩,⟨⟨Z682,Z5669,Z682,Z682⟩,⟨(R u91 Z1590 91),Z6927,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2764,Z5064⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5843 u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7133,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u121 Z2978 121),Z5152⟩,⟨⟨(R u30 Z1106 30),(R (R Z6714 u4 4) u68 68),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u108 Z2273 108),Z7405,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3278,(R Z5264 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5329,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,(R (R Z6739 u4 4) u68 68),Z1184,Z1184⟩,⟨(R (R Z2406 u39 39) u45 45),Z7463,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3321⟩,⟨⟨Z498,Z5518,Z498,Z498⟩,⟨(R u91 Z1424 91),(R (R Z6843 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2593,Z7806,Z2593,Z2593⟩,Z3776⟩,⟨⟨(R Z720 u94 94),(R Z5713 u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1654 u94 94),Z7000,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2863,Z5088⟩,⟨⟨Z926,(R (R Z5958 u4 4) u68 68),Z926,Z926⟩,⟨(R (R Z2112 u97 97) u109 109),Z7233,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3105,Z5178⟩⟩,⟨⟨⟨Z88,Z5375,Z88,Z88⟩,⟨(R u8 Z1220 8),(R (R Z6759 u4 4) u68 68),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2458 u44 44),Z7504,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3443⟩,⟨⟨Z566,Z5589,Z566,Z566⟩,⟨(R u30 Z1504 30),(R (R Z6861 u4 4) u68 68),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2651,Z3859⟩,⟨⟨Z772,(R Z5748 u120 120),Z772,Z772⟩,⟨(R (R Z1791 u33 33) u39 39),Z7030,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u57 Z2929 57),Z5108⟩,⟨⟨(R u91 Z977 91),(R (R Z6014 u4 4) u68 68),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2162,Z7312,Z2162,Z2162⟩,(R Z3207 u94 94),Z5210⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5430,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6781 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2481,Z7650,Z2481,Z2481⟩,Z3545⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5635,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u30 Z1525 30),Z6893,(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2667,Z4968⟩,⟨⟨Z806,(R Z5779 u120 120),Z806,Z806⟩,⟨(R u108 Z1861 108),Z7087,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u57 Z2948 57),Z5135⟩,⟨⟨(R Z1041 u68 68),Z6098,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u108 Z2259 108),Z7375,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3266,Z5245⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5469 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1384 91),(R (R Z6802 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2568,Z7754,Z2568,Z2568⟩,Z3707⟩,⟨⟨(R u30 Z687 30),(R Z5689 u120 120),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1597 91),Z6938,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z5069 u120 120)⟩,⟨⟨Z883,Z5850,Z883,Z883⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7137,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R u121 Z2982 121),Z5156⟩,⟨⟨Z1133,(R (R Z6719 u4 4) u68 68),Z1133,Z1133⟩,⟨Z2341,Z7409,Z2341,Z2341⟩,Z3283,(R Z5273 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5358,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1199,(R (R Z6744 u4 4) u68 68),Z1199,Z1199⟩,⟨(R Z2431 u109 109),Z7474,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3341⟩,⟨⟨Z506,Z5535,Z506,Z506⟩,⟨(R u91 Z1428 91),(R (R Z6847 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2621,Z7814,Z2621,Z2621⟩,Z3821⟩,⟨⟨Z726,(R Z5734 u120 120),Z726,Z726⟩,⟨Z1712,Z7008,Z1712,Z1712⟩,Z2867,Z5092⟩,⟨⟨Z931,(R (R Z5970 u4 4) u68 68),Z931,Z931⟩,⟨(R Z2140 u44 44),Z7267,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3138 121),Z5182⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5379,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,(R (R Z6764 u4 4) u68 68),Z1229,Z1229⟩,⟨Z2465,Z7529,Z2465,Z2465⟩,Z3449⟩,⟨⟨(R u108 Z598 108),Z5598,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u30 Z1508 30),(R (R Z6871 u4 4) u68 68),(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2655,Z3863⟩,⟨⟨Z776,Z5752,Z776,Z776⟩,⟨Z1811,Z7045,Z1811,Z1811⟩,(R u121 Z2933 121),Z5113⟩,⟨⟨Z993,(R (R Z6026 u4 4) u68 68),Z993,Z993⟩,⟨Z2188,Z7335,Z2188,Z2188⟩,Z3211,Z5223⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5434,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1353,(R (R Z6787 u4 4) u68 68),Z1353,Z1353⟩,⟨(R u121 Z2523 121),Z7664,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3574⟩,⟨⟨Z672,(R Z5648 u120 120),Z672,Z672⟩,⟨(R u27 Z1559 27),Z6909,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2687,Z5011⟩,⟨⟨Z815,(R Z5785 u120 120),Z815,Z815⟩,⟨(R u38 (R u37 Z1908 37) 38),Z7109,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,(R u57 Z2953 57),(R Z5144 u120 120)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z6570,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u108 Z2263 108),Z7385,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3270,Z5252⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5490 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1389 91),(R (R Z6819 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2578,Z7758,Z2578,Z2578⟩,Z3719⟩,⟨⟨(R u30 Z691 30),(R Z5694 u120 120),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1621 30),Z6944,(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2806,Z5073⟩,⟨⟨Z904,(R Z5857 u120 120),Z904,Z904⟩,⟨(R u103 (R u101 Z1999 101) 103),Z7162,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R u57 (R u27 Z3015 27) 57),Z5162⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R (R Z6725 u4 4) u68 68),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2371,Z7428,Z2371,Z2371⟩,Z3293,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5362,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1204 8),(R (R Z6748 u4 4) u68 68),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2439,Z7478,Z2439,Z2439⟩,Z3390⟩,⟨⟨Z511,Z5539,Z511,Z511⟩,⟨(R u30 (R u21 Z1456 21) 30),(R (R Z6852 u4 4) u68 68),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2642,Z7840,Z2642,Z2642⟩,Z3825⟩,⟨⟨Z737,Z5738,Z737,Z737⟩,⟨(R (R Z1760 u97 97) u102 102),Z7013,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,Z2876,(R Z5098 u120 120)⟩,⟨⟨Z936,(R (R Z5994 u4 4) u68 68),Z936,Z936⟩,⟨Z2150,Z7289,Z2150,Z2150⟩,(R u30 Z3173 30),(R Z5188 u120 120)⟩⟩,⟨⟨⟨Z247,Z5403,Z247,Z247⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6771 u4 4) u68 68),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2473 108),Z7544,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3493⟩,⟨⟨Z621,Z5606,Z621,Z621⟩,⟨(R u30 Z1512 30),(R (R Z6875 u4 4) u68 68),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2659,Z3875⟩,⟨⟨Z783,Z5769,Z783,Z783⟩,⟨Z1824,Z7065,Z1824,Z1824⟩,(R u121 Z2940 121),Z5117⟩,⟨⟨Z1016,Z6042,Z1016,Z1016⟩,⟨(R u108 Z2198 108),Z7356,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3247,Z5233⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5443,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1358 u94 94),(R (R Z6791 u4 4) u68 68),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2545,Z7676,Z2545,Z2545⟩,Z3613⟩,⟨⟨Z678,(R Z5659 u120 120),Z678,Z678⟩,⟨(R u91 Z1580 91),Z6917,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2696 u120 120),Z5059⟩,⟨⟨Z826,(R Z5834 u120 120),Z826,Z826⟩,⟨(R u38 (R u37 Z1912 37) 38),Z7114,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,(R u121 Z2974 121),Z5148⟩,⟨⟨(R u21 Z1099 21),Z6676,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z2268 108),Z7391,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3274,Z5257⟩⟩,⟨⟨⟨Z471,(R Z5495 u120 120),Z471,Z471⟩,⟨(R u27 Z1395 27),(R (R Z6824 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2583,Z7765,Z2583,Z2583⟩,Z3752⟩,⟨⟨Z704,(R Z5698 u120 120),Z704,Z704⟩,⟨Z1640,Z6957,Z1640,Z1640⟩,(R (R Z2827 u39 39) u53 53),Z5079⟩,⟨⟨Z911,(R Z5864 u120 120),Z911,Z911⟩,⟨(R u38 (R u8 Z2026 8) 38),Z7180,(R u38 (R u8 Z2026 8) 38),(R u38 (R u8 Z2026 8) 38)⟩,(R u121 (R u91 Z3041 91) 121),(R Z5168 u120 120)⟩,⟨⟨(R u21 Z1151 21),(R (R Z6729 u4 4) u68 68),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7449,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3303,(R Z5303 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z5323 u120 120),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1180,(R (R Z6734 u4 4) u68 68),Z1180,Z1180⟩,⟨Z2389,Z7457,Z2389,Z2389⟩,(R Z3315 u120 120)⟩,⟨⟨Z485,(R Z5504 u120 120),Z485,Z485⟩,⟨(R u91 Z1421 91),(R (R Z6839 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2590,Z7803,Z2590,Z2590⟩,Z3760⟩,⟨⟨Z715,Z5706,Z715,Z715⟩,⟨Z1651,Z6993,Z1651,Z1651⟩,Z2860,Z5085⟩,⟨⟨Z923,Z5872,Z923,Z923⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z7207,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u108 Z3095 108),Z5175⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5370,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1211 8),(R (R Z6755 u4 4) u68 68),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2450,Z7484,Z2450,Z2450⟩,Z3425⟩,⟨⟨(R u91 Z548 91),(R Z5582 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1501 30),(R (R Z6858 u4 4) u68 68),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2648,Z7850,Z2648,Z2648⟩,Z3835⟩,⟨⟨Z754,(R Z5743 u120 120),Z754,Z754⟩,⟨Z1773,Z7025,Z1773,Z1773⟩,Z2885,Z5105⟩,⟨⟨(R u91 Z970 91),(R (R Z6006 u4 4) u68 68),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z2158 108),Z7303,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3192,Z5196⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5412 u120 120),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6777 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2478 108),Z7644,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3522⟩,⟨⟨Z656,Z5629,Z656,Z656⟩,⟨(R u30 Z1520 30),(R (R Z6880 u4 4) u68 68),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2664,Z3884⟩,⟨⟨(R u8 Z794 8),Z5776,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u108 Z1855 108),Z7079,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2945 121),Z5131⟩,⟨⟨(R Z1038 u68 68),Z6084,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u108 Z2256 108),Z7367,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3263,Z5242⟩⟩,⟨⟨⟨(R u8 Z369 8),Z5463,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1381 91),(R (R Z6798 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2557,Z7742,Z2557,Z2557⟩,Z3644⟩,⟨⟨(R u30 Z683 30),Z5670,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1591 91),Z6928,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2771,Z5065⟩,⟨⟨(R u65 Z859 65),(R Z5847 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7134,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u121 Z2979 121),(R Z5153 u120 120)⟩,⟨⟨Z1108,(R (R Z6715 u4 4) u68 68),Z1108,Z1108⟩,⟨(R u108 Z2274 108),Z7406,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3279,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5336 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1196 u85 85),(R (R Z6740 u4 4) u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u103 Z2416 103),Z7464,(R u103 Z2416 103),(R u103 Z2416 103)⟩,Z3323⟩,⟨⟨Z499,Z5525,Z499,Z499⟩,⟨(R u91 Z1425 91),(R (R Z6844 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2594,Z7807,Z2594,Z2594⟩,Z3787⟩,⟨⟨(R Z722 u94 94),Z5715,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1655 u94 94),Z7001,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2864,Z5089⟩,⟨⟨Z927,(R (R Z5960 u4 4) u68 68),Z927,Z927⟩,⟨Z2117,Z7249,Z2117,Z2117⟩,(R u57 Z3106 57),(R Z5179 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5376,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1221 8),(R (R Z6760 u4 4) u68 68),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2460 u44 44),Z7506,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3445⟩,⟨⟨Z577,(R Z5594 u120 120),Z577,Z577⟩,⟨(R u30 Z1505 30),(R (R Z6862 u4 4) u68 68),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2652,Z3860⟩,⟨⟨Z773,(R Z5749 u120 120),Z773,Z773⟩,⟨(R u103 Z1796 103),Z7031,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u121 Z2930 121),Z5109⟩,⟨⟨(R u91 Z979 91),(R (R Z6016 u4 4) u68 68),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2168,Z7314,Z2168,Z2168⟩,(R Z3208 u94 94),Z5214⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z5431,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6783 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2485,Z7652,Z2485,Z2485⟩,Z3566⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5637,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u30 Z1526 30),Z6897,(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2676,Z5000⟩,⟨⟨Z807,Z5780,Z807,Z807⟩,⟨(R Z1867 u68 68),Z7091,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u57 Z2949 57),Z5136⟩,⟨⟨(R u21 Z1044 21),Z6100,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z2260 108),Z7376,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3267,Z5246⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5470,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1385 91),(R (R Z6803 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2571,Z7755,Z2571,Z2571⟩,Z3708⟩,⟨⟨(R u30 Z688 30),Z5690,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1598 91),Z6940,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z5070⟩,⟨⟨Z887,Z5851,Z887,Z887⟩,⟨(R u103 (R u101 Z1996 101) 103),Z7144,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R u57 (R u27 Z3003 27) 57),Z5158⟩,⟨⟨Z1134,(R (R Z6721 u4 4) u68 68),Z1134,Z1134⟩,⟨(R Z2352 u45 45),Z7410,(R Z2352 u45 45),(R Z2352 u45 45)⟩,Z3284,Z5293⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5359 u120 120),Z35,Z35⟩,⟨(R Z1200 u85 85),(R (R Z6745 u4 4) u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2435,Z7475,Z2435,Z2435⟩,Z3382⟩,⟨⟨Z507,Z5536,Z507,Z507⟩,⟨(R u91 Z1429 91),(R (R Z6848 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2623,Z7836,Z2623,Z2623⟩,Z3822⟩,⟨⟨Z728,Z5735,Z728,Z728⟩,⟨Z1726,Z7010,Z1726,Z1726⟩,Z2868,Z5093⟩,⟨⟨Z932,(R (R Z5974 u4 4) u68 68),Z932,Z932⟩,⟨(R Z2141 u44 44),Z7270,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z3144 121),(R Z5183 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5399 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1232,(R (R Z6767 u4 4) u68 68),Z1232,Z1232⟩,⟨(R u108 Z2467 108),Z7530,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3488⟩,⟨⟨(R u108 Z604 108),Z5603,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1509 30),(R (R Z6872 u4 4) u68 68),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2656,Z3866⟩,⟨⟨Z777,Z5755,Z777,Z777⟩,⟨Z1818,Z7053,Z1818,Z1818⟩,(R u121 Z2934 121),Z5114⟩,⟨⟨Z1002,Z6034,Z1002,Z1002⟩,⟨(R Z2193 u44 44),Z7337,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3219,Z5224⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5436,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1354 u94 94),(R (R Z6788 u4 4) u68 68),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u121 Z2529 121),Z7665,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3598⟩,⟨⟨Z673,(R Z5649 u120 120),Z673,Z673⟩,⟨(R u27 Z1560 27),Z6911,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2688,(R Z5043 u120 120)⟩,⟨⟨Z819,(R Z5813 u120 120),Z819,Z819⟩,⟨(R u38 (R u37 Z1909 37) 38),Z7110,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R u57 Z2954 57),Z5145⟩,⟨⟨Z1095,Z6572,Z1095,Z1095⟩,⟨(R u108 Z2264 108),Z7386,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3271,(R Z5254 u120 120)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5491,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),(R (R Z6820 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2579,Z7761,Z2579,Z2579⟩,Z3722⟩,⟨⟨Z699,Z5695,Z699,Z699⟩,⟨(R u30 Z1622 30),Z6947,(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2811,Z5074⟩,⟨⟨Z906,(R Z5859 u120 120),Z906,Z906⟩,⟨(R u103 (R u101 Z2000 101) 103),Z7164,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R u121 (R u91 Z3029 91) 121),Z5163⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z6726 u4 4) u68 68),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2374,Z7430,Z2374,Z2374⟩,Z3294,Z5297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5366,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1205,(R (R Z6749 u4 4) u68 68),Z1205,Z1205⟩,⟨Z2443,Z7479,Z2443,Z2443⟩,Z3395⟩,⟨⟨(R u27 Z522 27),Z5567,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z6853 u4 4) u68 68),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2644,Z7841,Z2644,Z2644⟩,Z3829⟩,⟨⟨Z739,(R Z5739 u120 120),Z739,Z739⟩,⟨(R (R Z1761 u97 97) u102 102),Z7014,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2879,Z5099⟩,⟨⟨(R u27 Z941 27),(R (R Z5997 u4 4) u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2154 108),Z7295,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u30 Z3174 30),(R Z5189 u120 120)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z5404 u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6773 u4 4) u68 68),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2474 108),Z7552,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3512⟩,⟨⟨(R Z639 u5 5),Z5607,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 Z1513 30),(R (R Z6876 u4 4) u68 68),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2660,Z3880⟩,⟨⟨(R u8 Z785 8),(R Z5770 u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1830,Z7072,Z1830,Z1830⟩,(R u121 Z2941 121),(R Z5123 u120 120)⟩,⟨⟨Z1022,Z6068,Z1022,Z1022⟩,⟨Z2222,Z7358,Z2222,Z2222⟩,Z3258,Z5234⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5444,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u27 Z1377 27),(R (R Z6792 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2551,Z7680,Z2551,Z2551⟩,Z3614⟩,⟨⟨(R u30 Z679 30),Z5660,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1584 91),Z6922,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2698 u120 120),Z5061⟩,⟨⟨(R Z827 u72 72),Z5838,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z7128,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u121 Z2975 121),Z5149⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),Z6692,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u108 Z2269 108),Z7394,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3275,Z5261⟩⟩,⟨⟨⟨Z475,Z5496,Z475,Z475⟩,⟨(R u27 Z1396 27),(R (R Z6825 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2584,Z7766,Z2584,Z2584⟩,Z3754⟩,⟨⟨Z706,Z5699,Z706,Z706⟩,⟨Z1641,Z6972,Z1641,Z1641⟩,(R (R Z2829 u39 39) u53 53),Z5081⟩,⟨⟨Z913,(R Z5865 u120 120),Z913,Z913⟩,⟨(R u38 (R u8 Z2027 8) 38),Z7182,(R u38 (R u8 Z2027 8) 38),(R u38 (R u8 Z2027 8) 38)⟩,Z3052,Z5169⟩,⟨⟨(R u21 Z1152 21),(R (R Z6730 u4 4) u68 68),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7450,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3306,(R Z5308 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19350 ok19350)
