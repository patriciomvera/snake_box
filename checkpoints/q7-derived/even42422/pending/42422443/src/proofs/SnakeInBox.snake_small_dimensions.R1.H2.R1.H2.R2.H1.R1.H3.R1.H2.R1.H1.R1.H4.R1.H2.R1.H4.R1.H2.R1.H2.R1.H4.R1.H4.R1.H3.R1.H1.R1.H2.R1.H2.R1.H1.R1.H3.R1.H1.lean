import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s32144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 140748226822176) (lf 57349)) (node (lf 1351717) (lf 92368305881128) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 95660598984732) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132963) (lf 1117010363386036310) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 11342651529) (lf 3408193) (lf 1071977670210601020) (lf 11342651529)) (node (lf 8560118009301034123428) (lf 98965375647796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489704943750) (lf 7379454321087469649950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020815994978472) (lf 15839494323) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494649641645491191848) (lf 1008922877850550356) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 103367511432038939215151126) (lf 9150620980841263448104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 1071944681640542240) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022454287) (lf 107215269134364) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 139651063988348) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 9371810779537410097204) (lf 16846135515) (lf 16846135515)) (node (lf 141304358887647) (lf 990876590349172756) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204363) (lf 3408159) (lf 122056797306916) (lf 1204363)) (node (lf 810740302977712260) (lf 125353654517804) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 70922862567457) (lf 963865983540641820) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563847118569510) (lf 139646433460336) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11745353871) (lf 3342663) (lf 14899970142) (lf 11745353871)) (node (lf 26941055131685) (lf 102263910432826) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557845983430) (lf 9371810767442782191646) (lf 127557845983430) (lf 127557845983430)) (node (lf 69826572574823) (lf 8191020976244990836744) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48929945346057) (lf 3408255) (lf 48929945346057) (lf 48929945346057)) (node (lf 93089501971846011145191444) (lf 1026938375871692886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106603593) (lf 900822184887795756) (lf 48934106603593) (lf 48934106603593)) (node (lf 974935) (lf 12617613372) (lf 974935) (lf 974935))) (node (node (lf 122608365609119) (lf 13087244316) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559979) (lf 83571205570584) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 102262903799866) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023743073) (lf 103364025614356) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 122057199960106) (lf 11074084997)) (node (lf 11745419399) (lf 963865987097739310) (lf 11745419399) (lf 11745419399)) (node (lf 106115557105825) (lf 1116994970222805020) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498665) (lf 12013748250) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96766553849992) (lf 3277151) (lf 1062971572346404952) (lf 96766553849992)) (node (lf 105015240155307) (lf 1026926277485690944) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040714439) (lf 1026913080728453160) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913457) (lf 14765064200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307817394325) (lf 878307490654584856) (lf 119307817394325) (lf 119307817394325)) (node (lf 516153) (lf 1117015865977405536) (lf 516153) (lf 516153)) (node (lf 66526963769369) (lf 1117009263874179116) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956185305) (lf 15839494284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 35736342749209) (lf 1008913529518686238) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 900803495874592792) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 9371900862525073948744) (lf 1843297) (lf 1843297)) (node (lf 141303956119745) (lf 87971265249306) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 140749300564016) (lf 13356032135)) (node (lf 92919941079177) (lf 900818890849321012) (lf 92919941079177) (lf 92919941079177)) (node (lf 827465) (lf 123152819290140) (lf 827465) (lf 827465)) (node (lf 66527500509225) (lf 2023644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004465171) (lf 3162479) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781442908838841073806) (lf 1008916280780783688) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7852433429) (lf 8412616109902717845544) (lf 7852433429) (lf 7852433429)) (node (lf 2007251) (lf 1044916486806503444) (lf 2007251) (lf 2007251))) (node (node (lf 1270046982769180699) (lf 1116999920173121560) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1368215) (lf 126456924340326) (lf 1368215) (lf 1368215)) (node (lf 123709622493337) (lf 837765196524503086) (lf 123709622493337) (lf 123709622493337)) (node (lf 16846119099) (lf 1062939681542668302) (lf 16846119099) (lf 16846119099))) (node (node (lf 15100813471) (lf 878300894658461736) (lf 15100813471) (lf 15100813471)) (node (lf 68723570745373) (lf 1008893184392282140) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474209) (lf 1144024264971518024) (lf 141302345474209) (lf 141302345474209)) (node (lf 3547567) (lf 1044956070164627482) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3408153) (lf 999920074293493792) (lf 286727)) (node (lf 55528894308389) (lf 95666840125484) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 116553870049308) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132901) (lf 1117015861212676192) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 127556637229126) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 878307492936286266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4899528713) (lf 810734797835304990) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 693631317556019208) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (node (lf 11879702697) (lf 1035944475614822484) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 1116985074887098408) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 846770197829746730) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165839) (lf 116561319460892) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526425) (lf 900803493189877784) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 864793390553235514) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099734106302) (lf 1062937482922033172) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3244321) (lf 140748495257636) (lf 1597587)) (node (lf 1026919682161262724) (lf 136348770959404) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 96718788228421268288241696) (lf 95665833492508) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777063) (lf 16577003528) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9597722761) (lf 3539285) (lf 17181671552) (lf 9597722761)) (node (lf 11068316686594672508964) (lf 102263910531130) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 127557845983368) (lf 9371954882630858309662) (lf 127557845983368) (lf 127557845983368)) (node (lf 1648379043718676526) (lf 84671522357256) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 31338296188937) (lf 3539327) (lf 31338296188937) (lf 31338296188937)) (node (lf 93091568025196665124454420) (lf 117660831318102) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 1116994970222805036) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023639) (lf 13288702022) (lf 2023639) (lf 2023639))) (node (node (lf 122606218043535) (lf 878294296917508126) (lf 122606218043535) (lf 122606218043535)) (node (lf 138001394393243) (lf 7084360455804573614104) (lf 138001394393243) (lf 138001394393243)) (node (lf 1576329145255452702) (lf 1008911877164236864) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70926889590881) (lf 118757188632596) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1006706695) (lf 3309867) (lf 1062968270724464682) (lf 1006706695)) (node (lf 1384489) (lf 1026927929101942830) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 1026930672914726940) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755017) (lf 12013879338) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 3440993) (lf 1071978771869712478) (lf 1204243)) (node (lf 131403519221927) (lf 107215269527616) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 1144006672784916520) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323209264) (lf 130851011411976) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 119307817394313) (lf 954870333587488792) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104730989123072213014) (lf 1144037463741677664) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709622509781) (lf 117656066375724) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445854497302812360888) (lf 1153043559793819742) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528777241) (lf 86870747643934) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064438813) (lf 954846691403137048) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010280481) (lf 9371909869724328706120) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304291655872) (lf 7969759136447480545306) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 129757137469488) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 963869285632622644) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 1117018059967332380) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 16577790056) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1035937878545055816) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 900812292772921384) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023635) (lf 972862191303327770) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 1144021517937393688) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 1144040762276560998) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 9150485876150976970798) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020102025499227619388) (lf 103363622961166) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 123708011454617) (lf 900827139132686376) (lf 123708011454617) (lf 123708011454617)) (node (lf 105565801365684) (lf 1144001175226662940) (lf 105565801365684) (lf 105565801365684)) (node (lf 1153045214564909216) (lf 1008922872280514644) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227913) (lf 93469226123296) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 1062977066146529312) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 102263909990444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 126450682658844) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 9150621013826612281444) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1400971) (lf 3260741) (lf 129757137649734) (lf 1400971)) (node (lf 1342104577880981547) (lf 954870335869190202) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7047159881) (lf 1008893184392396830) (lf 7047159881) (lf 7047159881)) (node (lf 15772442795) (lf 1044912088491556872) (lf 15772442795) (lf 15772442795))) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 1117009268907638868) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 954858784151683116) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 120957688709162) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798358) (lf 125353654517788) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622809) (lf 7379454317788934766616) (lf 16711622809) (lf 16711622809)) (node (lf 123160135155924) (lf 9150539925943575281722) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105473) (lf 990882087907393556) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 8781650068370359042084) (lf 1409359877)) (node (lf 6912548903) (lf 139647305891884) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 900818886352863260) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 16577691788) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879440521) (lf 3473751) (lf 15839592552) (lf 11879440521)) (node (lf 61026184060971) (lf 900825487919087680) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695883) (lf 86869741010974) (lf 1695883) (lf 1695883)) (node (lf 140203773485231) (lf 93467615510536) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252196339615170568) (lf 878288798956634136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702859460773) (lf 117660831416406) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882073) (lf 1144019866924613676) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943288) (lf 14899314782) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140627843104918) (lf 864777999202385950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227824150620029098) (lf 9150395792063801491480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099679) (lf 1116998268758130752) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889394241) (lf 15838904340) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 103365904662576) (lf 9597689991)) (node (lf 57727112224777) (lf 1116999921649516590) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595545760) (lf 1144024264971190300) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129454227529) (lf 16577429564) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 3375461) (lf 1153052362329292910) (lf 10403094675)) (node (lf 96218744414351) (lf 107215269625920) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 7379535391378320605224) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 1071986462813962248) (lf 958563) (lf 958563))) (node (node (lf 7969822190145161576596) (lf 1008913529116033048) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515671) (lf 125357412712548) (lf 1515671) (lf 1515671)) (node (lf 123709622509769) (lf 126452159529004) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056315) (lf 5682263785514463297550) (lf 2056315) (lf 2056315))) (node (node (lf 10625756950164884652056) (lf 86870747742238) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 1008889886931681304) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212121) (lf 1026930673720262728) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195139) (lf 103364428267546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083657170950) (lf 3359035) (lf 118759872987196) (lf 9740205152083657170950)) (node (lf 101716168319113) (lf 1026919680415924276) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229558448218118) (lf 126452159528988) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 136904835899593) (lf 15973376110) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371454885892) (lf 3457393) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 1117002671837872200) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 9150539916047970631720) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859795) (lf 129752707989530) (lf 1859795) (lf 1859795))) (node (node (lf 981886983751221386) (lf 9328492572) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8120639541) (lf 13087244400) (lf 8120639541) (lf 8120639541)) (node (lf 9150593986187843240136) (lf 1035923579323858990) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2089087) (lf 122055320911886) (lf 2089087) (lf 2089087))) (node (node (lf 2885984291) (lf 1008898684836642856) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 900812289282998300) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 116556554960980) (lf 15504023779) (lf 15504023779)) (node (lf 3162383) (lf 103364830920736) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 96768029491236) (lf 1138823)) (node (lf 125906229436579) (lf 116557561364524) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 139646432804892) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611172) (lf 126452159610982) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 148437156880390) (lf 3211591) (lf 127557845188696) (lf 148437156880390)) (node (lf 1053937981793255562) (lf 1008913531397734458) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107668906183) (lf 783713204097630238) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941738) (lf 6051198663690790535176) (lf 1941738) (lf 1941738))) (node (node (lf 14429708439) (lf 3506557) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 1144030866671910996) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 837768490630152236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117027413064843444) (lf 846773496364630064) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 122606352326811) (lf 13087146012) (lf 122606352326811) (lf 122606352326811)) (node (lf 67623924883483) (lf 837753097467297816) (lf 67623924883483) (lf 67623924883483)) (node (lf 15034196180) (lf 1035930176393625658) (lf 15034196180) (lf 15034196180)) (node (lf 70927023841345) (lf 990885386442326036) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 172037) (lf 3408169) (lf 103365502009386) (lf 172037)) (node (lf 11342766215) (lf 878307492130979886) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744801) (lf 1008908577555300380) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 16577052686) (lf 1908841) (lf 1908841))) (node (node (lf 11879587981) (lf 3227993) (lf 999920078051590232) (lf 11879587981)) (node (lf 91276186993368266130636814) (lf 963875882702389312) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1794187) (lf 837761893560320040) (lf 1794187) (lf 1794187)) (node (lf 1076488969238724782) (lf 108860778528776) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 119307280507029) (lf 810731505138958360) (lf 119307280507029) (lf 119307280507029)) (node (lf 9002857885867424759972) (lf 1026943873429831776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 109959484866604) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956283625) (lf 17181016192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1318945) (lf 954870333990141982) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 7822320290746845429784) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 9372062987713613070400) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926084087873) (lf 8781623037976501747732) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 122057602613296) (lf 10134610055)) (node (lf 89464347826474012186542088) (lf 1144021519413788718) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1630403) (lf 1008923970718318620) (lf 1630403) (lf 1630403)) (node (lf 57731139051561) (lf 16577658968) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161240211) (lf 3408231) (lf 14161240211) (lf 14161240211)) (node (lf 131403384938639) (lf 954873085252239432) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 9150422822457658785832) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 846758103201841172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 1035935126880305176) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 125357412810852) (lf 1466519) (lf 1466519)) (node (lf 119311441666201) (lf 136347764326444) (lf 119311441666201) (lf 119311441666201)) (node (lf 17114816747) (lf 84671925010446) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805829785) (lf 92368305225768) (lf 10805829785) (lf 10805829785)) (node (lf 68723839311901) (lf 756691601501437980) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025179297) (lf 9150620998433449492552) (lf 123710025179297) (lf 123710025179297)) (node (lf 3416479) (lf 122056126218266) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187370119) (lf 3522875) (lf 15839232060) (lf 110511187370119)) (node (lf 128105521225897) (lf 98965375549492) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466157489772093634) (lf 136347764326428) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425576) (lf 1112516665805701208) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117110136316053) (lf 3424627) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 1144024269602144328) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269653364884) (lf 8486529186987256873000) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389599349) (lf 120957017620512) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 107214463729692) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825541145) (lf 136352529088632) (lf 3825541145) (lf 3825541145)) (node (lf 9150593986187843141784) (lf 1144009971320455214) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 115457138711704186634616894) (lf 140747018862606) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11476983971) (lf 92368305782824) (lf 11476983971) (lf 11476983971)) (node (lf 8523358271) (lf 92366493253660) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 1144030862041382996) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 122056528871456) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 8191327234213792120864) (lf 155653)) (node (lf 29139809902627) (lf 107213659013160) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341855) (lf 98959536521244) (lf 8523341855) (lf 8523341855)) (node (lf 128108474425509) (lf 1117015860944175200) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 13490135177) (lf 3440961) (lf 118760544075846) (lf 13490135177)) (node (lf 8560081976655523119240) (lf 107214464319540) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 756691606333358110) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 129757271015475) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087049461892) (lf 3449251) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11216124826914795126824) (lf 1026937272601968724) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511405016791359471638) (lf 1116985074618597416) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566549) (lf 11007000612) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165851) (lf 109960491499548) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 756688302966538264) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 900818889842688052) (lf 14832853147) (lf 14832853147)) (node (lf 141304358887615) (lf 8559982885914686996500) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3440927) (lf 127554355527716) (lf 1335435)) (node (lf 1026919682362613922) (lf 125357412614188) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 70922862469153) (lf 1035923578652311580) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777123) (lf 1144050653250683000) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 13892837519) (lf 3391829) (lf 15571058792) (lf 13892837519)) (node (lf 33538393350187) (lf 107214866874426) (lf 33538393350187) (lf 33538393350187)) (node (lf 118760746303624) (lf 9371846796239801221150) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856897071) (lf 8559955857719852957704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143619751945) (lf 3441023) (lf 18143619751945) (lf 18143619751945)) (node (lf 93091568025198314593337380) (lf 1035945571368353878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882133) (lf 954865381221548076) (lf 66526426882133) (lf 66526426882133)) (node (lf 2040055) (lf 120958896668732) (lf 2040055) (lf 2040055))) (node (node (lf 87421577519247) (lf 139647305891868) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 6641611576436974796824) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 1116994970491748410) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023743041) (lf 990895282047123476) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 15839084586) (lf 10000375941)) (node (lf 15503581351) (lf 963877534318641198) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 102262903357468) (lf 141300197728433) (lf 141300197728433)) (node (lf 66528037642343) (lf 12013797408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96767761825932) (lf 3318163) (lf 1062977069904625752) (lf 96767761825932)) (node (lf 97318524510351) (lf 1026927930309902400) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165199) (lf 1035920280117411880) (lf 13893165199) (lf 13893165199)) (node (lf 70926084202545) (lf 122054918258696) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715094446217) (lf 900803497686532120) (lf 101715094446217) (lf 101715094446217)) (node (lf 466967) (lf 123154631458912) (lf 466967) (lf 466967)) (node (lf 66526426767385) (lf 116556554731564) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303956185273) (lf 130856648802414) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53328528793625) (lf 1026907585788018718) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 9150485864056349065240) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329689) (lf 8265105225299742343240) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304291852512) (lf 90170288537626) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 1122313) (lf 3473717) (lf 990910677089189936) (lf 1122313)) (node (lf 128104447402149) (lf 900827139937992756) (lf 128104447402149) (lf 128104447402149)) (node (lf 6778691657) (lf 1117015860944044060) (lf 6778691657) (lf 6778691657)) (node (lf 108807456308923179341512744) (lf 14899634270) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 1026930675532202056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 8486403086197690269736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 738675010679635994) (lf 2007219) (lf 2007219))) (node (node (lf 1270046982634954770) (lf 83572212858904) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 2023591) (lf 1117019164512288870) (lf 2023591) (lf 2023591)) (node (lf 136903762026697) (lf 864786793483468846) (lf 136903762026697) (lf 136903762026697)) (node (lf 1144052309766652090) (lf 93468018163726) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 123708011454623) (lf 878304193193394216) (lf 123708011454623) (lf 123708011454623)) (node (lf 95507501207548606221221916) (lf 1026907583170199580) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345441441) (lf 1117002667073142856) (lf 141302345441441) (lf 141302345441441)) (node (lf 3383707) (lf 129757137289242) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3424537) (lf 1044956070567280672) (lf 286739)) (node (lf 55528894341157) (lf 107214061027372) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 117653515894812) (lf 17114341567) (lf 17114341567)) (node (lf 134705812644005) (lf 9372063005305799114848) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1155211) (lf 3178821) (lf 15839313990) (lf 1155211)) (node (lf 1400875) (lf 900822189384204346) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 864777994169057310) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943843) (lf 738667313829806088) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 12953460911) (lf 116557561593940) (lf 12953460911) (lf 12953460911)) (node (lf 122610110881943) (lf 9372062974519473537064) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 891806194103533610) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915351) (lf 117660831105052) (lf 52228882915351) (lf 52228882915351)) (node (lf 16711688377) (lf 1026904284635299864) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 900822188377571386) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099733975230) (lf 8781370836397368541204) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597603) (lf 3277089) (lf 1062968270321811492) (lf 1597603)) (node (lf 1026919682362613892) (lf 136352529055788) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 96718788228421268288176160) (lf 1144009971319816220) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108608413863) (lf 1466508) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805698701) (lf 3359063) (lf 127558247841886) (lf 10805698701)) (node (lf 1351112876781576228) (lf 107214866972730) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1695939) (lf 1035914783230836766) (lf 1695939) (lf 1695939)) (node (lf 1648386740367253550) (lf 87970057289736) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 48930482233353) (lf 83572212072472) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916265447589) (lf 1117010364661170262) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 102262903357484) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 120959567757382) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 878300893987373086) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015911211163) (lf 7379508360984463310872) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 9150593972437638709312) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889590849) (lf 14765162516) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 129757137420330) (lf 4764803079)) (node (lf 57727112241161) (lf 95666840666158) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197630113) (lf 109958679560220) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500754985) (lf 12013928496) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 3490145) (lf 129757943136360) (lf 1812111379)) (node (lf 105015240155279) (lf 1116998270033264704) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 7822203205952626606120) (lf 5839167571) (lf 5839167571)) (node (lf 13577380161132323209264) (lf 140746616209416) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 119309428072601) (lf 963853892469833752) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515699) (lf 1035953267949748324) (lf 1515699) (lf 1515699)) (node (lf 119311441764553) (lf 1144031961552699436) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445854497302812229816) (lf 129757942481000) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 53330676293661) (lf 107212987826206) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 8265105198911463276568) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450662432) (lf 9150593976835685220424) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1157564758855778496) (lf 990885386844979226) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 9740205143286557491204) (lf 3408183) (lf 8781695110963702595632) (lf 9740205143286557491204)) (node (lf 101716705222821) (lf 963877534721294388) (lf 101716705222821) (lf 101716705222821)) (node (lf 56630687899719) (lf 125352647884828) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 1933491) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 109960491827272) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007239381) (lf 9371846801737359360040) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056419) (lf 120956614967322) (lf 2056419) (lf 2056419))) (node (node (lf 837756402512576650) (lf 107212987154460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543157) (lf 136348770959472) (lf 4362543157) (lf 4362543157)) (node (lf 123709622395033) (lf 9371846805035894243374) (lf 123709622395033) (lf 123709622395033)) (node (lf 1711438235534573628) (lf 108861181181966) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 15101075617) (lf 954855489308098600) (lf 15101075617) (lf 15101075617)) (node (lf 12886450362) (lf 92361929850908) (lf 12886450362) (lf 12886450362)) (node (lf 1153045214430691488) (lf 9150593983432754987092) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260681) (lf 7969759139746015428640) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1071986464424575008) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 107214866432044) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 7516553244) (lf 12819226783) (lf 12819226783)) (node (lf 1062977070778040484) (lf 1117018059967430756) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9463480452) (lf 3293509) (lf 1071986466974711878) (lf 9463480452)) (node (lf 1342104577746755618) (lf 963872584167505978) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 5973286921) (lf 86868935147550) (lf 5973286921) (lf 5973286921)) (node (lf 16846250155) (lf 5460875831733246869512) (lf 16846250155) (lf 16846250155))) (node (node (lf 14429659287) (lf 3416479) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 116557561692244) (lf 483379) (lf 483379)) (node (lf 9076798002144061571270) (lf 1008901980485435436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547861) (lf 999892585160622122) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615255) (lf 125357412614172) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 7822176175558769311768) (lf 1531963) (lf 1531963)) (node (lf 123160135155924) (lf 954865383906115642) (lf 123160135155924) (lf 123160135155924)) (node (lf 70927023841401) (lf 8560027921910960783380) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 1153051257985826852) (lf 2483101701)) (node (lf 6912598055) (lf 139651063988268) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744829) (lf 864793387331960860) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076843046387410583718) (lf 135804585345118) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587983) (lf 3490135) (lf 15973843054) (lf 11879587983)) (node (lf 61026184060943) (lf 900827140743299136) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 1144001175227334686) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 8191120055436793167880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84628054252200188107210760) (lf 878294296514854936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 134702859460757) (lf 1144031962425442390) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287332425) (lf 963880277192015916) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445950812216) (lf 15570403432) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104910) (lf 900806796221415454) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 9371756720948718764056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 105561438683200) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621089889) (lf 130851816718356) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134560903) (lf 3440943) (lf 108863462883376) (lf 10134560903)) (node (lf 57727649128457) (lf 95666840764462) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595480224) (lf 116555749425180) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129454227497) (lf 13289021510) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (node (lf 131403384971431) (lf 1144019867797536832) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698602707) (lf 7822257249148155150376) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 738668413609869326) (lf 958515) (lf 958515))) (node (node (lf 7969822186296669536392) (lf 1026904287253135384) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2023609) (lf 1117018061242564708) (lf 2023609) (lf 2023609)) (node (lf 136904298930391) (lf 136347495825452) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523849851) (lf 5903624714399380570126) (lf 8523849851) (lf 8523849851))) (node (node (lf 87046201075363972919820312) (lf 107212987924510) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 9150593950447406153752) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 9150611991234194735176) (lf 141302345490653) (lf 141302345490653)) (node (lf 3227907) (lf 108861986488346) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152083657170948) (lf 3391803) (lf 14765490236) (lf 9740205152083657170948)) (node (lf 128105521160357) (lf 1026927929504596020) (lf 128105521160357) (lf 128105521160357)) (node (lf 127007486189767) (lf 136347495825436) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899561) (lf 16577839214) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62125695688745) (lf 109960491925576) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269854716114) (lf 954855488301465640) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1859763) (lf 792721504743063584) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 13086588956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 139647305891952) (lf 4362543145) (lf 4362543145)) (node (lf 8265118743802991411352) (lf 1116988373153480750) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 70927023726687) (lf 127552879132686) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11208532131) (lf 1026913083346157608) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 954855485616750620) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 1144030862041284692) (lf 15772459235) (lf 15772459235)) (node (lf 3211535) (lf 108862389141536) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3293467) (lf 103365099356196) (lf 1204359)) (node (lf 125906229469349) (lf 116561319460908) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862583841) (lf 837765192095219740) (lf 70922862583841) (lf 70922862583841)) (node (lf 1892455) (lf 1144040757646032998) (lf 1892455) (lf 1892455))) (node (node (lf 148437157003279) (lf 3227975) (lf 15839461464) (lf 148437157003279)) (node (lf 1053944579064422538) (lf 1026922978950807610) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119310502125705) (lf 783713204902936606) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906717924) (lf 7305577260705321746440) (lf 15906717924) (lf 15906717924))) (node (node (lf 14429642887) (lf 3539325) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 1008923973604081750) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 864790088797028396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 11812306992) (lf 991351) (lf 991351))) (node (node (lf 122606352326807) (lf 136348770959388) (lf 122606352326807) (lf 122606352326807)) (node (lf 94902964506261946789871642) (lf 864774695634173976) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 9150620990736868098106) (lf 1826911) (lf 1826911)) (node (lf 70927023808625) (lf 8560054943508725055508) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 303109) (lf 3424553) (lf 1062952877561446442) (lf 303109)) (node (lf 15503532199) (lf 900827139535339566) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 1026922976333217820) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454243941) (lf 738671710735466516) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879587977) (lf 3277145) (lf 1044956074325377112) (lf 11879587977)) (node (lf 91277957943850287122169894) (lf 963877535526600768) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925259) (lf 864783491727196200) (lf 1925259) (lf 1925259)) (node (lf 1144045712696787118) (lf 8560181037701221892104) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 119307817394327) (lf 878300893584719896) (lf 119307817394327) (lf 119307817394327)) (node (lf 9002857885867424759956) (lf 123154631360608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 1144024264971190316) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956283609) (lf 120960775716952) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18144022470681) (lf 963857191004717086) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026805) (lf 7896107267041817853976) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 1144019866925105216) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358969569) (lf 1044956069761974292) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 127555160834096) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 878304193998700596) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728707) (lf 1117010363385823260) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 1802291) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458745999) (lf 963880280748900424) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973385299) (lf 837761897989619752) (lf 5973385299) (lf 5973385299)) (node (lf 2023669) (lf 9933258772) (lf 2023669) (lf 2023669))) (node (node (lf 32437673631771) (lf 83572212760600) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 1144039659006836836) (lf 1564839) (lf 1564839)) (node (lf 136903762043033) (lf 1144050653250650156) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114816731) (lf 990876589946519566) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910169) (lf 107213658357800) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 86864371630108) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345490593) (lf 9371981927318366765128) (lf 141302345490593) (lf 141302345490593)) (node (lf 3449251) (lf 127553684439066) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10268778629) (lf 3178813) (lf 130854501072956) (lf 10268778629)) (node (lf 128104984289417) (lf 107214464221236) (lf 128104984289417) (lf 128104984289417)) (node (lf 7896134315035445444742) (lf 1144050653250650140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 135805525491800) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 810731505810817156) (lf 3252619) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62126769446957) (lf 963886877818667092) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269854716052) (lf 1026913081534218280) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 8121131109) (lf 999887087602483232) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477269) (lf 102263909990428) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639529) (lf 1144050654123114616) (lf 8120639529) (lf 8120639529)) (node (lf 9150593986187708924056) (lf 7084387492795500675124) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 115457138711701987074490430) (lf 1062977064938569742) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15235080355) (lf 107213658914856) (lf 15235080355) (lf 15235080355)) (node (lf 4228341807) (lf 1116985074618007580) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 9150593984532266614870) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 127554087092256) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 1062968270053376032) (lf 286725)) (node (lf 29140078370853) (lf 1144006673658003496) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 102258474057756) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 123153624727648) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 13490266249) (lf 3506497) (lf 14765572166) (lf 13490266249)) (node (lf 8560118005452542083208) (lf 1144021519816441908) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5973286983) (lf 9150341752166807830558) (lf 5973286983) (lf 5973286983)) (node (lf 15906726115) (lf 135805525622888) (lf 15906726115) (lf 15906726115))) (node (node (lf 954862087250813060) (lf 3473785) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11216124835161333678124) (lf 1026937276360065108) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122610110882003) (lf 92367299149864) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 120957286055972) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 109964249595932) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622837) (lf 83565836730392) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 9371846808334429126708) (lf 14967070931) (lf 14967070931)) (node (lf 141304358756543) (lf 87970862596116) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597579) (lf 3178785) (lf 15839035428) (lf 1597579)) (node (lf 1026913085091496068) (lf 9329049644) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96716463925156082222497824) (lf 95665028186140) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608643271) (lf 666607519627640840) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 13892968591) (lf 3424597) (lf 1933532) (lf 13892968591)) (node (lf 33538124898341) (lf 1116994971498381370) (lf 33538124898341) (lf 33538124898341)) (node (lf 127556839325832) (lf 9150539910550412492830) (lf 127556839325832) (lf 127556839325832)) (node (lf 69826572574767) (lf 8781316786604770230280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48930482233365) (lf 3473791) (lf 48930482233365) (lf 48930482233365)) (node (lf 93091568025198314593337364) (lf 1035945575126450262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 963872580610506796) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089207) (lf 1044938477039059004) (lf 2089207) (lf 2089207))) (node (node (lf 105014032031887) (lf 139651063988252) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399583387) (lf 7379481339386699038744) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576329145255452758) (lf 9372062984415078187066) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70927023611969) (lf 8560136008302017871892) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 130853293113386) (lf 11074117765)) (node (lf 15503515783) (lf 1008901983371526190) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728417) (lf 1144016568389681180) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129454243913) (lf 16577200160) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 96767761825928) (lf 3342687) (lf 1071986468182671448) (lf 96767761825928)) (node (lf 131403519221931) (lf 1035935129564659776) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040845519) (lf 92366493286440) (lf 16040845519) (lf 16040845519)) (node (lf 70926084153393) (lf 127552476479496) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119307280490633) (lf 900827138058944536) (lf 119307280490633) (lf 119307280490633)) (node (lf 417831) (lf 123158389555296) (lf 417831) (lf 417831)) (node (lf 103971162662587912732344344) (lf 1144030862041055276) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136904835801273) (lf 140752253452416) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53330676293663) (lf 1026927928028200990) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504349) (lf 900803496679899160) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690018337) (lf 963880278936961096) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304291852480) (lf 6936741468317866606618) (lf 141304291852480) (lf 141304291852480)))) (node (node (node (lf 22541666164743) (lf 3506485) (lf 1062968271127117872) (lf 22541666164743)) (node (lf 97318121824393) (lf 954862086377865268) (lf 97318121824393) (lf 97318121824393)) (node (lf 827477) (lf 123153624596508) (lf 827477) (lf 827477)) (node (lf 136904835916005) (lf 16577708126) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 1026930679290298440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510599237843) (lf 900812291967615016) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056439) (lf 846761401736724506) (lf 2056439) (lf 2056439))) (node (node (lf 1270046982769172498) (lf 107212585271320) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 2023575) (lf 126453166342246) (lf 2023575) (lf 2023575)) (node (lf 119311307448473) (lf 7896107279136445759534) (lf 119311307448473) (lf 119311307448473)) (node (lf 1711438235534573684) (lf 7969759129850410778638) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 12953329817) (lf 864783496760524840) (lf 12953329817) (lf 12953329817)) (node (lf 106115557187765) (lf 1116979577059786780) (lf 106115557187765) (lf 106115557187765)) (node (lf 1013431976714764448) (lf 9372062992111659581512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 90170691190816) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1161947396767268868) (lf 3473689) (lf 129757137338400) (lf 1161947396767268868)) (node (lf 88253503491431971867082756) (lf 98965375057964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 123151745122332) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079461) (lf 1144037459111149664) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1171595) (lf 3195205) (lf 140750776959046) (lf 1171595)) (node (lf 32438747504683) (lf 900827140340645946) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 954849988058644510) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846282987) (lf 9396355080) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 12953460905) (lf 116561319690324) (lf 12953460905) (lf 12953460905)) (node (lf 119311441649815) (lf 1144006672785571880) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 11409653802) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 123154631229468) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416524441) (lf 1143997876691763224) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 9371846811632964010042) (lf 16846119067) (lf 16846119067)) (node (lf 9445881518900173848766) (lf 90169885884436) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 8781623046772594769956) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9329147948) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268019740704) (lf 837768490630152220) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143297191) (lf 2023564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879440525) (lf 3408215) (lf 15839510622) (lf 11879440525)) (node (lf 1433647) (lf 1144016569262653498) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 1035914784036143134) (lf 1794255) (lf 1794255)) (node (lf 13503584177088541540398) (lf 90169080578056) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 84628054144109948558278664) (lf 107212584484888) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 101716973625493) (lf 1117010368419266646) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 1144016568389681196) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926621024345) (lf 14496661592) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7010483411371519295630) (lf 837756401438113822) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138001260044443) (lf 8412526029114077249560) (lf 138001260044443) (lf 138001260044443)) (node (lf 123710025162911) (lf 1008911877969543232) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889525345) (lf 122055723565076) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 1062977066817617962) (lf 1543626759)) (node (lf 26940786647049) (lf 107214061568046) (lf 26940786647049) (lf 26940786647049)) (node (lf 7121298999747529801888) (lf 1117002666804314140) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273269289) (lf 135804451422256) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5570207763) (lf 3514795) (lf 1071984269427851368) (lf 5570207763)) (node (lf 131404458762415) (lf 1116999922857476160) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 8412499016312405999656) (lf 14430150867) (lf 14430150867)) (node (lf 1657395039200673840) (lf 1062968268442763272) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 6789122479188201341064) (lf 963877532842246168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564857) (lf 1035953271707844708) (lf 1564857) (lf 1564857)) (node (lf 136903762043093) (lf 1144037459110920236) (lf 136903762043093) (lf 136903762043093)) (node (lf 9187586568371679461560) (lf 130857722544238) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 53330676293657) (lf 1116979578335592478) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 963853890657894424) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450662432) (lf 9371954905720602493000) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141303889002688) (lf 9445498662346929029146) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 9740205152082650513412) (lf 3424567) (lf 1071986465498316848) (lf 9740205152082650513412)) (node (lf 97318121808009) (lf 1008905281906409524) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229559387750471) (lf 126451354222620) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 136904835915945) (lf 2023660) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980732527781374738436) (lf 3375473) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 109964249923656) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237781) (lf 8486457129393218813992) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056403) (lf 999883789067599898) (lf 2056403) (lf 2056403))) (node (node (lf 981871590588432522) (lf 92368305192988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 3825639465) (lf 136352529055856) (lf 3825639465) (lf 3825639465)) (node (lf 136904298930329) (lf 963865985285799982) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436586065756220) (lf 118756785979406) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1008911880453079192) (lf 954870334661230632) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12685099188) (lf 783718697226534940) (lf 12685099188) (lf 12685099188)) (node (lf 1859683) (lf 1008922873085821012) (lf 1859683) (lf 1859683)) (node (lf 3293449) (lf 96767761055776) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 9445804910420125663264) (lf 1335429)) (node (lf 99517145063587) (lf 107215269134380) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 136347495268380) (lf 17114325167) (lf 17114325167)) (node (lf 1099005867797004452) (lf 1144039658134306916) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1171471) (lf 3342661) (lf 14765719640) (lf 1171471)) (node (lf 1342104577880973346) (lf 963877535123947578) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 7047028745) (lf 1116979577059901470) (lf 7047028745) (lf 7047028745)) (node (lf 15906717924) (lf 78074452492296) (lf 15906717924) (lf 15906717924))) (node (node (lf 10671546515) (lf 3441021) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 116561319788628) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061571222) (lf 1116988373152940076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 1044928581434409002) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615247) (lf 126456924258332) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064422427) (lf 783709901133545496) (lf 33539064422427) (lf 33539064422427)) (node (lf 15034196186) (lf 9371900854828492554298) (lf 15034196186) (lf 15034196186)) (node (lf 70927023841393) (lf 8781388850795878055956) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 73733) (lf 3309861) (lf 96768432144426) (lf 73733)) (node (lf 11342766243) (lf 878300895061114926) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 900822184887795740) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 16577822860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805682313) (lf 3539287) (lf 17181802624) (lf 10805682313)) (node (lf 61026049810447) (lf 954868683447631936) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925315) (lf 1144001175227432990) (lf 1925315) (lf 1925315)) (node (lf 1144045712696983758) (lf 96766150443016) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 84628054252200188107194376) (lf 83572212203544) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 134702322458773) (lf 1144031966183538774) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 1026930672914726956) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 1933452) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843072142) (lf 900827138461597726) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224218816401005428890) (lf 7379535382582227583000) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9371954918371161194702) (lf 1144019866925006912) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926621089857) (lf 990910675210141716) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 118759067680816) (lf 11208302727)) (node (lf 89464347826477860678582308) (lf 107214061666350) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933327044768) (lf 1117009263874179100) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500738633) (lf 16577511494) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 105015105904783) (lf 1144021520621748288) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 8412553059507934543912) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 9530605582) (lf 1007715) (lf 1007715))) (node (node (lf 7969822190145161576584) (lf 1026927927625547800) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564851) (lf 1117018065000661092) (lf 1564851) (lf 1564851)) (node (lf 123709622509721) (lf 8322416684) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389615675) (lf 81373390077966) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225564) (lf 1144001176099864606) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221912093) (lf 9371954879332323426328) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025212065) (lf 9371972920119112007752) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260675) (lf 118757591285786) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10268778631) (lf 3440955) (lf 122058407919676) (lf 10268778631)) (node (lf 128104447385737) (lf 1035926879670681652) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 8322416668) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 17181892736) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 109964250021960) (lf 62126769446959) (lf 62126769446959)) (node (lf 990910679573217428) (lf 9371900844932887904296) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9224480056518695862450) (lf 891800696545394720) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236565) (lf 95666840125468) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543129) (lf 139651063988336) (lf 4362543129) (lf 4362543129)) (node (lf 9150593986187843240088) (lf 1144009971320356910) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 70927023726655) (lf 15838855182) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 11476967587) (lf 1026927928699289640) (lf 11476967587) (lf 11476967587)) (node (lf 4362592303) (lf 1008898681950502940) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 1117009264142909524) (lf 15369789603) (lf 15369789603)) (node (lf 3244303) (lf 118757993938976) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 118758262374436) (lf 1335431)) (node (lf 125905424130181) (lf 123154631229484) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 900815587817930780) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029942616135) (lf 136347764326512) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1215997190170861574) (lf 3260743) (lf 130856380121176) (lf 1215997190170861574)) (node (lf 1053944578863022218) (lf 1026927929907249210) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147913) (lf 9371756724247253647390) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941732) (lf 81372987424776) (lf 1941732) (lf 1941732))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 1008923977362178134) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 98964368425004) (lf 1777753) (lf 1777753)) (node (lf 1040503) (lf 120958091362352) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282383) (lf 136352529055772) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665770) (lf 900803493190008856) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 1035930177198932026) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808609) (lf 96766955749396) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 118758665027626) (lf 9463472261)) (node (lf 11745419427) (lf 954858787842981934) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 1035930175722176540) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 12013699092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 792721504878035080) (lf 3211615) (lf 129757137797208) (lf 792721504878035080)) (node (lf 91277957943850287122137102) (lf 1008911878976176192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053962173398139018) (lf 900812289283031080) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1144045712428351662) (lf 1062958372837965832) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 119307280507017) (lf 878304192119652376) (lf 119307280507017) (lf 119307280507017)) (node (lf 9002839869819446395028) (lf 123158389456992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 963886874261880876) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641238745) (lf 122060555780190) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 35736342749213) (lf 963877533244899358) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026797) (lf 8265042148516679974936) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 954873079682203720) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358969537) (lf 129757137240084) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 15839133744) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 864790093830291508) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1859779) (lf 117656066375708) (lf 1859779) (lf 1859779)) (node (lf 66528037642281) (lf 1802419) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 963880284506996808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7852466261) (lf 7896107275837910876200) (lf 7852466261) (lf 7852466261)) (node (lf 2056437) (lf 120956212314132) (lf 2056437) (lf 2056437))) (node (node (lf 10404224882845128286226) (lf 107212585173016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564823) (lf 1144039662764933220) (lf 1564823) (lf 1564823)) (node (lf 123709622493385) (lf 139646433460268) (lf 123709622493385) (lf 123709622493385)) (node (lf 17114816699) (lf 87970459942926) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954585) (lf 783718703467708456) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 783713199668314140) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345474265) (lf 1117002666804641864) (lf 141302345474265) (lf 141302345474265)) (node (lf 3482023) (lf 15838953498) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 140750105870396) (lf 92919001325701)) (node (lf 128105521160329) (lf 1116991672963498036) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486430125394151096454) (lf 139646433460252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 135805257089128) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954846693886673028) (lf 3375481) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 62126769446953) (lf 963886881576763476) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 9150611973642008690728) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 1044923083876270112) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478020867438799962132) (lf 107214866432028) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120639513) (lf 1144050657881211000) (lf 8120639513) (lf 8120639513)) (node (lf 14967087323) (lf 7379535397975390371892) (lf 14967087323) (lf 14967087323)) (node (lf 141304358985967) (lf 5903651739295679725588) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15235113123) (lf 1116985075893731368) (lf 15235113123) (lf 15235113123)) (node (lf 4228341791) (lf 92367298560028) (lf 4228341791) (lf 4228341791)) (node (lf 7047258149) (lf 1035945569556414550) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 15839002656) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 8781623044573571514400) (lf 155655)) (node (lf 55528357437477) (lf 1144021519011135528) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 109955994976284) (lf 12953575599) (lf 12953575599)) (node (lf 134706081112293) (lf 1144037459111051360) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 110512261243017) (lf 3522881) (lf 122059079008326) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 864793392365174842) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7047028807) (lf 756691607138664478) (lf 7047028807) (lf 7047028807)) (node (lf 16846266603) (lf 666609719791747080) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 1035944471856726100) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311441748167) (lf 1144006672785473576) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 129753379078180) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636831121423) (lf 116557561364508) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526441) (lf 810731499300290584) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 1144013269855240244) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099734106334) (lf 8191075026037589147668) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3211553) (lf 130852890460196) (lf 1335443)) (node (lf 8412526037914533249156) (lf 13087146028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 1116988373152940060) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777095) (lf 12013600776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7600842271574514024582) (lf 3490133) (lf 15973711982) (lf 7600842271574514024582)) (node (lf 33538393350181) (lf 1116999922454822970) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044953874296258696) (lf 954849990743326750) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826438291503) (lf 6272586614173472079880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48929945329673) (lf 3506559) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568007182266614972436) (lf 117657073221718) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348809) (lf 102262098051116) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023655) (lf 129754989690940) (lf 2023655) (lf 2023655))) (node (node (lf 122606218076303) (lf 756691608145297438) (lf 122606218076303) (lf 122606218076303)) (node (lf 138001394393259) (lf 7822203197156533583896) (lf 138001394393259) (lf 138001394393259)) (node (lf 1576312652513853470) (lf 1144016568390221882) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70926889590897) (lf 990900779605344276) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 140748897910826) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1026916381881040942) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 1144019866924613660) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243881) (lf 12013830180) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 96767761809544) (lf 3375457) (lf 129757272047710) (lf 96767761809544)) (node (lf 97318524477583) (lf 105562445316160) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 92367298592808) (lf 14966972559) (lf 14966972559)) (node (lf 1657395039200723048) (lf 15838806024) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 119309428007061) (lf 954846693215076376) (lf 119309428007061) (lf 119309428007061)) (node (lf 516119) (lf 1144037459983581280) (lf 516119) (lf 516119)) (node (lf 103972048137830297449857048) (lf 1008923970718318636) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9445854497302812360920) (lf 1044957168736731230) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 35736342732825) (lf 1035914785042776094) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860085) (lf 9371846792941266337816) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 9150548940839411433544) (lf 70925010329633) (lf 70925010329633)) (node (lf 1157564758855778496) (lf 93468823470106) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 999920075367235632) (lf 40134926082057)) (node (lf 128104984289447) (lf 954870335466537012) (lf 128104984289447) (lf 128104984289447)) (node (lf 1459221260487163908) (lf 1144037459110920220) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 128108608659657) (lf 15570722920) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 1035937874786959432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 9150485872852442087464) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 10335911962) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 1143997877564981272) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 126456924438630) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136903762026649) (lf 900815590502498350) (lf 136903762026649) (lf 136903762026649)) (node (lf 14020102025499227619388) (lf 96766553096206) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15100813465) (lf 878307491728326696) (lf 15100813465) (lf 15100813465)) (node (lf 105565801365684) (lf 86869740339228) (lf 105565801365684) (lf 105565801365684)) (node (lf 1153045214564941984) (lf 1144024264971616328) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 1062939682750627872) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 1071977668331552800) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 107214463729708) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 125351036813340) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611234) (lf 1035953266137808996) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1269899) (lf 3227973) (lf 1062968272603512902) (lf 1269899)) (node (lf 1342097980676988962) (lf 954865384912748602) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 57729259986953) (lf 963857187447603230) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 120955675410440) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (node (lf 105564995961000) (lf 1117009265149542484) (lf 105564995961000) (lf 105564995961000)) (node (lf 122609976631495) (lf 900815587817930796) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114389) (lf 972870987396349994) (lf 16712114389) (lf 16712114389))) (node (node (lf 52231030431771) (lf 123158389325852) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711622825) (lf 756688303235072024) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 954865383100809274) (lf 123709890978005) (lf 123709890978005)) (node (lf 9408965512754617893054) (lf 7969732111551181389844) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1044956070835716132) (lf 1089541)) (node (lf 3154452519) (lf 13087244332) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421873) (lf 864790088797028380) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394310) (lf 135804182691928) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805698697) (lf 3424599) (lf 130856782774366) (lf 10805698697)) (node (lf 26941189349391) (lf 1144021520219095098) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925327) (lf 1116979577060458526) (lf 1925327) (lf 1925327)) (node (lf 140203773485287) (lf 8560027915313891016712) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 84628054252200188107210772) (lf 711652313336627224) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103915996881045) (lf 117657073320022) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106505241) (lf 105561438289964) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943320) (lf 1802380) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8191075032088930599054) (lf 878304192522305566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7010609527555859234970) (lf 810731503327019032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140202833862815) (lf 9371954901322555981888) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889525313) (lf 127553281785876) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764852231) (lf 3457325) (lf 1071986465095663658) (lf 4764852231)) (node (lf 57727649128485) (lf 1116988374428614702) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545776) (lf 109959484866588) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66528037642341) (lf 12617932860) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3539297) (lf 1071986469256413288) (lf 10134659219)) (node (lf 131403519221903) (lf 105562445414464) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 810740300225347624) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 1044956068956667912) (lf 1007733) (lf 1007733))) (node (node (lf 7969714099905612644488) (lf 1008889888743620632) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515687) (lf 125353654616164) (lf 1515687) (lf 1515687)) (node (lf 119311441764505) (lf 1117019159478976556) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445854497302006923448) (lf 140753327194240) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10625612834976808796184) (lf 1116999920575774750) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 9150548914451132366872) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337444088872992) (lf 8486529204579442917448) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3162371) (lf 96767358402586) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869319544422404) (lf 3522871) (lf 108864268189756) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 1008913530995081268) (lf 128104984289445) (lf 128104984289445)) (node (lf 1468220762355195910) (lf 1117019159478976540) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 128108608430249) (lf 15972810803) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840616371656237074) (lf 3441009) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62125695688749) (lf 1117002668079775816) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771093) (lf 954855487496159272) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056371) (lf 1044919785341386778) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952621706) (lf 107213658325020) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3825639449) (lf 9329148016) (lf 3825639449) (lf 3825639449)) (node (lf 136903761928345) (lf 9371954891426951331886) (lf 136903761928345) (lf 136903761928345)) (node (lf 1711438235534524476) (lf 14765113358) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 1335331) (lf 963877533915988008) (lf 1335331) (lf 1335331)) (node (lf 12886450356) (lf 837761893560287260) (lf 12886450356) (lf 12886450356)) (node (lf 6913040483) (lf 1035944470044786772) (lf 6913040483) (lf 6913040483)) (node (lf 3326217) (lf 990888685782564896) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 93469494558756) (lf 1597573)) (node (lf 125905424130211) (lf 109964249595948) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 8321859612) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 1117019159479058534) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 148436083138566) (lf 3162439) (lf 122060286967896) (lf 148436083138566)) (node (lf 837765199679471754) (lf 1008908580441292858) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57730333745161) (lf 1144001175226777630) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906717924) (lf 5682263782215928414216) (lf 15906717924) (lf 15906717924))) (node (node (lf 14429642899) (lf 3473789) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 1144030862913814612) (lf 1532083) (lf 1532083)) (node (lf 9076770979996205891734) (lf 95665833492524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 129753781731370) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014166282395) (lf 9329049628) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576050203) (lf 810731499300421656) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832845012) (lf 1026922977944174650) (lf 14832845012) (lf 14832845012)) (node (lf 70927023841377) (lf 93468420816916) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 990888686453653546) (lf 2483200005)) (node (lf 11745435815) (lf 878304193596047406) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 954865381221548060) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 12013649934) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879424137) (lf 3178841) (lf 140753461313646) (lf 11879424137)) (node (lf 61026049777679) (lf 954870336271843392) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925339) (lf 810740295393443880) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983726) (lf 103363220307976) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84122774184073) (lf 878297595049787416) (lf 84122774184073) (lf 84122774184073)) (node (lf 6936804533563976614036) (lf 1026943869671735392) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 1117002666804314156) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445145505848) (lf 15973056622) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140077751713934) (lf 954849991749959710) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227823600260169882) (lf 7822284261949826400280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8265145767599913156766) (lf 1116998269026631744) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926620958785) (lf 1062968269248069652) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 14765391920) (lf 13355786375)) (node (lf 89464347790445215167578120) (lf 1144009972192886830) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9445602263833815416992) (lf 116556554731548) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738601) (lf 14496981080) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (node (lf 131404458746027) (lf 954873081494143048) (lf 131404458746027) (lf 131404458746027)) (node (lf 8043744303020015894674) (lf 837761897184313384) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007699) (lf 720657313635237908) (lf 1007699) (lf 1007699))) (node (node (lf 7969822190145161560200) (lf 1035911486507892760) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466535) (lf 125353654714468) (lf 1466535) (lf 1466535)) (node (lf 136903762043081) (lf 139646433361964) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523833403) (lf 8559955861018387841038) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 1144021518340046878) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311917) (lf 1116976278525575192) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490649) (lf 1035937872975020104) (lf 141302345490649) (lf 141302345490649)) (node (lf 3318163) (lf 14765211674) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 3506491) (lf 127555966140476) (lf 92919001325703)) (node (lf 101716705222793) (lf 1035935128759353396) (lf 101716705222793) (lf 101716705222793)) (node (lf 127007083520135) (lf 139646433361948) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129425608) (lf 135804451749976) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516071190661) (lf 3391859) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416605737) (lf 1144024265844047944) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098997070630109332) (lf 8486466136592473571368) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 10738565152) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 107214061027356) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120705081) (lf 136348770992248) (lf 8120705081) (lf 8120705081)) (node (lf 9150562459341049888920) (lf 1116988373421981742) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186634747966) (lf 130851414065166) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235063971) (lf 1035935127954047016) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 1035920280117379100) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 9372062998708729348180) (lf 15772475619) (lf 15772475619)) (node (lf 3260687) (lf 14765260832) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 14765293604) (lf 1597575)) (node (lf 125906229436549) (lf 123158389325868) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 954858784151683100) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214782563847118798886) (lf 1144050653250650224) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10671480967) (lf 3293511) (lf 140751984918616) (lf 10671480967)) (node (lf 8633913991695749628042) (lf 1035935129162006586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668906121) (lf 7084387480700872769566) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 990873291008933896) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 1026938372113596502) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 864793387331960876) (lf 53332287348821) (lf 53332287348821)) (node (lf 974951) (lf 129754184384560) (lf 974951) (lf 974951))) (node (node (lf 122606352326799) (lf 9329147932) (lf 122606352326799) (lf 122606352326799)) (node (lf 94905178124558541550665754) (lf 954846689523761176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 1116994970223247418) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808577) (lf 990888684977258516) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10000343173) (lf 3522857) (lf 14765342762) (lf 10000343173)) (node (lf 15503515811) (lf 954870335063883822) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 102262098051100) (lf 141300197728441) (lf 141300197728441)) (node (lf 57731273498697) (lf 1044916485397217300) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 87970460827784) (lf 3244383) (lf 1153042465382465624) (lf 87970460827784)) (node (lf 97318524510375) (lf 1008913531800387648) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966972615) (lf 954855485616783400) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202601) (lf 118756383326216) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 88520954912905) (lf 864774700667502616) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857884217955877012) (lf 1117015862219309152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 116555749425196) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905641107641) (lf 127558113919080) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 53328528793629) (lf 1008893187278503966) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738222026781) (lf 8412616101106624823320) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 954873080487510088) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358772929) (lf 8560289130689348747284) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 130853695766576) (lf 13355901063)) (node (lf 97318121824421) (lf 878307492533633076) (lf 97318121824421) (lf 97318121824421)) (node (lf 696393) (lf 1144031961552699420) (lf 696393) (lf 696393)) (node (lf 62129453998121) (lf 1802359) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29138736029715) (lf 3309929) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 1008916277022687304) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385237) (lf 8265042157312772997160) (lf 5973385237) (lf 5973385237)) (node (lf 2007267) (lf 999880490532716564) (lf 2007267) (lf 2007267))) (node (node (lf 1270031589472165906) (lf 1116976279800709144) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 2023615) (lf 126453166243942) (lf 2023615) (lf 2023615)) (node (lf 136904298930389) (lf 837765195719196718) (lf 136904298930389) (lf 136904298930389)) (node (lf 16846250171) (lf 90169483231246) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329823) (lf 878297596123529256) (lf 12953329823) (lf 12953329823)) (node (lf 68723570810909) (lf 963857187447488540) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890961569) (lf 109959485194312) (lf 123709890961569) (lf 123709890961569)) (node (lf 3514795) (lf 130852219371546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 1044956072446328892) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 1116999922052169780) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466154191170060422) (lf 756691601769955358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129196200) (lf 15839494195) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 954862087250813074) (lf 3408249) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11215908654132681343016) (lf 1008922874092453972) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232775721031) (lf 1035920280788975656) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 129753110642720) (lf 8121131061) (lf 8121131061))) (node (node (lf 1302559) (lf 105562444922908) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 139647305891964) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 837768495059386420) (lf 14832853203) (lf 14832853203)) (node (lf 141304358985951) (lf 84672327663636) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8338730055520019054755) (lf 1116999921246863400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341883) (lf 1144006672784883740) (lf 8523341883) (lf 8523341883)) (node (lf 13134604255219359170596) (lf 9150621006130030886998) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3195157) (lf 130852622024736) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p32144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459a8c1d16f22f6102c1718389232604f40a48455061646448c19195967e1eb45bb51918e4a12ec258878b0f1a1bbc8c886b8a32745ec8c7c08d0116079405f5189897212c4047808d004a008c00c80110b6e043c0ed81aca2df45ec20584b1011a022c0128019231215ac0f483890ada15842aa867f0d0211ec22a8b2b161e17c417490e7149e08bc05f87210e4a18e4047808d0a3a018c8b7813d035a2734086918f106e1f8c45590f70b361e2c3c686ef232318a41b3518f84b6095c1b6820114fa463638a833ca3130064008916722f60234045917f83d602fa8bec0e51d4145ee171917f231245ec0f385d922fa1d142a99161004200648c5c1e1023a0b241874ea1811e02347498ea1031a3a5a164c725082a1e2c3c686ef05920d9a8c4c0190022127c8c3c149011145ee8bd82e2a30b2bfc59b846315bd45fe171917f22f5460e25c84b1011e023400c8011093e022409e855b035a16da8c0c08d011602fa8bfc08d01160064008917f0ada15a404480bea2ff0b8c8becacb0f5e2dda8bdd17b0f721eb4567517b957a1ebc5a1517795961ee459f515d8042004407e4e8981163a1a5b9c1751d11188639086a308d61882171d15d097612c45258b7316d61ae4335866505c545963ef880e85c72d3c0088aeb13f2008c00c8a25044a081c8b2895b01120b8a8b2c56722c92dce5b98b6aa2eb16cc0db42e380ce0b8a8afc3170e4a1d7437a4b7396e6457a8b9c1b9017d28365068207040a29c2506ca210412283219cc31506712dce17489f9045e45cc5b985630ace2bac033895a96e7022c0468063017e06e425c84b116162dcc575806712b6156c2b681d9164e2cec4e485b70b26167c8504b738e7a1d1439186390a3a15a4335856f0aae2cec5af895b164e1c7c08591750fc622ac87b859b0b3e16744e48b73082e1e328bac379100e20dc097825501ba039c1008a79067b0c5419e517393f208bc17486390032004428e917322ee15b42af895b01122c2c1bc825b107a1f744069174a2ef022c8bb85671e5e45e625c8592a2ef00640088089012202347648e95056a3ac28bac08d011602fc0dc813501ca265a8b9c6390a3a15a4335856f0ac6155c59d8b5f12b62c2c593871f06f2132c085825b106e20f43f187dd1156203428085c7026545c64a789630f6224fa8b7c019002245b60a28088a2d7022c78f516987f60a343aa839d86260e728aed15d22bd459e24f8088a2c7023404591630181457e046808b003200448af91610112458e0a480c2a2c3023404580c0a2bf0234045849f018145768ae869f13f22dac8af916315d6019c4ad856d22c1458e17486390cd619c42b78b5f169e256c38f823106f2434c46b87e3144a20dc1038254a2bf27e4174869f0c72457c575866b0ce215bc5af8b4f12b61c7c118837921a6096c46b891f106d457e4fc82e90d3e18e48af866516be1c7c118830b158e0dcc12d88370fc6235c310846b164e154c7458b3aa2bf120c33d86b316e6458c59d87a522bd458e8b38b4ea2bb0244046916322ba090c173840716d62b1c3328e8b169e2cec8b3c55f22cb118c5855163812202341708b6b15d615a48b0cb3b1d16457e1858ac6a2bb024404682e105d218e428e89f916d62d7c118871f06162b1c1b98e8b167615b42af855312b62c2c5938067021611ac265825b0a0620dc8adc91f11553a2e3d88b6e85c7022c74542e185c20d6c17151598d12455e04881f50531454e8a980ec82a70e340898152a2ab07cc12351539122200e4738802a2a3133427b514f8b0605b28a6c31707621b941b34337862a0cda8a5c7230e1a44ba894c317075d27ae4f889fd0a6a27aa883c3f50c3310b41a4910710fd184e391912888af1c9c11f85f90c61055e30986df0c31053e0ab8351029d114e22b834d08a545261c6815506c20a128a3c34d06b60a126d8cdb11c3a1e6470f51458e26183a8a1c7bf08161e2a8a0c38d050d44fe1c481db02a944f6223843706cd44ee284847a91bf224c33187d78fae237a447c8fb111d44e61ad844ea26f0e2c3a742bd857a0d24429890310d911f622c847ca26b1c8c899c38f0e9d13ee5bd8b3f0f4a2b2a27ac4f50dc213ea898c38d02260552144c23b0c690a0e141834f051144be1c7874c821f044408785b7097200b2896c0f909ed44ae1c8874ea2530e443a65127848617c431851258e1a1d1a891c1190b66105c28a86ed0f1544462479110a243242c420511f8066094403648498fae212241ac8c31069447687e828e90872434421511b8092026288cc04f222f0acc04c5115813243f687e8842a227162425e5111809601b2887c2b1051d443601d824f0bfa0842885c38908a9225e4858896a2130d2442e9107923e21a2882c04f0131440e48587f0a203242c40950ff902a43f648687f2906323ec41850fb8e061da2465c8cd119543e61f98313051a0ef41ce50f78996140287ac72704760d9a879c313051a0ef41cd50f188221d741d950ef8992029a876c217043a00b2875c3f7038a10b2874c38903ca0552873c7250d6643961218636a1c7438c70b86531a01438e31d86411a05438631d863f1bb9437e11d8630a1bb156486b50db8a26146c089857aa1b318ec2f785fea1af044c28a427984f2099c1b350d586d60eec21350d38bde187a397c71b0e5d2ec61b583751761) (ReplayFast.packedGroup 6 0x1ace1a8834d011e02340dc81c1035a26da31ac231045e2c1c51e86350d662c2c3d18b169297042c27e84b10032009423d8351069a0db4390808f011a147438580e7148a2ac44a5819b036e26cc1fb824b1f7e3d5c0c68f8284970db418882510496442419349578fc621a41a4494b82160d441a68721011e02340988e931d2e201c3f188ab21ee166c0c681b713651e9639182e3027a12c40128021003200444e3874907220e143d2855f0aa615a40808afb14d2252c23d8adb011224d60738a448f4b04f439189c70e920e2c3d2855712ad1e9609e8723138e1d2449a839107160b8c00c801101121e942a689569463220c41dc90310751e963918749070a0e441a8834d011e02340108011020215cc3d28a6d15fe253c56f80e70212019c7518a31137d1e963918749072215cc1c2838b06a20d343d24a31946206da46bc91f11ad28c62848a308f4b008400881010972023c04691710b2204245208a5d01ce293c56789d10f4a06dc2d98b7e949f1ec45278ab094bb2c4c3d88ab494832a043d88a5c938f0b8c09e84b900320044386870f0e22271c5348a710aae154c2ad808914c2164449c80670cb23b3a4e3c0230e22004438682270e1e0b8c09e84b9004200644e385570aa6156c044859102022904545c94716062b5c104806714af19647574a41948208244a98ae301ce293e0338e9e948327f44a989430cb240ba4fec0e71f21271e1718b2f138e2c6c3d68b26938f1c3458f82090e1e2bec01187110022089c01080190ada15a4080894b01122b6c07380671d3124d61c589350a9a157c4abcab916361ee4593493592ae0e2c49a8afb156a154c57f87b91615255e1c2838b14ba29a42a98a6d0f7229e249ac02100220e141c8810107160b8c09e80230032147438589351516039c71f89570aae02247128251044238ea4abc31106d20d441a6808f011a2ae452b83bb064a217c3ec8809025e06e40e081ad137524d61c5834f069a0b8c09e8091011a255c4fe8ab914ae24d41178a4105ce1acc4e349fd827a0b8c4ab8a8b01ce008400883850722040439f838b004600642ab808913fa2ac40338ea30cb22b042f882210c2927f600880190722155c0448553027a0b8c4ab8a8b01ce00841c2810106a20d3c1a687230962023c046802515261bac319913b036e27f43dc8e8a93fb2b7c52789be93cb1ec43d28b7e92af27940108011070a0e440808351069a023c04689fd036e255a549c34d0696024404783b70aa62a2c073870b06d214745498aa5155b2d1c3d18b3a954b0c443d281cd155a04bc1dd880f064a1f7c4324a93869a0d2c048808f076e155c2a9873f0e460b8c3c4878b0d66141437a85f1230a1ee45508a4b045e24d2545c391071624fc4a5855313e3253c3dc895a93cb00840088385072204041c5823113e224d44f28a57869a0d2c048808f15260edc3ae89c796661e645974957803200444ab8b23138e039c2ab808915ce293e0338ea093fb008400883850722040400c89fd12ae2c8c07385570a1202245738a4580ce3a8c518c4871d3527f60108011070a0e44080838b046227c449a89fd13cb154c8b880e713c927f61a8834d069612e42588091011e023454983b70eba16d42df85d9035927961c8834d0696024404780190022155c2a9808913ca2b7c54587a5076e1d7457b49f187220e2c00c8011157224fc2ab80e701122ac44f2c0670c9a3a8a49ac70b06220e441b483f307760d2443487e310ba0c9419180e7040a24d2171c13d13fa27e43918019002228c44f8856d0ad202240cd82e313ca0e2c3a486dd228628043ca8a0485c71ebc500419b811a022c2ec80be827b0b8c09e89fd148a066a478c8f311e129162b68a4492ff46243c5419b83361d14046808b22ce02fc060897f148b27c4518c7ad140125fe01080190aa607ac2ec918a833702340458a050f421e8c4f889e50ada459c8bf413d85c6066c09e8b7b0f2a2dda09ec08d01160084008813d146229143d18abd0ada157c2b4893f22ce2ad455880bf00ce17640f089b1149e25fa522c08d011600840088b470ada157c2b4916712ce2c5c57b80bf00ce17640f089d501fa45f44d14a318f721e84569413d946215b42ad8567097212c42da808f011a458c0f2918f061604f48bc81af148a1e844d189d5166606fc2cf8ff8948b12ec25886bb097216d44df8a45168e2c6c35285a3219128c6048808f011a022c8b39161017e077c185843503d611048948a310f4226344df8a45143a3f1454b4a318122023c4d189d514ae28c47e28aac949f03f48be419b811a022c8c191670182066c8c1916722de45ec2058091011e46448c0844122522a940ef830b133627345278a291f8b056c1e4828d1f8946468b3866b0aae46428c9c6ef06cd46462058725097612e4258918103be0c2c2db86b90f193a9e1bc825b026620f4479880c8337460c8b3916f22f6102c171919503362b7c4a7806722c24604048808f088244a454b81df061626344df8a45143a056c1468ea68337459c048808f011a022c3d6819b0eba258c5798aa900ce45847548eb1072a3adc22080be8337459c20587250f12066c25d84b10d720c2c8b0419b8e4a102c3c587890e7a1d148b380230022199431186292302066c18a8227141a391a0cdc02100321bd41b38505033604728b3c0190022)) (q (ReplayFast.packedGroup 6 0xc8c171c94b11fd072e0a280be836f044420b81ac827b0c842f684b9036e04f42ef8594836f008400881b389da040a09ec1b713360c842f68a7d05c604f4047808d09f606cc46e8b3f039206fc0e5895f139a2b2c0888409035923762588025003200442b0855d0a92257c0448aef08f6038c52241b3933629f425c808f011a008c0088b0f0b2603a42e881af139a06ec4af856b15de28a41108b6b040a197c7c941af835e0d740d944fb836e17b409e8a7d133613ec0458ed689f712c40458025003203a40718b0f12be153c2b2847b15de3bd42438efc864306dc19084fb1336250c42fc8dd011e022c4bf44fb836e17b419084fb004200445bb80fb0ac2153c0a38b3f0f2e1ec45bd8acb0e4a102c22891890f161d741f644fb836e17b427d480990ca132c3ef88a709c513ee5878a7d004200444cd810301d2250a190c321036e0b8c2f689fd03ca24e2190c1b705c617b44fe851d1336257c0dc8a7d06da038c4f8832110be1f64404812f0216042459589cd03be13ec20dc41708350c861dc836d06220c824fec1b914fa0db4188899b03ce257c07189f1077227f440487d910be0c861908205145127f628e8135025e019c0858aef0aa22caa4f8c99b14fa27c41ef8b7693e3266c53e808b004200444af89e581f6038c76c45ed836e17b44cd493580c602fa359c7e1110d17b60db86b315de17b4171813d0972023c0458021002224d407e8145028215ac2c98eeb1df23cfc747817704a23c8c1978f04926b06dc3598aef0bda2c3c25c808b126a164c2b5895f01ca3b6a49ac08f011624d446e894312ff05d4775494381163b7249ac1b70d662bbc2f68b0f1256257c2b58559126a076c49cd17716d524d65958b3f097212c404589cd0b6e167c79e492b8116039476e48dd81163be2458c40b08a91ace0db813d05c617b435984b90b2e022c79f480b8be2183a39fc903101517b60db82e3027a006400885ed0ac215744af8aef01121cfa3d2c405075d1cfe033808b1d221ace32f8b6a8bdb06dc8ca8b6a8837023c046811922e906de09e8723036e092c20d870f0abe1d243598a6c883704f40db87a505c6106c12585ed14d91ace1c58a408bdb2a043d68a78884b22c447988dc8837092c53284fd0962009400c80110ada15a4044847b1272298403386b314ea0e5c2318a70872f1c8c3868947069e1d22125c7230e220e143a441b78f4a13f439182e3027a12c4012802300420064008831d036e1d24386870f044e092c2b685690202022423d8a8b072e254c49a8ae2872f0824231894301ce3e4c3298aea8497008c18e8011027a1c8c0db87490e1a089c38782e3072e092c58987ad1615092e09e82e30f4a1c8c0db87490dee1c343878023063a00441138397049612e42c886dd09fa008420d8b570f2e2d6c205878b231204044a98a0d13f9106e25c859109fa1c8c231841b0ade2bcc3cb8af7081625fa20dc209063a0084008810113fa258c3d6895a872f12e42c88011063a008457f8b370412118c56f856f020227f44a7424b80220db418e83110e42008428e8397084a2bfc59b8b4304120f4c191885f0fb220242318adf0ade04048b8810b01ce3e4c09781310836092a212c39706da14743d88a5d16ae082421291710ade118c57944258622042c07381cd064e0e6631a812e872f12e42c88011063a008455a8ac10412118c558856f020227f48b841b785c60c743d287210e4604f401080110a3a0d2c1a6838b0e7e0e4421285690ac6040449581b7156a2af449f80e702160e645438ab50e1612e4048808f0b223eec7c08f99072e092a1ccc091011e0edc3ae8acf0f2e2b4a0dbc4fd004a008425c84d700220c740808351069a0d2c39089f10216279457f84cb0e16039c1cc86eb036e2a5c8af8aac836f1c2c1b683110e42023c04683f30776092c1928f571f0621743f188ab21ee166c0c681b7137d0e661b683110122023c1db86f5152e17b41f983bb04960c947cd8f8310ba0e6447ac7e311ea1b624f2c10b069e0d341a5836d0e4213f4048808f039a1ee44f28a4f076e2c2c0e6810b0e421c2c073812f154a201c3c587e30b3622ac87b4a4f82161c843758a5d0c66132c0738469025e140c51ed15b100d279601280210972135c51e86eb14ba293c8af89e4949f1ec40e6836d0622039c09788070fc62d9455488690462293a51ec091011e0edc3d8831d155229741f983bb0e16039c12583e91f4924ae3d284250ac615a41c8838b05c60db428e8a3d13e20db44958a5d15fd293e1f98348947b2ad449f892b89961c2c073810b026220243ec88a309c518d64a58808884b0e441c587a509fa1c8c171813d0962009400c8011011211ec212855f22e218d403386b300ce12c400c802508f60d3c49549478be218ca495c92b0cbe3b12495c31d004600445af86330be2089c5a7820914ad1ace326846b1d7518d65588adf0f722baa212c7a509fa0064008839101120e2c171836d063a1c8c09e808d0116008408085730c6a24fc4a386b3125e0fdc05f870b0622023404581b9018224ac17483d101d2109419288811297244c42f46b386a20d34047808d035a17640db4635804a13f4258801908f60d3c1a6836d06221c8428e810b12962b5c55a80670c6a1acc09988070fc621a41a483f907e60fdc58b8a8f136e16bc4e3c75d0f15) (ReplayFast.packedGroup 6 0x3a261c3844c83fb1a440fe4e3f8d0219fc2f886369c77010413a822a9c4b04ac246806a9563023c5584ab9862e43c20cac19515712dfe3ad878a85ab0b541b34b5f88122d7c0da4b7b87122c5c0a643b3862e103c1d94b7786a206c25b9c12b00d52dbe77c81771dd5145e39484cd0a96145a5b2c31707652d7e1a8844c968f1ca428b4813902603b448587fc96871a4c37a4b3b811607d414e48db9206236a599c4cd0de9217e2e8885e91ef23dc36c4b2f8222104c0d64b27803a0892591c01d04412c6e0bb8ee68fff05dc0bd8f7e80e724343ff407180e600040384b1786ba1132589c111227d200647d8800915f240c4574b0b839e2c1e409890b104926de2be89b695ff1a3434586f495f710740ea4af3819603aa575c029097907f60fe829e95cf1e0435d4adf92d6077c4c04adb811601140494ad788ba1bd24ddc68f097921064dd884095a70e24226444f870e113a415c8e710552b3e420890b10a92b2e2be85ba958f1a3c8ab4abd811e2ae6068914e956b1a3c14f4ab181a216240b64aad8e521c942df4aa58e521c942da481991ce2062550c1f50449112621c844906cd2a5e18d83190059216e461885a9527067c2db4a8fa152170c8504a8b8042004c0494a8784fa050c0444a818d1212f22dec23121a516e62de84ad0b7129f625784b70b6d29e608b8514938f1c9420889c68f171c943c54a118ea61c743ca86a50eed0ebe0478091062e0eba500c09700d61fc63f889bb92161f924dbc5d50b290ebe20783ae9363102c227491d923a07ac25c859501163c724bdc091011a24aa4a7c7230ad228023f4c8fb0fd11d3e391874e927f24fc4bd83cb12e124fe1e683e114210b7616e82430d69247604589bb1de51f663ec891c925f24bc55e89b7129d24be4d8892f127d26c60e689b094eb12e42589189081616d2087c0250046004400c84b10226043a3edc091011a101c3ed439f8626056c1cf4a6d86260e7a534c08f011a29961a8834d03592816047808d140927562138887910e222448d8766935b0fcc1fc89ad0fc2275252ec87f14af247c48e4a538e460e3c3a44a41831a057a446c90d11192816204845506a206b2500c675226527c6085910693a3226c47d87f4939b018c09949c9910e222448d4861920621824dfc0e704b921c648f88709377022c04681b9018524be0e2892e936f07040e689be936708ec31949a781f613e2495c4071255268e1868454932f0d740a649638c021bd24adc10d0996140a4a1c2e304b90e661cc825c925708dc18382dc91571c8c339874891471b0c8594869871a02040a6486789ca1bd2190c71b06e20c8242fc4ed0b25214e20a86b8907b09bc060480f8ce61a5a0cdc71b0dfa43dc39a87d9115504f609e819b13e1203611789388fc3104452e43258fc2219a12ec3110649066e0cd81e704ba066c2aa856b0ac204f4407871b011e023428e89430ba206bc41e89a7136e26cc4dd837b0dfa203241ec08b10a63b7c047808d0312060c7a8480f828a4602406c66109961cd427188ff0fbf244c45147dd8b2e217a12ec19b0ac204f40f384b90b2e217c4cb419b827a0234045801900221474520819b12b60df44b187df0f3e1e4c5678a01133e203c2ae854901122bcc59780670cc2042c74480e3139a2a04099837f0e2e203419e87dd040220f412e82e903d6030a407c99f09722c4c2cb892a8fbf256c1be871b0032004428e8a0516fe1be4434855d0a9227240448af71666019c330810b0e6a241c3ef880f0266268c4e6c08f01162dca434cb1710d212e42cb894292c704f40cd895b1482008400880dd12c628145bf86f901fa27261be871b0a3a15742a48af71666019c330810b0e6a259e4af813092c704f43cd879316dd256e4b1879312cd24d632e866115d521a607289a290a7023c0468f531f0e06347be47e385d2030a3ecc91f11f9066e3928a4113a2102c0cd8a5d0bbe174453091430ea2290409e808d011627343ec893516de04f4434865d148202340458019002214743f180bf045e0bcc04489390aba1bf442947d9862621a41bd871b0f4e256c4e4810907fa1f8c1178349144a21ac1e5828d0fb221cc1ce49d1827a27443d587a7158d27465b787b5159d24e61bd871b127121b6479883c833704f40cd8a2d0f4e28920cdc40b148204f40cd87e290d328043d389f890a72c4c3d38b0a8fc707ac5298091011a0c2c3edc455069e0b720cdc40b14ba04f452b837d0e4a290438d8a650f4e0bbc4e68a0113a20c4c14683fb045e19741a4886910da1f8c3ed883710a6096c15d80630d3e066c3c64a65948204f452b81eb14c229a44fc89c902122992534c55d16164574495899694cb0bac1178a4103d629842058a5d027a0df4392871b01220064008851d0112066c3c689cd13922bac34f8313051a0fec33080671d660af40c48ea694c3023c04685af035d2976048808f062e1d741db4a57827a258c3d3895a932f267c3d3899694a7292c3d38a5293a3042c0848b2f08362742527c0e902b63e02522c8831203240c4804a4193e204f24fec28d206d27c64f88b3b0f522dba4f8c7a70f662d0a4e6caa90f4e2a824d8c1c3136125fe099895fa2ca241a19fc315067d1e96048808f062e1e9249cc25b0e6a237641e88f3120917b618a837f067513ee1bd871b06221bfc10283218e6a))) (q (q (ReplayFast.packedGroup 6 0x5c2870c22b009613fc87051d782e21d7c1d851d586ce1d1434051d3843200b28e8c18302bd473e2ee859080b3016402d83669d33069474c48ad8996140427187df1159471e8e38088a39b10443ae83b0a3970eac8e4c5d70f11471e13d80c2828f051c09c8366a38b21bc45a51c3a1fa026a5b9c49316e547068d981d1237f20ac3fb51bd8fca440c8d951b189be46c28b6c03f22d946ee020808904da030a8dcc06106cd46de0c08096a36b032c07651b38312025a8d8c12501d946be068803f09da051407e51ad8a0a135a8d5c2b5013546a62788596a34f1a0c877c08f21dd468e091806aa34308dc16f40df81be41ca8b8c299053a08dc8b3c40d05c909de26082769d77024c7904e51855e0262727c299123f005404940df9e42468c79080b51d6e41e405c905115b6406c12691a122ce393c7288049123e12248378ebb0fe61fd441787e9092601a483885df22e2024c0218fa101be40e48d2c6890d2d037e0f882a1041a037c3e9491f9e4202e482880b51d6e012456d901b049a459c48f51a19e42468c83b8f21016a3adc24a80b920a2094c8b38049123f4684036906f0fca440c48f8092a34702ac7b451a19e4202d475b916700923aec3f8806ca2cf3c8401780929d77116483c8f210172414405a8eb70092022c86f916720f61a0c75d519f8c5611fa89bc801102d2ad638883850e95247e00a8013009e441489b809722ce0ab4159903902fe05b483d8fd1123e2ad2236c4ff08d946760c6809aa3370854016519981f61c5c07e51978bc21652236c61d08d9465634386850de9464638a833ea31706640b6518982fe3e4a8c2c4ff08dd43760f890dca3073a5c37a86870979460628384d6a2ff16341d68170a2fb437c3f88068a2cf15f42c1907522ce3f42750c02704490416750833a81ff041400980fea2f716042c18b64a2f31a2414c516f8c1a18148b751778b161bd28bac8d9117617fa8b8c6070c0245be74b8594a2cf063404b515d909220128a7c54909e9452e0048470a2871d042f187cca27f10443ae878e92c7181c4b1513b8be218c289bc2af220944ce15a911aa25f12bc34b512d8bf61a5a895c6830d2d449e1619158a24b07d414e5123881a2d9288ec5a711822272889c8970fc90ece3b083b2a213440c04b51078196057a0cbc19702e20ec437686dd0b2a165c2ef84f6a1ef447404e50f383e20a3a878c62708f143be2629112a1cb015c01650e18fca225c23750df8092445a86ec2b5051d436e4398880a1af07cc01650d58196058a869c61d08e143261568298a05f03440b64fc58092025a7dfc4c108f53eee2be85b709fa12242374fa5898601740534eb38d1e0a6a543c2750111256e01380fa923f05fc0ac818d157241d42ea857d098a16ea13bc62708f90996132827706cd244e048805708b23aca488c72921b50c8637f83208337148c0cd46218c8a1882486c0911501242e01f8a8692071c844ad45bd8e3e16f247dc2a11e3d23e625f913a91ef1c5c89648f38e3e434a30fc71f0c3d0e6e189839a8a031c8428048e78e4243da399c71b0e651cde38d87368e631c6c39847358e361cd2281c7210a051de638e87788ef71c743bd47778e3a1dda466c63d21c10ca6188832886470c44191432786220c9a452c3f321a922261fd90f290f3222443c483f911220fa408c88910211b6648186d890fb240c452484b90fa212a40ec87d10391fee43e87fa8fa324343e8482f921a20ba459c8cd1165229e46688a6903f233440f48d591e62352427c8f3109d238648988f691a7244c48848bb9226234a439c91310e52136489884c90a3247c42848b991ce22ea3e9c8fb0fa5226e47d88b890d723ec44d47cf92161f3a3eac90b11c11b6647c86d8869321ac1a4400d8faa00323e8c7d100191f4e3e9800c8f9f1f3c0064f9b811e02340d74a11880228424d9c727136529e626a8a7891570e3c45543978cca0e5a4a3c727128d3e6639291429f27023c8a74f918e4a448a7c3c72322553e0e39191249efb1c8c89b4f578e4644ba7a9c727224d0a26393828882df023c0b7416b811e05aa0b8c08f02e105ce0478172853b024414e429781220a5a240c459090111e622c84789ea3023487740a7811a029a3c3c7250f0d2ec61bb8bb0876f0c5c1db43b5862e0ed23c7c7250f1d1e26392878887630c5c1d8429b81220a6a14fc091053d0a66048829882db023c0b644d788b6135a049c08b01251d36391874c8e931c8c3a447478e461d1a3c6c7250f19036e18d80da8e971c8c3a5433b862a0cea319c7270c653bce39390e48c6f1c9c31b462f8e4e18ba76fc72721bd18c6393863088ff116423f447b88b211ea0ffc31903fd3b6639490dc9daf1ca486b45138e52144a28dc7290a35145639485148a331ca428c41fd812207f24d6c3f7135904f63c8813c9d9f19cc8a548c191ce230275dc4c109793a5e2c08e969d6701040fa802c832b02340ca4eaf895a164a474c2c722a9230e46188e89d4f1dcc3554a93898e15f42ea8a929d47132416786b89d43011c1124e9f80a601541b34ab581222ad2712c031024e01aa3f7c87d0fdd08ae0258e24844708ac00a82229d370dfc1c480fa9d33068c1b34e978afe1bd2749c00900d13a4613e836696372c6c77b4e8f9092206a437c349111221ba40ac90d10293a2e7fb81771fad) (ReplayFast.packedGroup 6 0x197c6805265809201b2931c4b70126005414e526180be11f292fc04701f5497692e848b091e3afa92ed083092e3ae292dc66b0ac61d3292cd19d148343fc52052578cce251a92ad25524ae197c3288cfca4af495468186591c25495632d86610caa33ea929ce9f0111494692892531ba2195c6ee52538ca619746e9525199ca339c3278ce0a49f013c23849bb812226ea926c7730b51492e27f9249809e11ba923c6890539065e0cb816ca48b05c4013829ca487012c2375241801e024a518c373146148fe1d28170a47b19d42b18f56a4771bec397523989123afa91bc2430c6148d603386610a8624e2919c5ab1f31233e40888cea46316240b7522f8b563e643768ed6a45b00b454b823d06cd48ae266854f168d28c612d8a31085948a608481c30265489e1c8855b02a948960ec80a10369488e2008776a4430ac4148521f8dfe1cd290ec75714d9486e2028b64a4331d4c3bb49bf8e060dd41e989bea4231e641fc8428a3f70fdc21451d78db61ba427b506f8dfa14ec3cf906f0e65472e29a8732a38b039c09751a3a346339c671863d19c1468e8d186570c96373a8d1cdd90c82374a8c5c7ab06ee1ccc5228428909b1a0c34c42a984aa0aa442688388faf15f426284bc8cc7187433187d7113d45fe20b878ea213135c8ca50ef895e41ee53e85b5082e1e2283cc86d10c541de8fd902e9177095445d85fea0eb15f475b50738b06164a45dc8bb107141c625b8592a0df291421350518062468a81cc4e5203713ac8ca414b8b0605c209dc14b02760d9a7f8d1090fc906660cc902e9fa31c8c33c4fa18b12462a7b4c5e10b2a3c8625b86948fa307c43e84ebb83e2084275bc4c70b6d2ece8e28500975f440c42a4bad8ba616525d4c18901352e8e3158366971b12fc23e46af80360222347c5890369037e79080df23fe3ada101c68f21dd037e790920f01bd03868eb84bc81bf3e8407080df1fe22e340ba8fd120e63aec0098f93034a3c842c18171002e022c0519079097903869088f690092037c7f88035171a3c847d0817502463f448398583243241bc22c86af10863aec009800f002a01147c98171203605fc20791cb0906124c24a907120ee23e413b9075036a46cc1a88361022204643fa833708f611fc3f484af00d209348288ba322fe1e3c0708299172e0c2c5d440e1840603843e84ba9840a081c5d78bad17522ecc3d1866520fa17742bc4ba3a0f63da481c82e721ba0ad41028ba2a397037c7f88123009200d450046af88b2160c02480df1fe200d4790808b0fce1fcc5b9806b236641c424190750ba223e428484bf0b6a006c8e584790d5e12f290ccb8d01be3fc483981751fa2048c7b48049006a122403587e522063f140bf8f9300263aea558c1a71561485e42288310421438624690e0857b0fec15e52158be21bd2909c50d08f548469078f20971b3c845c6920f8086024a42fc57d10bd48363fd91b2a4170acc04d520980ae116424d88f8a40f002c1474b8d971a3c848ffc03d012547f61b88730a3f30ad48824fbb8fe620540af4b8d971a3eea8f5c0cb007247aa8eec7cf0fca1ff4037820501d52e3675d8017001e004c790907323f2037c7f88fa11d6e048c04584830926122424a907120de41dc47c84c304ee41d423d907b23ba3f442c18f9302e212f42ca81a50ebe17742aa878f171a41f28eecebb001e3adc244906f0906005c249907111f241d406f8ff11f42048c01c80cb23a2205c400845f01d93eee7908ebb002e004c83991f901163eec83784c323ba3f442c18f9302e212f40d290798ebe0ec44869078a3bb47e47908ebb008a406c06f8ff11f423adc09191dd20ea474440b87e923f947767d080cb23f23c8475d8045203641cc06f8ff11d6e048c8ee87e723fb47f403851eba3621ff4880815e9f773aec009907301be3fc47d08eb7024600e402591a30fd620ac7dd8fd10b063e4c0bf91fe9f771f9c40a8eb700963c8475d80452036005c8398fa10072022c06f8ff1019647ac8e887d120ea07c42be8fbb137640e2901d20301d92e363b98b8ca40b126413b5203800e01aa8fec24d23f9480622c849911f147f60569050a3bb15f406f8ff11f42048c01c8073236203b483884d923b9474606591d09f773adc025848901be3fc47d0803923461f9444b846f09fa1f9c40a807320e647e4263857d23fa3f440d38fbb02de16fc2e984118eba10443c451fda0e615f48fc84c701be3fc47d08039019646c483885d10b6e05fc0af51f99d6e3aec009800f002e41cc7b491f920de037c7f88fa1024647f47e885831f2605fc7e287f7105647fe0e885c10b2947f67d080df1fe2032c0c091b71f8a120c24987f320e2205447c8a4120e947e602480df1fe23e8401c8489236e468c7e887e5220647e47c951cb8b1241ec02480991f8a0ad40bf903902e616dc2df83ad239547ee2078170a3f305fc7e251f7809600c424790d32226468a8fac17f013547ce35491f191861fe28dbc0310092468c3f29103236d47be0c08fc4a3db0a4c064839302e147ae06580df1fe21f9c3f28815220647448db9075098e3da28f4c1190a313a461348e90a3cf15f42e88594a3cb108c83e51e387060cea16dc46315850b6616c82db06cd47862749194a3bf15f48eec5d10b250b5616882d4835306a40d58366a3b713545a351d981a2)) (q (ReplayFast.packedGroup 6 0x30a1f3c023002208a4510808b179e3c241858a4682a7022c2258445179d043e1c99317011e022c20c8a21077a043c20d815312a610ac0f083e6885729c41b58a21077a0fcc3c8808b011a4c4c0e089c3125214fa0a9c41b00460044087822914e2288498b8791011602340f381532626270c2158a0d13e6020405f442b811e022c0468ed28837043c51083bd08320e4c047808b166e106c21583e7938626441f3815b1dc91d3e387923c885729c40458011004207644a9899107ce279220dc10f14e2288498b8791262607140e689c312a6054e1b583bd07e6023c0468f9b14d2166c597903b0222291c031808102a206b417689f301ba105c452822f0e9e2d6a087ca21077a0fcc20c83930f22023c04692f9107a054c4f9837305ee109c43f887114ae222459b842b138629847cd859b25ee2d6c20d8417163e06b4295810f12a529860ec89530a8244c2215c3bd07e626440ad842a91130ef41f98791085614fc98689c28a7f07845308f9b25fe2d6a215cf5714d9054e41e8a21077a0fcc20c83930f22022c0468153166e14fc04280c1017e0ba418481b903c2291c2158991138621fc0ad8871111114fe97c8ae30a7e254c2a1913196a60fac976453f82a62cdc1c092f901022f4c0f38b032262148458f415387024be40a98ae30a6614fc5818bd312a520f60088023044a19d441e8a21077a0fcc3c88b4f05f6109c43f887122c20c2452390f91eaf1d545ab467587024be413a808501022b8c4a9854326422d4a0a9c1531eae19d45a9483d811602341bb837516a6254c3888081107a184a990c7110e994c7e37c865d0e614c761178254a63715044a953198e0a097298bc4bb0d2d4c5637f8322a07729a408881549e1329c4045809114420a341e18f089dc72d5c1e5903a8fbb12e406e833b13221c5c3ee474f910621fc430883b14ae097412d92f70dfe18e43c8874f16a53b4e76981811dc54c4e0458efe965f023c0468b2ea6231bfc952530f84da0892986c15b13214c2e047809125c94c263aa8a6ca60f10543c653058f324c0e3a98778a60310341db4f5782a62d4c3888f5682a714a429a8541163e2c0c4a980f9010e054a148d121052124a649480c30d660ba421352ff8b364bda97ec76925f7234c47f51c3a386437297cc08b1e59462e37c918aa5ef1d5c3bc52f587021c5410d833ca5df1c4497752f388121142497c1b91f3624ba978c38506754bbe1c2874ca5db0e143888338a5d707c410652e987ca1e92973c83b04a94b962069128a5c7116422d927c93630e2c3de89b0a5c3090c17241a18f0a06842dd5119a232013c4e890d2a5bf1fec46252dd83e2443a96dc54d22a14b5609392d4a5b3017401652d783e20a4a96ac49700e14b4e86f82b325a32ebc18152cf834a034407052cd86c209fa965c175220d4b261c18336a533142494c52c7802605c2962c3ab052d4b0e1ca8292a583013c869418595163e4a04bc4b5005901360268185012d3e1e2b68f86a333466427980fc964f003c59352bf803a115c23e48eb80822a82425c84b11d54af602b847ca57717c4317406fa22601ba888c04b091e444488990d2832703540c9816ca5730e0419b52b7865e088295ac05d04ed4ac634492b0a567183430286f490df0c4c1fe886ea497062468c4187830e3f12575c08f0b1a0ea4575520d844a088c0fb83310de94476925804f241a2282237c48d009613fc88e846ea56307d41d2829c88e3012c23852af884617240eb52ad83ea0a5a955c5490a294aa6304869ca54f15f42e98590a38b15f448648e786de471209ac10d11cd04b609a834302594a961b88732a33f01848cf51b980be46e2951c41702e54a860d38172a53f0c7c1538c02a53b02dc79a529b83ca020c0a752998afa12fc2da5297816e128a227c30d089d4a56025848900d54a4e12a929191ba1cd2947c46318114a3626584e2a51710240d8835108a14a2605a8f34a5034a0484d4b87863e2e1a943c05d098611ea942c10d115943c626090f0a507108406f528189263b1a93fc38908a149f60898b46a4d30d741a681549fe3012c8c24f7b88c62fca575caeb02e1265e1c4899708a13d8601382269bf706347e24d7b8a761bf43994d2f8b5e105c3c64d1f9ec217f47bd4b8d8126030a1eacb47171a14521e8c1f3096612e4020805500590f161ea83db079235ea1dfc3d1077e0f1468d4ce3a4d2339c3218ce29a3301247f8806c83670c5418d81b287a3301468c83d11a3d347618b83151bf52f3e5e78f1e877749f46978d1d077634aa93ed27d1a3e0f1c68d527d87820f4c68c508f8912420a766d08f09123b3293dc59f1159497692e92799d8a124c84c5277821a066a93ac44507dd2f4e07c8bd29e4f11143e642d79d3e00b2169c2d305ae0d9a6fdc44507d1372e127831f0425371e3008e969b87045c0164bd38e2e0cf25e7cf27054e3c1a5e5c7130b312f0e3a992190ed2234c4904bbd97962f3c5e98bbd0a522f0a5e9c5310a56372a5e7cbcb1b862eec2a08dc697972f4c6fd8bcb0a7a2f3a6fdc5430a7e37ea5e9c5270a5a14bc5e952738b3a239a463ca57118d49562438f289b170f7c1e28d8aa4a3495492851fd8dfe47f2938c70507be09743b7926f864a246a936c90111dd31b63258c6c9b33192c6cc526b90e2243a934c65d0c8e3762933c6450cb6) (ReplayFast.packedGroup 6 0x44c2a7815088571e344e3840b07d510a63a988872421106e38083e78eaa1d9a1d7c70904b90dae047808b05ef2dbc79142dd8b3e04d20e6c71701f2478a0dbc2330d4623ca09ec3d70ecd04ee37d865702670dec398410f87ba082c191401180222d5a010c37d1af500661bd865d0e6d0046010879100221474087872500322b0420587bd16a62d3c37c813d02662454480887d0e661cbc952836906fa0dec31c86430cb629c44a989f316962b8c18a823b010e15942ac914102762c0c58f84430fba4a3209ec10f0fc22a6c1e58a208267043c010801915821ef45a986f90fc22a6c3aa87910ecd006608787e115361d54010879107820fcc09e8b370266291c00c895306ea0734214887f10e243e45104019827a2cdc08787e115360fcc1e080110a3a023c046801916a6462c0dc81c5036e270a00cc021002212e400c84b10e82159c2ad856f0b2211ec5719085090e428a099c13d002212e400c84b105ba04cc17b89530ace156c2b781490b2211ec571908509123b0217bc13d166e0bdc087802100221f8454d83f307821e4428e83750852221446585ce826704f459b82f7021e008416e80110e821f8454d83f307821d543c8851d003212c41b5895306ea10a444188810e7e234c87d8b030a9a158c58f847b15c6042c0998ffb091e3fca1b5cb37002212e425885670ab62cbc2c88b1f138616dc2cf900885ef06e40e681c512a62cbc4e142dd827a10643e68020827b043c3f08a9b07e60f040108791002214743dd836b05ee2d4c44186f912021cca087c13d15820b7452383af07720f0408743af827a00843e482dd148e2d6c09e8ac107f21d4c01087910022024404685e30bae0dac7cd89c305ee21fc52b8777260a1a7c2d182e1163e0ba42a485550aa62c0c4a9906f16a50bde00880210bc60dac3c8808b011a0eba16ecb5b027a2b041fc80210f220044045808d05ee0b742f1836b08560ebe3f1842686d700441bb837516a615b44a942f787ae288216ec021027a1f1c59b8ac116b61d4c3c880110a3a0b741a1837512a6159c2ad8b03163e43ec939915b121d0b761d78b3705ba04f45608b5b05ee4844174836a875f008409e87c7166e2d6c56083f9002221fc1d78a5716064c142a6859d163d0dae045808d0372073405e808112a50bde010813d0f8e2cdc5ad8ac107f21d4c3c882f716060ebc21390eb06d50ebe5ad813d15820fe43a980210f2221fc4408a5711a64c1487d85a106d70ee41e089c3075e2a6a17bcb3716b62b041fc80210f22004425c84b10a9a159c58f85b5125e16742168a5d0ef10b7609e8ac116b61c740108791002212e425889f305e208bc1b982dd0da61be43818b53160615342b3855f163e16d44a9892f13e10b764f98991027a2b04178837316b60fe43a980210f220f644ea413d85ba04f452342dd880e0c2c0a9c4bb0962024404682dd05c104f65ad84bb09620ab45a786bb0d2a1a9409e891d05de288209ec0210122110c51087a515360a34827402180422d5c09e815316b504f60088021027a024404687e115360bdc49583870816291c1b5891d08aa12e40478091011a077c0f58991138616540ad8f5b055e3f2a1b5c011004204f418682f780422d5c56087af169d054e3ca8b4e821f4c2c54d4023821604ba010c4bb0d2e022c7a74011821e12ec04580110d2e3d3a008cb4f00222d4c3d38b5680232d5c25d8697169e008408784b102a600444f9830d061219b45608a4716961ae43d786a321a100460a9863914422d3c0878ab514e21c141ee84bb0d2e008c008822900420ba41b68a0d064640cc43187af10da2b0412a830b045e291a0a9cb4f09761a5c0118011021e2ad411491351efa27cc5608a0d0f5e40ca010c4bb0d2e022c0118011011a054c560836b16a60084114822525f219d417b80bc80430dac5a9815315822884087808f0122008497c92e906fe2a6c5ab899105ee28143ed84551386291c205815b051a2d6c3c98fcc85ef07ac0f2931b166d00861b58b5302a62b040878011004229c417b8a470fb625ec0f581e513e62cdc4a980fb132228342a080e31f1d0bde0a98ac122d6288417589f3070e0dac5a9810f07ce101422a81eb05ed0f9e510808b07da2f3a1b5c15315822884087808b004600441c58ab5123a1d2c11486dd179e106c0478091080e0edc1f641539442054c8b542f796ae12e40458b370b2a1ea47a2410f821e2a6c0458a2105ee1e949858ac116ae291c1eb82ed1e32043c54d82f70f4a2b04510930b148e0bb45ab83d7075e26b43f08b5b0f220f9c538836b084e10ae5a7887f14ae28421f3c10f1536023c04882f7076a1b74894834d004600441f3822506710bde0878a9b0fc22d6c98b8791012202341dc82f705d2110c56083f916ae0f9c4f98373084e21fc52b92190d3e10ac2068b4f05ce1a841218b4a88574c5c17b8443061e0f9e0878a9b0fc22d6c98b84bb011612c41848b4f0d76291c3528f4c85ef2884045808d22d610ac4f982f707ce2b02215ca2122d602440468153158224ac20dca4705de2d3a0a9c2fb169d043e045808d021e2b040a984450835054e98b810f1582288404881530616291c1468ee282a74c5c0a98a210116008c008808d179e089433a80c087cf11140614153821e2b0498b808b004600440468a210452054c1f3841b8886)))) (q (q (q (ReplayFast.packedGroup 6 0x231e3bc88c70b954ca60a29258a64f1a4c14c532586fe0d9a93cd2790922125475f5221872a48820c2c185262b02ac79a510782f2441a974c7290e4a16e28f6c4c325d12c1e0e685988a1b08dc14041858a1a484479a818520b92bce0bb8123063e2bca0c2c1851ff9204e20f9000830b061476391ed006a42b484d90e1211601742618813242d2bee5838afa902700d484d90e1211604ac2e284df10263f7499280df15b648ac8129043049a0a840f880710fce1fac42188b9221e151485984fd26294c96095841d02f61f54413882900e61fa490151ed9d8e06148f652f7a21e2b3c97b51eda15a2b6c8129217049a00d40918071214a1f9c3f28073102a20bc42189291fba160c8f690432456037c153831f02f6083400580eaa3db00d415081f1221e443485990b112f6422c02591ed0f9d2c2e0c18b0b12514c8e23d93218cce120298dc12b02463ea20c2cec71ffa4c6c56d90a526423f740d38184a64300d484d812b204a093403887e700e6222490b531f899a2d1a444c4df11114c6e7638035214a3ff42e8885f1f62048c56d9025049a01c43f387e500e6225c98d8fdd034e41d427e85092486422a98dcffd10be3ec40918175019603b426c91de8fab04943ea530d88161e32273c4e7261949662769258a62f1d7c1da531588f6120431384a8a62716442a687c2a61f05dc1ca90f0a61b034c5a548b58e8219e2437c86f11694c1698284a8a6170e540b04bad8afa2eb2982c50909014bfe3138480a5ef0ac41518304a2eb17bc8ba861ea5d3126423e525f91c223642de41438286497a543c041093e2a1a967c53116514b1e1ae836105bd4ade06a802ca56b0c5418c8226a43b187490e52ab84e209841b352a5893e45b2939c4ff0b4d499e2a284ff1e25497e196925ea3b307d450640cf805a033c16a4137826e033c08e4ba3822a476257dc18315f5242e24e890b174611f2931c40d05bd1f1e2d987c6967701041388b3aa4b7009c1105259865e03fa57dc17715f545ae261916a8a1b39b4286525594f200b2924ce53090e399a286ce6b0a1a48449134ee39dca3b8c75c523d85621aaa913d08b09123b1a879c1f31d31215688089288fab05ec0eb450d90aa484479a87d50a192cee19682208fab017490092808a1b130c241805d08fa189423d92b52502143428390f3167640943ea8fdd1d8e42b47fe803508be204c90bd20f1f61204e091892902ea032c40947d580ba120c261905d08fa186c22c922b01be0a9c852905d1ffa48ac06f841d215a42cc04692270b0642d422984bd11461dcc34987d522fe36d2879cec7006a42cc82e90430562118456d9025049a07c4150921721e548e61518177072a488474790f08b4f060c2d347d5814e0ab43ea522f9d92124c84e522b874a498c9638092869321cc1a452278b06487a912c58302dd47ae2ee91ca9677017422c808d008a07d48f5802d05aa09cc11282210c160cb437a80db0d262cea8f5c05d08b2023402281f523d600b259dc04503ea2cec13983ad044a182c37a521f8bba165290ec2b10d5148460548f34a3d73e9414b91d9881e059c0d851d3a3a6121c24a8eb8a3a742242448ec4a3a3495479948559e6a02a48e890b08fab0c1435487d510a9474624a8ec6a39716542cc84eb1d2d40ee2c1903aa387160c8ec41d5884207528e0c08d00a2010454b51bd843e474a750c0131d4146d67a8801b02e546c619791ad88820fba8bbc4b70d3145ae393872900ba12028b0c5af0b6615d2898d06f0d31448e3938480a243133495550ffa0e21a52571c04b15c543c60c18160a1d70c5418b83eca1af0c6c18b8170a1a307d4827508f8b1a45da837c4b70b29413e14e9123053140ee04692cf157940ce00b802b04413f4626380a69f9b0cac1114fcb8e2a0ce27cdc6dd0dd618527adc5970b2a13942f44f578e5204641b34f4f8e4e3f427a6c11102a110a63cc84289b9700dc6e5413d8e0204f21e2c2b523850efe1e283be9e8b00e48d84b73806a2dca78cc17523d50b8e1b882e2821f1c0408741a18bb60682784c7a7263d3b96249908e9dc7121491c4ce3a4ce338a76bc6fd23953b4e209922486430c44190462184661882369c4090da50b7628f82dc836f18ec0db4d7b87fe4bda5e9c70f24b52f3e2f0859896b715549174b5786e2487a5a9c113244d2d3e1ff921c969716148d645bd8c8216f20d5c4c7035610540534b378d124492597c38317a52c7e089922a94f31ca453c48ab8e1a22aa581c4af0d31059687f8164820b04141114ae3890e434a56bc11103692b062c185949537101c1724a718d121a62534c2ad22b1298638a860e91f3116447c485390a61ad252ec041261d291e2ea85929443126c8b64a0d808e4ada502c80110510036401800c93e720b4890829293e3160c2cb43a18d120e8414d49e5856649624eac90110e9270e25f84bc935b03d401649918a121264878497b80ba48124a9c049236524be02e9200912b116c56b422b912a1fbc115492b809246f45b9492982ea4742452c123111305d48da48858e1e1d1a1d9c5af0f1506662c4819882d305a41d9483d849a012401987e100d91f8e24492488fc31f943eed1031ca11f6e26685128e1306248e046d383b649fa35ec5551dad1ade35e84af0d6d0b8e98a82e323f919d6068816a8b9f116403090d68a7f) (ReplayFast.packedGroup 6 0x36de3cd87a30f2a36da9ccc7af1c451e7e3da879f273136ce3cd87931b654e663d58e20a72f10c420683eaa72b3d2c968c5fd1e0d39469688098975f0abc5d78e50a72706245005113891a012c7f891131c492b8e2c68ae2a7230614060538f816621aa9c6ca8b02d9270e2c4808f08b2270a87ed0fd05293f467cd869490f71a24348861087c701447e84291872a0a4443d83e2a71708fc2fc8632819f02340fa80cea3b715b455a407f8ab2044c23a815523b618cc03c807f047e00b29c4c38b0e1a1f043a55387810649a29c2c1e90712044c0a85383864641e412c525f86de039c1934c338e3e17bc92f4c2d96061aea1dfcc7718e61e7463043bb87760efc6198c2d077a30ba619c3cf078630ca9c0c54d0ac611ea9bfc7570739045e26a811701b54df6387874aa6f7102c2028762a6f30174261847c95cf1314573537784de182411153758932189c33f431986320c540228220a5b3023418c831b08b24b629b9c6830fad01960048064959f443c1588303959e0c0a9a9c78f0f85495618c831b248f01f403b802c975f2ebc17f4e3b8afa165a0d9c6091c75010e1a58359062a0c6c02181b301f602dc0aa520786320c5c92350e588b20c6418d803f21c946162b58150a24f15ac0aa50d78b06435a878c60723050a7e02e84c308b2023414f4dc780ba130c22c808d09520a7e14f92bf24a92e7e20c87cc95c703441d481708a2b046428a4a0da40e03b22fbc5f70c61256e38a86f491d713d45cf48b98a0e4772435c0ad1dee01be056806e90bf181c6e3406f80de4612144c2892576115c1124471895a165a237c95b141901be056806f08de3cd48938f0c88df02b4237935300de3cbc79a90eb255238b4475446f815a3cbc23788b926a511be06f80350912012c9a9846901623cd42378ee716360e544358f3110be128c796812b00d61f9444b8ae308e23ccc30d826f0c1219ea435cf3521e2205c4358ae325523cca45cc8b91e054d6e34383b6977707c45dd5353815a02c477b8e8d1db64d4c8fb8f32a6a701bc96bd2a91e69477606c935aa0f7069c0534505895e1744282907a9d6f16240d38eb6969703645a5406f9e0638b403748c18e822302690c5dd21fe40e434a48c188861f322d4c1830b5224a244ec4c72389169627f8ff10ee6227446085a480df02b40374bbb81960e543e9884525ad1f3e15292c280df3cbc037808d230a22e479a90eb0f9e4d4a45ccf351dee037c2448469016229c478688b908de3b9c58d839525ae2114423886b1032490c0b090f109fa05fc7989075098e15f42e885bf09464734690446f8b062af455889f102fe165479884ed0b8211bc79647cf8d3a1a648bb8b030c02181c25a859709d2460a037c06f1e5d0a4e2c481a702d901be8c28f351dee012c244803b0162023493381f11db638ac091806f1e661a7434c9177160617ec3008607096a460c14987cf1dce032c0ba91dc8f9f11a44f880d91f2613948a881a7029e128c7968bbb09fe3cc2149c12303e20a2c0258489007611a41498ee701961f3c3f29050852727c456080d91f2605c426c84e50b82069c1c9829308cd003600688bca4cf29c4786518581623a32787c0331e1d452e9aa86989e1f0944888448f80160a52037c48f0096094403790d29e170dec12a4e8f8d52238c472884310d6452c14748c5a32a1a6a2d3c5a71251207674790d48b4f169c40e88c488db122c2364dff941e082451148bd806e05ec18f80ea8a33044c28c415f8b8a13fc0c185a702ee22f445f881510d646140af4487890e39526fed0b1090e422a67bccf71bfa19746ff48b99e1a0a9406f45a9902a22f42d442939126224442488b905263c3c9338f0aa6e3137c2fe84669e4b3c940bb8efca6df1a6434e86850c294db64f8855d15814dae7e5869ca6d317743e453678b5a14528c9c6e523254d962568594a6c70e240a840d389d2034c07e536199c637746eb864b19c94d7e37886149443015c510468f8d1e05c27dec4df1f794d7626f90bca6b7139426b517f8afa45fa962c26b04be0d9a160c2c1258937ae1b0834f02a137a66f587a71bd146160039184a6b3049c26f8bb880cb0834003806501d54c2e0c0930a91d71a7434c935322ee1a1c47592b2a58707c49614a478afa291a9abc1831eb14d5625b8596a6a71a7434c91770d0a46a430a5351893a11ea926cf210b16258a475c4e90b2d139e27386f48be7063492642d784da01049a4809111d607d41108b3b0e2a183c373845d0dd617cc827829901a20b0416b534f872215b40a84425884a0b729a6c40b0d754d2e39387230cfd4d2618a831904414d1e88286a3249d475613c91d4a64b0c549925345a11a122476553439ca61224713529386f64a4a9a0d087090a425a99fc35b0c6d478e38a91e2a67b015c23f48eb84da23aa99dc53b0e6928060248a00a6731c9435b51f1a3e23a9a844d0890922121c8415089a132121484447cb8e461c943e547838e1e159c30942778982189c13b92610f0609e2847d08f02e545fe28484bf0b6d1d0e8bf81ec84ef130431382770cfe4984030874306ce1e0e16687830d6d2d0e340867f0be2185a433c4eb10cd0a7e02e847a83fb0a7c0fe8b42a4e717149395337896e4cd626b8afea667177c2768598a663094c888532f9d323e92996c45d03ee00b2995c51b0aed)) (q (ReplayFast.packedGroup 6 0xb0a162c1cd058a4b2425c859707063f2c00884bb09620ce436f86e125da18e418a8659060e43d49a68ede8cb3073423b836b03d2050497c89eb0cae196459f8b0f15de147c9e88b2a88ef266c32b896c858b0e0c19c86df25924bb47e5863902ce2a7418682c30c6618c422c82c5276226b423b92508c7f31ac31f86590caa3402635cc6b0c92193467e4c6b99f21984708464598d61914707865b1c21191632486451c2531ae6e98dcf0c863742328c6510caa385a54ec383259203d407b92ed1f96059c54e823517c20b0a62ccc3918821e746224c3b87c20f246cb468f8d1e05aa5b7cb6f181f31ac61d83cb181d2f8611f8be0953b0c343d28ba3153a288c5ac83cb01bd2e8e32b864f13f51e964ff8b6d0ca62d52161ccfb21c6384c9df8e1083330e0c15f41678f4a10140b392c907060ce436d93250dba0ec40fc826703320afe0f2844c84cf0e0c18a8459237226b20ccc4050706059c19c86db264a1b741d881f9057e486c96487a5062a099c161819902aa3a7c5d142c3a64a07e40f28383062a055474f80b1135a06d4259902e84cf10141c1816706721b6c99286dd076207e415f921b25921e940a0826705860a625f0c24513590b0e25a84b7135a016c0da902e84cf10140b392c9028249fc1c183390db64c9436e83b103f20afc90d92ed1f961e942c4902f0586099c33c8245174726b425a82988587175c96492ed039a1f0c2d98571028a12920b3c40507060c540f282c307621b948c981671d3e290e02d816889cf3c2c37c8ba282d32b6c05f416798b21e941c1840505860ec48c981e5089a2f8489481670dba0cec07b85cf045a0c5437292c50ebe1bac8e68169229a07344d682470956165c35d93d30706113456d84ab062a4b14174927f0f2208040e686bb0c5e4c9c082866709ce06d40588b130a3a290c58a8a0316f21bf47858ba391ba1cba521ca4321022672521c6f90e5e23f44828a5710da3c2c4ef89fb1422281a273c7c30b36175c2d6815500c62e8c27390810df2290c9ea89ed15b214b449c53d58a463cea840cb7d14562db452886a507c24202521cb35148627bc594837b0ef54c9e22692c50cca041262cc383080a0794185844c89cf2c545988a0316f21bf42734ba3931625bc4c489a1133a1c0c273c52312710b0e1c1840503ca11348a682c323260afc99342c3870610140f2844d229a4b345f087a509ce06d41619157013e12d44d644e7880a079493f84e727aa0e0c8a6844d259a1e942eb815518b212d403a89ac89cf0e0c20281e5089a4534966833517c21e9418a9325112a0afc5d189ad22ae3a7c34884e716254f5620281e524fe43463918c5f8e4a1f0a5f0cc5f070610148a687a521a20ec489486dd17c20cea868cc5f070610140f2844d229a1e9415f92cd264e2f8490d4c5f870610140f2844d264a464c36d921b07620cec81784b718b30c2c8ab4be1a05e12b425984b7135a4344120915697bf2f7c5f08c590b46319a5f0c5a10b3e317a5efcbe117be16745f453d38c7218ba9e8c475168d4f3e3519174a79b3b6423e851aa59b0e0c19d814d0e2a29725d1c405229a076c0da8ba3089a016c058802d008e05328a6c1f303ea453287cd1bd1f9526b607b89ac846b08e411a50db871a21a404092cc85db0fd4176508f804e423a162c2c51d65008e2988022846b08d401642ed85da43e486d8426a79717d401643af81c60eba3bdc6a50f36100439887d90ef54f263ac87868f0b08dc17244138f0a104c2dd4115938e105c0d781b516fe04540b853c78dfe4bf48fe46078d120a6a109c699232a181c34e420f806601a2002c213000a083a827c761209d4b0e987881b10924b0a9e2c459094d4f0e2fa81fea3d316b48f453bba77640429dac6dd2769326e6588c9b0d4a32d29e0c1110b5e06c29dfc64719f933ee9df93c119f618f467f53c18cae192c70753bf8cba190c3278cf8a77b1d5c3bb53bb8bfa3f9a9dcc66d13654ede3508924a76b1bac30b53b38d4a24963bb86cb11e224929d8c23f0bf207fa9cfc65924db082481150d1a2520ec4068858d01c136c61ad834d04fd353627591de9a971a248684d47804e05ca267c4d1099e05c264bc53d003249b436549c98f5e0f0421389c90835324637586ed0a360d8431b476b8ed61b3c3b74a8f8c9e48ea30cc71f06e608c430c4a4b8812078c0da4a258cce44ea504c55b0c2527e60f5844c83fb0eb40fe49438dfe250c8fe49dd951e42524ecc9d91412277417789f894130be41758a4a93b328944ec82f31411323e6478d471922168c6a64c8f9a96323c2ce8c969a97167c2d08d4a8f3f23a46d8879f1b6936ce1268253204523a63b88db280df06e4037425f84be23a296ec2a125b94e162aa9384a0ef034483b525f8e16497a9bfc3ff26fd47762bf91dc9173162c45c413780a604da8f6c05d23d93c261bd8f089da7044476952b582324e7a070c08f01c1480e0189202a41b4ad490653af8eb212f27f8c48d1fe14eb62459118a757060450053a983023c629c9c12327254e9e2c4817f02d9242e02b890aa74b00cc126806ca1e3180487853a3a2ee465a9d0c0ad030909de24c8276959f1b045675261806a12541298d18a24311e49309120a73f16b4890539d8a622f029cdc2e1081a0a729ccc79f1b6236de3cf93989b6736dc6d8879f1b65) (ReplayFast.packedGroup 6 0x1926117929285af08bc785837b0dfa4a42162cf0110d63bd212fc9eb1e4505a60e58167039a05a4388871504be4b2416291c3241e192416b468f981230dc1e58c5685af0c3434082d7204519262cc81e917ce0c3434041358b4604d2162c1690e2a073412f92c901ea1c4436d81cb02ce0c540f2830d0d021a7481182d7058a19d40b886d308122aa4259913d0c9202b45f0937923a64e5469a8c3b01bd0b5e16b868f181e037a347d28f040e3dea16bcbf11892081c603425f82d21c54388833504be072c1c181e510d2053434080b71e7d097e10081cb05d20e0c0f28869061605340a8868114ba2c9c7508ba3016e14740f98c6b160e3e4c9c28be718ce474412f416983ca0e0c19c868f04de07340b482d702aa0cec07a83150616483c05f88cd0b3124d658d80de919b4d2c2b685550bba1a0433f928724fe180c1ad840b0c6e3a5c26493350d751a3e0b4838305ae055428e833b02ce470c19c820103960ba4347856d0aaa177493f840b080e0c349078be7017e097c94391d28d1f07340b4838305ae0cec0b380f501ee0ce40e58eaf20e2449434791d30b9e31ac22c830b241e1aec05f92bf00ba26b2347d1c30616483c5f3868e85af072c1c1833b02ce05a48e18339016e073462e8be7119a0b5c1368145062a24d452e8b2703ee0c2c347908918ce1ca43264c67a67a11ec2608456926b0e0c19c833b028a03d449a4c5d870605145a9826d062a4d2c34086030c992d4e3a587c10b3123361c1833b02ce05a48e183390396073418a8adb16a6055495488cd17cf3c947774b538d3a18145a9927f06be19325a9d1eb0bba4342466c38306720cec07a81452552233449ac07516a646f2466cadb166e2974897912b257e0c2c844868f986a30744668c0682d30e0c19d8339039605a4186868f028a02dc55a893514863cca5a9c45921122612521c6090d0124d60b3927f07060cec05b8b0f028a2ad420590b50bd60efa347c169061a49fc203840b0da60e0c19d83390402072c1748167039a055428e8935161e290c12f8b530aaa1a3c83e84e718f22ff463e8be718ae31741bd810d0b46066a273cc670796310460d84e717dd319e5f58c01182a139e11784e68d1f1a3c62680df0796304c3ca8c18989b31d463c879b18f92d4e05f8fa5268a0efe1df8ae70f5a1e546334ae798f21ecc6324a4382ce05a493f83830676102c49a8b0f02aa1b4c5a9856d17be16e479e499fa66e1aea49ac38315b60ce2162d07f058a402a466c28d1e291a3e61f8c410f36311212fcc4b17e230746268c51045e1e6c49a416987060ce40e58315086e05a41378e7d258905a60e58169269639f20b4c4370f220e0c19d80f501ee0ce40e582e902ce0c5489e81f30b9e23340b480b1058e016c0aa825f135a12ac2598895133226144bb896f014e05c48e981b1264e175c3bf899d131e26943528c9682d323341c18339062a44f40f98437067603d40b381cd15521a3c0b4814500ea0c2c4d692ad25c626144b9897d12ee25ac4c4898b051a14847f58fc903023d9249acc4d18962fc400c88dd1e1505a61c18169067123361c18339062a44f40f98437067603d407b8167044a2334324c0b1016e1922466cadb04cd0b160bb8fe084cf02fc17b805b02e212cc87c41cb8c72099c97783830e220cec0a2918f058a0e0c1338711067603dc39183150c72092c89e81f3086e4b1411292ef0896051446685f10396183a466c30b258a290c8aa43d1989e30d41e58c0684cf0e0c18681e504ce0cec0a6871501064942133c3d1061a0b1431c8335126a020c13384a48c931a3c17b42678c92079418681cd0c720b1418583d1066a24d44668c6d06d60b0c30786e70432059c13384090cea3a2c06f48cd83ca0e0c0418155066a03d407b83150e4e202c11281f32716115c63588cc926b18e4928880b09ad1926162833507a20c3431c81cd0706192449a880b24a124d61c1862d839a18b2324c4d70c5b020c577859887a30c34162863907060c5431680f701ea024c1e8899f09ad0f46162830d070618b407b83d10c92181419a81cd062a1c9c326ce970b2d192631c82c3044a44ac22b462d86761c5434e43d183ca0c34162831501ee03d467e925107a2072c26bc64d26c2338c324866119fd0f461b583d083970b1430280f701260cd407a830b0c72059c0e6831509ae251c0e58be1096605c226bc2890b9e18c21e8c99b126a25b2144c62d0d06130463586ba83971c9c302830b03ca0a244a3868306b6091493f8ae703623d440e590e90a320f4426b86f50efa30b267ec0930c72267a636ccfd18da2fdc3218bf898db19746364cfd97f631cc3238c6e96571a648bb910895531024595499f81060c2c0f2918f094a02fc2e7916b1f4a44f4369493f927e28b455483c9133d33ee03c8aee987b30d43248c3c99f3165c2f54c8f89ae1d8c37a4c6b8e4a102c9924ba387060cec36d83150da6076c89e81f325992dae203872704864c9259fcb6b16da46f2326d36119c6385c3268d0296571a3c0d64b0f881210d433a82f695df07a489348cd89821aec25b918115fd194646686511bb2193c6eb47a58bf62e8c3d24a9d9de205dc77f49eb9dba05e477546598cb22fbc5fe83cb17d519662dc8f3d191e0f841e48cda8c7f18fc8d144b186761b8406d42c587063f2c97682c5061a))) (q (q (ReplayFast.packedGroup 6 0x664204835f18d6016c22984e70f8222d43a0855b013d22d60e683830e2a0cec7e58219116a0552554c56f0ce24bba273c05b08a608040e6816705ee1a3c49f819906be1564635838313d6139c28e81550f3a29d403c853907a129d66208c7907963052273ca5d09ce31e45fe8649182d139e3c884e714ea2fac54ec2f3182529d61e582eb17dd297660d8c29079630024f5c6fd0e0631e23eccc171832305498187d90e5d19261758648932b0dec76b46d38cba04ca33ad0bf0f521e5c63d46518a721cba322c185018905a661c816918c905ae0cc840902ce05ac25b816e8c7f18e4319863e8c5b0794229458b83ca05420b5c55902ce0664204816f095a05ac00d83830cea0cec38a87110dbe160c635805b0d761a540f2845302a21f0c2b5855508f618dc33b864521950bde0cc84090ab231ac02d81670706162c0f484530f820bdc33a816b02de0cec9c28151003612b425b85830dbe1c542b586bb08f618dc33b862c8c8b1944322462d90d2494406f86d320150bde0e6858b03d2180c17b93550d3226522c5c1990812059c0e681e50c5a19d42c5859905ed265654e80de91c3037c80681771fc522d603a879d866a03d407b8315135a4cb425984b525c6323a2c5c58b0c5b016c0f28199081215640b3838306761c44964814d00821b840a881cd010615c431689111f4a030c56d92c88da705ec7d5462d960e48c4049825e8333016c0cc455980b60e0c20382be89630e0c9648339135a1b7c0ff44378bf2115c24c863683b7076c1dfc40903610dae203824126490b5e1c180f50961072e0ed8aa882d30f2c60641058f3a31f202dc169086a04141c1805b06721b6c36f83bf062a47ac2258fcb0c060dac0b3936b01be4e545b74105877e016c97681690ad61f0c2ac851d07060ce436d8315227a10dc36e8fcb0c5a04140e582e9039a09e445a86290f1e29d45f08993133a0b5c4b7820712e50efe316805b25da180c08281690da623842b58559028249fc20583bf17be16e47a44987989a1e9c3c98c7692db1ea463a48ad8f4e2b9a2c9cbe118d510d604190e880b705a4041805b0a3a43a20f9c08315dd016e100862d020a05a40e582e9039a22b421a814500b6116416b826f0949016e4b686d30c5a10d40a0840906d606c40b380f51552131c0b4808d00b605142ac8383062a164c4d690f9042a07cc89e8f4f094925b602d862d086a05a42ac856b115a1cac100860306d604140e582e902ce073418a830d05ae261c06f830b12da26b40f98c6b17be16e47768f131c660e5489e8c591e91261e04881f51359027e5ef85b91e8d016e21a81690ab215ac301810500b610242058bdf0b723cc202dc10502ce18b421a8145028205a42ac856b01ea180c04f80bf00b631ac9928bdf0b7238ca21ac8ad040218b407a80f7020a05a40e582e9039a4be421a821904360b5c016807921d10b5e4b7898905ae1bf45b592930462265221ad2f90c5a03dc301816903960e0c18a89eb14ba261c21a938694bb09bc0438215278a26b24f5c079164e055421a89ea85af25dc4b782d7131122b645688e182d2079447049eb84de39e4962498784ce38bc99248e18706020c0aa48ad8c5a180c08281690396059c0e6856b0ab205042b78c6318b6315462088ad18d631ec2ce88e10da21c1c634821b182a2fec4c3927f264a1e443938d7b18e631bc49186a10462236c30f498798c6316c63d859d1882102420385b9255a309c1468f1291c304140b4856f0ad6318c2ac8c5b115a31ac63d859d039a315406e88e108124a145f248e1820a059c0b4856f188222b46358c7b0eae15ac631855918b6167418981cd18aa132c390899d1336050407a838324fe4c943c887271af631bc490892311c222bc2f782dd18d22f9487c809f813e2aa2456c10502ce05a42b7899d1336073462a855918b615ac631814101ea03740f989ad00b62aa45f2810d0b3e31e438188ac8c5b0e0c316897583ca05324b6c987133625b416b89748c5b020c0b4460395b64b242c5c0f701250dae047816902ce0e0c18a836b01ea19d40b886d303b6102455484ad096616242c580b11db22bbc0aa856f0b26129462f913d04f2016c5f090f91169164e18a916b00ba27ac240436b87060dac0b4808302990dae1c1833b0e2a1b6c9648167062a10d40ed8592820b05a40e5810514ba0dac3018f3e8b274b142c9436b94ba18b4082836b02d2059c1c1831501ea19d48e1817103b62aa425684b30b12162c71880b11d323b645f0805b0902129252ec62d02d2059c1c181e5010602b40a680f5155219d2316c169070618b40f28083241e0532316c105039607945f3460387062c1c0f491848b2719d40b58ea12591099e0f98224820b0e0c18681051f961c5419d82670c12483c71a4267862a0e0c18681051f96180c38a82671d2e05a40e680830b25099e1c1830d020a1c5419d8fcb043e059c1338093161d099e0b4830d070604147e587150676020c0f2816701ea087c1b593250126099a082c16907060c547a7862d0cf21c44976856f020a2ad40f9913c8c5b3d3c1b5816902ce0e0c0f28083029a03dc316809301ea0e0c18a82f7017e19d40b88e9909662f82316c3830c5a05a24f5cbe122790dae1c181cd02d212e40f2808306d6164e577859282d305a40b3893f01bd233675483951d61) (ReplayFast.packedGroup 6 0x1dc38a8383062a07ec74b82c30c2107ce008832f01ea03dc3df8433088607a40b480770e2a0e0c0f9851d02aa020c040807502a6085433f84d71cfa07ec30a4477a5c611da0f9c38303e60bdc00887bf0866110c0f48533028a031a299c16907060c540aa8e771d3e085433f84d7217505a60b487c123b505a60088169065e03d407c80f700ee2aa439183e50706166429f92ef156a3b3c332844308661ef49928153046a483c2c58f1d1e223cec29982ad05621adc7a145338bf2180c2998a170962343a301cd13143e12c22fccd11143612c22c5cf051e3a0a8478845718e2a185a2acc0ad1e5621ac7a1453f80ee05a407c80f50ab603dc2cc87150e460c540498b2b1e811406205878a8963101c1b5922c88ef11745958616817b024c05e416980ee0e0c8c6821f012605a2239c40b0f7a11520b4c1690ace15b42cc8f2e87e31a0c61643d19dd63b740ba8ef8832304342cf81911046208445788730a021b5c04f439fa2061ff21b1d2fb07cd0cd603f90fb0ea634b217bc1e501020c3406342d7818e484406142678eaa027c935807e84c30ffc3508bc280ef01dc34e90a4848334545b58d4e846b08d40fc8241052d08e613f8239046b07e403e829c82a724740a989d8842b004419980f501ee0f9418a872716d64c9411f807b00fa1d8c44a8be1012f276448e407d8976025a03dc4b9096600b203bc01107ca0e0c18a821503d205ac9aa8261057e01dc16b84b30afe16042be86bd1f3201ec07b80f5028a0ccc5a9807d086607fc0438cfb0cf23d3c01685f904cd07fe34090f50ced01f610a81e904c201ec0a282d70afa17a203dc383002208540f481510ad601dc9a783e502d64d5413082bf05ae12cc03d85dd0d020e0c03e8275046a09ec923833d08aa1b7c203829b03fd0b5e10a81e902d6165a132c40904ca06b2161c011066603d407b83e507060c540fd890b0a32323a03bc01104c208540f483e5070601dc009802701ea05442ee85d100f60a040b780db0dc20cf443482248503102452582658162115203dc5830afe036a03bc383002208540f4816b057e01dc394855525c64e1407b83e52386098423882650502076c28c85e900ae10cc916807a850307a42e985ad07a21152132c383002208540f4816b057e01dc394855525c64e1419780f705ee4bbc13091ff0d3a10bc9928be1066901de1c180110d3a08540f4816b04c20994391836306be1c9c15f8597096615f403b84550bba05441978281058639a203bc7230dce1b6c1b1872703d20e0c22185e9028a15ac19e933d00ee18fc7424265842a07a416b840b04c20e0c3df845523b60c5413291ff0d3a020c9288f4a85af0044130821503d205ac238838305ae0ccc0a885dd073e115420483d1880e01ee03d809303310e7e0088331070608540f482610e220ccc0a8856b0bba0e7c05b8f32873f0c541cf842f04ca49421cfc45506b60a0492842d7802208540f4816b057e09849aa869d07ca0e0c18a826708ba0b5c19e80f7028a483c5a982f700ea117401685f9066b0b0c7a541fb88ba0c549928e9f03f600b217bc235264a10bc14042d78dd611743788041241a01dc15fc4b90b2d099e74b8c8e84c30e0c008821503d22bbc0a6832f02aa15b42ee82610d02004410a81e907062bbc0a6920f02aa15b419785dd04c249447994261861a36c422a42158706166407c89750b322cbc020821504c2099a10ac1e500221664597804101f21a741c1853f02a213942b385650b2a12b425c84b30b06160406d8077164e4834996847b0e4e18fc33e8e8480ef010403b919a8333030c03a80a682d70e0c07c856102a1059e08b80db09a215c202dc3f117e900461c1805b00220d6c15f41418ea6168420188c6813f0ff41cf407f879a0f9a008c05b02ce07341c18c6b0332102417b8603013e18e4008871104964bbc504833b0f8215bc0a280df0b320a1c10a86590cbe05046094011813e05ac16b82f700b6004403f421587a2037a008c63907060a048a0807d00ee021c10d82150512004432a899d133600b2008c993002200b2144c983130a00b203fc09f05ee15641c1807f0e2a0a247e5407f85ee027c63686390ab231ac02d81670706494419a807f0672162c36f8cfb0c6218cc22c8eb3096101fe17b8603013e0cd49288c6d0c720664204855900b60e0c03f833b0dbe18cc7d284350936030203fc09f0c7205ac16b819906be1564635805b02ce07341c1858b03d215ac67d807e866b11dc008407f866a03dc1c183150f3a4cb4015938b08ae01fc239899e8b171f0c31642898c72086c63689470be218c4144880a89cf1a9491143f197fe16845ec41698706162a082c92111a61d9204fc60300b6027c2fd81050d3a3c7a082c1670ab20bdc06f8a5d020a0bbc0a0cc75079630fa082c09f039a059c17b805b18d6156406f868f0e0e29740cc840907e20e0c60b8bdb1832041453a8793028230340f48c1314220bcc4918beb1202020491d851d02a9050660b8c190f26168429a87d8820b4bb410083830e220cec0e68971182e302460c897318021c0c54e8beb042a26b403b82870cda304460986a1046645d204fc0df05ee06646358167039a0e0c607868f0e2a0cec04f81e9087216640a08169156a29d429a8675020a42fa04fc16707063f2c38a833b0436086417b8603127e)) (q (ReplayFast.packedGroup 6 0x1be43308dbe83e71d543b389eb0df231520a9cc151e12305a043cc3f1886311461b8c410ea627ac3b3891512023c245f790f5010e30d461e865082671e440b4801107ca0ee411c8153026630fc6218c4117de14fc784413382a608e40f987bf002210cc221879103d205ac0b483e507720e0c11a887510e621e44808921123604cc3938b6b264a08fc1228297042a054428e85dd03f6095c5ff8bfd14222fb212bc01905f227f461341fb98e6314c63a86fd07cd04ce11a88751202054c11c879103d205ac0b48c6d03f631cc6298bf90dfa04ca11ac153047207cc3c881e902d605a400883b9046a31cc6298c7517f21bf43aa83e7073a2454612890116d631b4099423582a608e40f987bf002210cc22181e907ca0ee420c8383023e07ec3938b6b264a08fc1228297042a05442ee85d7046a0be47cf8fef206e419c1468b0b169e30aa11acbff0bca2fb20fdc15304721efc3c881e902d605a400883b903f62fec5fb8bf317fe2ff437e826083f7054c3df879103d205ac0b48011077207ec4f58c5508e2315a0fdc1fb0da623f447f8a5711a60f9c6388c7d0d420ffc9de41fb98de31e41308c7a82a708e40f980110866110c3c883e507720b0c29982570e060ae43aa83e7122a243c48b890110e2295c427809f0736054c17c82ab01ee03d419781fb1c9a4c9404982350b15054e3df879102d200441dc8153195e17e470f415396d600443df84330886054c3c881e902d20e0c18a837b02661ccc32584d70a3a148c6558b6115de01e40a88cf7135a08f47ab439b80220ee40f982b904ae1d543c885330e060f9c4878871073a027c48a890105861efc0b4839b0c0e0dec09987330cc2192c28e85231ace35b464c8d7108ea16b428c439d851a0fec1ce46079ae6387c2f2c28d26fd0e6e00883b90f22095c299870305720f9c48b884f058607cc22183e505f20aac07b832f03f641a404986070b150aae0f9801100ee0ee41c1918d04020aaa15cc53304ae0b0c11c81f30f7e004421984430f2207a40b4807707ca0ee41c182b90e4e2dac9928245042a46340a885dd07362b6c78e439b85f20bac6af42b98e060e6c6d2853f05710e6e381875321f6245448b890111e20ae46cd8d9f0c8e1a8417c86c885733c246cc813284af14cc161823903e61efc008843308861e440f4816907ca095c6d08da31b4e0be432e85e5120a23c415c8d6116d6367435086ca8573197417c86a50d91095e29982c3047207cc3df80110866110c3c881e902d20ee412b887114ae21443018e231c42179417c890510da18b46bc828d045e0fec15c839b012a05640ad81ad196918b60b480110f7e388c710865d03e60be45c08433088608e40a9807707062dac70d82311e1608048c680f701ea07ec72684b08c0700441dc83ff0eae027c5a78d7b0eee05642cd81db193632c45b586a11959095e29982c3047207cc3df80110866110c3c881e902d201dc1c1883711fa179470e82f90c0646340a681510402018c2b585dd1bc6393432f9325045a095a301c16900222de43df8433088608e40a981f307ca0e0c07b80f503f6393499284b1046a27f46bb45e587061bf41bd86d302661ccc330864b0a3a377c70c815102aa01e410a4533858607cc3df80110866110c3c881e902d605a41f283b9070614cc6f88d931bf237d417c865d06f6179441b88fd003214740a8815503f6018c726825b045a4c922f2c75710e2295c04f8b4f1af61794653453385861efc3c881e902d605a400883e5077214cc6c88d8f1b2a1be4784875325f914ce16187bf0f2207a40b5816900220ee43aa84711bee1dac487887114ae027c5a78d7b0bca3292238c75500221efc21984430472054c3c881e902d601dc1dc838306f61be41f38915121e240452b86d302661ccc6f98b0d0cc2192c28e83ff0eee36f46f781510d3e2f8451242c384721efc3c881e902d605a400883e507720b0c6788cf519de334c67983ff0df22f0c35086a519da2dac665423983e60044221807707ca0e0c10d92f501ee03d40fd80810472024c2c54087810e2bba161c01102d20f941dc82c3086a0e0c0f4801107720f940b482c302a207ec3df8433088614cc301847119a214e466c46039a1214e467444718f7e1e44381875507ce243c4388a57013e11c46858c850bf32d3c6bd85e582b2166c0ed447183d2148c29c8c8119ba16b42f242c38f7e1e4428e856b0bae17e4161815902b6076c6418c85190211c464345f999a2336c66c8cd70cb61c0c397853fa5f61daa161c2c31a1633ac6838d0d08e31bf432d875521f64bec39742c3969e1d5c43a88791202246c87d8d0919d2341437e865b0e5d07ce3df801108861e440f4816b02d201dc1f283b9070607cc97a81510a3a15ac2ee82c31e3a11c41e881590a7e32fc6638cb90bf2332229fc3d102b214fc6a08d451a7e348c00c89d5169d14fe1e881590a7e349c6aa8d570bf30cd49358b4e8a7f0f440ac82f30bf20cd448a853f1202006469445f99ab2345c69c866116d619fc79f43358e060cd229fc915121e24044388019169e356a238cc151812305c6028c1317d61bf41b186d285870e0c0f98077231a087c04941f381ee024c0f981fb80220cbc3df843303d205ac03b8715070617749aa85d302aa1a640fd86e70c2d07ee00882bf08e24d5419780f501ee) (q (ReplayFast.packedGroup 6 0x38aa03ac56d0e9501561598e50802301540f280110706053407b807480ef02b4797407581263cba02ac011010e0e0c2cc80f912e900460f2808702d201dc00883e50706015422191ff01220cbc0a8807501ea458c04b40f584360cbc3c88715077200a4259921f02a605c41e88133131226744d0897d12de27ac1b18994812f01d40088091065e01dc10f821923fe021c01680970dd2036c5608e30812f01dc04880750432087c016808300220154219838307ca01dc0b48087088647fc048832f02a2086410d8715062a059c06c80f50dd6025c06180a105b248c49a940f582a2059c06c844301861bd42c6816f01461f0c3ac8aea812347fc00880550886021c0b480770e2a0e0c8c68b2f0b3205140b5809100ea03d2048c09125f2162c50c8a1d0a6a28a20b5c45d096a07ea07ac0770706463407a80f7005a17d48ff80550e2a0bdc0418615010e05a43e185930cfd015603b8055043e024c02a8077010e0c547168f3522de3cba04bc715062a485404b415388b6165427c4133931e26348de407d80fa318c4568c6080fb04cc63c87ad18e501ee10f82190e2a0c548de807d00f601e2099c7b312d9025e18a93251d3e091a03cc763112901561c18077231a03d407b8b2f010205a438a801107ca0c5403c842f00aa020c33f934b264a3a7c11f807d0469015600883e5070601dc8c680f5062a1c540b48081165e03dc03c8083085e463438a809700aa095430a85f10bea091a04bc71502a64c9203cc14508aa0d7c204840708ee025c03c807506be11dc1ad802d026621ec9e1407986b605ac03c81f3005905ae33f85f1241e185c581819882670d7c2038477005a0a6c9e1408780ee021c97a920f05ed021e0f4816b0396452c1c18077042a46340e58609002245dc0f481510ad604cc10f814d0126021c0b483e507a23cfc0b784d703b60a045b5920907e24aea0e5c383042a01dc8c6821f01263cbc1c181e9042a05442b5807702d61c5418a81cb0c1e4d2c32641cb870607a410a815100ee15ac2f881ca842b04cc0f4816b00ee1c540088383065e085457780790ad608e42f582bf0c2e11742fa89ac847345dc67c41538e4e1b9c9a584d7241e054c3084215802207a409980770e2a05a40b5832f047208542aa85ea842b004419780f503d205ac0b480770e2a0c5410a8b2b26964dba11cd355046b1a6410acb4302ad07ee34c861683e717d49e183a10c2d072e043813303d205ac0b4807700220f941c1867f09ae072c8c6814d02a2087c0498efd1dc23cfc0ba85d11dde0a0491241cba41e3d2c0a9d14b1e7d021e1c181e9026609540438bed02a607ec60e4153802230a41f28c1b0eaa05a461386f903d205ac60f813307720e0c11c88ff11a6054c1748455081630ac3c9876682a707a40b58011183e05a46138c290df208e447f88d311fa456c29c866107ca306c3aa813307720e0c0a9893900c605542aa8c210912240c5ee876703b61e4c6154153985208b41188c6b184630ac3938793264a10bc830408782a604cc0f4816b02d200441f28383062a07a404384550816072c6398bf9130e0bac83041cb85de41844c38c4d0f2a31ea043c1fb07720ba42178215010e31e46218c5717fa27ac11781cb189e23f411c41cb851a0fec4388851073a4dfc15d8751039631f2043c08718aa31044f58755048245a2043c7a7010e2fbc8b4926b03e5021e0438f08842b31cc6298c7517f208546258239010f1be447e890511fe21c447888d322d230fc3d3865d010e1d9c364875103971a7c3c44153826607a40b4801107ca0e0c0e58c15182e30145f5871b06f609546008c1302a608d447e4255880e0c2c22a423594ae0c4c50883fb045e30644ab8b5b03b6302c0868bda839708d40e58d5483f715ac21a41cb846a05a46a9823500220f9469381cb046a33143aa870300220ee412b81fa84730dec29c86610e6907ee09981e902d600441dc823903f6355a11cc13300220e0c0ed8c9283f71d540f4879321f62454487890114ae07ec6bd859b0bd1072e0f4816b02d200441f28cbf1a82348c1bd8755047235143c981ca847307a40b5801107ca348c18981691a821c6c09983b9070631ac5ad81db045a34f464683fd013e04341a441cb83d205ac00883e51a461d540b48d410df204cc1dc838300fe2454487890110e207ec04f815102aa323407a828104ca2ac40e5423583d205ac0b4801107ca08d411c8cbf1a82348c78486f90f4e4bec03f4239870600441dc83e503d204cc11a80770e0608e42058c6b16b6115411682e903b609843d382671e120dec32e890511fe21b43ef88d304aa01fc1008d25231a148c06e928c84cf32e41338c7e84c31c0c0b4801107ca0ee46948755192a095e04f824190f2246c3b641db881607a42d782810f16076c571814c84731c0c0b4801107ca0ee411c8d291ab61e541ff8bc30d4a1a8412042398f4e0cd448a890f120221c452b8f09199232e43a985f9013e31fa11ac1e902d605a400883e5198e35646a18d2b06f6197437e82391aba1e6c11a88fd0e6108e60f4816b1a8605a46ac86fd0cba0dec5178a2d02660e0c392840b18d62d6c22a822d1a920ba429189390e6a018c47e814d15de235c07b80f517c234e42588d510c42345a11ac87114ae180a10ac6fd0df237c20fdc37b0a3a15ac39987370dfa) (ReplayFast.packedGroup 6 0x45a40ac410f9bc205a45e38ceb06f20e2c084817d020e037c69d84650e961474133863904aa35ac6f3810f032236141f28c511b1a07248b48dcd10ea08542a9887d1b82372438180e5251906463828205064641e4175410f99d60e2c083810904aa35ac1178d3b05f205a45e3837902fa037c23282670c72043c6ea869d040e3f9c1548223051a05661f28d8c821f379c1c58107021209546b5846504ce19946ed86b70d46405480987ad22ee373410a8597201d041e0c881bf0f8237346f3879102fa04240b48bc707161c8c2198443021e36141f28c511a7636343aa876b122a243c48c873f10e2232c04f9169194635ac10c85cb0b36028408381af068205645364219862a147429b852b1b82372426681190bf20dac1ea41078b96166c1c880c5020e2732087c169021e2f1a0dfc7c11b9a05a45e381c918a1043e1b7810e8323037c0becde71a760f84628410982d22f1c0ef8ca3021207ac6e68c5104ba14740dc8de7065236140df821907ca36341fe815b02fa06440728dc90a9a370210ccc510432379c0df81eb1b9a41f43d68de084330864628432986de038c38283df07310b76183833484bb31441c584650e9608662228de701be06fe1f08d3a82d3079423286cb1b9a05a46c2801118a204440898ca30b7237242cf81bf0432159c2cc9008843311943658dcd02d2361462880110222328c0df81131b92167c2dc90030a3e37045978adb1df505a623286cf043233ac1b682dd0652043c6f38ad30e0a05a430986390c7e0974431830b0cea21b469d82eb1ad505a63c8836d0a3a159c6e0863f02d10ca616e821919d60db4367846507161d2c13084510a3a156c6e083b91b921c2c404825c85bb0864675836d08ca1b2c6e6838b080e10242028d6b1946363411783290e9609842ad867d1b82372416e872110dd0ca62028d8d06da043c6f383c701bd08661c583430432043c194434388ca37843658dcd0716099c3a58261115619b42ad8dc11baa376c6e489a3080e10246b58ca3084a06da10cc6cf07160864194c081061a11349348741050d08666f3863f0e0a1e442328af915ee10cc10c8ca3065214742ad85671b92370426584e3114e24643b7432982221c8c3098b1324aa3a4210ccde70c7e1c141a184651bc21b2c6e686d70c263b3c3368dd51bb61ab486c821906511b5e28e855b0ace372493d8dc08d9f03743678567029e1b5c0408cea8daf1b3c6f3826106da043c31f80de8d9f37040748c508ceb0c3433a46cb8f8201d235ec32304324362356c20b1a751a5e3d782fd084d11963868dd50e1e11946e0468f82324d9a33ec109021a2f1c2ad8dc88ceb33ac1028d3a821f1e441dc8de71a763144382876b24e2245407180e910c22f1c6e0810f0646159c6ea82051d9e33aa32cc3f5084d195632e820505c51946118825a8c9b22ac34e463f87ba34ea175c2eb263905f6984817d103e21da31ad1b90901016602c80a6826f13e427981371d224a92316c36f263107ce4968adf12f226844c4836f03e6039c31a93188c4303a4072893a8c2326f44e785311261181e4b789790412264a301c1e5221517e6393824306cd17d635a82430d7517ae9c5863308ba00b22f2c41f05464bda2d8c03b1d7516b678b88fb1e0d16962cb935508e312cc2384593865e49d22c5c6990586452a2aac5810b2d14e60cf81ec8a67380c70287ab1b5114568cb885f1ed111e6394872708f1140e344890d08e311c434d44b1888a450a23bc351069a06d223ac111082e43d2238c57f097212b4878443586fe0e1c113442f896a1a62168c371128507e60fc82d122f10ffe6d88e8887f709340198296850f0d6c1a6828687e317f475d43a18b6214521cfc22f05e63c2a1cdc1132799050629b8140872310240da4305883e0a9c1824383a48248021b1c58902d90d263de8788813f1d5404f4335870e08dc13f4165831a05946fd4325948237ea18ccdfb031a032c7dd431785564992181c4d509010bde2e785f682c320540b042d99ea645e2161c4b72352478215fc2b30ee61ab215dc2ad22f10ae61588e8e85571fc404c429b86064b7214bc04924ca1fc488b428588861f12140c4a9250d033e02380ce8283070c3cb8140825f1504071812f12be4c420dec1bd23f5099e1c58748842b0e2c3e0821484cb157c44242618e1e0e442b3874a84af161c2da42478d9e1b5c27141358b46100c09a93031166249a03ac39100e9090638892f0847302840d742358e220e1419e411b8236370a10cc8d510c50856387855f0e9507ce29b81090386239a0edc10b0996039c2818a3d0261072e38792da833313341ea41698e0609744328325114e246c27186d70ed1059e9e48698812f004c0b640878b86059a021ce2b0332392c0b48e6b010e38ac71b831526ee391c05c8e43006a397486b90eb0086390406f8e3d23de0e7c579408782d200d47258e67092a38ac0cc8e37010e02e418c8e43049249943f2910323de397486b8e40810f39ac7338e2b0332481c7248169010e1bcc371835706aa0d2c18b8e470c2a0a1412885fd2256335404b82e7051a33320ccc0ad1c9505a67138087810e392a0b3c48d0b49054618b831b0b124a82099c5630aba1f3207bc7730b5103d647493991b75025e66283570d2e330434185f70c76330a048c4c70baa067c5654087816e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2e0f5898e8d5b1ab433a46e181c62672090c299076d043e33a8771021e048444b45ff86fe10141f2845080f70f9403d4079896a12cc1af840500f10c4622d88f282431e6c3ca8b78821f1dc433a802b002e1b843cb88ad024211ac1888a830e1616f47be93890c722d64231810f15e916f622c851d0aa615a42b68b3115ea2594231836f16b222ac1cb8a03064e2d9a235c8ad062a2462188c6750f2a1e5c456812108b229ec188851d0aa615a42b68b2915da2574487836f11560e5c4fd8b61064f019c23581da862319d43cb88ad02421c0c3ca86e10056005c7be93890c72243c576810f929e19ac113810e82432c543ca8b0c821f1dc425584b50d6a19d40878b5916e22a0c5018b6706da082435085bd205a236426f894b064d043e3b884ab096a1ad438e87950ea629ec5a889fb16c20c4410485ef0462043c9718b29099623d446885fe821f29ec1b6831109b21c7400b802902022574073925f021e3e547c7885d0eea04844ab47978f421e543cb8b3c8f432dc43d08b4492331c8c25a84b3002e00a48ed87638e2222543b183e501fa0902370c2610cea2b443ca8ac884c319d413087710dc120de58a846316b1098620c867504c214a23d8c45b08b216ac2a885128e0f457c555426184c22e0433a845d08b6116438388ab0e1a0e5c501915f16ce1ec45b8837305fa08c4555871f0c8e1f7c03a831307e62cc44b2810b12ae20dc12d86db0ce2231a383c2610cea2d643d88b71115a2c54383846315ea231c4a785690c7219ac5018ab516ce0dcc17e8231150617bc10488ba915b005c22d80291159208657c8b5d08c62c62130c2610cea1ebc4cc47b79492118c51f4657938a118c4dc42618cea106432b8529002e00a43db82610206476c48c47b78cea005c01480fb01fa2ad42af87b083bb105c0ee93c08767105c1d946578cae1eda194c4f909ea453c53f851d0ac22cb44b081c702160ca232bc6571042240c1ec841907de3e8a48cc7b10ce9245e2318b38921f2d442318b0c918f11644634821920623ec76e46578cae1edc48188fb1e5d13e622d871709f11ede33a84190a51195e33a84190cae240c29446578cea1ebc32b890b121d1eae53780e91601195e3d584190f6e29fc07180e91042195c58846218c42299c0718948921f2c340748a7a921722142af84f4920712cc22d85950b2e1c3c2af84f68f631ec45b887b916891ec63d787b1167923ee56d823491e7158447b48e7896600a40b8886902d9233e22e8a60918f15a425047df88b611643ef48b588ba08141038a830ae22d62459c45d0e1a185a457c45d0c1e185c3399032915b157c1308ab50e1e03ec27b489796da2dd43c98b70910b12cc387815290fb07ac2ca45d9872a176243dc4b50956101c9a64879945e21de51587a7144d21ce0ad81bb1f8121be00b801f03ca0222434c5af138d1e965018af516b24e7c541463f8f4a18fa198c45d0056005c0ab860f066208823ccc45d08b20d3c1c386330f31218e20382de90c337fc102820714e5208e568867508b611642948ac9072e1eb43ca8ac5157e2b5423587df15751b6e36d8af48f6f208c5bc87b7168921462918b1c901f12d4407481f909e207c501484f93f60e1c56448238f561ec45a0482192c21eac4a0481f8f4e27fa405c34f227120260f584548fbf154c2d585128fb32d8c3278b4c8d5b07ac390464b8d5a192c5b647b38c7619044fd47a988b20214252479d8e1a18523cccb6d16c2192e32589fa8edf293452887a714a91db6578865d13d11da625a84b307164dec22845298a522dc45b687ab15911c863748b41168a1e9c59e46f3934226643d3899c8dd31ba45b887b316f11ba63d687a916d91b8637087a30f5e2e02370cb750f322dc236dc06712c914a62948ad10f4e2b32294c7b50f5e2de2293c5290a7a149c596452995e214a456e46d7928a150457846d5802e007c8e346cfa206225c9a346ad8c86191c4ff467d847618da33ac5571e7119b638b833e85b70b6c55b46578ac213d231fcb5113ea19745aa46138c260ef41e08a2e8c2728541e58ad08bb326bc54c81c3127916e62dc8a0f15060f2c52d45b98ab6284c1ee8aaa8ab70f0c1e38a2e8aaf005c049446f8e2e13da232c253052d10ce570851f0a6e2b749718944884b1bf4397440996022c441fec45b08b21504294894924fa2bf21eac5230a7625321d2c01708b600a409f919885ab0b5402c439982160df429889670e650e4602b935086d716fc2dd8549168d0d1e2e588cf02590d1634483a51a8e0a721a1c3a524890d06023832f08dd095e3bf85d90b0e068412b850b0aae4aac929431b8636036495943359df23c8c0bd8edc8647137c7d543078c123cca154c45d2795091e2f788db0db20d14479413d91fe234c3ef890511aa1e4432787cd0ede1d941bf83b90daa091c2ff80dd04020cda09dc2070e02195c09d890511fe235446985ff0daa04f212eca450cb10966203830b043108ce29f81088433079456941bf8df2462c399834712fd014e0478053256d05a61be896702d105f61bd8371199d05a637e933a82b31c4c8a8410f86f2096483c925e82131be43d48732820f119408382670c7205f4084838b1a76037c08788ab0cda37846ea8ddb02d235ac0ac8de682d3101c183845482b31c0411981b7279e236410588731b0a) (ReplayFast.packedGroup 6 0x217622e845b062a256a410ca1507a6283a3ecc7230e4a1f1231ec7d916da1f645b0863d16a11f663ec863b0c862d52339c673104119be33782b305623d8a337c66f1ecd19f622e84590cf919be15a9034847708ec337863287fb10241fe853b0a6e2d021fec51d12a20ff44b0451f90ba253428f894890bb217428f852b1601217658e853715f916ee259845b095611642898b47023216ea427c45b08b2046428d473386fa1cca382c7050df229fa28fc5250a3e2542411c237153510b61bb842d1106240439886f90df62d623e3c26108b6116408c8b470a36175c3e3426184c2019c568410f80ce043c5c04821896a117438686990c1d204636e87888fbf167c59a425b86f6096a3d1c6a316d11e7648486b307e5096e12d88dd1e110fce1b983f307821a5a3ccc63900ce1e4422e84591de61a7c492442787e60f042134775840e285a3b4cb510c8e2d3239ac45d0f390da61b4864b0cba2d8238dc40127651ba610088b4872f15fc1cb46cb896e43ba03cc40b00f11af638688ae8867147421944098a3a10221fec53507f90d0e34483428d5b00d494a4475871a11d2330c2a324410e7e32e839e8cbf022c540456d80ae319a011c37d004515ae3d18db6851b049414641598a96056204fc3cd013d11ce1c5847289a70f2c8b44437847e10da1d0c5d122fd019626983a0801b00dc006400180020192282c2a51775138e2ee931288d715fc7ad43978dda14121a4d34b1c7d0c9e2499358857b00cc579428d807222220eec175161506461538dca825b019c1308ad1061619d40338b450dd212d401580170956116435c839716b21a540838a03145e08941039024820f117422c93b880cf19d408380670e41045622c856b0106128a033c191020e019c096810f0cea0c9c3d8828d0e361e9c594834905d211ac53d85ff15461bcc4738557062607744ae837d021621cc4e58d2f0b5e1a7c08a8095059e0c343b789fb045e0af20eec7b1165215ac18881dd161a272c291815b1dd111ae14681910cea1e9c22c846b12ba15ac2518675051a1e9c235895d01060642235c28d06e2064433a810f020e0c9c3d887a71652019c096840b08d611441dc86f90a6215b4432894b114e23fc5ab865f0aba2c3426580e709c5197e31c8459094115b698c80e30de511ae14681910cea043c08383270f621e9c594834900ce0dfc21d8a7b01be0f7443c43498cea1e9c033810f020e0c9c205812d04c2114c22a83b907120dfc427895d14f614c41a486390f310da622e84590c72192c3198b62851b19d408383690ede043c1938067096a00ac146436980ce0c2c096836900c60db606380c5085e4e821b4c10700ce19d40878327081604b422a837f14fe1c1422c845d21ce2d8c1308387103e08c4325836908a60ee49c1820510f106460838067025a043c130867508ba005c00f8459064e102c1b68af116da11ac22a83870712207c044865f03222944873867f23a5064608380670cea043c193840b025a11541bf8a7f04c20e1c40f836908a60ee40c8887888d7041c1b68675021e0c9c03384b500560c2c3b7828d90ee1a6414c846b154e0a34821446b88161d7447383b686db019c33a810f020e0c9c205812d04c21be43d38aed06da0ba42b68451077211ac5ad8b290a5a1ab44fd837b0cc21cd447e88710d7a09543b746bd8cea21dc0c8916914f617fc55146ad80ce19d43d38aed061a0db2235c0670cea043c08383270df21e9c576836d05d22574235830d13f511ae22e845908d515b622e84590712213c4ae846ba46a08bc118876f21ce2d821b6c6750f4e019c0878107064e102c096826108a611541dc838906fe213c4ae8a7b0cc2150c1a4c4fb10f10c9e5be87a716e9041e42e88ad00ce0e2c391812d021e117422c81070ed211441aa835b0816101443d889508d62a1455786370dee1c341e38821129e0c9a083c85d00ce0e2c096810f096a12ac1dc8107118e253c2b4866b0ce22ad43a586f70dba0c9c205834904aa1ae2105c86113ea278410589da864f2dd45038b6916ba2a141b682090d79041e42e88ad00ce043c22c86ad08d6041c4108b19150a4e2445583970a3a154c2b68a0716d22cd44b4836d064d1ab62ab812d00ce21741dc838b08e610bc18686ad025a019c1c5885d115a12cc00f84ab04aa02fc05385af11511ab6456838b002e007c04486cb23b63e1c12a870d044618e43ba86ad08c6285c4f482071e0d1ab652489f514461ab4539477593da28fc50d8a670d5b0db40c841db922e2c0203ac56326f9019e13086750d5a1dd4130881114be1c1433a8ac900ce2acc463894f0ce218e433589e715862b141b68209046217bc45d86c322e9019e130810f15aa1f7c55d88ad156e118c2908ac311561c3441189e700ea0db44a0806703b523460c68fc0902320443ba48a98b2e179a408c45b08ba043c1308ad50e22457c0968675096600a44c081710d5a12cc00b8029115a476c07e859711f60f42096c2610cea225c09686ad957e1eb4564412d912e098435688ad156e1c0c0878ad50fbe2aec0dc84b30b2e079c4c08ab70996005c0148459128203f407285251f4e138c7da88a90ad2204455984890259225e0f5885d896616543d0c4b50d32155c7a0479781be0f861f08973079a284a1f0c3e1079625f23bac5290ce91ab633a86ad0a51)) (q (ReplayFast.packedGroup 6 0xbd44f48a3b020e19cc20a8ae915ca1a5431d81850f0a1df437a873b0e1e1ce456c8433218504d604f802115c22acc57687b90cea1f3425a804305fa27a433981118d2a39aa082c09305ad027e57a8067020a1ef45768af1013e0c2c186813b13d221d44808f08813f044457a8067020a1ef425580210e4a2b8425a845d0056005c22d801f08b204d451d90e7013e11140b587810efa244428d884f07360d644da89450dea070c38987170d3208a45728677277505ae57a8067020a04d451d87bd15e22bb422c845d21ce2ba432184b5037a08dc0b541bd896a237454d409f95ea019c3de8af115da116422e90e715d2190c37c840b0f2212d410c89450dae1ccc47e8871013e11341c3816b8cfe1a64858409f896600ac00b801f0052077c4da828902da027c55c8a8c826b2bb425a8699142e0bbc82e411195ea019c08287bd15e22bb4010845d08b2044457490e7147604d40f2811313d21db478482f3045e23f412d887100c60db409dca3b00ce12d40158443142e0a6426991cd151904d622c845d21ce28ec57a80670f7a2b842938add15e21be45768791096a00ac2bc89450e662414436813513d20bcc1cf905508861a6450b829901be0a94824413595ea019c3de8af10df21e4439988ff11a6102c57084b3061a0e1c33e81350f02077c09d411195ea019c08287bd00422b842938add15e21be457684ab08161e4425986430e5e23fc4698111061a0e1c0898579026a077c2db813b936a16542cf90b8826b2bd40338791089a0ee43b54113861a12d404081e511cd044657a8067020a1ef45788aed0c86186c0108ae10a4e2b744f4867f0226167c08889b48227186c57a8067020a1ef433f89e915e20084570852715da190c25584b3215616dc088c1110af24262088caf500ce04143de8af106f61e440108ae10056005c00f802902220044531828907be08ca082c021096612ac08289e9026a16d456e811315d22be4570859d096a12ac57686b50d4242ba089caf915c204d456e859d096612ac2da84b502261e8c3328695215904d657a80670b7604d457487c30e821e8a09ac5bb15f22bd403384b5096612ac30d81130e822bb427186b50c8e1a84866411395ea1f0c033410595da2be457a8067004212d425587c3020e19cc57486b50d2a038e35090b280432bb409d810515e2008457c879b01c60ddc1be837115662514531831100222bd456c811302222b744da85230269038e5788aed15f21e6c0b580e315660c340f5838715ea1be43a9873111fa23fc52b88d3142228ec203844d07721d9a071caf115da2be43cd867508321f12010caed02760414578816b0056005c00f802907e61e443df8af515661be41bb873111fe24244a586b30a1a06f40108381071a298c4a283d30c5a038c14441bd8056005c00f802903c20a244da83d9037914361748309142e28ec1eb865882d7117422c86390c8626cc574402195da04ec0828af107e61efc55984b508ba12ac22c8021010205ac4d9914115d208dc32186b914760bd4351906a82d72bb409d810515e20fcc57a87bf15661be41bb87910c721cc447f88d3142e0f5c3b54021820a2bc4576813b07e61efc559837715ea1be43c8802115b205ac31c8731120a23c434b810515e22bb409d83f315ea1be43df8ab306ee1e4431c873111fe234c22e845b0e26457c54683c107cd05ae57a86f915da12d422e845913662ba4321873111fa241446b88d502d62b9434c914482d7116422e89b315d206dc86c8a3b04021432010c94515662bd43c88af115da12d426c80210a76241447f88f1129626fc531816b15ca1a5434b864f2022430c0e085770f8e26d234bcaed08ba116431c867721ce19f451d869f05ea1b220b5c715043605aa1f9c6750f6a2acc18681eb070e22c2082c10515f21eec479410595ea04ec0838aed15d21a8403387950ea619cc3e08ae515661c041fc8105243104ee57689e902762bc457a80670f221f043dd8ab315f20bf43a983f907e61e8c5748647276d0fce09d8af115ea019c3e08ab30f762be41fc875313d22bb417e83730f220fcc34b887f14ae28443bb8a3b0d421e6457443f395ea04ec57880670f82231c559413b93d21cac1f9868102762bd22faca63044e49b209dcae515da197425a80670f4e1a542fa87bf027517d65768af90f4617d457486a1219d0fce1f988f380ce2bd21f9caed13d21e441f98ab30f7e2bd457c86f91e121d4c47e88ff14ae234c50888f3147523d620185a3260523ce203830b15ea1d9c0f584b5002e007c1dc82190112239e06288dd8d3206121f9c9e915ea10643c8872b15da3c243ec87c512121acc1f98a8d0eba217453183d30caa285a46cc7910ec9231e1eb8a1682772acc09d8a16916b2c44578846316a922be4a2846312a908ee22e8459047522b6188892c90a3117422c84e70eee28d434f86a11de629da29ac7410949102628e83fd08124b8c29a88509157005c014898901fa097a454c01700523a6a453c35306be1132444c4891d851eae3d5898e8f47117422c85f50c5d1a9e35387a316e91a9e35286a716c121ee2cd85a10b3a274c4278b3090ef116c38b84f283d307a48854865896600a491f464b896a1a64198436986d2192c4fb45f5896a005c012801f095600a422c85f50bd61ad2430ca2707ba29ea2b8c45d0ae1) (ReplayFast.packedGroup 6 0x412088c09f021e044401084b5002e046412e81ff04e71a54082425d813e1f1408742558bba42920ffc4b504a906fe3e1810e8337155c9c8411388b2044a08cc4590bc61784089c4f5074a3b8a088c02108c2008422f8b04813f00840cd82d70222066c04f88b50042243c32d845d08b21a0433b90e70226195c08c87910f7e0b6c1fb87b705ea10b40e081b7010206fa0dbc8af12910466130827308160c344044113822216bc427819b0cee1a0404f802108b209742bb8081268611d2088c19b013e22d425987210222164420486750f9a044c144409f833612d434a87250042117422d8459013e1c8433a87cd036e102c0888387022609ec31c867703fe19f434f877d0dea1bdc38b816b244e14742bc806302320bc45a08b3d0e5e241447886c685e30bc45b68a7f139e2584363836f24521cfc47742f18e5e241448388f122ca1b1c4ae89cb06fa48a213dc19b096a1a5413d80208223066c25a86950042116408842558d2a008422c830d02231a046fe409f8336008404f867500ce09845b88b7916b2102c0f5865b0df609cc404825505d20c34088876f140614742b086db101909ce13080670056005c1c3837f086a1a043d2409f84e6027a16bc4b50d2a09ee22c8dfc84e7066c25a86950042116408885610bc606fc05880b704d31b546fe41bf833612d434a802108b2489a088c19b096a1a54010845902223b3424284931d7904460cd802108b2422413d8680813f1efc3c880210336044425a86950e4a117400b845b003e116412e851d0bba15842a485e3030a03140318089037e0b5c6fe86390cee09a487386370efa1bd438b84ef013e2b34194899c813f1c0439789090d66027c4c0899912f225dc5d883d304e5027e380872f11fe234c4a5809f14be25041b883df075d0b5e5b88b7915a226845988965151e0ddc08581c712fd06fe5ac8ac316aa25544c9837707b2071c0df425d8042066c25a869502d711640b5909a822312d40884233901209820dbc19b0042117422d845906b20d5c92486810cee18dc3c0851b0042116472984850912395c71380810af1066e0db80210466066c12e831d07dd09ce17a865884bb00840db82330336097406f826f863a0f74410425d95a228bc1e780de8337102c3df81eb00ce2dc45bc865b06e20974555819b24fe113c517855b12ca280c2a184fa83371efc03381eb08160c7425a83b90d3209bc28083b30336274a137c45d0dba4ed4307903304e609bc22a419b86e22dc432d84b508ba166c2d58b310a5a0434190819b04022c5438981fa84bb1efc033845d08b61d748af89c710d248cc389859b13a62cc493b8b14846706dc11982d701be28bc1ed89a084671c8433a87cd04ba08ca16bc7210cea09743e642898af642520a9c4b302a508ce0db80df07be070e1ee8972836f008425a845d08b611640db80670f2208cc3df81c314f61c145378a7f0a7a196c397890511e20a2406f8699141e0f2c6fe86cd14b60a9c8af860b20490a26033825d888a110c0dec4b5002e06f20e1c1b700ce08cc3df8725096a005c42e877f0efa070c1bf87150042117400b801f08b20ce4217821b0c1e0a241a48c9106c2004404485791dc508ce0db872504ba297c42e875d15120a24309823284bb06dc12e872510ba1d74144823307ae0f04509425d836e097450783d701bd09760db825d05ae297a176c4b508b21a646fe42d780ce1e4453d802114fe196c38283770e6224144788a0f05f61b3212ec3b9051208ce033872510ba1df43c8845d08b2439c317867d0c7209745648b6d149a27ec178823284bb019c392885d0efa19f422c845d21ce1d7412e8a3914a228dc4ef879d1e110976033872510ba1df433e825d05ea0bcc4f3425d88b21174033872510ba1df431786390cfa1d743a8879104ba2b344f38f09120a23c4366425d80ce1e441198aa713fe0dcc1768a2a84671be41bb825d0e6106de392802108ba11645b88b79150621740db82610a522b443bf877d06ee08cc1dc828921ce324433e8a551662280c17a86590a5a291400c42898e2a12d422e869903f6183c10d867e84671c9442e875d1556184c06f41b78e4a21743ae8aab036e28bc1e489a0836f0dfc205872510ba1d7455587510e2a2de45b884b508ba11641198675036e1c8487381eb0ede1154186887903f6280c1ce820110ea20ec1cf4233896a005c06f81c3888611140dec699020906de1bf86750e4207ac2288455085e0c3433f833082d7121484541538e26054a09dc98908c6264a09aca83079e28ba083caab07b225f204fc3d90ed500860108ae1013e2acc57687b90cea1f2404f802115c22acc57687b90cea12d422e845b15ea1f3409a81070d2a19cc38689e922be0dcc54683c1084e2204469876a820f04d404f802115c22acc57687b90cea1f3457a845d08b6041c339870d0c1e22cc4f4915f0c7219941008373151a2ba4213823125ce220a083c135013e00845708ab315da1ee433a87cd15ea1174015801708b611645728701020e27a41b9865302762ba48738a3b07ea2724546915f0e221ce42fa413b95ca2bb44f486530bde08c43ba88ba820f2bb409a809f00422b8455987b90cea1f340838ae90c7641741848a3b036e1a8c46b88ed0d9104d609a809f00422b845598aed0f7219d43e687cb096a117422d82e905fa))) (q (q (ReplayFast.packedGroup 6 0x4b63df8067025a16f47be412d88b201e45bc87b1022a0f5459884a50f52259408580631406039c32e8168820b04042178897020a1ef42598591025a06fe0ed90ca825b055c56d8f40820b102c33a872108e6099c09688108203040421781eb037e04120f3d35d1f7a3eda0dfc42f0202043c3e080790966116485291cf253a128a0deca03162a259452a8a2f0dd21bf429d8648820302040878101010604ec3e141018966164408081be82830d4458b4101821e005c014813b045204040a0810f0276021411481bd096a00ac00b80b70d32079a0a0c10f083212cc01480b5088a077c0b6825f11561c2c56f8141125908a639184b50966005c01483150ec508863b489f48417005c01480fc83cf1af4114820b1e0d05064d281411341076e22e84590c7a26cc31f41d9a00a048c7db413f85fa186209dc4590a6a128a09bc34b00860ba4226411d858a3cdc0378f28822718847da411188b2020c2b284a28103044c130811d0102008422c8111016a474208cc4b309561dfc2da41118222044c130811d010201e42598017003e1d0408c808904ea08d48cb83a4823301e408982610e820444388845d08b6020408e8021096612ac22c813f03b2079c97182410b6e4d0408c915f07d50446040811304c2047405a8079004212cc22e845b095600a422c8137029204fc0ec81e721124b8c481816d0e7216dc9a0811922be0fa412f8110826f044c130811d00c61e4404081b900f21c8c010845d002e116c00f84ab0052116407d8903121602241c781372112492428e873b0bc615cc37a81ed109e166c12b8735027606dc0ed8621068d04de00b801f0226098408e808900f200843a0880f02d5047603c802108b20882089c08100f200842598017005211640f581e50b2a04dc222811301f60474110d1d30e823b8a08ec07903d62214259802903be05b42ca802110de02d4339825f0275044e0408439088a077c0f2807907161c8c0108017003e00a422c83150e220ce419d80fd022615343a0811d23a64aac4374137896600a404081df02da07ac2ca81e500f21c8c010845d08b6007c255845900ce043c4d08b4513a6102c12c83150e22092c55a915f1556056c137854d026e2cc42db859f044109be00b802901fa23ec7754259934212cc2ca807908ba005c22d802901f62a0c4428259162a457c5278aaa84b301e4010870d106d08864449086828b49bc3b34135826a2b441378a5e826b04d41eb8820810312d434c808100f21c8c010845d002e116c0148459028a088484492490e7647ac37a860f04b2040c09d855704d312d425583d115d60cd212cc01708b600a42b389a6844302040a2807900421d040b5414580f2008422e845b00ce043c130840b0716114435e83ed106e1c3c8af408180421164040842f244d020603c8723062a117422d87110dea12d4255822115d6155c217808104b209a40a2890307a109a6908802108b209a212cc079004211644d080670e8237f2110c55700f2090400f842f24221c441c28339237605140b580208223262c4c7859f12d5038e0ab88cf2065027e0508b8c80f7121c734407985ae027c25a8017003e01ec110825900f219fc3e287c30d3207ac07180890c8901e603c8081896a008434c816a80f3096416d827d0102088403d82d70222027c22d84590f8601e417185d70e260d7499542db85b6088403d82d7013e36c4171c7c50f860e1c4fc42db84b20884088860904ea066a03cc7c50f8627e41aa807884b3044401084b508ba1a6430782ed02ad088625a869905ae027c3e2811105b6088438a82e90086117422d809f05ae0964467934b0dea1d442b882010cfe18e43c88021096a007c255802908b20c2c35d863706c208b400882e3167e2df438d8a5085c7116c22c837b1e1620fc48487370a3a150c2968b4712990b6e04f82d704b212d42558a0713f61f1418586bb13be1a948594259861a1f12110c07b05ae044404f8021096a1174015801709561164124822102ae185c31c867f0dee1c4c3e287c303d60c2c22386bb0c6e0d84116825902d60ba4259845b08b214748e785d70a3615dc0a68063016e24e419a899c84b300840b582490042007c22c916d244d038e25a845d0956116412c8ad30d764cfa03dc2d70222027c010807b0f8a110c1dc8791096a12ac34c82e30dee1c5417681570cd21ad417882f501c62dc45ba8a4d0d4e10045e140e38c720ee43c880e316ce2da416d8a7681c712d434c84ab096a1ad407184ab096a1ad452c8a330d4e0bbc83642f59046484416e42f1895612d435a869916fa2db40718b6285db182c17642e3896a1a6422e84ab08b207ec3078201043618e413a86690d6a0bd41718b7d16da0bc45b142f5895612d435a8459150a29ec53b82f18d42424c2448ed080f7044425a845d002e0bc403d86e3269207ea178d34b0c9503a64be83e7134101ee16b809f0f8a110c3e181eb07721e4408884b50966117400b845b0052192c109863900f615c40fd87130b2e040c04980e90b5a21941e88999133a25bc32a897881d3286c5158a0f12e603a416842db8ea64f1a03dc025003e00a403d903285af027c087428995b63cba13dcadb1e6909761a9835f08a907fe1059022823304645a487df13ad046608c89c10b3a26f208cc5a10b462c72088c09f021e04443e14105802e) (ReplayFast.packedGroup 6 0x27e0338791002e027a03fc011042a01e42ae845b08b2009443b80670ba6144c2518085003e045405e807f259e257205ec9ef0a6224ca03fc6f90022085403c855d08b61164012887700ce174c28987bf0f221c5c18a84a10946018c042801f0c7204540f5837b1e1223f448288ff14ae21b446980e30cce02f429888ad12d2256403f8a1111ea194449e89370c220ba41f280a116bd02f60338791166a1d4c3b240258022085403c84590aba128c042801f022a009403387050f221efc05e8a8514f624ec4f08a7f0ea61b4c29888fd14d6295c95a8851080626aa05ec011042a01e422c855d0942128c0318085003e009403387bf0c72039c1ee80bd05d20c2c50588611456276c117825a81cf019c3c88705022a15740748b7d12c21d4c07381450c5903a6033879108b2157425086390a7e47f205ec011042a01e422c801f004a04540f583b907be0f740a085171456262c298892c804b11642ae84a10946021431c8115042a07ac22d8b7116f22594541817d0a621bfc59887b1168e144c0878b8106a20d742cd85d30f221dec27a8a5501ba0c2c16883b90899007e008821500f211642ae84a3010a018c08a801f021e00945b68b7d13fe25841bc80e7017a08540738b790f2207ac00b845b08b221dc2e98513165a042c098880714ae027e50888f514a2273c185809e81cf116c06e84f70e2e1b8453f40258022085403c855d022a11642508639003e043c3c884a3010a07ac25a801708b600a401286f90e5e23fc46980e701f602f427b87130d2a00ac00b82270ed64014815817b0c0d039e008821500f2157408a8459094602142508639003e009408787910df21cbc47f88d31cae1c5c07187650ea210bc73d885c81c7043c3c88f4f112a1d443b240bd802e00a407d8fa8804b004410a80790aba045422c801f021e1e445b884a3010a280c00c88fd14ae25945c081eb096600a44d0802502e22aac6bd875710e6166c27389d304722952012c011042a01e42ae811508b2128431c801f021e1e445b884a3010a280c00c890510da25941be8063002e116c0148405004a02f4333871316ce13dc32888a901f60ba41f289f8817b280c5b8863908ba116433c8b591de618dc37d8a55045a0bcc49c40258022085403c84590aba12840f584b5002e12ac35a86bb0cce0c2c139401f83d608543df867500ce17a44b285af0de6274c0dd8ff480231064080840b004a18e407180790022007c0f587bf03d21ec440484530cea019c5178b3106fe0e1c40f83b916f22a0c4b2853109f5007e00880e3004a18e4080840b0e4a12cc390801f017a0ff4073831506fe03a458a8b11160225244c486f90e5e072447f890711a6232c03f85cb1522166c3ae83e5239a44fc5b2844d03260b4a074c101004a038c25985910e4219d405e83fd0416039c7d5863908ba116c2708103134226744cc842511fe04f446989930e2a457c2f683b901d1040e39080e512c22574212896511fe234c4b0867508ba116c381813d12aa01fc38a915f1279039e080840b002202f410580e307fa116422e801f21ce1c8433a84b30b22009408183b9020a04dc2268351070e19e40a68fb50226039c4c4414d80f21c9422d84590aea04b428d81398efe258a082c3b9041612cc2c8802903be05b455c81391f56039e310892d01ce25e2081c0bd0416038c39086750966164420c8103088a3e8c31081f30f55040e01280e3002212cc2c880bd07fa01e425a80170d32024c0968f3a817b007c07187210cea004403c80250202102c39284b50056005c01481e507120864041814d0d3204b40aa835902060f94199829d112a1df4963401f81c6004403c8025096a005c00f84ab020a07940418699025a2c4c05380bc829b038c03c8083002204041c481e5004a1c9422d929b029a04b41ac821282732c544c483cd152104b624f8644820b038c1fe84b30b22004403c8025096a1a64105810503ce41945868a1b05de28fa082c49f0335004607180250c720404186830b085e004408280670f7e112c22180df096a00ac14c91cd07fa12cc2c88079027204b401484b302e6403482585d91fc504e622c84a3016e3cb2096c57522c2213a082c1bd16f1004625a802b06160a6418680e300f2040400b84590712020c08a87210cea110c8e680df094616e40088139066e478c11240e3804a18e40808725002e00a43de806701c60ba40218105025a056c0818ab5027200420adc1010e4a009431c87bd00ce038c1748043020a04b4040856f253504b62208a2f085e0c3450186e90616295458a84b312ca082c1bc82eb1072252c92f8a830e2222542cb855704d22682082c8970259038e3de8067162a0e2c20584b308ba116c01484730466180c0ef859904162d144b289a102da274c29b80e51f6a3e0439e815b0e0d00960808897020a04b421784b50056005c012830d06160a648e680e3044a076c06f904d20460a941f08a2e825b102c1c587bd08a100960828897085e04042058017004a007c0148459136211341a7837f070e17ac1b4903302ae07fa082c101002e00a422c8105041604b403387bd00f2020c25381390022040a096c105002e00a40818105085e12cc00b88cf065e165c0498b5925a23cfa082c897020212cc00b8029020a1efc0338b1516e204b454185ff02e2165c04983d11341)) (q (ReplayFast.packedGroup 6 0x1d4c38184db0d6a027c4ac40178022098403387bb0052005c00f87410c721e4422c802b13722c540128b0d156e2c648f4875307f22bf429780210cd64edc584402b8a4a00aa014c017003e004413080670e8212d400c8695095611644fd89f5135200a43dd91e9140e27bc03c89ed08c6008433581150d6a27dc49986a10a4a431203cc01104c2019c01487bb140e280c00c89f50e02279c03c893312de0dd40e383d9085100a6501801913ea1c0400b89a90022279c00f826100ce1d0439c87910966117422d80810f9219ac8af807f13ee278c4f7871f0bde0c4c3aa83c10836245436c84cb01c5005e00f801104c2019c3a087390966116c00b802901ba039c071c02313d9037607180dd0052005c00f801104c2019c3a084b500321a5455b8abf00f2167c4a0852b2181039e0148017003e004413080670e821ce4259845b01ce008c01240e786e6038c08680dd08ba0044130801f00ce1ce422d80290f92457c040866b0fb21e4402188950ea2039c18980fb078203a42138701110d03a61fb8019002209843c88b3901d22d3207dc3f7002209843c88b67168a03a60e2861881cf0fdc08684b500321a5400882610f222a6454f81c50b3e3a0c30c40e3803e004413080670e82116c22c80dd0a26117439c80290f92457c00c8b2915762cc44f78b21152a0bf41fb837313910376008826100521f240bf801f00ce1d0439c87d90966116c25584590b6e1dfc5a38359112900a600b801f0022098403387410e7218e425a80190d2a1f643c8845b08b21eec040866b022a04ec7358063112a03743a884030052144c2cd85d30ef213cc49189ed004a2adc584883b06e61942014c01104c2019c3dd801f01c6020433581150276018c06e84030c721e445948abb13de2c94014894c81c7004413080670f7612cc255817f09fa16fc00f84b500321a54040813b0cd6045403180dd0b4642b206ec01f0c720044130879115aa2dd45038b6912d20fdc014c2fd046207045184017802e00a401580bd896a006434a801f002209840338741213500ae008826100ce1eec00f8741096a006434a845b08b202f40158512817b137426d8067003e18e400c801104c21e445948b3116422cd4231871d0ea600843b2866b122a2c9435082468053005c26c817f003e004413080670e821ce425a80190d2a1f643c884b308ba116c014845901021f242c8866b22be05cc7408e7f1fc622543bf8513218e2ca455d89ef164a062c0c1818f027d027e3508e6f1865005e27e84d9003e004413080670e821ce425a80190d2a1f642598017005211642cb81e71d0242f484880fd112a148427f8021218e045408c4079803e004413080670e821ce4259845b09e6165403ac1150101019e00f80190cf2186c033807500f2004413087cd090612d400c86951d8e48447ba804f249e22843fd8f35214a02d42e98ffd236642b203ac4b500321a5422c908a80cf004413087cd00f2116403184a30bba1e8200fc4b500321a5400882610966019c010801f0266473c03a85690c7e432a03ac01f002209843ec801908ba11643e687c90e76027c03a86330c5e0d5c3be8894813f0044130801f0966019c0108133239e12d400c8695219501d611087b316c2194c4fb406789060202015c5d32149009658682fd156d006600882610032020433887c5004a117422d871522be0fac22e801104c2006404086710f8a116c012871522be037c0088613020e2a2200cc01908ba185438a8025802204d41f780de8033007c0088261003212cc8e78288803f116400f401988b2006400fc4a101010066008826102660202008c011003e020401285650032019c01587c308ba005c22d802900ea1c4c0a9915f01f61e5c25a845d065e07ea03ac4b3003e16540088081004a15942a5801900ce00ac3e184b50d2a01d42228443025a06fa03ac0df00ea027c55c83e0813f12cc22e845b005205c48af8717038625e203ac0df0966117422d802907be01d40b8816d22be077c38b8a6f12760724806407581be0f3425984ab1572238454a8a9903be16dc4d7859f218d009600f8081002212cc00b8029004a165427a811101f500ae00f80110966116c3878563004716542794019803e004425a84b30056005c2558b4500322de4387838b16e2020403a856317a61d3c3de874d004a2d9c50185bb170216d435a86711506089c43d86a116b2082481840198e5601e400f801109662dc4390809f0a3a15944b2837d0032165401140198e6e00643218a0304762d9a011c0110e5601e404f856512ca152c598801f168a241c8b280bd150613e44d080dd0392008a05ec72b00f2004404f854b166215944b2810b003e1c845a289a106fa0724097409f8022007c5a2872b00f21c8433a87c3004a2a0c1b886ff16e21cac22e845b08b2128408884a30c722594031808523fa15045018905120e21b48b2922913a601fc598839901ba13dc389867916b2439c104839f14a901fe22d84590b66144a012c4b30b2a21da00fc01108b6116410a80790aba045400f802510ee01fc5bc89650a622cc43d885130ba6043a03fc011042a01e42ae802510ee116425084a3010a18e40f5845b00ce1efc2e9851300fe2db45be89ff165a027c490892311a6236c05e86d10e022d543338b630d4208c430f40bd80ce1efc5be875311b1) (ReplayFast.packedGroup 6 0x65c06487d2843b0c7c76d421ba7923f443c342178f221a642209177235a16549e480f50bbe2ad20f5c84b0d5502760c685f325be02720f2d2df0be5078e1518f0c80cf1824033411b89320a4416d4025a5522b6c01240e5896e08c2012c025051245dc43e40259e720094426816701e90096144802514e21a7434c860d01ca1a1c1d8840f262e0d7c55e823881df37746f087931bbd039612580de81af096c894808f01d100960128adb1c5900960128adb0d3a1834302917705121a649aa84bb232a1a1c2ca886704ca128407284310882030406b82f481cb1a74250884d25760fbc10d84d7060d009656d802516060a4402b8adb01821c94391844101ea39d2012c69d0c1a45dc58180250d324d5407984bb232a1a1c2ca84d101ca03bc21e843103c605b48dc83b7021e0fb2077c3ef021e015c06040e5a2ee165434c84bb26aa1a74581884d017646b413c821f05ee4482012c69d0c1a1814581884d0d3212ec8ca811b01ca099c21e8431237203bc06082f503ca126c0f589dd0049039608d884d0d324f2434e860d01ca1d1c07a90a881df3b7c18180ee82371a6434e860d232a1a2425d8605160621348d88441042e046c8d6830f043e0cac91b82e72372120426a85ce81cb1a743028b03109a08741ad863101ca0a6c143421d8d3a1834426878d01ca294c17540e581820104072421788821a741a68749042e0c3c97a91ac842f0d341ae844105920b8a08dc21704d63b7c962821d023618d218cd16b265d09861008260862f1b0490e40cf821a033a189d0eb0b1507f637681fc85e73e0c17942c58f5e0b12188c581239d00a63948028817b12dc05e40538d26014a0fec6e503f90c26903812e85fb1b0c2f242bf8d860afa17ac60305e909c64e3840d0d6d035e0208271042e035c95542f58082494c044837f1645092e1258267077508be2bf822e85e7092c89a822285e302d479740e580ae126c8c3407d84324d5c7ae40258682111485484f505e201f401282f31c062f4429d80e51f690bce36290a285e337a46f642ed806a00e474342eb8f8a0b8e07a8f3885b746e4909836685af004c92d42d382824d8a08bc11700590ae615c8d8b1afa0f346c142d18a660b4470487b51b590b463d787ad0f4e36aa162c7950f5a36ba15ccc4f186a0f1c618429b89364af200bc417002d0a46394912284fb0e546c442798aba12a207ac8e901ea1e7c2b587a71b7109ce137834d080a46341f7426f87da0fac1bf918c84c307fc1304269854216c2130c2a52069097e024831684b71d841d8425980ba4c149bc4257854a00ec0f883f1072a27ca12ad20500be46e413c874526e9091e7998f2d0e5a3ce2122c2a5258509069078faa847f47fc797423b88ee4bca11cc31b032d035e74f80d7005908ce2c6924c832f160c0cb41d58b8e0752118c57f0b0208be959869a845b47fc76a4229867e1c5c2cb42218e264d7c27b421983122342105c91f22f1082604780d1005906462fe81908407082406f41f383e6080c76242098266204c7f6420383e63ad41278eac83ff0a8c153901683f7483c79741f39b66416c128901883db40fc151905683d33dbc76080a91e5d007e00f863683cf10c40f641df865e0fb41f78405076d076e0098f6083531a1c0d441c98bba1662078c0cb02f203c20e3c0c91f2507162bf859083874e746ee40978126078404b41c18c3a039a0dfc0370fa106f68688514837707d40459157017a029407441b7854e037a0c7c4c5031d06a62c380e88337131c83d4139898e04e20c7c5870d1a03a20c5c36506be06b455641458b060d0a09cc5d10afa2a940748d4d027205120bec063012a03120b5c2b1052104ce099928320c105a62be84c701d1056e2ee91770d3243440aad0390b21054e01b8504829b0ac496e884b1d4d05161cb919482731744953874121a21f0c27281391a4104fe1bf8336827b0b3c03f413b81a241dc070413780261aba09ac6cf0fc904ce20e91e4826305e47e04053874e0a72008c01100a504be00885028237004408d412d8022197a08cc011234d0456008889c822700449b94111802243c2087c0112379043600891c08217004481d41078022460a082c0112389040e00889ba8203004410140fd80222a5a07dc0110fad038600880e081e7004448640ef802243b2074c011097900b6008802c81cf0a8c15c40cf802201440fa91591676033a071c2a521b903762c28962817b413c14e409f8ec20ed2042c661072a2072041c8010005020689b815c80ff1c9c99c407982f20c6203ac1a900b1019e1128a43086e19e2015c2b1049a0a8414d40298e262cca012d06309be3e7a011c561029d000e079800301dd00864058a9a803f004411f82450059006618683fe802f00445bf93af0f15004600b801f01020044130801902761f3200cc4b500321a54008826108b20954251401f810a020200bc01104c2019c0408017010604ea00bc01104c2005c3e4801f00ce1d0439c84b500321a543ec845b08b239ac44a877f0a26008428f909a80430044130801f00ce1ce422d80170e8212cc0114017803e004413080670e821ce425a80190d2a116c00b84f30ba6178405e808102d604ec908845921163dd47fe911d2159005e03a801104c2019c3dd8029003e12d400c84ab017a005c4ae81b712ca25a44aa89490cd6)))) (q (q (q (ReplayFast.packedGroup 6 0xa265e7820b270212b48cb426784ce1914143d1ff1e69099e85681851eea42d48528f35016a3b1c1338fdd031a37ec93087f30fea42c440a87e915b63f747ba8ec7009240949d2928109624ccc06f91071f61099e13390a484f32b6c8124267a16a1784560426589824bfa0dbc7cd08161f0a02ac049049a06dc02a425d824e3e2211dc05709a213342b6802c83bb048c0ee4217a03e0c7c7d5420b8bc23c9a0eac52d17ad071e331846c832f1fc4712416782f62e1a0aac4c9020504ce092931b1d7d02766e28bcd0a86380203ec7270e4619da03dc791109a008403d807d026642bc7fc90590d86108c850809d08a6038442690af14e23f6406f904105620e546c492e51ac501f603d80210f220ba4021807d1cca099a09fd20f14e21a6434e8adb04de09cc9ad413380f63cc2085c69922ee055203ed0a100f700843c88279038e01ec03e809d08a6042c070c58323fe2a2c0628f93034a028c09680e082171e4409980df0b8e1e444268167241e042c3b98db50d863f3c2d48f9c8217171c82f8fdf1f662bec494409d8f2243ac1338723021501f603d81c7004201f404e410b8f220d4c1af872508aa03d203ecac113e21e442f4855f21ae21340b3807d04ba03d204ec02104f2071c03d824b0ee61e444268167013a114c0998db50d863c6a04ec7730b8e099203ec9f10d321a742358713232901ee0e3827900421e44426807b01be108404e80b702161dcc056884d02ce483c06f807d0b062b6c54582291f2611dc9798c471a620f6c6c0407d81be21343ff807c8217483c7648fb302f607540568f76813b071c0108279013a04fc2c180b1011a213403d80df1e6e1dcc21082e90086171c3c881671c5a047474684c301e603a408586871db6048c10585e911721a749598111032d082e6d7899717a904fe03d8935109a037c79b877308421e440b38ee70306085c9458c46813b213413c81c7004201ec06f8f370ee610843c8809d0d7e21340b3820b03123b5204ec09d04761e442f4884d00f6037c79b877308423b547998189017e21340b380df255246bc7818edb063e04fc23b936b25e6360209fcca1027e327211dc84d00f63cdc3b98791126a01f603e81af042f059c5f4409d909a01ec06f8f370ee610842e3879102ce36bc11d8ed480f70ba4021879114e21a6434e868700f6483c1338adb01260d941af826f015a004c0da8f93076d01ee34e86990d0a1a1c3c8884d05d2010c2e3824b0ee6085c2f4807b10d60274132ce2d1dce0c4c2d48eda813b27c49b6802910ce4a1c72a407b8f2221342e382e90086092c3b982170bd21a64342868702ce2c0c04e86390d7e09944f8936d10ce378423c807a84cb01f40d78cb2813b1a6425d8b0305d2010c716809d1e65085e34c86850d0e1e440b391770d3a085c2c88e0d0e261e9c1628e0b08761c8c433874a838f09e42e380210f2221342f38265050e071c14490a6850f09e413280df084200843c885e70b8e21347978167214e1dcc6d780ad1ede08ee0c4823b195107560c48953237e0752132c0210f22179c13c85c7109a0a1c132877302ce381c144c6c320ad085e3c882171c0e106498382d10c9a0c3a143c0210f2209e44268f2f016e483c0b38265015a1dcc3c885e70b8e0a1c1448ca9035e48ac81f4289831201f49158f62850f1e442f385c70ee63dbc7608fab03120ad40918ca91ade3b4c5ea427980423fdc3c88e451c86099a135c2c301d1099e89885e904b71a6481c914a848747fc062420b996608ec6da41c788a604cc6d4409d8d3a11ac0884021804202740558f30813b1e4401081c70ee6082c361809d048621340558a711c5a38ac78682b103d63c0c34e92a90d32452c21586050c1a1a1c4338747048e387a121c7910042071c3b9820b0d86037c20f884d048629c40558f0c84870ba4158826b260e36d440582e905160ac44318d748473090c931420b804202cc0558f1a838f213401080ab1e6d0276010802581563cba010c791109a02740108e63215e3dc482c80250d8640840e380df054e3cc405a82391d85071e01087911cc6009479882312141008604e8791109a096c1338773038e1b0c0108adb0462037c20f8279041609aa13cca7105c10086361877300420986156820b841619ba010c791109a098406f841f04d64c1c0108db484d735d49868d6284c31e444268adb016a10ac6ba8ec1203e4e5c12687851a0d071e133825b013a1e440218f67004a406401d9057016a08c475a80df009229c47b3866f206a09840f880e321ee21140bf818d0fa6071c7e7426784b602743c8884d1ce2417c7bb8025204e099405a82311d92037c024824d083e0a9c5d78a712089099642690a684b73b54125825b04ca1b0c3b982b324ce07ae0f592dc84cb1e447818e2b0049096e04e8f1a8497213479b4239849a4b4a0f0c1e11f2508c69078a710d3245dc34e86870b2a025c10dc273076e09ba10bce07261a36a204ec0b9017602720cbc0df1e063b6c18f8f31109a3cdc3b987911e66086c2fe86bf1c2a46446c3409d9e62213479b8ed50f220ba402180251e063cbc10b80df1d1a01240cb93331e5a170c93381f1056a0a9487b809d02fe087e55e8ee6832f1e441748043004a3cbc42682171daa3a340248f0314e23b6c01d884d1e6e037c78681f1054a054c86e8ee7108a) (ReplayFast.packedGroup 6 0x3b9c4f884cf08de0fb2013c03b1e6617f47968491037229c478680e3108a211c447881908ce13644f88ee716364c2a010d2c113a247e200ec01d004242547b78ff70172415c02b8ec10482124c0cb40219e5e0076013801d1dee00841218f5d1fea02dc7558493016e3aac7fa81351ff204bc01a812700562804256817f271a086209ac4bf005604be9078f848057012472282e9008638943f291031ffa026409782b51fd100860108ef6805300e426f80cb22a6119a010cf5d1fe60084121804f1fea02dc755848d241e3e140a78127178204d47124021a52e090a00ec0270056008405a82e3058a02d42418ee315b602e434f819303320acc86f87f30ff2210c42d88c30926395c72c901d0a2a0b4496e909f212e40f436182bf01261a2400e83050c36005406f847d08fe1a6c02984ad0c0200a42cb4199892641520c9cadb017202d434f8e291d7e389c75a8ead0a2a0b441598ecb1d861b0c2e1877303d63ac40498689003a2a2c00a9179053a06dc2068ea905ca4b842c1819303c206648cf42e3816a4a02162ce9509263db2151d11501c500ae013830f0042483c015406d83e20bf4765402b80da3a547b68f551c6e38e4093803101723d9c7ba8adb0a2a3d7c7bc824d0d8601c401587e71ec6223434484df04bb44b4233406d80da012415180b915b6097482a8f9d1c4a1f94881826101310a8e03680b920ba2b6c12e42979efe19847cb425d87f63e340cb901c80db38a475f8e27136e3b0c76380b90a2a3ad476582b300da025c7544021804e26dc79a8e2b1c5a14540108f38832f01240cb90de80db170c0db4027804e425479790a31ede3fdc0368ec1092e02e414b905680db009c1878ff6804f009c77b920f1ff63fd47ae8f8500da3fb48ff82e31d5501b67c280b7029e2b6c7fa8ffb016e3aac093849700923f9401b825100da1f948818099055a0ad47f48093002a45e4254815727762efa013c25d241e3b547968f33004e3c6c02b8e8d092e0a5e1298035052d009e7998f2d004e02ec746849709523cd49d18f39048e0bcc35f8ddc804f3b547998f2d1e0602ec7468049092e00cc7878251223e3ca40138d1884bb0b1405a80b904ba416c7d78f7321323b1486f80490fea1fa493c8e2484bb2b6c05c80b503e6097474a8f6d1eaa3d7c24b803125aa1f9c446937084bb02d493c80b5017207cc198832f0666097414b83fb00623e3212ecf9d20aa0b44093803120b2280412f817f05460ab412e866e866702d40f982831d6a1b042548ce4865f02d40f9828309520cba198d25d15b60cc474a8f6b1ee63c3c7af433183e60cc482d8ec507f6408a198c331012600bc888829720a50cc675a91191d710cbe67286c120b90b1676d8ed51e5a3ccc197833101763a340248497024e00c47128a01004f1f948818099055a0ad47868f3502fe45e407280271e623e4c16243319e36015c74682e384a6125c171432f9e663cb476a8edb1e524eb4027848b1e36434c45087ef1c4a02ec746432b897e15f407443298bfa093c46f8466864745c465b432188ce0c762fd869c861f02ec02b4303863e03c217bc5dd118103ae0e78a0501d50bd62be85d1154a472a0b0c161104d0bc612781f105422b3a175c2eb0256049c7c542eb9f72048c80342e788ae3b7c11242e380620a5a170c01b14f23efc13284a885b70ad48d581f121f90b5e34e8b03264501868d2830903f244ea00ec689003a018414e916722f10b4604584bf0afa03a42ea906e859b2cdc8ac80f3081a45ea164c583151605b40a5840f1606035a12bc741173d04ee2c1813a82bb1fcc40a8843091e057204bc583012e2b020f0c1e120e506b6128825681bb12fc04581a9234a0374096418b835a062a0c7c2a5078903ee04580fb031e1744345886720e509de15e915d0f9d06b62e8906f1385062e04584bf0a1215f40c583a104ee0e0c0748a65082e18d40d683610bed0aa65e283c717690a6e18f8b968217177408542898ee209de2e8929884e344fc1f5425da2f2009c7c9425587de4bbc3e241d983b204ac12e40d787621d7c06b4083810621120eac9910982075424c847883cb10440b941d58c4e1304902825504ee006c166827110a61adc25b92a281cf0d8c91880d905ae3a841d4895a81ab05bc0b683a301aa039a033c74100cd00460fa8b3700820eb4008831b25562a82042c179010900162318004838f213479a41b783ca467202bc057251200844db82f0813b027429781d482930c8c84a4057816a015a08bc47b257e045a073d2ab1d41015e02b8f391e5e15f48cb40e5897e041202bc0b500ae0a6c7158f391c5a145479740579e36039c14d8f39015e3cb47998491109a3cdc7168f311c563b5479785e115823b9c0c680571db6137c0a48f0301ca465a0a4c0390bfa119c44591032415015e2f0884d1e6e1b047968e2d1e6238ac01f91971ed22f2c25684b901ca3a5c2fd8f030be2093c0e38f2900ae120453c82a881cf3ce4073829b1e36015c4268f3102920a2479741499e6e178c06f8f2f26662b040578edb1dce3b54065817913c9039e14d8f39029221342f18f2f0592039c3a09143036e1f0c3c7875b10f90b262f19197088a16043a1936881cf3c6c06f884d23a23cdc7948f330c3a1b040739266858b063477342a39ece06347e7429b84ce4172148c0351255)) (q (ReplayFast.packedGroup 6 0x97c68c87e7055a0abc0c6882f20863f749158ac701be0644812412f9e6a004484d812f21164904902412fa14a040c2448fb1215a04c405c905d006a04bc7ee818d1a32093413c412f82063ec409880112136177c7358e6d26ca04ba098d0ad0022426c735803500c63ff44a993930fe6489c24a8815216224a47ee813103aa4172098c2e902f904be01d90730d1a1a2c4334127a14224a47eb4103850e3b1a015c17b02610046081801100563ecc9078f368057004408182311d923cdc28e922f024e0124110802b0172417c56d90271c4a04bc3f2904522061a240498099002a4322118c103002200ac02b80b71e6d08861188103909a429479a802b016a3b1c28e92810172417412384c50afa2b6c0818220848f3cd41239216844308848124247a15a3cd401580b51d8e00d428e9281024e444c500908b02fe06341708f931fb9088641e9042813f4c5c04f80e88327015c75a408f9a662e742988d36805700440158fff005621347fe403b811e160c074402b8326483c01d802b00223ecc9d48fde8057064c90780110076091c0158193002214747648221245e00d40498a0100264e9a123d1ff032700ec0c9421f8b06023c07482c313e1064e0088f3680772134008803b216504be024812e81a7144c28c80d2825f09343f0820e807700ec080d20f1e6900ee143803b043e3b1c09781010092064c3f09042807700ec82e4231802242ca110c0111d920a44857403ba14a3cd4907812f0a3a02dc0998adb204a00ec76392810126004c8c48a00843f3b1c14890ac832701245b9402b8a3a0bac0928ea48023064c0158011010347fc7604011812a147411880108057018c0158095043e0312015c19315b6091c0c9822104aa04ac031821f012a1474040901f0066124c148802b1402428415a8181207e3f5c344920f1386053c27a814909462ee212ac0950a3a0072123c193012a1474852823195b60202110c19315b6064c05b8220832702540c94221812a14740408ec0843f025428e81b90039078645181e0840f00ec19441fd8886095207dd0d701f50276241809c83d743ac12d41bd8bc206f20f0c2e904cd07662cd807a836f2b6c11841998dde07f203ac4c700e9064e28e801082bb0074008808123fe064c7ea920f203a06e40a781331f52059c049922b002640f40ae8f9282cf037c0cb816683273afc0c091ef0fe6483c40a92cb1f5105760bf815c8103007400891ff0101057616d83930126004c0a5409b80660124126917c8103020490781330136024c9158013005e3e4c0a5817f0726057416d81931d6105760c98eac813704cc0dc814f02ba026a0cbc33f0e2e27c20aec0df0126004c0178f9302fe065c0ae817b257246445c28b83040e2e2a0cbce9d0327124c500409b81be04cc0dc814f1d5a40947c6829109260b240bd9021171203942514081a41e064c0cc80df032e02041528eb10926026a0ccc13f025d065e538812e8103037c09981930372053c0408337067e0d341bf86dd16ca04d2099d31b02663a7209acba117360f045cc40818ffe06e40a7804f0102124c09a41939d5a3f0c0c98f8c82bb04940b340e795b6039a09dc035092a119209ace9d1efe4c6c01a93aa81cf039c0dc824281d7060406580ea81cf04d405b920f01ce06e40a78f731d2a3db47af84a91eaa17f41938221032d039e05b81b9241e053c254819901ce42647d48ebf04a204cc01b92790bfa44449258d19172246dc5df9083212e05fc8a3830d1faa3e6c97a80e5244a0fbc1d840e7a41e06dc01980e715163e4c0bf815d0275039e019804901ce125c88f815d0fce060444693711efd06de25481b9029e3b1474e812509be49e42fe8bb904422efa0ccc0b7203a3ab40158093055a0ad400a9179202d02067548e9d0302049401b831f0196013c07588bd077a020209ac135016e3d7c0ab8d1f032f06e47b98e951eda12a41288497025633848a48bbe826b02dc09a4193892646da09ac1352135057698d8497140104d60dc920f026a024c009802f1f2605fc9408ec703b2280209dcec524f24c6c5004135a41e04be7d893a91fb9039e7628faf1fb649e48db409b9d623f1c09580332755013e092829a805701241558b7280230044797402789b2119a008c01d037202fc00e802725ae0042013c01d00223b547168f03004e3cd40158a711e1a013c1e2408380f63ce2027c2a50626037a015c17f0302087a013cf031c563cb47168edb024a00dc79a84df14e23c3415a81f1004e037c34c869d160645dc25d85fb022200ac2428f29072213f4266850f13e216447988ee70b82169a013c17b063e020c0714011837245cc06180271daa38b40278f3500223b6c5388f0d056a0c4c786809b160604ea04dc0df03723b9c49a8181072a057404d401184da3ccc79684911c5638b40dc869f024a137c9d48ee700223c3415a812f01be2b042e08135048e17a42a389c3116e1a1488191f501cd04d62218bad04e20952097c0391e5a137c0928f330922002c1904011922607d41608010801705ec26f8893112221244018f450006002c14783c30529013e7998f2d09223b5479492c1009e22843fd8f35004202645348f0c804f3cd4781803b1e6617f479684911daa38b401380df14e23c3415a81f1062600ae7968edb09be119c44988911092200c14a828d0726) (ReplayFast.packedGroup 6 0x448f38f2c804f00447968e2b02b63cba010c0fb004200f403590a71cba39840368ff7010202dc7608049004e1fcc3fa881510861fa40199085009a483c7d58123041e09448518079207e07c415a81bf052a032406583931fae08cc0b84079a41e398472e922b01ba049a026c06b0066421401387f710561fd43f487f3108601cc0368ff7010202dc760804901f6429c008909501be038c81f8689241e3eac09182bd02f6083c7eb82511386428c850807b03121c2485481cf0b82095a019c0270fea1fa4035806d1fee020405b8ec100f21ab2013c06b00da3fdc04080b71d8200cc02480fb214e398472d8e5f1cba004484a91ef1f8a446c4a98fd702fe0ab415a90a1241e162481f8fab025a48ac0cc9179024612fc06f81ef210a47dc00690a3019a44bc2fd8963009a12245a5888d004d02060359057010203ec03590a700da3fdc04d807982460902036c0fb00d6429c036903f0172415c02b92dd046e3b02036c0b90d1201ac02b920f1f5601b47eb80cb01f6429c82b8ec107f6120c0089095012a024c00a8299053a04ec244939b0726428c84282e5020214248cf406d80d6415c02b8ec1049a0254907868901f60804915809301be026400a8217054e0c8a035ca7100d6080404a80bf00da037c90789b7012e01e40ae85df0b2a160410d8f2080f303ec008909d04b63ecc8578fdf0bbe01e2036c0bf00d603ec036905f04b6411490782a7009200cc12681f11f660c7c10687dd105901b605f806b012a09840368193206a0124151406d817e483c05a806b054e0304036824d21be4b4c3f986c310864b74823406d80da3ac2060c095040205742ef81c9175a2b0426c80c30fe60302061c07310864b7414b8fc7006e0c0a060d0df04323b0a05fc06b048502ee2298c2e813346448d2406b80d602e4174804300223fd40ad80bf200101ae90782e9008602e405b80fb0022025404c909d02b601ac07d8fb31d9200cc09190b70402037c18f817b084203ac7ef819702ce265c617409981760254100815d05d2010c04c87f3108601ac90780df01c629c47cb40bfa3ce01ea05dc0bb013329c404a820102ba02dc04c80df059204bc15a80bf031d026604a8201013102fe8fc911b1752060409440bb8fe6210c03982010176037c07180b7017e29c416440bf81be29c475882bd1f8d02ee04a809982ba0ba4021806b8126004c05c81eb027e2c0c1b2835f0dce3e4c17a81b480ab09bc34e403d81f6008485290b3007a410c0f882b523fe01543f9884325ba0a5482e83930172483c0498ffd1f62004c007814b00d63f7202ad1ff1d8e03ec859803d2266410a01ed0a5241e3ec407d8011213639ac0108201012a02647ee80932456004c01e814b1f263b1c1d5817f00923f143fa87e900aa3ff4091816720a22b5c0c5922680ab03ec859802101723e8482e81e100a90266852920f1f62004484d8e6b01f642cc73680210196024c0078015007a3b1c0358ffd0bbe02e482e83fb0906489c47c90ad02ca0e4c8e58691053901ae76380cb0022426c0ba91b7064a120c91388f921590086136827b0042181434e402195b63cbc07d8f3700223cb401080531c5a38ac0358f392396174403d406b966e4564206917b243d014e8ac8b37081a07d47168e2b2562051c02982791dce3b6c43381c500d6477c2e085dd1dee3cc407b8f3880432b6c0108f0c80d7177c8e5402181f62b6c79b82b500223cb47158f2f012a056c79c80211dee02fc9548f330d7e01ac7949209050e3cc2010cadb1c563cbc04a80111e5a03040ad8f3901f63cdc15a80bb1d1a012404c87f911864aa4799849500421afc7948ea70d560a2479840c18186015c06041c590ce071443392b321fd0a1e8f88ba884f31bc436f8605118909b61368011203a479c80f4243812a090a136c26d204901e603c80cb01be05941c9859504de3c82136d01f00224074723815b00f640a2076c12301d909ae36585b50237161c3ac80e880bf0d441ae805f023501ae30e806a84bf230c18b423790921fe486f42198566437c905919d1d52015c10c418795b61a2494f91910d3504a612f8fd280d70ad48f991f8809b122401a804900221f9c3f9889900d6013488281870fc604a415b8bb2828f49648ec8237028d077e2aa81de84cf1a142fb8edf1bd6022212fcea924123f620ccc6dd0dd60eb484786dd0331096e02b8ec884ab0234263857d04d6291a098cf6f00ef01dc0984247a16621ac84542119ff242bc037908682930a94781413183aa009479780a9030a07ec0a78ff71d8204ac82b84f50292091c09892a904aa2f22038c68915b6407c153824d00e21f9c3f6882f10b6084417f81ef0575095617d82f905de2edc5c982dd174d091e93c84a9177102f648f80bc842300cc126912d042108c60398843141908863f48801240507567b68191831a02b4796418d830a05f67968adb1e5a415484e901d14e240f40be80a91d7d05f696e884510620a841268033063a3aea098c14f02660524475412f9d6247bc7e34127824e3eaa081c84d213504068508fd702ca3b0207dc84d020221340818fb1025e04c48588f35092a03ea098cfb11e6a004484d899100c6489c07dc1310022426c73691b7214a03ec7ee41319ffa26dc852412f9f62040c8568131025e42c479a8495006a02e482e825324ca))) (q (q (ReplayFast.packedGroup 6 0x3b9c2c18ac10b82151427e84ff1e62069c0cd816f081a020201bc4831db600e426c8f3309421b0410385fd049e130c30d84670902224c0ac8835234a09a478640318016001c06f806d015238b4908884d062604c200fc037001700c406681851c5203347138ec1000e037c018800b13e23aa47468adb241e1a742cb93551c7609bc1398e9d0b02217c7618175076e0a0c0f981831c9e02845ec400b8d3a2c0c0188eb5109a3b24760800701be03347148e270372015474e8e8d15b6024c756826f04e6004c00581751d5200ec560814507523e4c34280231d62028443382a1056204cc5ca400b9d82024c0098adb1d5a3ad44268ec9019a007c75882a10562002c60080a11f25007e7608093002a2b6c4268e29019a0c24096811522f20a0c0f9858f1d8644fc050805a8017213476480cd011a38a47138ec105160bc41db8ec50dda0442003c00700163ab456d8e8c8017001c0368033242201a48ff804100da043405f808d00a20ee40dc884d016e002c241800d0c1209d404481cd044e076c0fb8a430cf6072c943801e801b38b4241884d00da023402880bf23a2130c11d811726f200ec80d82668017002c8ff806d01620ee404e800c801701b41dc809d016e47fc05f84d91db600e40bd884d1e6e38b404a841d00da043402880b107723c3415880bb095e12dc342868710ce05f409282310016209c42b88e308ce032c79987d5255e073c2e085c51e7205fc79883e314fa104c16f84cd047a030a065c6c10d52190418040bb816e47fc05f84d91db600e44268f37012a0104036808d00a20ee40328f3124723b9c01d84c31e5202ec88781ef005a13440618f330d820702061c0410c1209d411381cd0e2e2a1c27b40bb908a223c12e40b7a3fe38b405f884d012a47fc020806d021a014416180cf00ca3c3479b8f3124723b9c10480d1157a050c8794073a2d63952034d1ff1e0500360f18f1a800f001c0068ec1026200de05b806c801b001c01b806d015201b40468051017e003401f84f109d203f49088e2d232a1a62032c08d02d1013e028808d01fa130c8b592bd0656041c312829e801b0ee410080bf0cda01b4058800d077206e476d8f1b1e5a0c7c027841d05a6346a01bcec7006e01540038201077206e4099814f02ce3a7201bc84d1d923aa40bb80311d6a0a9c20e80371d6205ac18f8e9d00ab483c746403780623aa40bb80071d7e033410081151d8600dc75c8ee302bd00de75480cd022a3b0c0c184c301e600dc14181f317b201941404037819a130c07986891c52389c2384031819a02b474640078066001c27680bf1d1a483c003c03304020ee40dc8031019a00dc75a841d000e065c19b833f06fe19b47548351069a1b748ef818516ca06c476180990306233464f4007806200dc75a841d054e3a7418f817b019a00cc1dc81b9000e3aa402a884d1d9205ac75881151a363b0c0a08183077e322202ac1850199001e2c18006806f00dc01880ad019900de746803180da02a4018817b1db500c603680b1001a0ee410080bf0cda0874601400d854e3c6a003d21f040602ea001c06b01c601b4066811b007204bc001817b02ea037c09480e5019221340498a8b13e22b04080800f1f26136495a81eb01d6039c24982d708ce08ac06e400381c6003401b806d019a046c0918039151627c45608f9309b21704011817f03a22e14413882900e61fa40188003000e0814034400d81c600dc100806d019a046c09180390252003440b910110022094452828d057a136407580df23be039407b81af03062f8c8a5815700da03140e882f70b8e030a006c11b019600dc100800d01be058c064839300a903962fd869d0191003649480f721aa03241ca81270726032c03680cd02461a2407280dd053a012c0f7800c806f03b456d806a80130c7c0bd8037054e093409181470006083440180090fd601a20a3c123106620d440187ed117a001c107413f9732486c5cd413ba54e3cba008c01103a901de008807682630044098412f802238e2094c0111eb1049e0088f62823700447aa410180223dda07dc0111eb903de0088f7081db00447af40eb80223db2071c0111edd03760088f6a819b004474a40c980223dd2061c0111ef103060088f66817f01b403c80b7909a484202bc06d0162015c77b40b580da29c4908407980da47fc908807924cd027e100929f04524644790409da2b202941664095a3fe01b40588f1a80f347fc03680b11e3608fc8ff806d1c5638b4908809d1e0601e404a91cf062212dc117409580f247fc11f806d24223ce48ef807a80f308fc4f8806d23fe08fc05880571dee3cdc908809d1e06063405a8f33016e3ce403d84c700f21b04145808d1dce02540ef80df08a6027c13e40959dce01b4058818d00ae3bdc76d8095051a04944008829255d02de14592a71e6227c477392390306037c78c81df1db502d68ff809d1e0601b49549210813b08fc8ff8f3723fe0a840f892dd108a20c48868f3300da48447168e2b0b49026e79c86c30299025e77b80959dce05d476d4081898e02342be80e920ea16fc2e986b102361e2203ccf1b08463ce2026c011009901b6008822c80d7004476a404d909a3dd2024c467090a3ca2018c03101d900f604e81c31b8900ce00881e8804f09ac0744021863e346a008c0211e6a009c79c807b1e5e) (ReplayFast.packedGroup 6 0x3ccc1769330803b1f3434082630891006600a800d001202cc28481310032011c8a887130e2e0614263857d0342067c7d280b3001204148d082228033176c0cf84c7001a142400480b302622b2c3bf857d03423e942888015099a4ba404692d900321bd42788185020a2b0416f80db0b9d006696c800d0a1200240598131033e00542ed92e90dbe454412a8184802b02ac09d400d833e176c83a802480130094059808d02260612003d20f00032b6c0048005109a003c0038015001a3f047f28fe9005600e43e7831f054a054c4228801106203c400084d900f23aaa00ac0071f0a00360558032800f003c0028009001a00bc0039019206a3f3c13b8f9c801b022c019800f000a00240dc83b9001a00740038063002a0ba420e81ff0032007c4538b7b172e2e8401683c703e604fc3768212803f003c00481ff000e10740458033000a06e41dc800d003a018c00a82e900c606e44268b9b029e436c65d81f3049a04e4010401d800e018c09981231f2e3dfc00f8f8c8033003c1dc91910d390026002800f077200cc05480ad03f2007404c800900460064344800f077200cc04584c7017a03a200cc41d000e0064010cf8d1f8607748104019883a001c0dc83b9049a0a9c0108f7f1f5a060c00c8cbb191636c45bb827e803300640a083bf18fd00860dc83b9063e008400c8cb68047001c80c8fcf20ae3e7408a82bd20b221543fe401d8d12003c1dc81bb0065002601980ab001e0ee401980ad000a3fb47e08f851fca05e40c34005806602ac0118ff7241e003c003802f0046415c20e8fab024600740118fab001e001c0179057083a2b6c0258037203e085c0a38009054e001200ec02f0046415c42690a7006602ac01a800f207e07b400e82b1008a00f4020404b805e008c01980ab001e3fdc7d59057024601c2020c2ff10ae216442187e91d260a3a01ec249109a429c0989057207e094c851860900ce089485481ef05f9007600e8037a03e093482b401d806a3fdc7d5901f207e085c00e402f815a00ca011c033015a003c1dc80330156038200ace411c8e38f47138e4304ee3922007c00f0d0e1a62009c4c70351003e019808b0082037c907809315b6004c0078015005e008c0828e3b05260142017c4ad095e44bc052803704de09cc09040238082037c049802f001e004c01980ab015202b456d90eb241e2134025803b13e22b042c1814b1f261a1401183a3227e028495a869d0e261854029821500aa115490f801123ae3a6401e9321094500f601e919f1dc6023c02d82ef1aca35a42988ba480b73fb475a905921c2414a02ac353087e11ac4b1405395b6483c01980ab07de08d48c687c506a607ac2f4405180a20fb41f5871706fe0cf2028d301076e103c053404b81be29c410d869c80831a6402086830d1200cc0548ec10156483c8538adb1fee3eac842903f203e01bc025848920ae414442092dc80831a0c01990a702621a2434e80ad006639748b58051250e141c4b1804080a31264020d03f20ae428c1788adb203d00de07480a302d900ce001884d020100c695f847d05b23382014c11f0d5900760a380288007007405c920f000500760718031037200742ef8ac1019200c49078129036e046c0608adb01da037c0bc809e806301b40624003800603ea016cb8f00322e6a014c2a525d5007e426800b0f9e09dc0d688471c7a3ebc40c8139261e3eb2006c0df00163eac7eb903f15b609dc80f400b801601b4054801f0052002c0368051016202fc00380df006200342639209034e16240cd8033258e00dc01691a100820dac0298ac11e5d014e2c4855d0bae04dc0f240418b12069c26386ed099a3adc8e485be805b16240d384c700a20e8c0d5817309a200b201bc5610a9e3ada019c06d0b12069c1a29210801b3cc400f8f37001a3c0c005806d01623c6c0188029000e037c9088f2f0b06051490f809b1e1900c6006801f0052002c03680b1017e00cc27680311e6e3c6c7818ee71db63cc405a89291e1a206c42492dc806300cc005806d0052484405f808d098e1744032857d03521a145528e2b10cd00b6904836a801b002c03680b11e3638b400f8f370082043401480bf09b2023400380df0372484479780532652139427588c504f23c3476d85fb0c120c1c0838039001a130c2338f2904be224a014c00b00da02a4005806d0162007c0c681310062001c06f81b91db63c6c79b9211005200b4794848500aa239442288bf006e3b9c9398f31022a3c3418b92dd1e664aa478140379c5601b40588f1b1c5a01442c181451e1a0c5c96e8f331e0609d4304804101123f347a680d4805b00a4005806d242238b4058801f031a04c40188051017e130c95e928700c245442668f0d0e2e00b42c18ac10d1e029c11c816e805b002c03684c324223cdc0588f1b1db602340288ee7051a201442492dd1e0601040d981168053002c03681b9242202c400f818d00623b6c0928e2b1c5a04c40468051017e001c06f8483006e3c0c02d84c3005a3b9c04b831d005100b624e82790082160c560803b0d0e00b424084cd02b21a3c06a402d88ae0b9c18d802c80b7002c0369211006e3c0c95484a0806f120c005806d2422007c79b80b11e3600c476d818d0262014405f8037093a3ca402a884525ba02d47864055801601b409280bf09b20144400889b051a)) (q (ReplayFast.packedGroup 6 0xac77b830f002a005c93c84a91e660014426802504020a842fe801f00623c32015c02b241e015c90784a91e6a0096907884d0042002401280471e0500be7fd902300120014023884d004900ae100802b003e49e42548cbc8057483c02b40078032001c0024029800e3cba00ec01d0056002c0318023a41e008200ec02d00464ccc00e4023802200a4023830f001a0024234851d091a034c25180331e6a213401785e109d213c428e8023232e164c2c080df1a960ed415c832d11ee00ec5de4033979e00da014c30f001a00b40089333003a00f47f88899114222343f78033006a136401480fe806b11a4002884d061e003401a80491c563c0c01785fd037a3cca019c00508d200b4999801d00220c3c2518009062a00e43ed80f9006617840de92ef177900f60048f3080770c5497781bd0e9500e60169333179e007401bc01100670014426802f861e00340048f311e6e021c79c402d80223cba015d20f1ded000e0398002804f013c0014025853e000a009c01321c9001600180050309008e0ca800280430014063401f800a0a0a00dc19d000500660028f1a802f130c001401580ba000a002c003015a0012008c0ab0005001679a80030166001c0088f39000a2eb47974005800e3cbc00282e9000e004479c8e2d0086042a002c003000e3bdc0028ee71e62060c42680151c5a02c4098819114e23c3478c8edb0626037c1228f03008e4aa46e3401180f6000c0098791109a001c00a84c300221424797857d0ba2009a008c003002205fc42680071dee00147738e2d016200340988191022a04ac2e48f0d1e323b6c189893501be0e54210816103a5004600180130f2221341748007002a130c71680431f4a0b2c185807b002204c404081a90a1e1e2434e81111f0603d2008c3a11e5d001600280231e7200e400b884d002a00440018023002e001479c81a700f5005e0118f34802301ec0018fa50986004405882591ea61a7200ac11d0005004600180b30006005c008801900360054108802303b23cd200dc0170022006400d82e9008600840098003027201ea00cc003000a00ac85b40118026000c056801905d2010c8f6862b0986004400b805f0932006c45c8025003e044479a4019800a005401180831e69005e0018005059e005c02e897b0c4e3e941328f910d6d005e001802d002e0064264801b00761a345608003059e01fc00d800505d2010c2f485530e7a477401b402d800602b4020401780060064167807f0992006c2c1800505d2010c00b803b02aa1a3428086b70c5200b420283b1087600ba016c003059e001400c80170036132401d868d0a021adc314868b0b060ba4021807f00662134058802d034a3a64992843b0712037c01e85e910ce012c91380448097000c31482cf00fe0ba4021855124ae477438c8036808b03bc0228de70f36378a022c7950f4e379201ec0032386132401d868b0d1a02b417480430162003483988671dee04cc2518ee505522eaa00bc00300260b3c264801b0b06001407a89c7002e00b68da800280330064001401b800600f40d38589005a0b3c7a8801b02d901060028f38805b000c01e8015125e00b201ec0050046020c8524025804a000a015c86b2119004600182e900860d341658318800b00140118f2e800b000c00280ad1e69001601e8039000a005401580110626110c13883ef03fa0a149548234802300e40038ef70006004c0588039000a00ac174804301be0114261821f029e160c074868700ba00f4008800d0256001c53884931582170476d8f0d09be05ec110882903a2075c0bf84191f4a0104165869d02920f5c1e783bd01ae0c6c0878d7e808b000c002803d002202c40068007007200d400a821121c23ca2020c00309863e9409a82cb01ad00f600180ad038d00e60598002800b008c002403780061bd457f86231d45001679a800505d2010c0ad403380060d441ae81a300b100160028f2e805f000c74c8058805b15640014005800a4292015c00300e621ac09e8e72804b01cc4358e72804702b40014021848e000a00fc07d23a900760818010802b000c00a8077003302b408c8f34802b000c05681a700323e9400a401980060b1c00c82cf016201942fb80ad098e096400a4019800616240d380ad02da036479a80030026131c2c481a7155a05440d489630d3900560018f29271e092c79a4013811a000e0268101000601aa006ce8d000e3b1a004c00900d6002401980c88013009400a8771001a002405780ab15263cdc7468f3909fa004c79480b309123c6c0c292430d86045444f8f0d118648f2009c015001a0024046805d016606ac0c280130f1100560488024801b00340558e2a801b002400689b70261003600c819f0bb64ba4263800d0a1200542a6850b0a2e02cc004801f0892007200fc34f06b60b5402c85f9234219fa00ec00d0a12005458f85db0a7100660578015001a14242cd81b90f22176c28e8b1f0a16145c2a68019016607cc14191d319ce2e4466f837d0b9a2324480810919d100660068015003200742a680250bb615f443e87cc803b13344db84f2803300540068019033e176c9748009098e1b8c0599315003a04c498f810506a20d741b092c700e9007605980ab1e3600540068019033e176c97486e30156353427780af0e261c3c285854b003a3b040048f371e52) (q (ReplayFast.packedGroup 3 0x1c2cd8003000201ec00685e11e71003600180011ded001e06f8003000221340038f37001a2b04773808524cd004e00d81e6801b3b6c001c01d0006483c7944003a41e00340108019000a004c0014019801a004427680bf004500460148004801b00b40088f352666002403d801880072134098800d003a000c05f803f093a13c427482c3004d00660088e2b00222134098800d003a000c28a8f38801b07ec006920f00310036907800d0372005e005801580c60082006c017002a092400f933314423fec129800c803f483c02b8017002a0034129824d095200ba00bd20f003a3ca200ad20f002a4ccc77b4015a41e) (ReplayFast.packedGroup 2 0x11000a000400380010012000c1dc800f0105000e42680010006002c004820b179e465c68e85e1037a1e0c2c087c900261e3a005c001000f0ee40078ef7001600041dc800f0029000e00084450772003c77b8001088a0ee400780168003001c0dc80030002005a003c0070006000401e800c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32144 : (runProg 6 (evenMask 217) (s32144,get4 s32144 0) p32144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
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
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h86 h98 h104 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R (R Z7467 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z883,(R Z4306 u126 126),Z883,Z883⟩,⟨(R u27 Z1571 27),(R (R Z5088 u78 78) u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2568,(R Z5832 u120 120),Z2568,Z2568⟩⟩,⟨⟨(R u72 Z184 72),Z3615,(R Z7721 u46 46),(R u72 Z184 72)⟩,⟨Z1037,(R Z4462 u126 126),Z1037,Z1037⟩,⟨Z1817,Z5198,Z1817,Z1817⟩,⟨(R Z2699 u120 120),(R (R Z6662 u46 46) u54 54),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z509,Z3860,Z509,Z509⟩,⟨Z1223,Z4596,Z1223,Z1223⟩,⟨Z2193,Z5409,Z2193,Z2193⟩,⟨(R u57 Z2951 57),(R Z6944 u6 6),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z726,(R Z4148 u78 78),Z726,Z726⟩,⟨(R u91 Z1422 91),(R Z4732 u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),Z5607,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3245,(R Z7182 u46 46),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R (R Z7541 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z930 u86 86),(R Z4346 u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1622,(R Z5107 u78 78),Z1622,Z1622⟩,⟨Z2619,(R (R Z5871 u120 120) u126 126),Z2619,Z2619⟩⟩,⟨⟨(R u72 Z334 72),Z3651,(R (R (R Z7803 u40 40) u46 46) u104 104),(R u72 Z334 72)⟩,⟨Z1096,(R Z4498 u120 120),Z1096,Z1096⟩,⟨(R (R Z1865 u98 98) u104 104),Z5267,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2811,Z6759,Z2811,Z2811⟩⟩,⟨⟨Z574,Z3882,Z574,Z574⟩,⟨Z1328,Z4628,Z1328,Z1328⟩,⟨Z2225,(R Z5444 u86 86),Z2225,Z2225⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6984 u6 6) u40 40) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z760,(R (R Z4184 u78 78) u126 126),Z760,Z760⟩,⟨Z1475,(R (R Z4964 u86 86) u126 126),Z1475,Z1475⟩,⟨Z2392,(R (R Z5703 u120 120) u126 126),Z2392,Z2392⟩,⟨Z3272,(R (R Z7240 u40 40) u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R (R Z7607 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R u91 Z979 91),Z4390,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1646,(R Z5135 u78 78),Z1646,Z1646⟩,⟨Z2651,(R (R Z6262 u40 40) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3754,(R Z7824 u54 54),(R (R u72 Z402 72) u104 104)⟩,⟨Z1176,Z4530,Z1176,Z1176⟩,⟨(R u101 Z1996 101),(R Z5321 u86 86),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2866,(R (R (R Z6857 u40 40) u46 46) u104 104),Z2866,Z2866⟩⟩,⟨⟨Z604,Z4080,Z604,Z604⟩,⟨(R u27 Z1363 27),Z4664,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2242,(R Z5478 u86 86),Z2242,Z2242⟩,⟨Z3095,(R (R (R Z7024 u6 6) u46 46) u54 54),Z3095,Z3095⟩⟩,⟨⟨Z783,Z4228,Z783,Z783⟩,⟨Z1504,(R Z5017 u120 120),Z1504,Z1504⟩,⟨Z2435,Z5760,Z2435,Z2435⟩,⟨Z3309,(R (R Z7299 u40 40) u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R (R Z7666 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1018,Z4430,Z1018,Z1018⟩,⟨(R u38 (R u34 Z1724 34) 38),(R (R Z5174 u78 78) u120 120),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2667,(R (R (R Z6608 u40 40) u46 46) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z465,Z3818,Z465,Z465⟩,⟨Z1197,Z4564,Z1197,Z1197⟩,⟨(R u34 Z2137 34),Z5376,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2933 121),(R Z6913 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4112,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1390 91),(R Z4696 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2262,(R Z5530 u126 126),Z2262,Z2262⟩,⟨(R u121 Z3150 121),(R Z7092 u54 54),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4264,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1520,(R Z5066 u78 78),Z1520,Z1520⟩,⟨Z2477,(R Z5785 u120 120),Z2477,Z2477⟩,⟨Z3339,(R Z7384 u46 46),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R Z7474 u46 46),(R u1 Z10 1)⟩,⟨Z898,(R Z4314 u86 86),Z898,Z898⟩,⟨(R u91 Z1585 91),(R (R Z5093 u78 78) u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2580,(R Z5850 u126 126),Z2580,Z2580⟩⟩,⟨⟨Z191,Z3620,(R (R Z7772 u40 40) u104 104),Z191⟩,⟨Z1041,Z4472,Z1041,Z1041⟩,⟨(R u34 Z1822 34),(R Z5209 u86 86),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u101 Z2736 101),(R Z6715 u6 6),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3864,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1233 72),Z4604,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2201,(R Z5415 u126 126),Z2201,Z2201⟩,⟨(R u57 Z2955 57),(R Z6960 u6 6),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z733,(R Z4156 u78 78),Z733,Z733⟩,⟨(R u91 Z1426 91),(R Z4911 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),(R Z5659 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3259,(R Z7199 u54 54),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,(R (R Z7545 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z934 u86 86),(R Z4358 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1629,(R (R Z5113 u78 78) u126 126),Z1629,Z1629⟩,⟨Z2627,(R (R Z6000 u40 40) u104 104),Z2627,Z2627⟩⟩,⟨⟨(R u72 Z380 72),Z3715,(R (R (R Z7807 u40 40) u46 46) u104 104),(R u72 Z380 72)⟩,⟨(R Z1117 u54 54),(R Z4506 u126 126),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5297,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z6771 u40 40) u104 104),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z582,Z3886,Z582,Z582⟩,⟨Z1332,(R Z4636 u120 120),Z1332,Z1332⟩,⟨Z2229,(R Z5451 u86 86),Z2229,Z2229⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7001 u6 6) u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z768,Z4192,Z768,Z768⟩,⟨Z1483,Z4980,Z1483,Z1483⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z5734 u120 120),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3276,(R (R Z7265 u40 40) u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3524,(R Z7615 u54 54),(R u1 Z89 1)⟩,⟨Z989,Z4400,Z989,Z989⟩,⟨Z1651,(R Z5151 u78 78),Z1651,Z1651⟩,⟨Z2655,(R (R Z6418 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨Z406,Z3760,(R Z7835 u46 46),Z406⟩,⟨Z1181,(R Z4540 u120 120),Z1181,Z1181⟩,⟨(R u101 Z2000 101),(R Z5326 u86 86),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2881 u54 54),(R (R Z6861 u40 40) u104 104),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,⟨(R u27 Z1377 27),Z4672,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2250,(R (R Z5486 u86 86) u126 126),Z2250,Z2250⟩,⟨Z3100,(R Z7030 u6 6),Z3100,Z3100⟩⟩,⟨⟨Z790,(R Z4238 u120 120),Z790,Z790⟩,⟨Z1508,(R Z5025 u120 120),Z1508,Z1508⟩,⟨Z2454,Z5767,Z2454,Z2454⟩,⟨(R (R Z3314 u120 120) u126 126),Z7325,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3572,(R (R Z7675 u46 46) u54 54),(R Z162 u8 8)⟩,⟨Z1025,Z4438,Z1025,Z1025⟩,⟨Z1765,(R Z5180 u78 78),Z1765,Z1765⟩,⟨Z2677,(R (R Z6616 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,⟨Z1201,Z4572,Z1201,Z1201⟩,⟨Z2150,(R Z5380 u126 126),Z2150,Z2150⟩,⟨(R u121 Z2937 121),(R Z6925 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨Z2266,Z5548,Z2266,Z2266⟩,⟨(R Z3181 u46 46),(R (R Z7120 u40 40) u104 104),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z822,Z4276,Z822,Z822⟩,⟨(R (R Z1549 u78 78) u126 126),(R Z5072 u78 78),(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,⟨(R Z2486 u104 104),(R Z5798 u120 120),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3353,(R (R Z7415 u40 40) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,(R Z7483 u54 54),(R u65 Z20 65)⟩,⟨Z906,(R Z4322 u86 86),Z906,Z906⟩,⟨(R u91 Z1592 91),(R (R Z5097 u78 78) u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2589,Z5854,Z2589,Z2589⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3637,(R (R Z7784 u46 46) u54 54),(R u101 (R u65 Z239 65) 101)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4480,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u34 Z1832 34),(R Z5215 u86 86),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u101 Z2745 101),(R Z6727 u6 6),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3874,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4612,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,(R Z5422 u86 86),Z2214,Z2214⟩,⟨(R u121 Z2976 121),(R (R Z6965 u6 6) u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z747,(R Z4166 u78 78),Z747,Z747⟩,⟨(R u91 Z1430 91),Z4942,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2376 u102 102) u126 126),Z5677,(R (R Z2376 u102 102) u126 126),(R (R Z2376 u102 102) u126 126)⟩,⟨Z3264,(R Z7209 u46 46),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z7559,(R u1 Z37 1)⟩,⟨(R u27 Z945 27),(R Z4366 u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1635,(R Z5117 u78 78),Z1635,Z1635⟩,⟨Z2642,(R (R Z6080 u6 6) u46 46),Z2642,Z2642⟩⟩,⟨⟨(R u72 Z385 72),Z3721,(R (R (R Z7812 u40 40) u54 54) u104 104),(R u72 Z385 72)⟩,⟨Z1152,Z4514,Z1152,Z1152⟩,⟨(R u101 Z1897 101),(R (R Z5308 u120 120) u126 126),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2847,(R (R Z6810 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z589,Z4056,Z589,Z589⟩,⟨Z1351,(R Z4644 u126 126),Z1351,Z1351⟩,⟨Z2233,(R Z5463 u86 86),Z2233,Z2233⟩,⟨Z3074,(R (R (R Z7011 u6 6) u40 40) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z773,Z4210,Z773,Z773⟩,⟨Z1495,Z4988,Z1495,Z1495⟩,⟨Z2421,(R Z5747 u120 120),Z2421,Z2421⟩,⟨Z3280,(R (R (R Z7269 u40 40) u54 54) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R (R Z7635 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1005,Z4412,Z1005,Z1005⟩,⟨Z1655,(R Z5156 u78 78),Z1655,Z1655⟩,⟨Z2659,(R (R Z6504 u40 40) u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z437 65),Z3775,(R Z7852 u54 54),(R u65 Z437 65)⟩,⟨Z1186,(R Z4548 u126 126),Z1186,Z1186⟩,⟨(R u121 Z2100 121),Z5353,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),(R Z6881 u54 54),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z614,Z4096,Z614,Z614⟩,⟨(R u91 Z1381 91),(R Z4680 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2254,(R (R Z5501 u86 86) u126 126),Z2254,Z2254⟩,⟨Z3105,Z7037,Z3105,Z3105⟩⟩,⟨⟨(R Z799 u8 8),(R Z4246 u126 126),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,(R Z5038 u120 120),Z1512,Z1512⟩,⟨Z2462,(R Z5775 u120 120),Z2462,Z2462⟩,⟨Z3319,(R (R Z7345 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3589,(R (R Z7705 u40 40) u104 104),(R Z166 u8 8)⟩,⟨Z1029,Z4446,Z1029,Z1029⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5185 u78 78) u126 126),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2687,(R (R Z6622 u40 40) u104 104),Z2687,Z2687⟩⟩,⟨⟨Z484,Z3829,Z484,Z484⟩,⟨Z1206,Z4580,Z1206,Z1206⟩,⟨Z2162,Z5387,Z2162,Z2162⟩,⟨(R u121 Z2942 121),(R (R Z6929 u6 6) u54 54),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4130 u78 78) u86 86),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u27 Z1398 27),(R (R Z4716 u120 120) u126 126),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2270,(R Z5577 u120 120),Z2270,Z2270⟩,⟨Z3211,(R (R Z7147 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z836 1),Z4286,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1553,(R Z5078 u78 78),Z1553,Z1553⟩,⟨(R u121 Z2516 121),(R (R Z5812 u120 120) u126 126),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3382,(R (R Z7436 u40 40) u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,(R (R Z7504 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z918,(R Z4334 u86 86),Z918,Z918⟩,⟨Z1606,(R (R Z5101 u78 78) u86 86),Z1606,Z1606⟩,⟨(R Z2593 u98 98),(R (R Z5864 u120 120) u126 126),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3644,(R (R Z7799 u40 40) u104 104),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1091 u86 86),Z4488,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1852,(R Z5231 u120 120),Z1852,Z1852⟩,⟨(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),Z6750,(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u91 Z557 91),Z3878,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4620,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2221,(R Z5431 u86 86),Z2221,Z2221⟩,⟨(R Z2998 u126 126),(R Z6971 u6 6),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z754,(R (R Z4176 u78 78) u120 120),Z754,Z754⟩,⟨Z1467,(R Z4954 u86 86),Z1467,Z1467⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R Z5698 u120 120),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,⟨Z3268,(R Z7221 u46 46),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3509,(R (R Z7580 u40 40) u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z970 91),Z4380,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1642,(R Z5131 u78 78),Z1642,Z1642⟩,⟨Z2647,(R (R Z6140 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u72 Z393 72),Z3727,(R Z7818 u46 46),(R u72 Z393 72)⟩,⟨Z1169,Z4522,Z1169,Z1169⟩,⟨(R u101 Z1902 101),(R Z5315 u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2855 u120 120),(R (R Z6848 u40 40) u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z595,Z4070,Z595,Z595⟩,⟨Z1355,Z4652,Z1355,Z1355⟩,⟨Z2237,(R (R Z5471 u86 86) u126 126),Z2237,Z2237⟩,⟨Z3089,(R (R (R Z7015 u6 6) u40 40) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z777,Z4220,Z777,Z777⟩,⟨Z1500,Z5012,Z1500,Z1500⟩,⟨Z2431,Z5751,Z2431,Z2431⟩,⟨Z3284,Z7276,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R (R Z7662 u40 40) u104 104),(R u65 Z125 65)⟩,⟨Z1013,Z4420,Z1013,Z1013⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5165 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2663,(R (R Z6604 u40 40) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z450 65),Z3786,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1193,Z4556,Z1193,Z1193⟩,⟨Z2117,Z5360,Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R Z6906 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,⟨(R u91 Z1385 91),(R Z4688 u126 126),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2258,(R (R Z5506 u86 86) u126 126),Z2258,Z2258⟩,⟨(R u121 Z3142 121),(R (R Z7060 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u72 Z808 72),(R Z4254 u86 86),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1516,(R Z5057 u78 78),Z1516,Z1516⟩,⟨Z2468,Z5780,Z2468,Z2468⟩,⟨Z3331,(R (R Z7372 u40 40) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z176,Z3596,(R (R (R Z7709 u40 40) u54 54) u104 104),Z176⟩,⟨Z1033,(R Z4454 u120 120),Z1033,Z1033⟩,⟨Z1812,(R (R Z5190 u78 78) u126 126),Z1812,Z1812⟩,⟨(R Z2695 u120 120),Z6640,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z501,Z3837,Z501,Z501⟩,⟨Z1214,Z4588,Z1214,Z1214⟩,⟨(R Z2168 u98 98),Z5403,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2947 57),(R (R Z6940 u6 6) u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,(R Z4140 u78 78),Z677,Z677⟩,⟨(R u27 Z1402 27),(R Z4724 u126 126),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2274,(R Z5586 u126 126),Z2274,Z2274⟩,⟨Z3234,(R (R Z7151 u40 40) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z868 65),(R Z4298 u120 120),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1560 27),(R (R Z5084 u78 78) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),(R Z5816 u126 126),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3388,(R (R Z7463 u40 40) u104 104),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7469,(R u1 Z5 1)⟩,⟨Z885,(R Z4308 u126 126),Z885,Z885⟩,⟨(R u27 Z1572 27),(R (R Z5089 u78 78) u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2571,(R Z5847 u120 120),Z2571,Z2571⟩⟩,⟨⟨(R u72 Z185 72),Z3616,(R (R Z7769 u40 40) u104 104),(R u72 Z185 72)⟩,⟨Z1038,(R Z4464 u126 126),Z1038,Z1038⟩,⟨Z1818,(R Z5204 u120 120),Z1818,Z1818⟩,⟨(R u101 Z2729 101),(R Z6677 u54 54),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z510 u78 78),Z3861,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1224 u8 8),Z4598,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2194,(R Z5412 u120 120),Z2194,Z2194⟩,⟨(R u57 Z2952 57),(R (R (R Z6951 u6 6) u40 40) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z728,(R Z4150 u78 78),Z728,Z728⟩,⟨(R u91 Z1423 91),(R Z4905 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),(R Z5615 u126 126),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3246,Z7184,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R (R Z7542 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z931 u86 86),(R Z4348 u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1626,(R Z5110 u78 78),Z1626,Z1626⟩,⟨Z2621,(R Z5872 u126 126),Z2621,Z2621⟩⟩,⟨⟨(R u72 Z335 72),Z3708,(R (R (R Z7804 u40 40) u46 46) u104 104),(R u72 Z335 72)⟩,⟨Z1097,(R Z4500 u120 120),Z1097,Z1097⟩,⟨(R (R Z1866 u98 98) u104 104),Z5276,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2813,Z6760,Z2813,Z2813⟩⟩,⟨⟨Z576,Z3883,Z576,Z576⟩,⟨Z1329,Z4630,Z1329,Z1329⟩,⟨Z2226,(R Z5445 u86 86),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6986 u6 6) u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z761,(R Z4186 u78 78),Z761,Z761⟩,⟨Z1476,Z4966,Z1476,Z1476⟩,⟨Z2401,(R Z5705 u126 126),Z2401,Z2401⟩,⟨Z3273,(R Z7242 u46 46),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R (R (R Z7609 u40 40) u54 54) u104 104),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z4392,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,(R (R Z5136 u78 78) u126 126),Z1647,Z1647⟩,⟨Z2652,(R (R Z6318 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3756,(R Z7827 u54 54),(R (R u72 Z403 72) u104 104)⟩,⟨Z1177,Z4532,Z1177,Z1177⟩,⟨(R u101 Z1997 101),(R Z5322 u86 86),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2868,(R (R Z6858 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z605,Z4082,Z605,Z605⟩,⟨(R u27 Z1365 27),(R Z4666 u126 126),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2243,(R (R Z5479 u86 86) u126 126),Z2243,Z2243⟩,⟨Z3096,(R (R Z7025 u6 6) u46 46),Z3096,Z3096⟩⟩,⟨⟨Z784,Z4230,Z784,Z784⟩,⟨Z1505,Z5018,Z1505,Z1505⟩,⟨Z2441,Z5761,Z2441,Z2441⟩,⟨(R (R Z3311 u120 120) u126 126),(R (R Z7312 u40 40) u104 104),(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3568,(R Z7667 u46 46),Z141⟩,⟨Z1019,Z4432,Z1019,Z1019⟩,⟨(R u34 Z1726 34),(R Z5175 u78 78),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2670,(R (R Z6610 u40 40) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,⟨Z1198,Z4566,Z1198,Z1198⟩,⟨(R Z2140 u46 46),Z5377,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u121 Z2934 121),(R Z6918 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4114 u126 126),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1391 91),Z4700,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2263,(R Z5538 u120 120),Z2263,Z2263⟩,⟨(R Z3155 u126 126),(R (R Z7099 u40 40) u104 104),(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨Z813,Z4268,Z813,Z813⟩,⟨Z1521,(R Z5067 u78 78),Z1521,Z1521⟩,⟨Z2480,(R Z5786 u126 126),Z2480,Z2480⟩,⟨Z3341,(R (R Z7385 u46 46) u54 54),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3434,(R Z7475 u46 46),(R u1 Z15 1)⟩,⟨Z901,(R Z4316 u86 86),Z901,Z901⟩,⟨(R u91 Z1586 91),(R (R Z5094 u78 78) u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2582,Z5851,Z2582,Z2582⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3632,(R (R (R Z7773 u40 40) u54 54) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1042,Z4474,Z1042,Z1042⟩,⟨Z1826,(R Z5211 u86 86),Z1826,Z1826⟩,⟨(R u101 Z2738 101),(R Z6717 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3866,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1235 72),(R Z4606 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2203,Z5416,Z2203,Z2203⟩,⟨(R u57 Z2956 57),(R Z6962 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z737,(R Z4160 u78 78),Z737,Z737⟩,⟨(R u91 Z1427 91),(R Z4915 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),(R Z5670 u126 126),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3260,Z7200,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R Z7549 u54 54),(R u65 Z33 65)⟩,⟨(R Z935 u86 86),(R Z4360 u86 86),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1630,(R Z5114 u78 78),Z1630,Z1630⟩,⟨Z2630,(R (R (R Z6070 u6 6) u40 40) u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u72 Z381 72),Z3716,(R (R Z7808 u40 40) u104 104),(R u72 Z381 72)⟩,⟨(R (R Z1121 u6 6) u54 54),(R Z4508 u126 126),(R (R Z1121 u6 6) u54 54),(R (R Z1121 u6 6) u54 54)⟩,⟨(R u101 Z1894 101),(R Z5303 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z6785 u40 40) u104 104),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z583,(R Z4050 u78 78),Z583,Z583⟩,⟨Z1344,Z4638,Z1344,Z1344⟩,⟨Z2230,(R (R Z5452 u86 86) u126 126),Z2230,Z2230⟩,⟨Z3052,(R (R Z7003 u6 6) u46 46),Z3052,Z3052⟩⟩,⟨⟨Z770,Z4204,Z770,Z770⟩,⟨Z1487,Z4981,Z1487,Z1487⟩,⟨Z2414,Z5735,Z2414,Z2414⟩,⟨Z3277,(R (R (R Z7266 u40 40) u46 46) u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R (R Z7620 u46 46) u54 54),(R u1 Z92 1)⟩,⟨Z999,(R Z4406 u120 120),Z999,Z999⟩,⟨Z1652,(R (R Z5153 u78 78) u120 120),Z1652,Z1652⟩,⟨Z2656,(R (R Z6462 u40 40) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z411 1),Z3762,(R (R Z7837 u46 46) u54 54),(R u1 Z411 1)⟩,⟨Z1182,Z4542,Z1182,Z1182⟩,⟨(R u57 Z2067 57),Z5331,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2884 u40 40),(R (R Z6862 u40 40) u104 104),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z610,Z4090,Z610,Z610⟩,⟨(R u91 Z1378 91),Z4674,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2251,(R Z5487 u86 86),Z2251,Z2251⟩,⟨Z3101,(R (R Z7031 u6 6) u54 54),Z3101,Z3101⟩⟩,⟨⟨Z793,(R Z4240 u120 120),Z793,Z793⟩,⟨Z1509,Z5029,Z1509,Z1509⟩,⟨(R Z2458 u46 46),Z5771,(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨(R Z3315 u120 120),(R Z7326 u46 46),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3574,Z7683,(R Z163 u8 8)⟩,⟨Z1026,Z4440,Z1026,Z1026⟩,⟨Z1773,(R (R Z5181 u78 78) u126 126),Z1773,Z1773⟩,⟨Z2681,(R (R (R Z6618 u40 40) u54 54) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z480,Z3825,Z480,Z480⟩,⟨Z1202,(R Z4574 u120 120),Z1202,Z1202⟩,⟨Z2155,Z5381,Z2155,Z2155⟩,⟨(R u121 Z2939 121),(R (R Z6926 u6 6) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4124 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1395 27),(R Z4710 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2267,Z5550,Z2267,Z2267⟩,⟨(R (R Z3182 u46 46) u54 54),(R (R Z7137 u40 40) u104 104),(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩,⟨⟨(R u72 Z823 72),Z4278,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R Z5073 u78 78) u86 86),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R Z2487 u104 104),Z5799,(R Z2487 u104 104),(R Z2487 u104 104)⟩,⟨Z3355,Z7416,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R Z7486 u54 54),(R u65 Z21 65)⟩,⟨Z909,(R Z4324 u86 86),Z909,Z909⟩,⟨(R u91 Z1596 91),(R (R (R Z5098 u78 78) u86 86) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2590 u98 98),(R Z5857 u120 120),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3639,(R Z7794 u54 54),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4482,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u34 Z1833 34),(R (R Z5218 u86 86) u120 120),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u101 Z2746 101),Z6731,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3875,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4614 u126 126),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2217,(R Z5424 u86 86),Z2217,Z2217⟩,⟨(R u121 Z2980 121),(R Z6966 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z751,(R Z4168 u78 78),Z751,Z751⟩,⟨Z1447,Z4943,Z1447,Z1447⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z5678 u126 126),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨Z3265,Z7211,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7565 u54 54),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),(R Z4368 u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1636,(R Z5127 u78 78),Z1636,Z1636⟩,⟨Z2644,(R Z6084 u6 6),Z2644,Z2644⟩⟩,⟨⟨(R u72 Z387 72),Z3722,(R (R (R Z7815 u40 40) u54 54) u104 104),(R u72 Z387 72)⟩,⟨Z1158,Z4516,Z1158,Z1158⟩,⟨(R u101 Z1898 101),(R Z5309 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,Z6813,Z2850,Z2850⟩⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,⟨Z1352,Z4646,Z1352,Z1352⟩,⟨Z2234,(R Z5465 u86 86),Z2234,Z2234⟩,⟨Z3075,(R (R (R Z7012 u6 6) u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z774,Z4214,Z774,Z774⟩,⟨Z1496,Z4990,Z1496,Z1496⟩,⟨Z2427,(R (R Z5748 u120 120) u126 126),Z2427,Z2427⟩,⟨Z3281,(R (R Z7270 u40 40) u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R (R Z7652 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1008,(R Z4414 u126 126),Z1008,Z1008⟩,⟨Z1656,(R (R Z5161 u78 78) u120 120),Z1656,Z1656⟩,⟨Z2660,(R (R Z6570 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1187,Z4550,Z1187,Z1187⟩,⟨(R u121 Z2102 121),Z5354,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2918 57),(R Z6887 u6 6),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z615,Z4098,Z615,Z615⟩,⟨(R u91 Z1382 91),Z4682,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2255,(R (R Z5503 u86 86) u120 120),Z2255,Z2255⟩,⟨(R u57 Z3106 57),Z7038,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z800,(R Z4248 u126 126),Z800,Z800⟩,⟨Z1513,Z5039,Z1513,Z1513⟩,⟨Z2464,Z5776,Z2464,Z2464⟩,⟨Z3321,(R (R Z7362 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3591,(R (R (R Z7706 u40 40) u46 46) u104 104),(R Z167 u8 8)⟩,⟨Z1030,Z4448,Z1030,Z1030⟩,⟨Z1797,(R (R Z5187 u78 78) u120 120),Z1797,Z1797⟩,⟨Z2688,(R (R Z6624 u40 40) u104 104),Z2688,Z2688⟩⟩,⟨⟨Z485,Z3830,Z485,Z485⟩,⟨Z1208,(R Z4582 u126 126),Z1208,Z1208⟩,⟨(R Z2164 u98 98),(R Z5388 u126 126),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 Z2943 121),(R Z6934 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z670,(R (R Z4132 u78 78) u86 86),Z670,Z670⟩,⟨(R u27 Z1399 27),(R Z4718 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2271,(R Z5581 u120 120),Z2271,Z2271⟩,⟨Z3219,(R (R Z7148 u40 40) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z859 65),Z4290,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),(R Z5079 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),(R Z5813 u120 120),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3384,(R (R Z7453 u40 40) u104 104),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3447,(R (R Z7514 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z924,(R Z4336 u86 86),Z924,Z924⟩,⟨Z1616,(R Z5103 u78 78),Z1616,Z1616⟩,⟨Z2594,(R Z5868 u126 126),Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3645,(R (R (R Z7800 u40 40) u54 54) u104 104),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1092 u86 86),Z4490,(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨Z1853,(R Z5233 u126 126),Z1853,Z1853⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z6755,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u91 Z558 91),Z3879,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4622,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,(R Z5432 u86 86),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6974 u6 6) u40 40) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z757,(R Z4178 u78 78),Z757,Z757⟩,⟨Z1468,(R Z4955 u86 86),Z1468,Z1468⟩,⟨Z2382,Z5699,Z2382,Z2382⟩,⟨Z3269,Z7223,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3510,(R Z7585 u54 54),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z971 91),Z4384,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,(R Z5132 u78 78),Z1643,Z1643⟩,⟨Z2648,Z6179,Z2648,Z2648⟩⟩,⟨⟨(R u72 Z396 72),Z3729,(R Z7819 u46 46),(R u72 Z396 72)⟩,⟨Z1170,Z4524,Z1170,Z1170⟩,⟨(R u101 Z1903 101),(R Z5316 u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2856 u120 120),Z6852,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z598,Z4072,Z598,Z598⟩,⟨Z1356,(R Z4658 u120 120),Z1356,Z1356⟩,⟨Z2239,(R Z5472 u86 86),Z2239,Z2239⟩,⟨Z3090,(R (R Z7016 u6 6) u46 46),Z3090,Z3090⟩⟩,⟨⟨Z778,Z4222,Z778,Z778⟩,⟨Z1501,Z5013,Z1501,Z1501⟩,⟨Z2432,(R Z5752 u126 126),Z2432,Z2432⟩,⟨Z3296,(R Z7279 u46 46),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R (R Z7663 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1014,Z4424,Z1014,Z1014⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5169 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2664,(R (R (R Z6605 u40 40) u46 46) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z455,Z3787,Z455,Z455⟩,⟨Z1194,Z4558,Z1194,Z1194⟩,⟨(R u34 Z2119 34),(R Z5361 u126 126),(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨(R u121 Z2930 121),(R (R (R Z6909 u6 6) u40 40) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z621,(R Z4106 u120 120),Z621,Z621⟩,⟨(R u91 Z1387 91),Z4690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2259,(R Z5507 u86 86),Z2259,Z2259⟩,⟨(R u121 Z3143 121),(R Z7062 u46 46),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z809,(R Z4256 u86 86),Z809,Z809⟩,⟨Z1517,(R (R Z5058 u78 78) u86 86),Z1517,Z1517⟩,⟨Z2471,Z5782,Z2471,Z2471⟩,⟨Z3333,(R (R Z7373 u40 40) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3598,(R (R Z7710 u40 40) u104 104),(R u72 Z178 72)⟩,⟨Z1034,(R Z4456 u120 120),Z1034,Z1034⟩,⟨Z1813,(R Z5191 u78 78),Z1813,Z1813⟩,⟨(R Z2696 u120 120),(R Z6644 u54 54),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3854,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1216,Z4590,Z1216,Z1216⟩,⟨(R Z2169 u98 98),(R Z5404 u120 120),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u57 Z2948 57),(R Z6941 u6 6),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z683,(R Z4142 u78 78),Z683,Z683⟩,⟨(R u27 Z1403 27),Z4726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2275,Z5587,Z2275,Z2275⟩,⟨Z3236,(R Z7167 u54 54),Z3236,Z3236⟩⟩,⟨⟨(R u65 Z872 65),(R Z4300 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1564 27),(R Z5085 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z5820,Z2541,Z2541⟩,⟨Z3390,(R (R Z7464 u40 40) u104 104),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R Z7471 u54 54),(R u1 Z6 1)⟩,⟨Z894,Z4310,Z894,Z894⟩,⟨(R u91 Z1580 91),(R (R Z5090 u78 78) u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,(R (R Z5848 u120 120) u126 126),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z186 72),Z3618,(R (R (R Z7770 u40 40) u46 46) u104 104),(R u72 Z186 72)⟩,⟨Z1039,Z4468,Z1039,Z1039⟩,⟨(R u34 Z1820 34),Z5205,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u101 Z2732 101),(R Z6692 u54 54),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z511 u78 78),Z3862,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1225 u8 8),Z4600,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2197,(R (R Z5413 u120 120) u126 126),Z2197,Z2197⟩,⟨(R u57 Z2953 57),(R (R Z6953 u6 6) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z729,(R Z4152 u78 78),Z729,Z729⟩,⟨(R u91 Z1424 91),(R (R Z4906 u78 78) u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z5616,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3247,(R (R Z7194 u40 40) u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,(R (R (R Z7543 u40 40) u54 54) u104 104),(R u65 Z30 65)⟩,⟨(R Z932 u86 86),(R (R Z4354 u86 86) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1627,(R (R Z5111 u78 78) u120 120),Z1627,Z1627⟩,⟨Z2623,Z5963,Z2623,Z2623⟩⟩,⟨⟨(R u72 Z336 72),Z3710,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u104 104),(R u72 Z336 72)⟩,⟨Z1100,Z4502,Z1100,Z1100⟩,⟨(R (R Z1867 u98 98) u104 104),Z5282,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2815,Z6762,Z2815,Z2815⟩⟩,⟨⟨Z578,Z3884,Z578,Z578⟩,⟨Z1330,Z4632,Z1330,Z1330⟩,⟨Z2227,(R Z5446 u86 86),Z2227,Z2227⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6988 u6 6),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z764,(R Z4188 u78 78),Z764,Z764⟩,⟨Z1481,Z4969,Z1481,Z1481⟩,⟨(R (R Z2403 u39 39) u45 45),Z5706,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3274,Z7244,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R (R Z7610 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z4394,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1648,(R Z5137 u78 78),Z1648,Z1648⟩,⟨Z2653,(R (R Z6320 u40 40) u104 104),Z2653,Z2653⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3757,(R Z7830 u54 54),(R (R u72 Z404 72) u104 104)⟩,⟨Z1178,Z4536,Z1178,Z1178⟩,⟨(R u101 Z1998 101),(R (R Z5323 u86 86) u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2877,(R (R Z6859 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z606,Z4084,Z606,Z606⟩,⟨(R u27 Z1368 27),(R Z4668 u126 126),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2245,(R Z5480 u86 86),Z2245,Z2245⟩,⟨Z3098,(R (R Z7026 u6 6) u46 46),Z3098,Z3098⟩⟩,⟨⟨Z787,Z4232,Z787,Z787⟩,⟨Z1506,(R Z5019 u126 126),Z1506,Z1506⟩,⟨Z2442,(R Z5764 u120 120),Z2442,Z2442⟩,⟨(R (R Z3312 u120 120) u126 126),Z7321,(R (R Z3312 u120 120) u126 126),(R (R Z3312 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z149,Z3569,(R Z7670 u54 54),Z149⟩,⟨Z1021,Z4434,Z1021,Z1021⟩,⟨(R u38 (R u34 Z1729 34) 38),(R (R Z5176 u78 78) u126 126),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2675,(R (R Z6612 u40 40) u104 104),Z2675,Z2675⟩⟩,⟨⟨Z472,Z3821,Z472,Z472⟩,⟨Z1199,Z4568,Z1199,Z1199⟩,⟨Z2144,(R Z5378 u120 120),Z2144,Z2144⟩,⟨(R u121 Z2935 121),(R Z6921 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4116 u126 126),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),(R Z4702 u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2264,Z5543,Z2264,Z2264⟩,⟨(R (R Z3179 u46 46) u54 54),Z7100,(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩,⟨⟨(R u72 Z820 72),Z4270,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1527,(R Z5070 u78 78),Z1527,Z1527⟩,⟨(R Z2483 u104 104),Z5787,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3351,(R (R Z7403 u40 40) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3436,(R (R Z7476 u46 46) u54 54),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z904,(R Z4318 u86 86),Z904,Z904⟩,⟨(R u91 Z1590 91),(R (R Z5095 u78 78) u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R Z5852 u126 126),Z2585,Z2585⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3633,(R (R Z7775 u40 40) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1044,Z4476,Z1044,Z1044⟩,⟨Z1827,(R Z5213 u86 86),Z1827,Z1827⟩,⟨(R u101 Z2740 101),(R (R (R Z6723 u6 6) u40 40) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3868,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1244 72),(R Z4608 u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2205,(R Z5417 u126 126),Z2205,Z2205⟩,⟨(R u121 Z2974 121),(R (R (R Z6963 u6 6) u40 40) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,(R Z4162 u78 78),Z739,Z739⟩,⟨(R u91 Z1428 91),(R Z4920 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),Z5671,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3262,(R (R Z7207 u40 40) u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7550,(R u65 Z34 65)⟩,⟨Z936,(R (R Z4362 u86 86) u126 126),Z936,Z936⟩,⟨Z1631,(R Z5115 u78 78),Z1631,Z1631⟩,⟨Z2639,(R (R (R Z6072 u6 6) u40 40) u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z382 72),Z3718,(R (R (R Z7809 u40 40) u54 54) u104 104),(R u72 Z382 72)⟩,⟨Z1148,Z4510,Z1148,Z1148⟩,⟨(R u101 Z1895 101),(R Z5305 u126 126),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2831 u39 39),(R (R Z6798 u40 40) u104 104),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z587,(R Z4052 u78 78),Z587,Z587⟩,⟨Z1347,Z4640,Z1347,Z1347⟩,⟨Z2231,(R Z5453 u86 86),Z2231,Z2231⟩,⟨Z3069,(R (R (R Z7009 u6 6) u40 40) u104 104),Z3069,Z3069⟩⟩,⟨⟨Z771,Z4206,Z771,Z771⟩,⟨Z1493,Z4985,Z1493,Z1493⟩,⟨Z2415,(R Z5736 u126 126),Z2415,Z2415⟩,⟨Z3278,(R (R Z7267 u40 40) u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,(R Z7627 u54 54),(R u1 Z99 1)⟩,⟨Z1001,(R Z4408 u120 120),Z1001,Z1001⟩,⟨Z1653,(R Z5154 u78 78),Z1653,Z1653⟩,⟨Z2657,(R Z6472 u46 46),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z415 1),Z3763,(R Z7838 u46 46),(R u1 Z415 1)⟩,⟨Z1183,Z4544,Z1183,Z1183⟩,⟨(R u121 Z2093 121),Z5334,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6866 u54 54),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z612,Z4092,Z612,Z612⟩,⟨(R u91 Z1379 91),Z4676,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2252,(R Z5493 u86 86),Z2252,Z2252⟩,⟨Z3102,(R (R Z7034 u6 6) u54 54),Z3102,Z3102⟩⟩,⟨⟨Z796,Z4242,Z796,Z796⟩,⟨Z1510,(R Z5032 u120 120),Z1510,Z1510⟩,⟨(R Z2460 u40 40),Z5773,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨(R (R Z3316 u120 120) u126 126),Z7331,(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3575,(R Z7685 u54 54),(R Z164 u8 8)⟩,⟨Z1027,Z4442,Z1027,Z1027⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z5183 u78 78) u120 120),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2682,(R (R (R Z6620 u40 40) u54 54) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z481,Z3826,Z481,Z481⟩,⟨Z1203,(R Z4576 u120 120),Z1203,Z1203⟩,⟨Z2156,Z5385,Z2156,Z2156⟩,⟨(R u121 Z2940 121),(R Z6927 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4126 u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u27 Z1396 27),(R Z4712 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2268,(R Z5562 u120 120),Z2268,Z2268⟩,⟨(R (R Z3183 u46 46) u54 54),(R (R Z7145 u40 40) u104 104),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨(R Z826 u78 78),Z4280,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z5074 u78 78),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2488,(R Z5800 u126 126),Z2488,Z2488⟩,⟨Z3357,(R (R Z7426 u40 40) u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,Z7488,(R u65 Z22 65)⟩,⟨Z911,(R Z4328 u86 86),Z911,Z911⟩,⟨(R u91 Z1597 91),(R (R Z5099 u78 78) u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2591 u98 98),(R Z5859 u120 120),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z300,Z3641,(R (R (R Z7797 u40 40) u46 46) u104 104),Z300⟩,⟨(R (R Z1068 u5 5) u53 53),Z4484,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u34 Z1834 34),(R Z5219 u86 86),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z6740 u40 40) u104 104),(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u91 Z550 91),Z3876,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4616 u126 126),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2219,(R Z5428 u86 86),Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R Z6967 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z752,(R Z4172 u78 78),Z752,Z752⟩,⟨Z1455,(R Z4952 u86 86),Z1455,Z1455⟩,⟨(R (R (R Z2379 u78 78) u102 102) u126 126),Z5679,(R (R (R Z2379 u78 78) u102 102) u126 126),(R (R (R Z2379 u78 78) u102 102) u126 126)⟩,⟨Z3266,Z7213,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3495,(R (R Z7570 u40 40) u104 104),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z964 91),Z4372,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,(R Z5128 u78 78),Z1640,Z1640⟩,⟨Z2645,(R (R Z6092 u6 6) u54 54),Z2645,Z2645⟩⟩,⟨⟨(R u72 Z390 72),Z3724,(R (R (R Z7816 u40 40) u54 54) u104 104),(R u72 Z390 72)⟩,⟨Z1164,Z4518,Z1164,Z1164⟩,⟨(R u101 Z1899 101),(R Z5312 u126 126),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2853 u120 120),(R (R Z6821 u40 40) u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z591,(R Z4062 u86 86),Z591,Z591⟩,⟨Z1353,Z4648,Z1353,Z1353⟩,⟨Z2235,(R Z5467 u86 86),Z2235,Z2235⟩,⟨Z3076,(R (R (R (R Z7013 u6 6) u40 40) u54 54) u104 104),Z3076,Z3076⟩⟩,⟨⟨Z775,Z4216,Z775,Z775⟩,⟨Z1498,Z4992,Z1498,Z1498⟩,⟨Z2429,(R Z5749 u120 120),Z2429,Z2429⟩,⟨Z3282,(R Z7272 u46 46),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R (R Z7660 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1011,(R Z4416 u126 126),Z1011,Z1011⟩,⟨Z1657,(R Z5162 u78 78),Z1657,Z1657⟩,⟨Z2661,(R (R Z6572 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1188,Z4552,Z1188,Z1188⟩,⟨(R u121 Z2106 121),Z5357,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2923 57),(R (R (R Z6893 u6 6) u40 40) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z616,Z4100,Z616,Z616⟩,⟨(R u91 Z1383 91),Z4684,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2256,(R (R (R Z5504 u86 86) u120 120) u126 126),Z2256,Z2256⟩,⟨(R u57 Z3112 57),(R (R Z7045 u40 40) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4250,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1514,Z5041,Z1514,Z1514⟩,⟨Z2465,Z5778,Z2465,Z2465⟩,⟨Z3323,(R (R Z7370 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3593,(R (R Z7707 u40 40) u104 104),(R u72 Z172 72)⟩,⟨Z1031,Z4450,Z1031,Z1031⟩,⟨Z1799,(R (R (R Z5188 u78 78) u120 120) u126 126),Z1799,Z1799⟩,⟨Z2693,(R (R Z6628 u40 40) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z488,Z3833,Z488,Z488⟩,⟨Z1210,(R Z4584 u126 126),Z1210,Z1210⟩,⟨(R Z2165 u98 98),Z5389,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u121 Z2945 121),(R Z6937 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z672,(R Z4134 u78 78),Z672,Z672⟩,⟨(R u27 Z1400 27),(R Z4720 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2272,(R Z5583 u120 120),Z2272,Z2272⟩,⟨Z3220,(R (R (R Z7149 u40 40) u54 54) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z862 65),Z4292,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1558 27),(R Z5081 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),(R Z5814 u126 126),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3385,(R (R Z7461 u40 40) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R (R Z7539 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z925,(R Z4342 u86 86),Z925,Z925⟩,⟨Z1620,(R Z5105 u78 78),Z1620,Z1620⟩,⟨Z2600,(R (R Z5869 u120 120) u126 126),Z2600,Z2600⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3647,(R (R Z7801 u40 40) u104 104),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1093 u86 86),Z4492,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1854,Z5246,Z1854,Z1854⟩,⟨(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R Z6756 u40 40) u104 104),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨Z1307,Z4624,Z1307,Z1307⟩,⟨Z2223,(R (R Z5441 u86 86) u126 126),Z2223,Z2223⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6976 u6 6) u46 46),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z758,(R Z4180 u78 78),Z758,Z758⟩,⟨Z1469,(R Z4956 u86 86),Z1469,Z1469⟩,⟨Z2388,(R Z5700 u126 126),Z2388,Z2388⟩,⟨Z3270,(R (R Z7230 u40 40) u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R (R Z7605 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u91 Z973 91),Z4386,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,(R Z5133 u78 78),Z1644,Z1644⟩,⟨Z2649,(R (R Z6202 u40 40) u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u72 Z400 72),Z3752,(R (R Z7820 u46 46) u54 54),(R u72 Z400 72)⟩,⟨Z1173,Z4526,Z1173,Z1173⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5317 u86 86),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2857 u120 120),(R Z6853 u54 54),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z600,Z4076,Z600,Z600⟩,⟨Z1357,(R Z4660 u120 120),Z1357,Z1357⟩,⟨Z2240,(R Z5473 u86 86),Z2240,Z2240⟩,⟨Z3092,(R (R Z7022 u6 6) u46 46),Z3092,Z3092⟩⟩,⟨⟨Z780,Z4224,Z780,Z780⟩,⟨Z1502,Z5014,Z1502,Z1502⟩,⟨Z2433,(R Z5757 u120 120),Z2433,Z2433⟩,⟨Z3297,(R (R Z7280 u46 46) u54 54),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,(R (R (R Z7664 u40 40) u54 54) u104 104),(R u65 Z127 65)⟩,⟨Z1015,Z4426,Z1015,Z1015⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5170 u78 78) u126 126),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2665,(R (R (R Z6606 u40 40) u46 46) u104 104),Z2665,Z2665⟩⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,⟨Z1195,Z4560,Z1195,Z1195⟩,⟨(R u34 Z2131 34),Z5374,(R u34 Z2131 34),(R u34 Z2131 34)⟩,⟨(R u121 Z2931 121),(R (R Z6911 u6 6) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4108 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1388 91),Z4692,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2260,(R (R Z5508 u86 86) u126 126),Z2260,Z2260⟩,⟨(R u121 Z3144 121),(R (R Z7074 u40 40) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z810,Z4258,Z810,Z810⟩,⟨Z1518,(R Z5059 u78 78),Z1518,Z1518⟩,⟨Z2473,(R Z5783 u120 120),Z2473,Z2473⟩,⟨Z3335,(R (R (R Z7374 u40 40) u54 54) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z181,Z3613,(R (R Z7711 u40 40) u104 104),Z181⟩,⟨Z1035,Z4458,Z1035,Z1035⟩,⟨Z1814,(R (R Z5192 u78 78) u126 126),Z1814,Z1814⟩,⟨Z2697,(R Z6660 u46 46),Z2697,Z2697⟩⟩,⟨⟨(R Z507 u78 78),Z3858,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1219,Z4592,Z1219,Z1219⟩,⟨Z2170,Z5405,Z2170,Z2170⟩,⟨(R u57 Z2949 57),(R Z6942 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4144 u78 78),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u27 Z1404 27),Z4728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2304 101),Z5588,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3239,Z7173,Z3239,Z3239⟩⟩,⟨⟨(R u65 Z875 65),Z4302,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1565 27),(R (R Z5086 u78 78) u126 126),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 Z2557 34),(R Z5828 u120 120),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3412,(R (R (R Z7465 u40 40) u54 54) u104 104),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,Z7472,(R u1 Z9 1)⟩,⟨Z896,Z4312,Z896,Z896⟩,⟨(R u91 Z1584 91),(R (R Z5092 u78 78) u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2578,(R Z5849 u120 120),Z2578,Z2578⟩⟩,⟨⟨Z187,Z3619,(R (R Z7771 u40 40) u104 104),Z187⟩,⟨Z1040,Z4470,Z1040,Z1040⟩,⟨(R u34 Z1821 34),(R Z5206 u126 126),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u101 Z2734 101),(R Z6714 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨Z1232,Z4602,Z1232,Z1232⟩,⟨Z2198,(R Z5414 u120 120),Z2198,Z2198⟩,⟨(R u57 Z2954 57),(R (R Z6956 u6 6) u54 54),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z732,(R Z4154 u78 78),Z732,Z732⟩,⟨(R u91 Z1425 91),(R Z4908 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),(R Z5649 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3258,Z7197,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,(R (R Z7544 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z933,(R (R Z4356 u86 86) u120 120),Z933,Z933⟩,⟨Z1628,(R Z5112 u78 78),Z1628,Z1628⟩,⟨Z2626,(R (R Z5998 u40 40) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z352,Z3713,(R (R (R Z7806 u40 40) u46 46) u104 104),Z352⟩,⟨Z1106,Z4504,Z1106,Z1106⟩,⟨(R Z1868 u98 98),(R Z5283 u126 126),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2824,Z6766,Z2824,Z2824⟩⟩,⟨⟨Z580,Z3885,Z580,Z580⟩,⟨Z1331,(R Z4634 u120 120),Z1331,Z1331⟩,⟨Z2228,(R (R Z5450 u86 86) u120 120),Z2228,Z2228⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6989 u6 6) u54 54),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z765,Z4190,Z765,Z765⟩,⟨Z1482,Z4970,Z1482,Z1482⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z5707 u126 126),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3275,(R Z7259 u46 46),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R (R Z7611 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z985,Z4398,Z985,Z985⟩,⟨Z1650,(R Z5147 u78 78),Z1650,Z1650⟩,⟨Z2654,(R (R Z6370 u40 40) u104 104),Z2654,Z2654⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3758,(R (R Z7834 u46 46) u54 54),(R (R u72 Z405 72) u104 104)⟩,⟨Z1180,(R Z4538 u120 120),Z1180,Z1180⟩,⟨(R u101 Z1999 101),(R (R Z5325 u86 86) u126 126),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R (R Z6860 u40 40) u54 54) u104 104),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z607,Z4086,Z607,Z607⟩,⟨(R u27 Z1372 27),Z4670,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2249,(R Z5481 u86 86),Z2249,Z2249⟩,⟨Z3099,(R Z7027 u6 6),Z3099,Z3099⟩⟩,⟨⟨Z789,Z4234,Z789,Z789⟩,⟨Z1507,Z5020,Z1507,Z1507⟩,⟨Z2445,Z5765,Z2445,Z2445⟩,⟨(R Z3313 u126 126),(R (R Z7324 u40 40) u104 104),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩⟩,⟨⟨⟨Z161,Z3570,(R Z7673 u46 46),Z161⟩,⟨Z1022,Z4436,Z1022,Z1022⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5177 u78 78),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2676,(R (R Z6614 u40 40) u104 104),Z2676,Z2676⟩⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨Z1200,Z4570,Z1200,Z1200⟩,⟨Z2147,Z5379,Z2147,Z2147⟩,⟨(R u121 Z2936 121),(R (R (R Z6924 u6 6) u40 40) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,⟨(R u91 Z1393 91),(R Z4704 u126 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2265,(R Z5547 u120 120),Z2265,Z2265⟩,⟨(R Z3180 u54 54),(R (R Z7110 u40 40) u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u72 Z821 72),Z4272,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5071 u78 78) u126 126),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R Z2485 u104 104),(R Z5788 u126 126),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3352,(R Z7408 u54 54),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7477 u46 46),(R u65 Z19 65)⟩,⟨Z905,(R Z4320 u86 86),Z905,Z905⟩,⟨(R u91 Z1591 91),(R (R Z5096 u78 78) u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2588 u98 98),(R Z5853 u120 120),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3635,(R Z7779 u54 54),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4478,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1828,(R Z5214 u86 86),Z1828,Z1828⟩,⟨(R u101 Z2742 101),(R (R Z6725 u6 6) u46 46),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3873,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1249 u86 86) u120 120),Z4610,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2207,(R Z5421 u86 86),Z2207,Z2207⟩,⟨(R u121 Z2975 121),(R Z6964 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z740,(R Z4164 u78 78),Z740,Z740⟩,⟨(R u91 Z1429 91),(R Z4937 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2356,(R Z5676 u120 120),Z2356,Z2356⟩,⟨Z3263,Z7208,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7553 u46 46),Z35⟩,⟨(R u27 Z941 27),(R (R Z4364 u86 86) u126 126),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1634,(R Z5116 u78 78),Z1634,Z1634⟩,⟨Z2641,(R Z6076 u6 6),Z2641,Z2641⟩⟩,⟨⟨(R u72 Z384 72),Z3719,(R (R Z7810 u40 40) u104 104),(R u72 Z384 72)⟩,⟨Z1151,Z4512,Z1151,Z1151⟩,⟨(R u101 Z1896 101),(R Z5307 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2843,Z6802,Z2843,Z2843⟩⟩,⟨⟨Z588,Z4054,Z588,Z588⟩,⟨Z1350,(R Z4642 u126 126),Z1350,Z1350⟩,⟨Z2232,(R (R Z5462 u86 86) u126 126),Z2232,Z2232⟩,⟨Z3073,(R (R (R (R Z7010 u6 6) u40 40) u46 46) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z772,Z4208,Z772,Z772⟩,⟨Z1494,(R Z4987 u120 120),Z1494,Z1494⟩,⟨Z2418,Z5737,Z2418,Z2418⟩,⟨Z3279,(R (R Z7268 u40 40) u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,(R Z7630 u54 54),(R u1 Z101 1)⟩,⟨Z1002,Z4410,Z1002,Z1002⟩,⟨Z1654,(R (R Z5155 u78 78) u126 126),Z1654,Z1654⟩,⟨Z2658,(R (R Z6502 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R Z7849 u54 54),(R u65 Z434 65)⟩,⟨Z1184,(R Z4546 u126 126),Z1184,Z1184⟩,⟨(R u121 Z2096 121),(R Z5350 u126 126),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),(R Z6870 u46 46),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z613,Z4094,Z613,Z613⟩,⟨(R u91 Z1380 91),(R Z4678 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2253,(R Z5500 u86 86),Z2253,Z2253⟩,⟨Z3103,(R (R Z7035 u6 6) u54 54),Z3103,Z3103⟩⟩,⟨⟨(R Z798 u8 8),Z4244,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,Z5033,Z1511,Z1511⟩,⟨(R (R Z2461 u40 40) u46 46),Z5774,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3317,(R (R Z7335 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z165,Z3579,(R (R Z7697 u40 40) u104 104),Z165⟩,⟨Z1028,Z4444,Z1028,Z1028⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5184 u78 78),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2683,(R (R Z6621 u40 40) u104 104),Z2683,Z2683⟩⟩,⟨⟨Z482,Z3828,Z482,Z482⟩,⟨Z1205,Z4578,Z1205,Z1205⟩,⟨Z2159,(R Z5386 u120 120),Z2159,Z2159⟩,⟨(R u121 Z2941 121),(R Z6928 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4128 u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u27 Z1397 27),(R (R Z4714 u120 120) u126 126),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2269,Z5571,Z2269,Z2269⟩,⟨(R (R Z3184 u46 46) u54 54),(R (R (R Z7146 u40 40) u46 46) u104 104),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨Z830,Z4284,Z830,Z830⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R Z5076 u78 78),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨(R u57 Z2490 57),(R Z5807 u120 120),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3359,(R Z7428 u46 46),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R (R Z7493 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z913,(R Z4332 u86 86),Z913,Z913⟩,⟨(R u91 Z1598 91),(R (R (R Z5100 u78 78) u86 86) u126 126),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2592 u98 98),(R Z5863 u120 120),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3642,(R (R Z7798 u40 40) u104 104),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1089 u86 86),Z4486,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1838,(R Z5221 u86 86),Z1838,Z1838⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6748,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3877,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4618,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2220,(R (R Z5429 u86 86) u126 126),Z2220,Z2220⟩,⟨(R u121 Z2982 121),(R (R Z6968 u6 6) u54 54),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z753,(R (R Z4174 u78 78) u120 120),Z753,Z753⟩,⟨Z1461,(R Z4953 u86 86),Z1461,Z1461⟩,⟨(R (R (R Z2380 u78 78) u102 102) u126 126),(R Z5696 u126 126),(R (R (R Z2380 u78 78) u102 102) u126 126),(R (R (R Z2380 u78 78) u102 102) u126 126)⟩,⟨Z3267,(R (R Z7219 u40 40) u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,(R Z7572 u46 46),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),Z4376,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,(R Z5129 u78 78),Z1641,Z1641⟩,⟨Z2646,(R (R Z6138 u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z391 72),Z3725,(R (R Z7817 u40 40) u104 104),(R u72 Z391 72)⟩,⟨Z1167,Z4520,Z1167,Z1167⟩,⟨(R u101 Z1901 101),(R Z5314 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2854 u120 120),(R (R Z6831 u40 40) u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z593,Z4068,Z593,Z593⟩,⟨Z1354,Z4650,Z1354,Z1354⟩,⟨Z2236,(R Z5470 u86 86),Z2236,Z2236⟩,⟨Z3077,(R (R (R Z7014 u6 6) u40 40) u104 104),Z3077,Z3077⟩⟩,⟨⟨Z776,Z4218,Z776,Z776⟩,⟨Z1499,Z5003,Z1499,Z1499⟩,⟨Z2430,(R Z5750 u126 126),Z2430,Z2430⟩,⟨Z3283,(R Z7275 u54 54),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R (R (R Z7661 u40 40) u46 46) u104 104),(R u65 Z118 65)⟩,⟨Z1012,Z4418,Z1012,Z1012⟩,⟨Z1658,(R (R Z5163 u78 78) u126 126),Z1658,Z1658⟩,⟨Z2662,(R (R Z6602 u40 40) u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z447 65),Z3784,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1189,Z4554,Z1189,Z1189⟩,⟨Z2112,(R Z5359 u120 120),Z2112,Z2112⟩,⟨(R u57 Z2924 57),(R Z6902 u6 6),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z617,Z4102,Z617,Z617⟩,⟨(R u91 Z1384 91),(R Z4686 u126 126),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2257,(R (R Z5505 u86 86) u120 120),Z2257,Z2257⟩,⟨(R u57 Z3118 57),Z7049,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4252,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1515,(R Z5051 u120 120),Z1515,Z1515⟩,⟨Z2467,(R Z5779 u120 120),Z2467,Z2467⟩,⟨Z3326,(R (R (R Z7371 u40 40) u46 46) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z175,Z3595,(R (R Z7708 u40 40) u104 104),Z175⟩,⟨Z1032,Z4452,Z1032,Z1032⟩,⟨Z1801,(R (R Z5189 u78 78) u120 120),Z1801,Z1801⟩,⟨(R Z2694 u120 120),(R Z6632 u46 46),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,⟨Z1212,Z4586,Z1212,Z1212⟩,⟨(R Z2167 u98 98),Z5392,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2946,(R (R (R Z6938 u6 6) u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z674,(R Z4136 u78 78),Z674,Z674⟩,⟨(R u27 Z1401 27),(R Z4722 u126 126),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2273,(R Z5584 u126 126),Z2273,Z2273⟩,⟨Z3233,(R (R Z7150 u40 40) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z866 65),Z4296,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),(R Z5083 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),Z5815,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3386,(R (R (R Z7462 u40 40) u46 46) u104 104),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R (R (R Z7540 u40 40) u46 46) u104 104),(R u65 Z27 65)⟩,⟨Z929,(R Z4344 u86 86),Z929,Z929⟩,⟨Z1621,(R Z5106 u78 78),Z1621,Z1621⟩,⟨Z2616,(R Z5870 u120 120),Z2616,Z2616⟩⟩,⟨⟨(R u72 Z331 72),Z3649,(R (R Z7802 u40 40) u104 104),(R u72 Z331 72)⟩,⟨Z1094,Z4496,Z1094,Z1094⟩,⟨Z1864,Z5247,Z1864,Z1864⟩,⟨Z2806,(R Z6758 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1324,Z4626,Z1324,Z1324⟩,⟨Z2224,(R Z5443 u86 86),Z2224,Z2224⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6979 u6 6) u54 54),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z759,(R (R Z4182 u78 78) u126 126),Z759,Z759⟩,⟨Z1470,(R Z4957 u86 86),Z1470,Z1470⟩,⟨Z2389,(R Z5702 u120 120),Z2389,Z2389⟩,⟨Z3271,(R Z7232 u46 46),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3515,(R (R (R Z7606 u40 40) u46 46) u104 104),(R u65 Z63 65)⟩,⟨(R u91 Z977 91),Z4388,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,(R (R Z5134 u78 78) u120 120),Z1645,Z1645⟩,⟨Z2650,Z6219,Z2650,Z2650⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3753,(R Z7822 u46 46),(R (R u72 Z401 72) u104 104)⟩,⟨Z1175,Z4528,Z1175,Z1175⟩,⟨(R u101 Z1995 101),(R Z5318 u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2864,(R (R Z6856 u40 40) u104 104),Z2864,Z2864⟩⟩,⟨⟨Z602,Z4078,Z602,Z602⟩,⟨Z1358,Z4662,Z1358,Z1358⟩,⟨Z2241,(R (R Z5477 u86 86) u120 120),Z2241,Z2241⟩,⟨Z3094,(R (R Z7023 u6 6) u46 46),Z3094,Z3094⟩⟩,⟨⟨Z781,Z4226,Z781,Z781⟩,⟨Z1503,Z5015,Z1503,Z1503⟩,⟨Z2434,(R Z5759 u126 126),Z2434,Z2434⟩,⟨Z3300,Z7283,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R (R Z7665 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1016,Z4428,Z1016,Z1016⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5171 u78 78),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2666,(R (R (R Z6607 u40 40) u46 46) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z462,Z3799,Z462,Z462⟩,⟨Z1196,Z4562,Z1196,Z1196⟩,⟨(R u34 Z2132 34),Z5375,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2932 121),(R Z6912 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4110,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1389 91),(R Z4694 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2261,(R Z5528 u120 120),Z2261,Z2261⟩,⟨(R u121 Z3149 121),(R (R Z7087 u40 40) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4260,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1519,(R Z5065 u78 78),Z1519,Z1519⟩,⟨Z2474,(R (R Z5784 u120 120) u126 126),Z2474,Z2474⟩,⟨Z3337,(R (R Z7375 u40 40) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z182,Z3614,(R Z7719 u46 46),Z182⟩,⟨Z1036,Z4460,Z1036,Z1036⟩,⟨Z1815,(R Z5193 u86 86),Z1815,Z1815⟩,⟨(R Z2698 u120 120),(R (R Z6661 u46 46) u54 54),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z508 u78 78),Z3859,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1222 u8 8),Z4594,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2175,(R Z5408 u120 120),Z2175,Z2175⟩,⟨(R u57 Z2950 57),(R (R Z6943 u6 6) u54 54),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z724,(R Z4146 u78 78),Z724,Z724⟩,⟨(R u91 Z1421 91),(R Z4730 u126 126),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),(R Z5596 u126 126),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3240,(R (R Z7180 u40 40) u104 104),Z3240,Z3240⟩⟩,⟨⟨Z878,Z4304,Z878,Z878⟩,⟨(R u27 Z1566 27),(R Z5087 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2563 u54 54),Z5829,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3413,(R (R Z7466 u40 40) u104 104),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32144 ok32144)
