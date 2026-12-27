import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s17928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9932832788) (lf 90117) (lf 90117)) (lf 12953526425) (lf 66527500738601) (lf 1026926274868150300)) (node (node (lf 13691617421) (lf 17180917848) (lf 13691617421) (lf 13691617421)) (lf 15436792008) (lf 2007267) (lf 8412724213885960978504)) (node (lf 10671579287) (lf 134705007206597) (lf 2089087) (lf 78074452492296)) (node (lf 128655344124076) (lf 122610245099679) (lf 3260741) (lf 107761535320076))) (node (node (node (lf 2483101701) (lf 90170288537626) (lf 2483101701) (lf 2483101701)) (lf 35738222026805) (lf 1925227) (lf 9150593953745941037086)) (node (node (lf 7748434236364146507923) (lf 8707854102468317904964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15638012041) (lf 16712114389) (lf 9298276031209849946212)) (node (lf 15033958558) (lf 66526426865689) (lf 70926889590881) (lf 103363220307976)) (node (lf 130303739076749) (lf 1843421) (lf 3293533) (lf 8781641047976964751372))) (node (node (node (lf 13221666949) (lf 8707908122574102265882) (lf 13221666949) (lf 13221666949)) (lf 12819325103) (lf 13429720636300764741676) (lf 9298167911833444024360)) (node (lf 14429642899) (lf 7315496973) (lf 9445854497302812360888) (lf 1112518860668239898)) (node (lf 125905692598437) (lf 14967070931) (lf 3547567) (lf 8707863076682223829000)) (node (lf 33538661720085) (lf 130307766132963) (lf 3342701) (lf 90169483231246))) (node (node (node (lf 79791760605869319544422404) (lf 127555966140476) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 680003) (lf 13503584176538181550126) (lf 9298167918430513791028)) (node (lf 119857371898002) (lf 1843401) (lf 70926889492541) (lf 17180917879)) (node (lf 57727112224777) (lf 123709890978005) (lf 3244315) (lf 666609716570521612)) (node (lf 1466535) (lf 8707908163813707907236) (lf 3309953) (lf 1044913185855569934)))) (node (node (node (node (lf 548883) (lf 129752305074196) (lf 548883) (lf 548883)) (lf 16711622809) (lf 13282128667113555558440) (lf 1117009263874179100)) (node (node (lf 81605370723245044522893318) (lf 130856648556636) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1646665) (lf 2056419) (lf 9371972920119112007752)) (node (lf 10671546511) (lf 1098999269653364932) (lf 9445881521099734106334) (lf 666607517547266056)) (node (lf 33538124849165) (lf 1144037465621479582) (lf 3244363) (lf 127552744914956))) (node (node (node (lf 4630618117) (lf 107762474844186) (lf 4630618117) (lf 4630618117)) (lf 95509714830349899516968988) (lf 1941739) (lf 8265042157312772997160)) (node (node (lf 83418980732527781374738436) (lf 1153049056546455640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 876635) (lf 16443547861) (lf 1112466082901360648)) (node (lf 1351843) (lf 103971162662587912732344344) (lf 14167680482238421467232) (lf 122054918258696)) (node (lf 11745419407) (lf 15772459235) (lf 3277151) (lf 8707908114877520871436))) (node (node (node (lf 10134560903) (lf 120957285662756) (lf 10134560903) (lf 10134560903)) (lf 17114325167) (lf 15906726117) (lf 9371972902526925963304)) (node (lf 48929945329673) (lf 1679501) (lf 8523849851) (lf 16577429564)) (node (lf 8412526040113757855906) (lf 16846119067) (lf 3178765) (lf 8781713103371979554824)) (node (lf 101716973625493) (lf 125909316706469) (lf 3285391) (lf 107761669537806))) (node (node (node (lf 7379454317793297612932) (lf 13154058308) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97926090784102505085681668) (lf 17114718383) (lf 9298185936127558189114)) (node (lf 15944730714125) (lf 14698586323) (lf 139105067180253) (lf 5460866824533992112136)) (node (lf 128104447385737) (lf 1008927827197329612) (lf 3227941) (lf 9445399575458545303564)) (node (lf 1368215) (lf 1892455) (lf 8412471985918548705304) (lf 84672327663636)))) (node (node (node (node (lf 1335429) (lf 8707745989688981749780) (lf 1335429) (lf 1335429)) (lf 105016045559963) (lf 16712016103) (lf 1117015860944044060)) (node (node (lf 95668115988614) (lf 130856782774366) (lf 95668115988614) (lf 95668115988614)) (lf 57730333745161) (lf 1859763) (lf 8412724220483030745172)) (node (lf 122606218043535) (lf 1098999269653250196) (lf 9408965512754617893054) (lf 8781316786604770230280)) (node (lf 12684992677) (lf 70925010329689) (lf 3162451) (lf 8117414146134136815628))) (node (node (node (lf 9463472261) (lf 127553684439066) (lf 9463472261) (lf 9463472261)) (lf 9298023808194401697964) (lf 1925347) (lf 9298059825442386935848)) (node (lf 810731505810817156) (lf 1925339) (lf 2089207) (lf 1112518859460280328)) (node (lf 1351717) (lf 1794139) (lf 141304224751809) (lf 140746616209416)) (node (lf 131403384938639) (lf 1053968771944571042) (lf 3178857) (lf 7231790287708884205582))) (node (node (node (lf 11208351879) (lf 130852890460196) (lf 11208351879) (lf 11208351879)) (lf 1441222253865320504) (lf 15906676909) (lf 9298113870836938735660)) (node (lf 10268876937) (lf 15906611405) (lf 16980598971) (lf 2023512)) (node (lf 8412526040113757855876) (lf 68725987057749) (lf 3326221) (lf 8190993956846249820172)) (node (lf 9002839869819446395028) (lf 134705812644037) (lf 3408249) (lf 127552879132686))) (node (node (node (lf 122891) (lf 129755526299716) (lf 122891) (lf 122891)) (lf 125908377215173) (lf 1958121) (lf 9298185939426093072448)) (node (lf 51129237069837) (lf 1744981) (lf 139104664527069) (lf 7231754255613330292744)) (node (lf 1044928033423917192) (lf 1135030266232471756) (lf 3309885) (lf 8707556834106585333772)) (node (lf 3825639449) (lf 1908841) (lf 1134999473395925020) (lf 8707556838504631844884)))) (node (node (node (node (lf 89070240841860) (lf 8707854076080038838292) (lf 89070240841860) (lf 89070240841860)) (lf 12819325083) (lf 15638241449) (lf 1135043453861691420)) (node (node (lf 10403094675) (lf 140753058660456) (lf 10403094675) (lf 10403094675)) (lf 1646729) (lf 8121131061) (lf 9298276029010826690656)) (node (lf 15101075615) (lf 66526426882133) (lf 70927023841345) (lf 8781343808202534502408)) (node (lf 15906349229) (lf 15101321437) (lf 3178845) (lf 990868890010189836))) (node (node (node (lf 10000375941) (lf 8117414153830718210074) (lf 10000375941) (lf 10000375941)) (lf 8523358271) (lf 68726792478765) (lf 9298113868637915480104)) (node (lf 954862087250813060) (lf 7315497029) (lf 70926621024345) (lf 12013649934)) (node (lf 88255274378863047984037892) (lf 14967087323) (lf 9482770506747171569856) (lf 999873890375893000)) (node (lf 1482931) (lf 59930430971941) (lf 3178861) (lf 8707529813608332689422))) (node (node (node (lf 1122313) (lf 107764756545596) (lf 1122313) (lf 1122313)) (lf 17248559293) (lf 13503584176538450182222) (lf 8265096203806836424750)) (node (lf 85232590831888008332066826) (lf 6375989263) (lf 16846119099) (lf 15839158380)) (node (lf 15503515811) (lf 105181121531399715726983244) (lf 3277077) (lf 5682263784414951669772)) (node (lf 1515687) (lf 130307497435301) (lf 3219847) (lf 7231970431693979353102))) (node (node (node (lf 81000834017453136196747268) (lf 14898937944) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1026932878649892996) (lf 2105577) (lf 8265096218100487585864)) (node (lf 51131384569877) (lf 51132995510293) (lf 9445872513900345131228) (lf 8707493781512778776584)) (node (lf 15772016813) (lf 105785658228184424664121374) (lf 3547567) (lf 7231862344203410636812)) (node (lf 12416622761) (lf 66527500755017) (lf 1135001672419213340) (lf 6936714443421567451156))))) (node (node (node (node (node (lf 548869) (lf 120956211920916) (lf 548869) (lf 548869)) (lf 16711688377) (lf 57731139051561) (lf 1008922871206674460)) (node (node (lf 112161729912964) (lf 122060555403356) (lf 112161729912964) (lf 112161729912964)) (lf 14362935430) (lf 2007251) (lf 9371954905720602493000)) (node (lf 10671579279) (lf 121510330671253) (lf 70927023726687) (lf 639585919782993928)) (node (lf 128655344107682) (lf 140202699579551) (lf 3293509) (lf 9395961868))) (node (node (node (lf 4630585349) (lf 6936714446720102334490) (lf 4630585349) (lf 4630585349)) (lf 68723839311931) (lf 7449976939) (lf 8412490009113151242280)) (node (node (lf 1220629) (lf 9445795923012080205892) (lf 1220629) (lf 1220629)) (lf 647245) (lf 16712114357) (lf 9372063007504822370404)) (node (lf 123158188507288) (lf 53332287234073) (lf 70926889590849) (lf 107761266884616)) (node (lf 130304812884109) (lf 17248821469) (lf 3342685) (lf 9445723834631716569100))) (node (node (node (lf 13221798021) (lf 103365099356196) (lf 13221798021) (lf 13221798021)) (lf 12819325087) (lf 13429788191944845393964) (lf 8486529186987256873000)) (node (lf 10671546503) (lf 1679557) (lf 1153058410315284664) (lf 12013830180)) (node (lf 125905692565637) (lf 16846151899) (lf 3211529) (lf 8781650052977196253192)) (node (lf 93091568025198314593337380) (lf 128108474425541) (lf 3162479) (lf 6936714440123032567822))) (node (node (node (lf 756688309476966532) (lf 129754989428796) (lf 756688309476966532) (lf 756688309476966532)) (lf 1613893) (lf 17114718443) (lf 9298185932829023305780)) (node (lf 119859250970779) (lf 15034056904) (lf 70926889361469) (lf 17181892736)) (node (lf 128104447402121) (lf 139103053766869) (lf 3277083) (lf 8117234002149041668108)) (node (lf 1564839) (lf 9003056068993060733092) (lf 1144052852273938499) (lf 8707863079980758712334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 130851816718356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9150449853405299277976) (lf 13282196222757233557544) (lf 1135023662652096540)) (node (node (lf 10604372102) (lf 140752253354076) (lf 10604372102) (lf 10604372102)) (lf 57730333745221) (lf 2056403) (lf 9150620998433449492552)) (node (lf 12819095695) (lf 990909030104334484) (lf 9445881521099734106302) (lf 8117233999950018412552)) (node (lf 59927477723173) (lf 1843297) (lf 3260747) (lf 129751768203276))) (node (node (node (lf 2483200005) (lf 10335485978) (lf 2483200005) (lf 2483200005)) (lf 106115557187765) (lf 16040943843) (lf 8412616109902717845544)) (node (node (lf 83418980840614172431630340) (lf 8707863122861712195676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 99740291233317385855844362) (lf 16443547829) (lf 12013600776)) (node (lf 15235063971) (lf 103972048106303450790821912) (lf 17249067261) (lf 127552476479496)) (node (lf 12819226767) (lf 15369789603) (lf 3293535) (lf 8781713105571002810380))) (node (node (node (lf 11208302727) (lf 122056797306916) (lf 11208302727) (lf 11208302727)) (lf 17114325151) (lf 16980484331) (lf 9150620980841263448104)) (node (lf 10268893333) (lf 14832738501) (lf 17114833147) (lf 13154803780)) (node (lf 8412490009117514285188) (lf 9224371956933029675162) (lf 3244301) (lf 5682236762817187397644)) (node (lf 103915996881045) (lf 134706081112293) (lf 3309935) (lf 9530179598))) (node (node (node (lf 900812294652502150) (lf 120959433146436) (lf 900812294652502150) (lf 900812294652502150)) (lf 97926681079912863791333380) (lf 131407411994799) (lf 9150593972437638709312)) (node (lf 33537051025429) (lf 14698602707) (lf 139105067049149) (lf 5682227753418909384712)) (node (lf 128105521160329) (lf 1135030266232520916) (lf 3309861) (lf 84671790792716)) (node (lf 2023591) (lf 16040927463) (lf 954855485616750620) (lf 6936669407425293664276)))) (node (node (node (node (lf 1204359) (lf 999880487445659668) (lf 1204359) (lf 1204359)) (lf 12685107355) (lf 15638257865) (lf 1135030259721961500)) (node (node (lf 1006739465) (lf 140752387571806) (lf 1006739465) (lf 1006739465)) (lf 1646789) (lf 1728691) (lf 9298185950421209350228)) (node (lf 122608365592719) (lf 1761367) (lf 2105473) (lf 84671522357256)) (node (lf 11611185293) (lf 70925010313305) (lf 3211609) (lf 882782498684698636))) (node (node (node (lf 10000343173) (lf 129752707727386) (lf 10000343173) (lf 10000343173)) (lf 1135012671898730676) (lf 2056427) (lf 9371846801737359360040)) (node (lf 954846693886673028) (lf 15705260236) (lf 2023655) (lf 1112467182681440268)) (node (lf 29139809902627) (lf 6376104027) (lf 17249050817) (lf 8117414143935113560072)) (node (lf 131404458745999) (lf 1876069) (lf 3211625) (lf 8117234003248553295886))) (node (node (node (lf 1171591) (lf 140748495257636) (lf 1171591) (lf 1171591)) (lf 17248559295) (lf 16980484269) (lf 9298167914032467279916)) (node (lf 12416393365) (lf 14832738445) (lf 17114816747) (lf 14765416540)) (node (lf 11745435815) (lf 53332555767837) (lf 3326223) (lf 8559928838321111941132)) (node (lf 9002857884217955877012) (lf 128108474179749) (lf 3424633) (lf 129751902421006))) (node (node (node (lf 221195) (lf 130855037943876) (lf 221195) (lf 221195)) (lf 125907571875973) (lf 2105583) (lf 9298276011418640646208)) (node (lf 51131384569883) (lf 51133264076869) (lf 139104664527037) (lf 630578720528236552)) (node (lf 1044936279962468488) (lf 1826911) (lf 3350935) (lf 8781343810401557757964)) (node (lf 8120639541) (lf 66527500755045) (lf 900814488306286620) (lf 8781343814799604269076)))) (node (node (node (node (lf 1089541) (lf 8781641052375011262484) (lf 1089541) (lf 1089541)) (lf 16845889723) (lf 136904835899561) (lf 1144050653250650140)) (node (node (lf 14161191059) (lf 130857722298476) (lf 14161191059) (lf 14161191059)) (lf 15638012041) (lf 8389566517) (lf 9372063005305799114848)) (node (lf 15101075609) (lf 66526963769431) (lf 70927023808609) (lf 90169080578056)) (node (lf 15906218125) (lf 1843423) (lf 3195229) (lf 1044912086343942156))) (node (node (node (lf 11074117765) (lf 1044919782925336602) (lf 11074117765) (lf 11074117765)) (lf 12953575599) (lf 68726792429613) (lf 8412679160297501147176)) (node (lf 10671562903) (lf 5167947789) (lf 113643749955258445950943288) (lf 16577052686)) (node (lf 88255274414894044026257412) (lf 14832853203) (lf 3162371) (lf 1062924286098604040)) (node (lf 1532083) (lf 57731139018789) (lf 3244397) (lf 8781316789903305113614))) (node (node (node (lf 2751668233) (lf 12617187388) (lf 2751668233) (lf 2751668233)) (lf 17248559289) (lf 13503584176538450182190) (lf 8264979113515059462196)) (node (lf 85232590957988797898440714) (lf 7449731087) (lf 2072701) (lf 15973376110)) (node (lf 11745419399) (lf 105180088500219139439820828) (lf 3326229) (lf 6051198665889813790732)) (node (lf 1515671) (lf 134705543946405) (lf 3416479) (lf 846754801177296910))) (node (node (node (lf 11543879812) (lf 15570108504) (lf 11543879812) (lf 11543879812)) (lf 1026937276964839556) (lf 140753462198504) (lf 8412670170690432434248)) (node (lf 51131384569869) (lf 121510330785989) (lf 9445872513900345131196) (lf 8781280757807751200776)) (node (lf 15772115119) (lf 105785658228184424395685918) (lf 3178821) (lf 8560027917512914272268)) (node (lf 12416622745) (lf 66527500754985) (lf 954862082686615580) (lf 7231862348601457147924))))) (node (node (node (node (node (lf 286727) (lf 122055723565076) (lf 286727) (lf 286727)) (lf 12416524441) (lf 66527500509225) (lf 1026937269984591900)) (node (node (lf 1171471) (lf 127558113624156) (lf 1171471) (lf 1171471)) (lf 15436677254) (lf 2007219) (lf 8486529204579442917448)) (node (lf 12819095707) (lf 134705007206549) (lf 141304358756543) (lf 81372987424776)) (node (lf 128655344124066) (lf 1144037465621479638) (lf 3342661) (lf 120955675049996))) (node (node (node (lf 1409392645) (lf 8707601877799440515098) (lf 1409392645) (lf 1409392645)) (lf 68723570860085) (lf 15906726115) (lf 8412526037910170271784)) (node (node (lf 29139004497941) (lf 1062970465587003480) (lf 29139004497941) (lf 29139004497941)) (lf 876621) (lf 16980549861) (lf 9372081021903331885156)) (node (lf 15033958552) (lf 66526963769369) (lf 70926889394241) (lf 9127526408)) (node (lf 1062952877763625100) (lf 2105569) (lf 3162463) (lf 8707863078881247084556))) (node (node (node (lf 1006706695) (lf 107763145932836) (lf 1006706695) (lf 1006706695)) (lf 17114325179) (lf 110016824868412175078228012) (lf 9150611973642008690728)) (node (lf 14429708439) (lf 1810637) (lf 1121531563521933496) (lf 882803944261713956)) (node (lf 125906229436549) (lf 14967070875) (lf 3293449) (lf 8707908112678497615880)) (node (lf 103916265447589) (lf 130307497681093) (lf 3211631) (lf 738668410120208398))) (node (node (node (lf 900803497552822404) (lf 130854501072956) (lf 900803497552822404) (lf 900803497552822404)) (lf 55531042054213) (lf 16040943791) (lf 8265006138411358617658)) (node (lf 119859250946194) (lf 102157552558725185994768402) (lf 68726792364093) (lf 1044942877702815812)) (node (lf 101716168319113) (lf 139103322218709) (lf 3293467) (lf 8707529812508821061644)) (node (lf 1564823) (lf 9003074083391570215076) (lf 756688302966538264) (lf 8781650056275731136526)))) (node (node (node (node (lf 1106053) (lf 140747421515796) (lf 1106053) (lf 1106053)) (lf 1531963) (lf 15638257893) (lf 1144030862041055260)) (node (node (lf 11678113926) (lf 127558247841886) (lf 11678113926) (lf 11678113926)) (lf 48933166948361) (lf 2056371) (lf 9298276015816687157320)) (node (lf 14966579343) (lf 1098999269653364884) (lf 9445881521099733975230) (lf 8191020976244990836744)) (node (lf 59926403915789) (lf 53332690051161) (lf 3293515) (lf 130851279847436))) (node (node (node (lf 4630683653) (lf 120956614574106) (lf 4630683653) (lf 4630683653)) (lf 139100906021037) (lf 16846282987) (lf 8486403086197690269736)) (node (node (lf 83418980840616371454885892) (lf 8707908159957497610334) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1794253) (lf 991351) (lf 16577003528)) (node (lf 1368227) (lf 103972048137830297584074776) (lf 17249067257) (lf 129751499767816)) (node (lf 16040583343) (lf 15772475619) (lf 3318163) (lf 9445804899425009385484))) (node (node (node (lf 1122439) (lf 127554355527716) (lf 1122439) (lf 1122439)) (lf 1581121) (lf 15906726061) (lf 9371846803936382615596)) (node (lf 84122774184073) (lf 15906480325) (lf 16980599019) (lf 16577495108)) (node (lf 8412526037914533249156) (lf 1810525) (lf 3260685) (lf 78074720927756)) (node (lf 9002857885867424759972) (lf 130307766132933) (lf 3539315) (lf 120955809267726))) (node (node (node (lf 900812294652502148) (lf 122058944790596) (lf 900812294652502148) (lf 900812294652502148)) (lf 97926681115941660810297348) (lf 1144045712696983726) (lf 9298167925027583557696)) (node (lf 51129237069845) (lf 14430134419) (lf 141304224719069) (lf 76974940848136)) (node (lf 828755251310133384) (lf 1135030266232520908) (lf 3391797) (lf 6936669403027247153164)) (node (lf 9076653869361316282518) (lf 16040911015) (lf 1008898681950502940) (lf 693635712381304852)))) (node (node (node (node (lf 1335431) (lf 1062930883168370708) (lf 1335431) (lf 1335431)) (lf 16845873339) (lf 15638257833) (lf 1144037459110920220)) (node (node (lf 1812111379) (lf 129757942218856) (lf 1812111379) (lf 1812111379)) (lf 13490495625) (lf 9224480056518695862450) (lf 9150612004428334268512)) (node (lf 8191210140077751713934) (lf 14967038103) (lf 70927023841401) (lf 8559982879317617229832)) (node (lf 15906218149) (lf 15101321437) (lf 3227993) (lf 8560172032700990390284))) (node (node (node (lf 11074084997) (lf 130852219371546) (lf 11074084997) (lf 11074084997)) (lf 1135012671898730668) (lf 1941613) (lf 8265096200508301541416)) (node (lf 954862087250813074) (lf 1679437) (lf 2023639) (lf 12013633548)) (node (lf 55528357437477) (lf 6241869851) (lf 17249018081) (lf 8560136001704948105224)) (node (lf 1071961176664227982) (lf 59930162520133) (lf 3309929) (lf 8191020979543525720078))) (node (node (node (lf 1237127) (lf 1062939679261392932) (lf 1237127) (lf 1237127)) (lf 12953559225) (lf 9298226494919463764140) (lf 8486529189186280128556)) (node (lf 12416393353) (lf 15906480269) (lf 17114816731) (lf 14899634270)) (node (lf 15503532199) (lf 68725987057693) (lf 3195157) (lf 8707502790911056789516)) (node (lf 1515699) (lf 134706081079493) (lf 3449251) (lf 130851414065166))) (node (node (node (lf 1155085) (lf 140750642741316) (lf 1155085) (lf 1155085)) (lf 1026937276964864197) (lf 1941737) (lf 9372062987713613070400)) (node (lf 33537050976269) (lf 51133264076821) (lf 139104664395965) (lf 8190984947447971807240)) (node (lf 1044936279962452104) (lf 105785658228184424664186958) (lf 3440961) (lf 9445426597056309575692)) (node (lf 8120705081) (lf 57731273498697) (lf 954857684640038940) (lf 9445426601454356086804)))) (node (node (node (node (lf 872488965) (lf 9445723839029763080212) (lf 872488965) (lf 872488965)) (lf 9224227824150620029082) (lf 16712016073) (lf 1144052852273938460)) (node (node (lf 10403111059) (lf 140753327095916) (lf 10403111059) (lf 10403111059)) (lf 15638012101) (lf 16980582645) (lf 9372081019704308629600)) (node (lf 12886196376) (lf 66526963769429) (lf 70927023808577) (lf 8707601867903835865096)) (node (lf 103915460010125) (lf 17248821471) (lf 3244381) (lf 8560280119092047478796))) (node (node (node (lf 13221601413) (lf 8707854079378573721626) (lf 13221601413) (lf 13221601413)) (lf 12953575583) (lf 13429788191944845590604) (lf 8412724196293774934056)) (node (lf 14429659287) (lf 7315628109) (lf 113643749955258445950812216) (lf 12013699092)) (node (lf 88255274414894044227608580) (lf 16846135515) (lf 3252619) (lf 1071931485487562760)) (node (lf 1466531) (lf 64328745918533) (lf 3260781) (lf 9445399576558056931342))) (node (node (node (lf 4899151881) (lf 120958896275516) (lf 4899151881) (lf 4899151881)) (lf 1153027620231151800) (lf 13503516619794991923246) (lf 8265006135112823734324)) (node (lf 120409073901723) (lf 1679561) (lf 68727732019293) (lf 17180917811)) (node (lf 15503581351) (lf 105181121531399715726917660) (lf 3162395) (lf 81373255860236)) (node (lf 2023609) (lf 9003074085041039229124) (lf 3539325) (lf 8560136005003482988558))) (node (node (node (lf 13691363460) (lf 15838576728) (lf 13691363460) (lf 13691363460)) (lf 15503909065) (lf 111830139851395718072385586) (lf 9150539933640156676168)) (node (lf 1302559) (lf 121510330785941) (lf 9445872513899808129212) (lf 9445363544462503018504)) (node (lf 102266259734690) (lf 123710025195735) (lf 3195205) (lf 8707601870102859120652)) (node (lf 16711622837) (lf 57731273269289) (lf 900825483422728220) (lf 103364025614356))))) (node (node (node (node (node (lf 286739) (lf 127553281785876) (lf 286739) (lf 286739)) (lf 16711622825) (lf 13282196222757368004680) (lf 1035944469373550620)) (node (node (lf 3154370575) (lf 129757136912476) (lf 3154370575) (lf 3154370575)) (lf 15436791942) (lf 2023603) (lf 9150611991234194735176)) (node (lf 14966579355) (lf 134704470204565) (lf 140203773386943) (lf 6936642379230459625480)) (node (lf 1417261) (lf 1008928926708973726) (lf 3162443) (lf 122055186694156))) (node (node (node (lf 2483134469) (lf 103364428267546) (lf 2483134469) (lf 2483134469)) (lf 68723839311925) (lf 16846266603) (lf 8412580081105698816040)) (node (node (lf 83417800140907063963435012) (lf 1062977062656868440) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 745539) (lf 16980549845) (lf 9372081032898448162936)) (node (lf 11208532131) (lf 103972048137830297584173128) (lf 70926620958785) (lf 120955406614536)) (node (lf 1433647) (lf 15504023779) (lf 3211615) (lf 8781650055176219508748))) (node (node (node (lf 9597689991) (lf 11006574628) (lf 9597689991) (lf 9597689991)) (lf 12819226783) (lf 13429788191944442740780) (lf 9298185926231953539112)) (node (lf 1253401) (lf 1941709) (lf 1153058410315186360) (lf 12617932860)) (node (lf 6641602578041397330052) (lf 14698569883) (lf 3326217) (lf 8781695088973470040072)) (node (lf 103916265447573) (lf 130307497681061) (lf 3260783) (lf 103363622961166))) (node (node (node (lf 900812293645844612) (lf 140750105870396) (lf 900812293645844612) (lf 900812293645844612)) (lf 97926681115943860034904130) (lf 16040911023) (lf 9298167921729048674362)) (node (lf 981886983952621714) (lf 14430150867) (lf 114852675792889672658419772) (lf 5239505895649074839560)) (node (lf 128105521160357) (lf 9298167940976811344076) (lf 3326235) (lf 8781316788803793485836)) (node (lf 2023615) (lf 9003074085041038983332) (lf 774702701744455704) (lf 9445777878926756741134)))) (node (node (node (node (lf 1204357) (lf 8117414150532183326740) (lf 1204357) (lf 1204357)) (lf 12819341499) (lf 128108608659625) (lf 1026943867054456860)) (node (node (lf 11678236815) (lf 129757271130206) (lf 11678236815) (lf 11678236815)) (lf 57729259970569) (lf 1859795) (lf 9372062992111659581512)) (node (lf 14966841503) (lf 1098995421161226388) (lf 9445881518900173848766) (lf 8707529810309797806088)) (node (lf 59927477723149) (lf 70925010329693) (lf 3342667) (lf 140746884644876))) (node (node (node (lf 4630814725) (lf 122056126218266) (lf 4630814725) (lf 4630814725)) (lf 864795044787683500) (lf 1958123) (lf 9150485872852442087464)) (node (lf 117110136283283) (lf 1925325) (lf 2040055) (lf 1112492471180820488)) (node (lf 1859747) (lf 103972048137830297449857048) (lf 17249050873) (lf 130851011411976)) (node (lf 16040452239) (lf 15504007331) (lf 3342687) (lf 81373390077966))) (node (node (node (lf 10134610055) (lf 129753378816036) (lf 10134610055) (lf 10134610055)) (lf 11806492703664705601592) (lf 16980484325) (lf 8265096202707324796972)) (node (lf 10268893321) (lf 13758931085) (lf 16980599003) (lf 1466456)) (node (lf 8412526040113556504708) (lf 68725718605853) (lf 3293453) (lf 639588118806249484)) (node (lf 9002857885867424759956) (lf 130307766132901) (lf 3252619) (lf 122055320911886))) (node (node (node (lf 106507) (lf 127556503011396) (lf 106507) (lf 106507)) (lf 97926681115943859833552900) (lf 1958125) (lf 9371954901322555981888)) (node (lf 33537051025421) (lf 14698569875) (lf 141304224522429) (lf 6936606350433440595976)) (node (lf 1044936279962468516) (lf 1135028616763703500) (lf 3522869) (lf 8117261023746805940236)) (node (lf 1515577) (lf 9076870068535266394278) (lf 1026913080728420380) (lf 8117261028144852451348)))) (node (node (node (node (lf 1335443) (lf 8560280123490093989908) (lf 1335443) (lf 1335443)) (lf 138001394393243) (lf 15638241481) (lf 1135032458745249820)) (node (node (lf 10134659219) (lf 130857453863016) (lf 10134659219) (lf 10134659219)) (lf 1908937) (lf 8121131093) (lf 9298185957018279116896)) (node (lf 15100797081) (lf 1108007568553951382) (lf 70927023841377) (lf 8707556831907562078216)) (node (lf 12684992653) (lf 141302345490653) (lf 3277145) (lf 8781532961585907662860))) (node (node (node (lf 13221568645) (lf 140747824168986) (lf 13221568645) (lf 13221568645)) (lf 1135012671898681516) (lf 59930565189677) (lf 8412670153098246389800)) (node (lf 954862087049461892) (lf 6241755205) (lf 2039929) (lf 16577036300)) (node (lf 55528894308389) (lf 6376087579) (lf 17249018049) (lf 8781496930589865377800)) (node (lf 434227) (lf 59930430971973) (lf 3342697) (lf 8559955861018387841038))) (node (node (node (lf 1368199) (lf 8707854084876131860516) (lf 1368199) (lf 1368199)) (lf 141300197728441) (lf 1957999) (lf 9150611975841031946284)) (node (lf 828746454143238280) (lf 7449862223) (lf 17114816699) (lf 15570722920)) (node (lf 11745419427) (lf 68725718556701) (lf 3227925) (lf 9445372553860781031436)) (node (lf 1564857) (lf 134706081079461) (lf 3187075) (lf 140747018862606))) (node (node (node (lf 3020136461) (lf 14764703832) (lf 3020136461) (lf 3020136461)) (lf 954875284611965060) (lf 2105581) (lf 9372081002112122585152)) (node (lf 51129237020685) (lf 48933972254741) (lf 139104127525053) (lf 8559919828922833928200)) (node (lf 12550791341) (lf 105784551419033653416149022) (lf 3522881) (lf 90169349013516)) (node (lf 12953526453) (lf 57731273498665) (lf 1008900880973791260) (lf 90169885884436)))) (node (node (node (node (lf 1409359877) (lf 8707908119275567382548) (lf 1409359877) (lf 1409359877)) (lf 1548349) (lf 15638012073) (lf 8265096195010743402526)) (node (node (lf 14161240211) (lf 1062957271447437380) (lf 14161240211) (lf 14161240211)) (lf 13490495625) (lf 16712114405) (lf 9150621013826612281444)) (node (lf 15033680024) (lf 53332287332377) (lf 70927023611969) (lf 9445471630853560107016)) (node (lf 130304812884133) (lf 17248821469) (lf 3277149) (lf 8707854071681992327180))) (node (node (node (lf 11074183301) (lf 8707863086577828479002) (lf 11074183301) (lf 11074183301)) (lf 17114341567) (lf 13429788191944845590572) (lf 9150593959243499175976)) (node (lf 10671546515) (lf 6241755149) (lf 1153058410315284712) (lf 12013748250)) (node (lf 125906229436579) (lf 14832853147) (lf 3318163) (lf 8560289124092278980616)) (node (lf 1466515) (lf 59930162274341) (lf 3309933) (lf 84671925010446))) (node (node (node (lf 4899282953) (lf 122058407919676) (lf 4899282953) (lf 4899282953)) (lf 565315) (lf 13503584176538449985582) (lf 9298113875234985246772)) (node (lf 102265185853586) (lf 1843405) (lf 70926889492573) (lf 17181335680)) (node (lf 1384489) (lf 105181121517887267174711324) (lf 3195163) (lf 6936642381429482881036)) (node (lf 1564851) (lf 9003074085041039229092) (lf 3277185) (lf 8560172033800502018062))) (node (node (node (lf 112161729912964) (lf 15972810840) (lf 112161729912964) (lf 112161729912964)) (lf 15503908999) (lf 2056437) (lf 9371900862525073948744)) (node (lf 52228882915343) (lf 117112149942421) (lf 9445872510601273245884) (lf 5460875831733246869512)) (node (lf 128654538801314) (lf 123710025162911) (lf 3227973) (lf 103363488743436)) (node (lf 12953526441) (lf 66527500738633) (lf 954868679756480540) (lf 107762072190996))))))
set_option maxRecDepth 524288 in
private def p17928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268e1d383ee9343022c02781ec933f0a1c4cec2e7062d266e2b182aa917f035445f49838666260a4ccc3bb051e09aa4cbc1a7093d2656120895893270ce4485499185120a124c3c987043925ee016897a931f0134032421d812a03b406c40c389b2087205fc0bf018600624c6c09501b1262e1698080931300e403d443985f200b415e8439086e0d7c2cf88ee930f157447749858af60cd429d4983871a0d6a4c0c27712ff12a41ef497d809a00624bdc44111da23ba479c2cf11e525e6199858e92e70bcc1344127824e00624b8c2ff0929256e07b802500f1241e020827a91df0be413748dd807e25ca465c3350bc3025406d45df81a2256a2eec2cb00820c0c13d45d78196034c0f645d5813202ca2e7c3eb05091736029808a8b9301344b845c3808e23722dac28f0b6916b603789068ae70e9c46544bd804a175225dc28f11dd12c603985dc82eb12c40ba426984be09a2136c25f04d909be12f826e84cf097c133426b84be09aa256c4ad0979070e25684ba81b701cc06d40d980e603620dbc1b703850226038808880f301bc03c45678ae6159a2adc5730ab5154e2b985528b4b16b42f045718b5a15c22cbc5c90bbd16562e485968b23173c2ca42e58bae0b9229dc5d70a75002e2eb800a8b1b175c2e1458b8bae169223ec5cd08f90b962c882e48557162c15545898b120aaa2c3c58d055514ee2c382aa801714ec005491984be0a3c1db802311b70ae446d4903806e09e23b7c5370edd237e1768902899712c4265438389620e0a257c4af11bd239625788e491c312cc47048d9851e2362284c4b10a11144625885108a1712c428544c5895e1312260c4af098112fe25784be8a1f12c428740a1837e02820e7c1b9039d22c625988b087df12cc1f748af896a22ba18bc4b5062d23f62438918893f065447e441b8836127a22fc45f06f225de2e385a98b9216a22eac06f01d202542ea807892eb12e4205497383da034c0e480b08a8715f42a14965867a25924b8c0350b9704a400c43d18b5a172a1e1c3c307a212524b7c50308bd25b601f814a92d7012402581ec92d300c403e45478ae6151a036c2cb11e501ae035800d00d90546272835c829305440088148836301440d8808c92cf0ba41a54965867612522ecc16b03d9157e2ec855e92c70b0c13b4961808609e22cfc59f0b9216024afc031123d25760d581ec92b700cc031421d8376090c10e4209895e08224acc1bb0439255e0d7842f02fd2556094818292a70b9c24a49518026022a4a7c94b092915562a185d90aa925362a180608aaf173c2ab455d8aba175c2bd494b88620aca4a4c431092922ce19c88b2928f0acc216c42d08561252490c107124125161c9835892870b141d082e292830d1407145078a0e0e2249fc03501aa059403648f7859623da041c03b0326020a49ec42f056524ee094814692730b2403e4935926a01f249bc38f06b924d615680e0926703440324931832623c22a8c5730aa124be0d7808c8b3717642cd492d923e0034045492b835e24a621788fa924f026427e4925808e022a491c42f030924861a280e0923f0b4c03e491d855a246e25a84b1070924660f0849107dd16d601183bb02c216d413549178a7e160a2b1c5c90ac524560948184922716fc2d0425384a6096c0f64911837e06f400c490f9176110a486c8b50509242e16888ce9213042408581ec920f0b040128079117611022dfc5ad0b7d2416158838688c7118c159490381820c5a26bc4b1048a135a480c1db03ae0452459c39906d9163e2c782aa8edf12bc3b7480f81261c9a3f5c0930e591dbe20e88b2898f12bc26344c3895e130a2eec33701fe03622bec5d90af9175606c85d3917a15222bcc5510ae616122bbc5770af217722b7c0f90edd15062a0856e8ba317542e941d38372074a286c50d0ba1176e3f580f1101d15b625784a303fa1302286c5db0ad9135e26b850c91ff12ac0e841cd837207320e8c1b903a1132e265850a91fb10a447dc12902fd23e605488e38b0215662e4855889ff0b9c18744fd867e038223fc4ff08fe13f205ec4b5017a0b9c18b449f895e127c47243af895e238a0acc4b302b20ebc1f743e788fe122c18643e187c212041f347b385e60bdc3d948f786060da247ac09901c123ce01e807c91e300ec45c48ef91b20edc2dac583081214fe29f85b48343068416a803b00fd23b62dd857f8b9e15fa475c2d311d300e403e48b38406131a2c9c57d0bb2164a188c03d1165079625781e4840f00f4167807e83cb081c263417582ea0794287420583fe0814091430b8616120c18848e788fe122c184417589620c5c245850882e305c40ec817491cb081c26242098412131a471c209098923860ae83a707dd237e24f84be870703141c1824b062e122c28648dd811602340338065018a091c10288b491b709ac29ec57f0a7a16ec22048d984be0ae41db802304d5235e15c83b7088123562a688d38b92167a468c25f05720efc017826a919f10a415948cd8b0615ae2d6856a8423084408280de919710341ef846f07dd130e24e84c29193040c04548c780ce0194462c20502dd230e00a801100cd23060b48066917f033c0f648bd8bae157245dc5bf0b5a153a45cc2c900fd15a62a585cf0ad122de15782e2916b12cc0aa81ec91670b3c13c48b182aa0fba457c0bd062d) (ReplayFast.packedGroup 6 0x26540bf4a078852281a300c03f03961802082c105024e2372255c4b9065d0436086808e839b12ac0e649a19212268252bc4b5018a07b24ffc2d109ee22ca4b7c2d712dd271e0e58148827300bc09c424f8a32093a4ccc18f14ad261e016898692f70af44bd47e9866e271a06dc0e901b510e615484388ae712cc2b941f3856e1fa20e1c1f3038514161ce850492e7008c4b94497858627fa1fbc49707ed0b96010899884c3098417248ef805a23ba527c191149d28be1d18a2e93d30ae44f4495b857e256a29ec2b90a7a09aa52ac42914a90b3e01e82ce93ab10c44ea48df896a237a05cc0b902912a4e19f890a95230cfc1b64a8f847606d2546c16900d5281e1098a0701bd2a2e1c78a20944f00fc5134a898532250a207c3a7081e22c21ccc33907320da2531c03f14c5289e0e581270bae289a543c4db087d2a1614a8902895b0a7c25649f5882a019a4efc98d05ee15842bf8a52926700cc49948c1806a23023f4c2f313050cb6189832c8943128425f4733853a0f4c4b04577868a27d21e6c2cd053a0f3413c4569885205fa298c037052a09da061c0dd018504e609c826a8a1b0b0c0238925006e0a7c171811700c9126619989de8387126428681c28993026406f412780ae049a261c0f701ea1cca127c4c90986093a273c7e901e21d72261c57709cd126624c81b6840714c410184c2893b127425f450f8492143a09dc56902752a0e07780f50fd92a06178826e94ff13bc1b644a3852e173a0fec4a303fa131253ec2c100f129ee2bf8588926b040c4a8893494f312841d74a7782ba06d2282c505021e0e2253ac46112ee0dd20f2c20903ca01aa2a9c5530b5d272e4e580a894e7084c06f4a7180a60062505ca0b01010dde02985cd050603f4189837694df0e6c1714a6d821a24b2535c04d00cd227e17a889e94d3062403c4a67802a05641424a6585320134142467d897219f22aac0610aaa029a080c0c70716048a04ec09d02020382531c1cb028d29860c888fa94bf014c2e74a5d84b208da52dc19f0852293a52cc3d7078e125222fc08b011a03f40d3845e94af1394211890e8303084c0c04973851a25ca52ac19512a92586161896083470b540d180809173065c45c4a53857600a41344a5185860a4c13a4a4f8252084c0c14a4d872a0b8a525c2690b3e0d62524c583148f16fc21e4a4585ce290e0628316948310344704a3f85860a4c13b4a3d855a0b8a511ca2300f128ee08685cc947315fc1334a37859225a2167c2cf04ed28d625c828b0cf928ce19c83848c0304a40a745ff80a60a0a2fec5fd0bfe099430045d3883e05c2276c4f109da22721b2c365094e13e213dc04304f5036e04a802501b6174c03c4a318a821e2a223c7ff01d620a221fc43f054a111a517c4ef06d528b613588cd919a04f2515c1bd025e25922dac25f0b6928a6514877e8ef7063c0c688428a83218c0c4884e88fb1dec1df87a88487091c121892284e7150423e4143828609cc1f041c38932070a514c18b0eed015602a8284944f00fc0584a25812e02c2362c3b707721b124f7c03f016a02cc0dc89ee944723541ad4371809a0a0a1b5c36b055a0dc2462c06500ce054c4624a218a060de203ec00f00f9243e160890f00f1287e1a28107070d232e46580ad044a0d7a10ec33504392876214818294370bd44c14a198b3e0d7a50bc29905c5285616488e88b47159c2d14a138a9201e2508c2690b3e0d6a507c19701012836081892494170abc156821314130394503c01703052816011828d1351280e23384cf82ba0fba0abc0191222055c0f644cd899a133c1594a01801a00540a741b38366042c047468b853601342e7468585960aca316c0530119132e295824908d2132a127c5190472093a256c2c312050fde18e84ac87e70fdc317862d07e618aa1fbc3f708020fec34243f78d160fdc34349ff852e09d413b840d001a0a1249bc333126d144619c82b289a313440c1424b849614424fec03b123d27ee1b483710662136c29d85b90885241648283850496142a4fcc33f06d125c61588368860f0c1c4b849f78556234c1ac49f5820e23d24d5c983066626aa4f9c04307a609ea4f8c39706d9236e12f88da936f10bc4db49ef812e07b209cc8cd027127b600a817e93d70d0c21982b28b0f16fc2c349e9805e0efc13749e786260a0a2e1c04d0b85070e0f981c291b70edc46d49e5857209a24d2c36d06d2129c266849487ab00b44d243c5878a0f5424a49ab91a60aaa2afc55f1355278e2a880788b2709a42c983288bb3058c2ec49e1894a0f7a4efc2d70a75170e14185c3050926fe4df807893bb156c2d1495d825206540a5411383522572088c111022607b209fc13f0031276e0ac828693b3013c02881ec93af108c22049d5825e0ec24e9c17f0306054c4e8c2410369273e1c78358939b0b540cd8080939715642a649c98aae15824e3c0ff097927160ff816e9387043449249c187d20a1a4dfc57904d526f621384250929074e25581d29377025407484b0839f051c0a583d7039d26e64b28495084e0aca4dbc1af030926d61d9826a93670b3415949b1891e0c5a4d7c54700c125b616683d912c102e64b681ce816b02e400780b492b30cf419f8958935b0d1c24a498d81d226324d2c2b7134926ae2d3837693530bdc13449a7877609aa4d2c2f904d1)) (q (ReplayFast.packedGroup 6 0x38e24788ae80231764532815d0532004403582df01c6119c12381b4802300442ec8a6502ba12cc14c804d05062bf416382c5059203540ff83a50736046c55088af0482120c24581d109f208cc0d241ff82ba119c0da823b15fd07b628a851b0cd90476434887705f22002071c205082a2b32008c011055a0474123824101c504761568951013a29940ae84b3053207b445f806b03fe0b7c09240118bb22994157811d08ce29940ae81b5041e00440c1411d8bb20abc532815d09660a64026817d023a08ec0da88bf0b9e2714035411d94ca0a640be815d0966013400889950306086c0da88bf0b9e01ac08e812502de0e6c480401194ca0a64026801113ea23122ecca6502ba12cc14c804d0506270c49282ed02120c5c2478493117e01ac2ec81af07dd195e014865688fb1df423e46578cae01e2595c18d10891de63be887107721de23bec3b707761df24d8c5ff00a60a142e6808d018a26c45014b298bae242412a812488d7022c047800d02b6175c0fb89a0816f11ac0ae80b681cb0d24072489f806e240c13b84a9113d2c9e0268285081e019a592c29f14dd2c8e18183989643003402b89a304f12c7e214889f88620f7a03fc07f002226523c8c5cd05c60dfc2ff435d857e0d720e1c523038512fe20884bf098e12040ec83ee8edb00fc0e5814e8ebf1e443af80ed0ed90bb604682470115030644f881081430bb406080a0963b06ec52a4b1b80a60a1206fc1bb037e040c06f4b1989ee0daa0a6c1bd037200fc0a64b1782c21aaa538c1bd037e29c258ac3bb0d852c4e0c38a1c95df10a45774b11837a06ec4db4b0f833228760de81bb14392c360c9817c9567065c103417d83c2077c0de81bb02fa060c21781b492fb10a40de81bb0336060a333c0310ccb06f40df897c8cc306f40df803312f919760238b048cb70cfc4a84223837606e432e82230cce08843304223837606e411182270cb519760dd81b90cba1994112866c87970f2c4dc421780a617fc5338ab281cb026410b80e4865b0fa41fd832d050d02de1d683ee8137026c05b46578cae152a585c043059609e2583c2d1160d278e4f185c0958f0af4563455f866e157c4c64b0981ee256c46a8a1a960b00dc4884a6981de16be0138a688acf159c2d746558772195247fc3b91609233601380250ff504ee07a81c1027601e232bc57f04dd195632a862307f6195a41cc0cd077623323f7c0e91071176e2ed80ef01f61fba118c8ff04612c1e27b8a90960b063421185ac960712a4184848f07c52c0617b82f3103112ae1c984aa8c0f17ac30383fb0c11229617c82f711492bfe123812082030f542c088d30ab20be42ae8095039203f408080a89293013414c8282813f027c072415782ae056c0f644eb867e084c11a80e509d613d400b809f1292060a57ec04d053224ca268c4d11329025e0198097016e06fc0f64aab81f62aac57dc4e3126d2be604c80b095ef13dc168845494430b6c19b80ff14412bd60dc81bd028d2bce14c8a6a95e3136c57049b58afe26d2577c1bb037a061246dc42311b52bb655e8ab48af30aec4ad857911dd2bae1df897a84cb0b5c1324ac789be2b1a574c01500220192155c2ab11a60d7a4cdc06f066e266c4dd426589be108c15d806f04be0e3c199849913ee16e41328ae095cf122c27c4ae5958a09aa4c2c98507a92b8e1d082c506d92b86211843c91bb026446e4aa580520aec5524adf88462b6a56ec3bf158a234256dc4e101ea243a47ac0f500f1080e092820306d5041619f809d007e0cfc47a8099020925060838213128102ee09280bb024111162118918869f01bc2c1857b0b0a16fc29d8551088a0d3c03c49ad935a039a56cc10715a90a6e14d8a6a933303ec4cc4a13877e11124c3c0e915ae284a42ac8a70776215246bc42311ad09ce07b84df121d082e02388c0836f09cc0db41c5838a082a49ac335130d01ee01d807a8ae315c449a4ad785ae2a6a4d4c02d13512aee06480ed0151159621185648453025407581c101b208a42b080c715752b5652782130562038a2d1c1c90b460872489c913087d2b4e1ea859f039115c600688c8849b23441df818b049907de0458013016207dc08e41c9866a0be4076835a833b072405a407b833a01ea2b2ca9b0af509362728ac4845303ac04a811f024a03f412680d90aca15842b88557045202b4568c4db05e20daa567c5d9117e01aa0bbc23702ee08ca54bc03501aa2a5a566c15302dd2b2e47684449593108c24c4973856e25ca01cc03911710ec609583b093e30ce44f84ac78846110a562c5830b7e10fa561c3bf0a79070e11381c295830efc55a4abf837206f40a64abd877e0edc4264abb8aae029a4d3c02d05ee164a066c02f134d02ce0dc81bd090a12441ee814c812f00cc066809701652ae6094819114c52ade0c8892a956b108c29e460183221802559c8df0031001e00380ac956316fc2224a0b832e282a54dc073153505160d7862c827f051409f4aaf837206f40a74aad852e0fba555c8d500f10d7619a80f106b92aa625984b5154f014c1434aa581ea0bdc551c0790af209a22aec3d50aba0872550c8af092622fa54fc3d50af2256a54ec4b3050d26e616889b895370cdc29d4951837e06ec07244fd8206254427e4a998252265254bc16500c526b61a489ac952b011c49949958306) (ReplayFast.packedGroup 6 0x23942408473116112ee269850885370efc14d446d805203ec4df43bd82a606d21bec0290582278c46b410181da04021b8c2af12e10d8e4248309910a05843934305853a0c4213fc48f09120d2a122c48f09020c22114c8df04fe006209ec13d01b5043622582b281b7043406d87d6821b043451d889281b71e3c06d880d01262bf4398410d81b62034086813d0f1e0aec15f8875121a222a112c2cd0a610436440810d11160e3419980db101a2bf450a87310f1e08a4112887500820b0c4b1809305c61f5c1be85fe844b036c4068afd0e6228543c7801d05e60a34112422981b6203457e8731142a1e3c00e8289052621d41798225942203c441b80930fae070e02988c883270844513410d821a2264095c2971285043606d880d15fa24343988875021a036c4068afd0e62243443a828f03261e3c00e83a1058a1b7c371812b05e20bf41828a53137226f42c284890566154419f8363106e070c43380930fae014c31682ed0bb2022a0e1c6df0dc603bc534807910a6061c52c8454825710d406d880d15fa1cc44868875051e064c3c7801d07420b1436f86e313f20dac1b4883709da13dc26682b112ca219c11280ef00f2152c2bf80cd10a604ac0ca89948327036c569413d81b6285440640db827a036c0c941b781fe157a06dc13d01b621d41a6803701460a7c256896309520c341738370827b036c43a813d11e61e3a09ec0db10ea0b0c09e8a6f01b621d4161813d0e62024c17187d70bfe26c41be8496827b036c149887481b7091439881b7048a1cc444080c9077a1e3c06d888b048a1cc411487d7127200ec429898b07420b4c022802d05c60a5c44c81c3129a15f4468813c877b0914398822908d90ed604a80eb015108a6122873111020a3406482f701b6222c01684fd074220dc1c3878f14da247c496898b112600ec07e8187066e214c11483b4870f025401680e911f2294a122c0db03272a2444540db8326224c12280db0f1e28dc0c98893048a036c3c782c90e620ccc17c82b7005a06dc1ea858111a60e1c0e483bd14210e1e1c582e283270e1c1648a6f0976064a25ec2c914dd12ee51b878f0532036a1dac19710cd09161da824501da0ef607c88371416219a122c289048a0f520c9c73103261cc408682971131064e1da8475032622621dac78f076a0e1c44943b585120f5407b82458b02234c17c82b71306220206dc075048a036c53743878f1e28ec3eb80930e62036c14c8a6e848b0914440429b831a195a122c89306661e3c07b82f9057600b41c68a1105160a3444c873111260914429826182d200d414d42458f1e2204566818d08ea2272112c867030e0624336885309d207c62148a9881cf005c07340db81ee0b0c163887505f2036c41b824509761cc454f81b7851a220206dc2c310ea0be4163889d073603dc01282af0dc21b7419a809501b6061c336818d10ce214c3bd88fb041a00442f087310ac2155c2bf80a900ba0f5206dc095066a0be407b8025055a0afc4ad865701b612f42a4854b0a9a0ef41df83b501fa155c4698387015202b41af8313044a07c426e8261036d09161cd86df0dc6041c1a28389053229bc163889d0976195c1db83bf1132214c460893f002625ac12280e689772274336818d10ce2b64429437d86fa0e6c42a811f133a07a425d84a90ae512ee18884ad0f1e1cc404985cd0fad0df617382c30dbe1b8c4b689610e660f6c25d837d128e11ea25dc043023e237c13f85ca8327070c16481930106214a0c9c8e9101a008c1478081032e061c43381c110720ae409ec19b113904361f8847b113a064c09e810d03861e3a086c9190842024c08687d708ce18b20c9c89d07e211ec0c381930f1e0634429892b08db024c3eb4193830e0b24040413d851e22741db88d90b0614fc20584b70ad616fc25d83e907e211ec011826300b2246421f8421021a1e3c09e8931113a0fc40b883e10caa214a086c0930fae06bc497810d08da005426b8922827b22740c9819710a6219c09e84e50382222c569c8eb1019070e0b0893110a504de2008137038514d629a84be938b15043bf407f833601fa14ac2cb164501a601b8295009a01a22d1c2b70b45147601b89c483db14740f646578576195a566c2bf1611072615b81c8955b0adc5694a078332281a53ac15d1559170e53885c2926b0adc49a4a4d858a2932466c0291199082e150820a91df0adc4774855818a215222fc2d708bd269616b8a748aab007c2aa49278562269247bc4d30565151629f854488cb119423382b3050e0cec18b45d5867e0104181892711ee045c2ea4aa1836206cc4d04a41858624f21e5c2c316490f061e083ca93eb108c2c389d6938b0a7c2568473164d270e24784810619241e25784a1120d2556149894292a30b14488c92f085e06bc00a82b3011e030c491490d860623160208a3e89a304a4268420188ce290208fc28100aa267206bc11f0242080406b485586fe26723bec4df09ca219a080c02d02011dee0c889548cdb063c44e45d983522ca2245c48b0bb1092623482490a15176643582f50ffd173e007801300cd15063bd854089170bdc179880284670bcc1c9864e84370eec44a420f965621c2102c2f705e61d8a0ffcabd10a900465328299009a0a0c00888c1006a24fc03280671222033c486824704920b7c15683891406))) (q (q (ReplayFast.packedGroup 6 0x36c0f081df036a2bba0b6c0db02da07540f0817308d229920b6c0db08d205b40b486b90d56024c49886b482db07840ea8a6502d911a620a88fc87eb1b0c3658aeb0da50d8636183bf0d9505561498310828312e4367413180862afa06dc46f0db211bc27d85ed08e204c436b848508e6124424986130d8600d40c880db07ba0504161829f148209dc171806b06c2034418640db895a036c36585f902a904c623881d5090a11cc260846f09f617b424881e1037a06ec098816f07be12b4307892308ce11a436b84ad07e60fd417080db0d961b3c56e84b909b6134a309cb1102f9183e55e86c50dc917e61db822089f728dc2f64221891a12140ef81d5037606e410f84e104ba13ec3388663044219a22f6c471092212140f081d509261aac58886d702e61ae423780930db21ad450a86bd0bda0f7401e806d061a28fa2f6c5f10d860ee42f645f180762afa2f6c1b9162e189431181c1032e070a2b5c7270dda03dc3824543879e1e221a8c78f09be1e2a0e6c1cd026a0d42298c0ed0ed50d5e07b829a86ab0b0c13a43538a8615aa0e6c1cd06a617e4329435386ae0d54327435186a614c41aa83510bd50d4e31c864106a617c2298c5310bd917e61a986508bef03fc2d145f585b2266a2edc6ed0f1205843bb45d985e60be43f6456f8ade03c407687688adf1e8c074881c8ad7185c30283510c1d159650a87848abf148428b861a8a87150c1a983550d25150e34883570d2d14c631a83570c81147615683888a1f146c30e44058c22184c28a861487f30fe420285db01ee1fba202c3f90ebd100e23e879487ff146c29086a487f30fe41ff875901e61d8a1ffc0eb0add0fe607a85da87e70fcc1fac3f907ea100c1ff864a87f310141fc83fd0c89101632184050d3d134e35186a10a2e1a52267c0930e5110e607c860a879b00944cc41cd8bee17e41a885f4827f04fc0e64349803e0bd455d41c3838621644798155838621640aa895510b908ce267828682ab1dfc15f81550e42007421c885f10b608cc3fe80f701920bd450d80930b3a1f1c2ab80a9012a014c46488268467070c42c82c30082216c0aa872106920f34430829104660b8c4b683a5108605c4433890702c212e431743498efe0d2441380f10386216442d81550e42134c43181c310b20b0c0aa87210efe007414e84710e660b8c43289c5074a108c2b5890e8693070c42c82c3008210e41a4829d12c609e4206811e8693216c1a481c310b2055439084d390c20a44149886305860d3417183a510ce11fc48383c589be14721a4c1c310b20b0c02086c90d8e08cc4b1827905fe11241e28349136508ce0e1829310b1070e0aa87210466216c0aa87210386210c26987c71262157a269c1550e4210e442f84d310ba0ccc01182f3056e0e3450880530b9a232407e88270aba03c43fe8a150efd070e0aa87210872217c269885d0666008c17982b7071a284428787fd142a1dfc07888270a62070c3e345318efe0554298450f82aa1c8421c885f09a62174199802305e60adc1c68a1101ee2ab4064877f104e164c49c8571062600343e38283008a0a5c2a144d382aa1c8401184d30efe23ac48f87fd0076210c28787c7008a250c42d8289052e032417b85438a862182287c15509a61dfc2e681090c5a247c4c58187001a0b4c39080230872250c2328289052e219443088db139a218a269c1550e42134c16283a1057610e442f81550e4213f4171882700a6173431682970212218423288650aca143c431456585ae097c2b288d8887310e40aa8721142a1dfc0498a3b0f8d10e63fe839b087221642e5c2c305260b8a269c0930f8d10e621c81550e42007c51d87c7008a216c06482f709a6218c23a88610a86210c0d0855e8a870584274c3bb09af01842a1826c89a728ec42d82f702aa1c8406487c7008a10e400f89e50b0a151c04980610efe12f414b886102c2135a21cc1550e4208ce146885a82ab28dc0aa885b07960e6c42c843905120a2c5268a6f10c22174163804d15fa11e4460830b10ce06944e2823288732a2451b877f02aa0f2c42c839b10ba2bf43fe8a9f030e0a6445b8a6f0b96004447d89c482ab0a640aa843910b200dc535443990b610e4433815510be0e4426987fd053201ac06385d9051613a443045d9946e1dfc15d804d13ce269a269c15501a20a640354155853205540b48861006a10e44338a89009a2bf4269885d00ca1ff4141885b05ea02f451f8a3510b1147625c868c887311dc4318a370efe147421c885882ab05542ec885909d328dc3bf843909d117660aa8419095905562ec815514c917664308299009a24cc3fe884302de075c06a806515d200dc42c83bb0bb21f1c5068925104e03f44a1893510b91766421886110b20eec51b877f010a2a2421c885d10c615e42378187036a15a22e5c2c714dd0d761c984df06b915ce26f893682730eec0b081388ad7137c433455f81261dfa298c0930e41143e1d0846f10ca024c3e3847508ee2184433862d1476143c42d885f09720e44281869b0412128410144ed830e0202274c47510c5137615d826a8873217c21c8a8910b910e619982bb00de097c026829915fa1ff417c80f70536210c460803510c2170c1db84dd0f8e15e42bd82d9087214ea26ec3b711de2bf43fe44d79262210a080c2b70201134e0f28a6515e6) (ReplayFast.packedGroup 6 0x2bda17fc2ff01ca0f0a1a5c4cd06950d6e17c835a8c37060c123812d0369065e0cb891082a303ec0a840078aae001a30bc9811205122e254895280d3252453284ad060a103c05e8068823b122c08e413388e604f2005c13300151146256845106090e5616283950566252c48d850a8c2b234c239835d0279184e16089d68c1f0b8c1d2847a85030b0c149828316420a022fcc2c505f60e622f8c18b038517b64528b011029178e014802d0eb5170604987ca8b5f024c3d7458f90d221f41df88468b130eec1df889489f700a44df41db83b607a40b9424f84822952113c227049d04ee015813a891b0ac44824397885212321b0c2bd06c109d61cb827489bb009427d442d805213721fec2d3141d0e661628398860b0a7c21642eb85d60c12196c3fd06590d3e15e834e8ae70adc4c241f781a607da298c025130d04ee0c4813a8a4700bc41c4515856e2842275c65b09d509ce01282728a170abc49341058cb6041227dc18f15bd107620e84a089a7024c389420f841e1e02260c577105112ce049872286430c7c190863e868303ac15b802d0681124e05187f489230abc44f443d81ea16ba17dc33906020bec21e40e78852084c0cc80e70305123610981991411121e15b8333071e292a242c2b7149511a615b8a1911dd119604987cc88a7028c298878483f7059401a806b118607ec0a3423d9472162211dc23d0476023a228c9c312fd02464ec8090887b27ac4a7421b8436213a0bfc18702fd10b601b8962883f0edc1458ae486df0cf4266836e87ff072c0c88a5c849714e4125812087470e8c53f40e9833215a2051c0e901ee20b407480a315121c4a1fac33115e22b8a1f6c1911251028e04980a287cb12d4259828081470f9407480f501460fb43df83f1058a0e8451d882700a625542e6862d021211941f98ae306d60cec1878305090208ca1f9c4f709de11ea1f6c3e5058a03a41d082e3052e20c21e0c1990852242c1e08af687cb03a407b882c87c71a6c34e85230cdd0f7e4b282fb085a1a121e0c33b07810e062c088d30b0616fc07c84e506be0aa421e43618666137c4e74349825a06a42b44341812a0cd417c83d50af6160445e855911a6232a0f1c1e303ae05ca182c381148509d619c8a7e84bb02541a4422f857a137c489857284471df4349421585860852110c2c3122108561498148841700dc59341b982a606e40b941df886608543bd41bf86820aca0dec29312d906e60eb81b4830b015c1f6828482fb0ba4186414f85860a7413c414d805203c419a8a1082931e444d840498292012c0248ace829301940338163117d050621182db0b1d02ce0f081d502e602ca098c3a50279025e04b81850db204c4361818d029904c60a086d7030a1b6404b8187037a06ec0dc817d0292053c500841f026105f60a086d7030a1b6404b8187037a06ec0dc8419082e051c006813180761ad40c781c302fa060c157813105c60464045416d84d61a2434385830a2a291a0a0c097030e28740b683f1012e061c248848503c2075436c818d0d8605040b98035155e05f432e83dc830b2c4c04b416d812e05360c381bd03761ad40c182af010105062488485037a06e40a3814900860f72098c1bb037208ba06dc02911b5025e06d8141012e1ad433380db0282025c35a897d01b6050404b86b502621aac36c89310d8600840a686cb041614f20a6c0db0282025c47986b482630ecc0a686d902620c4436583bf12621b0a098c1310766107c14e85f106c1053624281e103aa11d423b81a111fa1b5c0b984c1037e1b0a0a0c6db091a12140f081df03aa06ec21186d908ea11dc52a8a1d161e23f436b850b027a13040b786c308a2114c363825d07e60b8411181bf07fe134a04bc16d01b61244246848503c2077c0ea81bb029a061432e86cb0576025c22086d908ea11dc52a8a1d11fa1b5c285813d098205bc1f1845307e60b840a084d2812f19743658029057607840ef81d5090e06e42dd85c10afe1544137807905e2025c35e80e9141a1afa0c2c14d00de036c36d848d090a077c355801d030a11e423a850b027a1b6416084410b72088436582c3053a29bc4a186d509f21b4c28184df0bc61262110cab504170a3436741858d56053406d816d092212140f081d511fa1b5c0b981850d862c5c11086d908ee04f4260820b0d9e0f8c25c864484432464365820b85262c6a0c2cb1d0db22464365804314e105360b680db090a07840ea81bb029a1b6423a847711fa1b5c260818502e606fc52a86c2837f0ecc1f983bb05261b2a0c2c65d163a2c54365414d82da04c40a6865d04160d820a6c13108f204f416083b30d5600740c2814d0d860efc36582c3053a09d413c82f100821af413986d30cb61b3c35f80c9012a03a44e58078829b06e40a681490d7a2b6c0c881c2830b036c0b68469083e2c6a098c3b303c2075436b83b9076e1b0c36584ad02e604c20b6c0db02da1b6c35c84930db2108c0df86ab030a088404986b484430ecc36c85f10d860f7c1df83050d95061635c84930db2036c36d8423037e1aac04986b503c2077c0da8491090a06f40dd817d030a0abc58681970d8e0f7c23c813d044210341f28417007a09dc537811e87bf1aac36c8491090a1b5c48c86cb07be05520dfc0db0db6124c36c8423037e01342e48661160a1af454483f48927)) (q (ReplayFast.packedGroup 6 0x1b42b282c500da23ac22b8afd0742250c063810508ee02243a787530eae12e44c987510a060e4426a841d0412080a044c6ed08ee0e8416280450f0604f4086876b13261e1c1c88997011104164a1828915fa2434475878104be0bbc3a986b30dce1d541db810511b2108c15c82fc85df115c23d88eb0f1223ac3c583b705b601c44a1828911d60c24177878a86130b6c038825f07422bf435486f9020a108c15c86eb04ce1bd419b823d13ea0bc40c38a2f09a10bf63a582670af62b5c3a842ef84be108c15c830911b1099e15c82c5073222cc17884db1492099a136c39905fa0bba063c06d15fa243447583f50f021e244a185d308ee0a241d088eb0e9a23ac3bb802f07761bb402281610f0604f425c840b0b6616dc2be854704da018417880c704060c82201c39114410fd64a1828900da243447583f50ef21e043a6807105b61ddc1da878a87eb1d4c3ca884d0f52100c03882db076b097c21182b911a20c262c1857b0b7e0fd429d4225812e08920cdc3cb00d101b622b809700da066c11288030f9a21dc442886b023a00b41458a370e4e032402283b50c720c2427443b591b2236c2c281870a8e23c41b18060844b0554140803d147e079e4e18224833701b43c240bd819201140f3406d812e0ed4544806d123e262c1d089430076066c14481870036050c05e8aed101222543e9887d0e5a213c17b8045019216240b084d6817b05c43ff87c910de1c8c434884510e2011406483b902c2132431e85e906360c7431d863705ce0bbc05e43b5858a115c54483a112860a241da84770eba1bb43c187890e9a04f402284b9021a1dac26c89ff16321e1c250850307221352086c33f021a2a4226cc1c30192079c2aa8776876b1d344a182890742255454482c508ae01c416d875d0dda1e0c3c487810f1611ec01688d901920bdc12f842305720edc2c18581047a16fc2ac833115c20e8c26d81c315220ed43b544d589761a6a264c161077201842a2840a88d720b400b81c2819b00bc06682690f360bcc3ce440f85a62a421e1c1c309b204f2154c18b05f203e4154432985e60ca2102c47d07c2081427343c18eda103c53140b98252065421482d10786115427880b8839f13540e7438781920e1a10cc1030992086423541f7811600340fb434983320f0c1e083491345015e214801500ae060c4e885688aab295424f890b04822562102c2050ec20be43cc4553807e2572287c0ef0e2513461b5837109a113fe0c58adc882717c41df850e85070a1c209828289e721041dd882489cf0c2c33d44a7802e19a21ecc18f0aa50e5e04a80ff01b2159c51043478042007c3fd41e782c2079a156c3391279091e25384fe8463104c4ea41e7812a03ac0e0855483af282c0e1414b869a114c27340e191be0c5c1a380e0825f2acc0e1412d8086127c1ec8195025206e40a540e7842610a41cb8a0703060bac00a89da802f2c3c0cc84290302084c0c18017025a04bc0da8a8f03ce075c12380e7135a0ab4279823108a90aa627282b7077e27a4325858305522ac2325c2b7143227a22e4c2cb0c9513ae181836a8143172410c80a089b313842718886869f0d3c4f44323877e13620e4c323039113063ff80f10981027e0c8833f15aa084c04f8a4f09d610c408c850a81cb11fc07284f8849f093c53b4323864602a2320c25f05e60aaa30cc107024115ce1db84fa88db11b44ae456f85e612121cac28b0729157e0c68acc8aa7009447a45198d161e22287cac513d1090e12181148a130bcc4f4859f06b113560ec81b483c3078412e448b816e0a1a1acc333057a0e342728358874f09744ee8a1a800f03d4003438185f20e041ea42cd874e25fa112c3e70915062615f818884170b34542820b0449130e26a84c30ecd135605187a101da1dca25dc4bb0a121354159435b81ee256c46a835a8313009c0c48aaa81130b6c07f8a210aa60222261c81b01e21fca236c49f077b093c1de435b856e0d6a213c4c30ca10e5615e842682a30af40a842ef86720e52039c07308d906ee0dd82ee880b0aec20244b5857e1902245c4b509150ec61e383b082db0ae40b642fb85960bea26cc02f14590e0615e8380883f0ae420f446d84be15ca1e0cb0f0781082e138820a828301c40a0414d857e053209cc28f027107ee15f846c822b02fc08a417383ba07ac0b94067806a019c0fd896a85df13641778494836f0b640db44938ade124c3ba440580522a8a1f1c4050abe143c30c4127807e026409388dc83db0f8c0f686990a3219aa348c4b515391a161dd866e80ff0b5403f467181f210f2337c2b711de167c1ad446985f211a2336c28b0cc5199e07b86668cd306240e140cb807e072c0658a248ccf0e3c199843d85f200b428a413b9202048a003c1c1087a04ec003854a8cc70eec27dc2bb09f5198615f833501e2288a32ec1891549195e08184c88a0f043c283465581320062329c2f30a2917b60b0884e818317b406041e1939208720eac1d503c205cc57a46518e0e03ec385461d831e070a0abc0f10e2502460ab8090884f0bcc1db8266884b109c30e43b1884a0ec20c0c42903320602327c33f127902b604a80eb0159192e19f83a28c871f2c17987cc8c8303ec57d463f809606d231cc88703422122311c259027906760ce89ee8c3b0d0c159419f833e271a1e1c4290332) (ReplayFast.packedGroup 6 0xb1c24f819513d606fc0dc81f114b2067a044c089018d0b3604b800704c2013401a845707360a644a48a6515e62a5c5378a3d062a22d4163850508f509ee4cc81c284e7133427c423f894212bc13d423d85c204820d2c2bf059905fe003873308ae0c0c02a414185ea0324054410f857a0502074c0ff03c102a615e84e501f20d7c2cc859d0a76155c00480a881cf097c16d807108460bf2066c345119d001e0d280e9019a001c073810f02fe0eac259847505b60bcc3f581b784be009c211818d077e0d3a0bfc00701ce043c16d8479027a0e4c0bf81b705e6252457e8475062608fc1998503047a0dd440485a701ee166c0f9423f900a0d5c447423d804e06341328ac0836f21b457e84750ffe157c438417f88f204f41508457108a212c179850312922bf423a81750616213c132867e821f203c43582bb08ea09ca073c02b0f020adc23c847502fd001e003810f0966203c1d58371099e0ccc1c683f505e600a422b80930516053428a871301f6039c0e1410f82e200ac3c385db0f121ddc3c086ed05e60e3404483bb12e6160c29f810f074a0c62087c63d160618d2003c457021e06dc00382f3047a0b1c4a48a6505322bf423b82e3061614d409e8175146a2234403850301ee183211ec23d05e600a415d825f00e20f842c4829915fa09bc185857b0cf60a2c4468ac9112908f6179802910962134199838d0516145457e80f70fed001e0db80290576115c442884911060eec145842d0af622f414c8afd023a0c2c401867b1376001c23583e0836f115c422886b10da0e3411e894915fa0c4c3ff81b7159a129c414423d90da21144388afd031a2b343ff410f85b601c401587870f121ddc3c08333071a0bcc1dd828b005e097c15b826b047a15ec211858b0f162524189841a819b033407481a5012e043c11f84b3101e0eac194857708ea0bcc049872d02ae0a6a194c2f308ea024c2b5829b0e5908fe16d80710056083e3c086ed04be0adc4b9857b041e1d742bb876b066a14ec21184750f15083e4b985810b2a1564146839b019209743b58a1f06260ca4091c39305dd043e1cd82a108f211d4171813d056a2474008817f041e09cc1798393010e00cc0688049021e147411f8122810f0c2c32c80870c3e041c0a5860284e721244438423031a0efc22085bb0afe2bf408e89e8841f21c4422886b041e108c13984df004e1304487417f80561ddc3c083510f160bcc21189e9077e2922066c0e9034a05fc06683ab101e0dc420e85770966134c071844f85160a3439540e385e605341c980e2883b0dc440784b308ee04f41c980930e561c14145865d155a070c1dac9410e250dc6049872b0e5a1c8c145818d01b5033616d80710056176c3c487770f021bb404483bb04be0adc01782f3019a01142c185850a7e151c03080c90eba15dc3b58335047a108c3c5847706330dc4205417f87360c640bf82c7142d05fe0bf83b50736115c1f0829915fa0474185847b083a21c444a8589051619ea20ec0271332070c12c861902960a6c43788ff0ffd0ed6435888507760a2c14c8afd14de047418582c707c219ea0bfc39b08ae2124422884d057e00a4179828b04d216142a8829915fa299c53788b70fee00440bf895a86331e243c0828b05322bf453782c7040903a607481a506060c6404b83b50756133c407847908ea024c09e818903860a741f280270e5a108c0c684df159a243c38281570807125c02082ff029d03a60d283030632115c20183b50526299c14084cf075610741c6831306660a4c23b81e9027a0fa42818189134a070c0d380e8883b0eac049872d031a2b343828041023d106e1ba850301c5100e1da880e8633100c23a802b0f0e0e341998403053a0b6c3c5842308f204f41a8850303d20fa422c85c50b8e166c2d4859706c20dd418c8528880700ac1da81710dda115c2ed87890f0e0a441c68403074a04f42818293050205d431944038f120a441498628876b115c0cd43ab81261c6a1cbc39302790dc625c813c86070b0c1498a6e859b03dc50d411f85860a4c51f8279059a047a073c19901cd0bf653d89e8834b04ac1cb834d05fa024c0d2837106062bf4162872b0e460eec145842d0af6162c4c9842905661ca419f871308ee100c09e4371834a0c0c57e82db00e21cac391872d05160eec1da430395fa1c6a0d2c3a109d6177422784570bba0e8427589e107560c0c162836f06e217541f981a51329104e2b684a101690e5e095834d05fa2a241cb83f581261caa1cbca89069a0bf41cb80930e090e5e1a682fd01260d3417e8a8907ea1c6c1d0841309ee27fc5838ae308ee1ca40518713066204f41c88396882719a40e180f50cda255439143f581261c6c22b872d031a23fc1fa80f501461c8c0e185c908f50f6616083d8831f063c53e43f5805e0a2c57641e9850a047c0068a3e80ab0a4c4b08043050228fc1e482e7062e07a41f78054864307f420d893a81c711dc09e406d81c622c2015c06d05fa0c844988877142a200c51b884911e60b2401583f5034602040c3886b0e4e221c1468ac087eb23cc4248a1508ea11e44358887023a0f0c209432185fa1e12184c2b914090bf6095806c85df11e409e4203872212ec3414105852e2932056c0eb015a272425840c78dee0a343ca408981120a2c14786f281131e4c14886f080db)))) (q (q (q (ReplayFast.packedGroup 6 0xe6412388b2819b11c422740c7858a193a05cc28b0a3102be18682e9148102a614b83e50805020621481990426060430d8a0680e70b1c467406d9176184a033c4e1121d015614982c3147e079c13c40178e66010c1498055147e0f9417d4007802e024c003405781321ab40c981c2800f115c042806d002e01d400380570102005c05c80a9071a0ccc0428075000e01b40398457093e021452a8241036a056c1278075069a019c382856b132210f2054c085002e01d4003807308ae01943944081802e024c0408085002e01d40bf8722811315ec529401780da021422b80c7002e015e01f82c70852065452a849f025211b412083bd078e0f5c0da8ab9028e07ac0ec815b027e06ec15940178172015c1c6808500da031c0d0817f002e295404482130f021d743b5828d15590226063806d0172015c1c68333010a06840bf80170f021d740e1828d0ce1015e03680c7034201cc3c34017817201b40428457018e06840bf801700ae1bc4179803f032a295424f812908da090412783bd079e0c842a181b5028e2ae40ec815b027e1bbc32a80af0dd603cc3034057818e01b40d08017010a115c0544017818e02e40368073010a115c0bf80cd06660e3404486f10dd217dc37586e9032a127c02b8017049e0a1437782890ce10226042806d00e6115c033c035032a287452a849f0252022412083bd042606d408a814703d608ac11e8066819b115c03286f4818f01b404289cd000d02e6042802b012602e40638726817302140158075000e01b422b80b8818f115c042802b00ea001c039806481730b1c2148195143a295424f812913a6090412781b5076207ac0ec80b907ae259415940a98852065452a849f0252274c120863f0bbd0226214819514aa127c09489d30482073a036c0c7019a02a4042806d00ea00ac1798a1501120ccc1c6872d051a008c28a880901f203a44318a0b1065022604480c7819a02a4042806d00ea00ac15b82f304be0b6c0388423018e0ccc1c6849901ce27dc2bd84df12620e544b9884d08f21c7a063c06d12620334054806d142a021403a802b00e6031c39440d784c60f841a680d6818f20144258023018e0aa44178a0b10bd033651b806d819a01b43f5810480cb00d41308064820b1e2c066c085000e02a412f807305b601c421182b900da03341a682f3020a133c4d5849901f615ec4b980970ad6070c3568157019602641088126820b02a4042800700da033417982b90846097c03982db00e21e1c199838d093227dc2bd84df072a25cc37e84790ded0336042802b012603340958726819b02140158093019a02a4042802b0572108c12f87270e561ab414583b701b610b430e857b15ae027c38940cd810a00ac03984ce815302a40668870815302a41648081019a283c042807500562854039872310da0ccc498842305b601c40df87ff0282070a066c8f3015302a4042817f0f0102a6040808502fe12ca044c073111d020651b806c80ff0a84546406d810a001c1308085000e00d4039845700cb0a64026894914ca2bcc036806480f70efc4f4818b159501ce10c808900e60b5404e8425034610a403f4073811212f41448219013a285416480a9010a01d40158073141e218c03d89730b021564419825d101101ee38783410e2d01ce04484bd05120b240428075005602a415b82f300e601ec45c80810036061c1348aed0b0611e42df8ac7027901ce2118089097a0a24054808500ea00ac50a8219013a0adc12f82db00e201cc4b985830af616fc29d8335019a070a06bc47f0445033615b84e5049a110c0c388f1104101ce389842305b601cc38240a9811202a414b84bc8153022410c80cd059202745078931142a021403a802b069a0b6c03881c311e621c43ff811d037e20a421180c9066a02a204eca150736041c1a2809d01ad03360448219010a01d40158a15069a115c11287228113067c23a82670432113c04280890126099c08280850112067c07182c704320334389419f810a022413382bb04320b6c0388105033e0b34146872d084609ec2bb81570e260cd432084df05dd09ee042808904ce0864166828d0e5a04140148705018e0ed4014827a859b02140448267020a0bcc10c8a530af6024c15d825f05b601c439684230a760cd438985770e0a2a7c1da861c833f099c10c844f010a022410c8267020a0bcc529857b01260aec12f82db00e21cb4395842301b614ec30e833507690416042808901260214044817f0432067c082872684cf0864042817f09660222111cabd044508660428a370599008601084c8821b0b44086401794b6005a073c2b901cd037e06f8218841f0ae4191409f8cb6027a0f8c209082507a614981e8839306540f841bf80460d1a0dcc30107bd067e25983f501261c9c19c819f12161cb20cfc28b08460edc133410f873600d40268af3053225245328a9705c628f418a82c708f6141447e88b4818f108c17982b704be0b6c038833500e603b404a810f0a76156c2cc81c8811300ac0bf800705b601c404b82cd041e0b6c03880890f021bb4022802b0dda25cc2c285470b0216542ac858307a215ec011839b05e60adc12f8789018e15dc08383451282287c3ae838903860c4c064850100c20cac20083fb070211844cb878a818f1bb435b802b08ae1dac19a825d0a761d7421084230f16) (ReplayFast.packedGroup 6 0x15ec2c08585117a15642a38087008a202c428883501920254055800b00c1021e00780070e221c643a18095096204c40758736805f038406b800f000e21cc003800f1136046c070802f051602f414c8afd018e0e6c5378011010d00be070800f15fa046c05684db027e0e2c1cd8065024602f4199802e8237046c0704123801e001c44840ad815a047e007800710e502b6056800f000e226a03fc0d100fd02b6070813701c2035c05680e102360504144828b05c6004408f8087801e001c08e8889112e048c0434141815a038408d8137027f035c007800705320b8c45b80111016047444480f7153e0a6c0c388fb10a104de57e80d6823f038408d80c70179046e54480d681c3003c003878c815b0e6c003800f074a0e84056800f000e0e941d082e108f62bf44a48a6500ca14d4206841500d603540678117023622bc070848309860744439830b017a17f417985eb0c12182c30281370bf502b605680d7801e001c049872e818f003c00380711122056c40540bd801e001c44440ad8f2e1bec14687a10f2e1bec3d587a70f5a0bcc0118014801f11bc007402f85e6121401785e2801f003c479800f08e602f40568871018e12f41448a15146e027409e880910660e4c55640c7817a003c05682c90736285444380c18672039c2318a32815b003c50a80ad069a0c2c05e80c1059211cc49c89690262218c23f80c71022228c27180d6818f02f4396828d056e006c13485810b2a00340078473142a02f409e88090192128c2558894815b047c0078a15017a031c0988863027e228440c8857115620f4580802d012a0704056413f823e003c23980bd12be0e8423883e110e205c4447813d109e1cb444a83910b12058431e40c7817a031c44340bd801e23cc23880bc81af0bd421c40bd817a0d340078473027e2854185811f01ae0f8423f830b023a0f0c422886f07721a4a06bc2f301ad04fe098800e817b047c0078473142a10bc09e81310386138405e830b08fe2124401886b023a07041df865f03a61a4a05ec2c908e604f42708a1512be247c08384711286262c00d8289030e04fc42287ff10521c8c05e886e827f107c27f884c82630b24507411f9262003a05cc2f506b1005626f8486801f003c18180148097120c573401580960054049878a8097005400780550e5900de1618037053e050422884910c2e0344499806b009605bc15981f915f209fa00ac00f028e003c09f801500aa133a00ac13f012611cc09e8015001e015409f872b069a07a423380b90e36047c0c683b9008215ac11740b989be0a4c0218961147e0ecc17883610b4216fc21f83ed0c390056007813f0126025c14983e500aa0b0439383a1121a005438281310e2602e438d40559512015209fc471027d051e1f581e8827f04fc1a6800f052611cc02a86ed069a1e2409e8351052212e40a381710bb618c424e862e828f0b0c11f89610d1a0f6c1394055812e01520a0c29f128504fe09f800e802b196c00a413f92aa1e12099c4a1095e2942098c29300862c2c1e481b9147d015601b8afd00aa252205cc18d0fd1005616589f9020e10ac0dc400f802a003c05c8131096603fc1448afd10de11cc0f2886b061604f43ff811d097203dc30440ff8512250a05cc015001e02e407f81318d1612ca07fc0ff0965045646a815081ff2bf414c886f08e603360f2830b027a047433e40b9802a003c54484b2802b1e04007c00f0126005202bc0f9026500563c58015001e011402b847107360ae4011828d00b211f41f0826b0b0a151c0b885db00c218f4192831f0c8a18dc23984a080af11c415c8015001e008c146805908fa0f84135858111a6015c17981710bb61e1c1c68361026218f202bc78500b20e840b885db0f0e18f41c88132802b1e2c238800f051a00543c4878511b20edc17985830b0214fc2ca8473027a12e4255805b081500561628789019a23642c085950b0614fc2df83b7058a0e841468473027a12e41c8840b080e057c02d832d065e003400a82f105ee27e43ae836b150e061c0a381cb09a1003e02b800f0e5a11c407f80b900ae003c09f844f022a203a09fc057017200a4007844f101e1ca4179838d0666121426f813281ff015c007872d00ae11c41f080b9001e04fc21780fe827f0e842388abd0e361cac394818d018e11cc336813d014612e41c8870503e21a5205cc0570dda003e0078afd15121a2c14c830b16020f8405c828b112902e610d867a801f02e457e8a890d16013414c83e1157a0614463800f027e0a2c4268181053605fc403892108a504fe185811d0cf503e626f8944819b0ab43c340b995fa2a2434582990172081202bc0f90e5a03e40a08057085e03fc39380cd022b0bcc0c98a530c3a160430a83b481ff0b1428840578e520b6403880ff0e4e0bcc08a838d06661c14066809700520534242871309ca015a07fc729025202141d082c5018e11cc49e84710e2604f4198844f0e5603fc1c884b913be1c1401f81f1027d064e54f84050e0a15dc0ab418185e60bdc40b417f80e2201c442888d02b70b6408a414181f21bb209fc2430c4103e60948035009a0a6434880e9030a199407c88bf073628f428341278c3a07ec0e1411586660e34179825f057a03dc337835b086e26aa083c33f056504161a582b281f325241148a6481d30a644c740e7858a)) (q (ReplayFast.packedGroup 6 0x6ec0bf41cf801628ec0e5c479026d071e1498b0a837f11cc00541bb88ee002a0dcc029003a1c8a073c33912360e64173850a801706d404b839b058a0ce449e800b04da039c1cd8339123617e20daca3b02dd06b609e80e90a0602c20d1c2bf074d06861c68652833f28dc08d417787ce259a05ac16914761ca2032c2550bae01941d2812480cb09542eb81c7024a02d403288e7011a0d940bb419b86f20dec198831309160aca0ccc4bf09a90126024807c80db170403640ad939a00ac056412f858a0e8423d83f3074627c412c833d147a092c3b78125041229e451740f3900e21bc2ae883080770a341478084805723cc0798a150282033449c803b0056075c154812281e704fc079802b146e28540b48141019a03040af40f3827e04bc01584e5057a108c1038187088600ac07984e5007a0cd415e85bd11a60d7c1788a3e81830304184402b80ea00aa0c9c3fd0385062e2668364830b167c1ca400980120a9c06c4007800e190a0c0c0070f6505fe00387d282df001c3e64169800e1c020afc0070f95056e00386ba829b001c3de4147800e1ee20a1c0070f69050600387ae827f001c3df4137800e1f42091c0070f81047e00387c2823b001c3e2411b800e1d3208ac0070f61043e00387b681ff001c3dd40eb800e1f92074c0070fa9039600387da81c3001c3ee40d7800e1f62066c0070f9102c600387ce815b001c3f14087800e1bfa042c0070fc101ee00387e680e3001c3ef406d800e1c0a032c013001a02c2018ca890021006e30e837c8023001c39387cd0a1a21ac43b8011110e11d4442828b05322a5423b80cc80230a6400387cd0a1a21ac2e18a95006200d4401811d0f0a212414d8a0d08a5002e00882b2800f006c00580850056001a026c3b713f22a4417884db04de23b4032404992ee0dea017c48908622652008c48d005e0e12003c007002221fa017c34311ed006e00d802f000e11d443e401b810e00bc00d8007139a229a017c02f010e001c0248931108d01260248087142a0d3402688f306150136043801b000e21a4167829d10f5012621182db010e285415e82c9000e01c4056885b09ca0aa4024807b06660cd42ec8025102500be017806c8037013406b8087000e28dc00d8869010e00bc1648007051e008c43f84ed11b5035e4798086809b01344e68086815b04c404340ab80ca23b446c409389b60ffa043c00700161e0a03ec42312dd012612f8587009101961db8ae080c30efc47740498316284a012c07d1241002e0558afd00160182008c007005e021a007c3331515002e04980ab001e002c003886908de082a007c04d005e01b400580070e4a115c0cd800e8017006c06b800b054211e407082bb04be001c04b86d110fa04f421184dd10b6009401a81690092173c108882b0bea21e41cd8a6f116e0044530402590fa0aec13180250142163c4bd84410b5a21dc2dd80a3058a0e844fc857f1501002e07082630016001c056887d076e2a240328877014215e2070c2630016001c1638a8910ee11d414c847714de04f443c887b01ee0ccc1c7868500ca211a06bc263001601b6003887e804f009c03640cf81f6026a036c18d077201b403c40c7851a0e1a060c8e304b902f615f806f04be29ec4b9409b822a063a02ac1cb0082077c3008ab903220f4c1ed83c903aa05cc24a8307013500de0298a3b0c5a173413f82eb046500be005802f00aa10d401b80aa81430634423402f805e23cc0054055800e002c05e8055014102f600389310f0502b6003887a806f0f2c2388036813b063438d400b80162bf404e80ab800e02860498724813b002c50a802e810f11bc43e408381e20a6a022ca291461008625280e4802b097c15b8978801711bc007804d000e2004005809308e200540058059000e008402283b70f060274239882b027a0cd407684df08d1011617c82b90f3612f404e8473051220ec45483d5066a03b426f8a1880430e6c00387830592030443b401580c200540038878802b0084005800708e2021c17c8473004621ec09e828f0029008600580930016001c40082c5008a0164003802f074211c44a1891f08e6262c04181ff10f60a240a1813d030e05c44238161041e2b742f7863d014a14840104087800e21da030c0071001002e00d800f00160136003887c8017002c026868b000e2a244008abd000e01840c6857910ed01860038846809b006c51b802f800e1e0a005c00b0037001c392400f800e21a2005c03515e603a4067804d152e29944a48097116a10bc0d680a11229001e00580d7001e066c00380930017002c4e680e0800f003c00d8a15000e018457e801b805e021c00d800f000e21cc055828b001611d40078007112d02ae17980ab119a0afc007800704d21604469880b057e002c163800f000e03dc50d829914de2242055c00f000e28dc3c640878016003c00381a100c2002c007847500cb043c032402f801e001c444800f000e2a24017806181ae1bea017c9cd0015006e00780070e5d002e00588f301c2035c005800f0335002e08f800f000e226c005802f142a003c003880b017a24c400780070262070c1548850801700bc007800711360b4c47489311316061c00584db01fe003c0038add10a1002e4af82b91272006c49883a105a6097c007800700e222cc571836b081e28f4178828904d2) (ReplayFast.packedGroup 6 0x4012811b003a05fc0218061007604dc033815f019a0a4400580f1010204fa038c15f017a0332033c17f08ee0004074804300c204dc1b98293050206f40ba8171027a140c091815f02c20a44319403b80c2010c00080250236019c03c8071003a038407d80850076002a03cc0250236018403380e1008605fc0de884d031211dc03d406780ce11dc0bf4067827a010c012811b057e03a4000850300ce01e408f816100fe035c17283bb051e160c29f897501c901fe0008025023605fc02180e90a0601e416380610a060dcc072829109720a4c09984bb0d1d01e61c78189096a138c2d085a50a5212e408e406780c2010c0bf802502360004096801d0852065409489d3019a0a3c15f80cd0386199c25a81410b3a26d42a9406188ea05fa021c0070161009e14982c30c1d0096074802b139a05fa000c00102d1004e161829d008209da000c0010125000e0c281f28003000c008802700fe0b0400981b90086027403c854b0afe1524391825f00de001c394871b1592018438280250026000400186ad012e1cbc027caa1036606c4032404380022adc01380030022004c391807f0086013c17980b5002a1cba027c0070e721cf438482f90029010e0008ab90c0210640008601007e06440948ab707822ae40098007004a076c059804314c20ea41ee8483062e2a9a021c1e303b605cc0098001000600940d480650225004e03f8003028a004a013c003010e0042009c2c1009e1cbc033872b00861c6c01388c50025010e0278043147d019e003872900220b0c02789f3053a1c6c13b818d00820304382400b86660682000c0030112002c391809300fe1c9c0278001118a001c42f806701821c1a000c0670e4e0244000809a81832b34392400189ca108c15f8999088600042dc409b800e0f343864091809e2312005c00b0dda000c044872700de019c0148091013629f4043c15701f6021c009409b856e097c003854915921ca2048c02900ce000c39382b7000e00943a0886301f601e42a688d303e61c92044c0250e5a022439182210e5d0226001814504c6001c00580110e861cdc37d833301f606e404d838d0e49000e01289550e460224048894309fa0a24049806700061cdc3a4850f0ae604ac3a34067804a1874396400392aa1c8c044809109fa024c15d80250372250c144800310c6143c03c854b0afe019c23c87450cc61c7401286b112aa1c8c04982bb012e250c144804f00a61cec31685cd05da26a40d489090e1e034c0ce4067804a04ac23d400389fa024c15d89430512097c0038423000611e4060885f027a143c03340c1884601bc1d082c5009e0b5c4fd400381b6108c15d825f000e1cfc38a800315ae03bc2a4818e81331084083409192a202261d082c5009e0094356836f06d60da427a833b145602244a18097025e105c11884948113255c11689b680071cdc46d873480030af400080031591021e32b80df04261aba009c01102ae021c21388c90206004c53940878016046c07b8086809f03041788007004a002c39481690d5a1bb404b872d0e5e0b5c044801101ce013c39181b7002a1c6c2b580fb007e02640e181030422032c048404f82d2025c00586ed0d5a038c2b580fb013201040e188c902060844027809183ee0242071c0070e520ccc00586ed004a1cb416080e302d1039e003872906660b5c012872d00161bb4160816902ae005439180e38e4a0e344c185990b160a4c1bb401586660b5c21182c100de097c014801515920aac2a8857b00f210ec1374089800e1ca4060872f05ae0094396842305e22554391825f00161bb4012872d058205a4003872909fa250c389828915360222060c00702d2014c046808b08ce04244cf409380161bb203fc0250e59003e16b800e804b11d40128169058e10a41598053028a232401b402588ee0b1c21482b3074211bc23a872b000e1ca409e872f0a0605a402985cd0e4a0bac1c884b903320a1a005c00b139a1cb2005c8f3004a250c1448193004a087c39188eb0e0a00b4005872f084601fc38d83bf0be214f203fc9fd004b1c9c39189310e36285438282a90262070a005c169059206bc497842f032e27b2003ca3b0606033401289cd0236002c0af807f01c6001c09f8577028101fe1458475026d001e005834d14760c0c066800702be00944e6811b057e0b1c1cd89a901c6160409f859508ee287c073813d062604dc25c8393064d0096181800b069a28ec0bf80cd004a04fc0af800700fe046c25e8a1500560a240a080e9155a11cc1cb407f866a03c414d812300fe0504060816901260a2c13081368127040454f8aad0c3a0e4c311407f8536048c01482bd00fe101413485150c3a16041c988d3027a024c1af407f85160a3409b807f02d1009651d815f14760c0c0668025023615dc0a0800b02fe049c54f80f705f20a6c09180f5026e0a341308168824f28ec012811b1282187207ac00b1476009408d8303019a05fc1db828b1282049a073c39b052e0b8a012c2c90049002e005839d036a28ec07a811b05a60ce41b682b3012e14ac21880e7070903d60da800b073a28ec0e782c5037609d407a80cd003606fc074401b8052070c160804d003603bc09f40f5801606d41628275038606ec30e82c1039e28ec14a814101ea0f642a785bf037e03a401389d702460ecc0e341bb9476))) (q (q (ReplayFast.packedGroup 6 0x13dc09e8871001e20a419b8869006202a4439400f800a026c4354009800a21ac1d0802d00560014435800700260b14171829706d601c45228a03050d0016003886d10d20e3404487810d9a01e4002882901e20afc0378333006e22f41a68097005a2bf407e80010012007400788711592033c439804f038501e6044878110da0ccc01b88bd0ffe03dc0578829131a03f403c8001034621a2057c0130139022601b88bd142a022c3ff8829043a03f40164039852e022201bc6cd0b3221a401c8781000e21b40d287ff015e00141a680a908ea00dc03940af815e001c43640af80721e044348599034a1ffc4388333071a05440e186cd012e0014414835d027a09641d280ac807321a42cc89cd10e20af4003886d015e070c01c87ff143603b40458828815f001c43680b9142a1ffa007c00d0b1600b407e8477027a003c2378872815b02ec09081250082034c2eb807f00a20172002c0df000901960328004809f013c0024037806e0012054c145000902961a480048147085c002409f8476001204ec8c90009026e27e800481332c6c002409385da0012048c1110009023e2ff8004811b2aa4002408b8ae20012044ca5f0009021e1bb80048103117c002407f8226001203dc909000901e6492800480a30144002407783520012036c1ab0009011e023800480cf023c00240618116001202ec08d0009014e08480048083042c002401380a60012006c005042a0014006829d081a2c6a006c0070586172c0308475053a0d5423c818b029e003402083110e6612b40008005011a022c1d088c90232045c0bb82b302f605e411a801307f217cc02e85e680c3085400240578bda225202ac9a100090136002805102a60232022c13d008707b402185210a36149c33b40438086147c29286a6808719cc28b8674802f001404b82c50aaa244443e887f0c3a0df400b8868807b0524002403b85ba29d41d6827f056500c6002842300a6140c1c8845e805b1734002402b8c5a0012013c05d00be1792012c0f3110900862ae882a80370bdc06340138a820112002c01308de03a40028afd08ae00ec009c01300422434002401382be004c01880cd0042006c09b8001051a0b1400383a101620a5c2388479004e06b41014021802605ba00dc01302de2a24066817f000e00040588021027a001450a811b08e6006a010c8d90b0216542c1853f076e001450a811b0742008c14583f10a2612e41c881f10816184402d8077065e2b4420f401585320002009c0050026285408d4013802603340bf802b002a001c0128001057e0bcc4b985810162234c1998056802b00ac036401382fe057c002802b0002007400380b106660e3406781c30026015400a4013800a010451f802b0002057c012801d000e02c41c68333019e070c00981370522001402082c305e2198409f8021052609e2010c13705860d34002827108e604f448380210789004e0ad8097000a01043998013029e0bfc00a806680572bf40024015831a048a002c007002a046c4e68005005a051c015847101fd00b60028015023600f4026815f005a0184021800b051a01a651b80008087010c238802480c302b423880ea800b00140af803d0302013400a811b00c201a44e681370162000c0bf4069808600040128973051a03242c0859508e601fc09b4061802a046c4e6804d000a057c01e81810286043c0a383950056160407f88d306c211cc0a64015809a00f40af8015000225cc2c088d3056e018407b8a1b01610186034801580f2005401e804d0286018434580ff08f211d40a68265028d01e600a815f007a01340a180610d1603fc03782b7000a060412f8a530af62b2423a814680c300540af803d009a050c14c838d000a098c1858181021e0a2c33c83a503ca01e200ac03d009a057c0028181002a03dc014813700f602c200ac0f701621a2c074801500c10136002816e807b00140b780cd009a00f40a040698b5e000201ec005148201a408d803d02aa28fc254817c80d3057c034800101620bd415f80f7130616742c8847101920bd409b8473052201fe255813c80d3001418284ad095202ba026c0cd00d20092021c0f7033d00164aa80cd058a020403f814102fe0e8401682b90086046c4af89fd0056000409180e9077e11c4171813707c205c414488d902c204e429185850bde001405289ae808702040bf814100fe010c0748471009a02165448000809b04dc1db82b9058a236414785830ae616fc05180990881010e040817f0572050401683a1000e02c403f825f058a115c2118531027e013409b8043003501fe0c3825f000e056c0a0817f0162262c15c811b0c3a0634091809f014604fc042857b1512000400d88d900fd021619b88bd0bc208343bd8421085e2b5c07440819512273408d846f003501fe238813680630164018407b8516002a03cc14d022a060451a4071891e120418740438542250a00dc01b0077010c23a803b08ee0b1c00383a1128602c40af813d035a04341c884b909aa1dbc26382090275010e012816e8037000401280e900860fc423282c512aa05fc06683a1025e006a021c16f007704ac09b4025804a010a013c1cb0279009607482d7066600ec21180250236000400e809700e2057c1c680cf0386009c3998123031a2b340a088c50152019e1788661027d009e21a80268077) (ReplayFast.packedGroup 6 0xf4403e80390985000e00e806100220e341798097001a000c426808d004e0004185802b0066045c301402b805a00ac03d402380d20b24507803d011623a4199838d012e008c146856f011a13943be803b104604043fc4041804202a42614021802a0002008c00f002100060108025000100fe036804100cd00f6028807700b900ee04f825b00a900be00f8031005e004a01bc01d00b900d600a803c8003263c000401380260002019c06b000100c606a8000805f0594000402d82d60002015c1630001009e1508000804b034400040218066000200fc035000100760238000803707740324019857a03e200bcabd09e5004e0238062801f02a4007802b005a004c02c800504c6005c210801901320a1c144829705c2174c00d8021003e136c265844b08f61624289852f0a6600740b0863d0c921914313800703ea08e41288a450aea18dc2e883f6803b001400e88950b060ae4523402188920f8200fc01b005a004c00c8287018a003c02c80990ba60b8414b801705620abc0028007062e29142418367163e007c442836310ee0eec31b863d063e0c742f483af0c89007e003802d0026006414380c5062e003c00b8099052e120c58f82e1148a006c02c85d3000a007c2c48352803f11340e683528037005c15880730152003c428801901320a5c4268013002e1084002884f057223642bd8025000a097c56b809d1041006600b82b1055e02a4007802b034e00b407e8013016e01cc14b8479050622dc537813d06260e2c00c8851109e212c28182d70091006600b8433005602dc23c8249027a0abc14b8a6f02f21054158807300420804210800f000a008c131801900360a342c788790a06017c324401b800a006c1df888f0a06193409a863280370014344816d0a06223a00cc017015210cc01580b708f2092409e8297056201cc010820108420014011889b10fe0efc146816c802f02a4007802b034e00b402c800500320fa41008021003e0fc41478171002e0eec0b085b50c56191420482a3054a09f417085b10c7618f42c6831b08ba21fa00bc0a9005a006400f83f102b20084015815d07d2003c0d3808d000a025c428802708ee006c427803d05660ae446c844508460b840558583030e136c1e8818308ba116c06182d70a02212c00b82570121009e0078847005600b400c801f07e2280c24480a9027a11ec12484b9058e00f401383910049009e170813d0152003c42880210d36140c012c0071095007e0168019001e004c0028023004a007c423884f109a0a3415c829708f21054141813d06260bac15982c505be009c4244025815200ac1f481a7005a03f400982c708ea11dc44b887b027a001c446850305ae0e4423089770335007e0168019004200ac1008013000a008c012829708f21054141813d07060c4c17582b3056a0b1416482df003e21f4443828d004f0bcc1c9862900b6164a00fc0a9000a0efc013828d10ee1e0c43f8265003d009e34486810a361a1a012c0a9001e00b407e80050046098c0ac889710f622541468aed030e17c40c681830f12084c1fe8024804302a40078005004612fc23b85370a5e00842088897109a225443d81fd08460a345618187046e17c2012c9890049008605484bf0a5e14b429b8477005612dc10083e9001e016400283f102e207f45018481098a07bc010884f00ae162432386250c4e192424d822680430a3c1f88abd11b2245c203401b80560fc45018005051e08041f4800f04c60ad416282dd0b6a0914423884f10922af4179867a8033004c00c400f801e11d4163802b005a004c01e846f0036008415882eb050e238453a8a55032a123c06e8455000e0412010c073001d006e2378a9300e600b4046801305d60cf414380a50391003e007829701321044007801302520a5c0478099005a00841bf8229007e024c0158077012e295c0b3893101fa250c04e81170232006c01381c507f100860078013012600ac03b8097005a0a5c0478a57025224c404c82e308f21044162813d07060314003809d062e08a4025803f008609541fc83e28037004c04e83a11262006a007c0a9001d006604c828705ba0bac159400f800e003a00bc5390089003e009809d0032003c162802d00a60e8400b82eb133a0da200bc12f002e004c094802b038601dc1d082c5007a0a24498800504c60a1c1f78071005e061c01084db06d5008600280210f161e243c682b90155008600282bb154a202440380ab1015005e0e189310f0621ec5418016801f04a40158077005a023404b803f017e0e84007847a803304a40158931005a03f40098005015e00c400d803f0032028c46f803b050d006e002802110061e14416801b10ed00860a5802080630a3c146887a804300140188021100100c60028023001620140f0882e803f001c43c401d800a21344688894800b0034002400985ae021a002c0a90056069c01680fd000a21ac434800710da004c162887305ae00245498477105204f419b83910a0602041bc84210b560acc1e882eb13821182004c02b00ee0014435800912860a5c01686cd012e11ec1cf8053001f094c0564009800a21ac04d800710da20a419b87ff012a00240e18447000a21ac016886901fa03642b085630aae15345448001003e032405381c1108a27f43c0818f0aaa21c2004c00710da0014435800909de)) (q (ReplayFast.packedGroup 4 0x7401b806100a6023400480270056008c0194009803a027400080070016003441f8017159a00bc00f8008801b0bcc01480f10cc210141c6828b1159002e0038001011a007403080fd012600a404b800d007a00540788055005e150400d888f071a002c2d1828b103d005600e809d002a005a009c01105e60aec014800104de16044698013001e0004003801d013a20fc0d280210fe1002600487f0802b00fc01e8097003a00bc04e86c100a9004e01482f3057609bc2c088d3000e03c44c1888e8023000443e8003858e11d400780348003000c0008097007a00fc00786d1005e0152000c003002210d4006800f003a018404e882b0b1e03f449a8801142a00043c18289014203c427d40038022025c179800f003a00dc03080530026005400c80030a1227a40e1858111a60d84046813d074a09640928023806201fa00cc00f003a018407e809d000e1e1c417884b059223a41df893510090056009800f003a027400882f3000e005441780831095005603a8013001e007404e801105e6000c14d80210295004e007801d00c2014c01b8097005e023403f4009803a024c04b8025002601340468054800700440118333071a0bcc00e809d0006006442683950af6162c02080150011006600e8037034e02741998027000211e424980190b42) (q (ReplayFast.packedGroup 1 0x400780848003000c000800f00d100060088001000e00243cf800f0f4a00741c68061013a03f43b885a300421d92004c001110e004404b8013001e) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17928 : (runProg 6 (evenMask 217) (s17928,get4 s17928 0) p17928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h24 h78 h80 h85 h88 h99 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s17928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u91 Z1426 91),Z2662,(R Z5142 u78 78)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z7672 u24 24) u88 88) u108 108),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R u121 Z2932 121),Z5768⟩,⟨(R u80 Z751 80),Z2160,Z3211,(R (R Z6736 u24 24) u88 88)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2421,Z3637,(R (R Z6972 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7308 u24 24) u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1501,Z2700,Z5295⟩,⟨⟨Z455,Z7756,Z455,Z455⟩,(R u104 Z1863 104),(R u121 Z2975 121),Z5860⟩,⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z2239,Z3276,(R (R Z6818 u24 24) u88 88)⟩,⟨Z1140,(R u104 (R u80 Z2476 80) 104),Z3747,Z7025⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7392,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1590 91),(R Z2776 u56 56),Z5401⟩,⟨(R u91 Z554 91),(R u37 Z1915 37),Z3100,Z6284⟩,⟨Z922,(R u101 Z2313 101),Z3339,Z6875⟩,⟨Z1324,Z2568,Z3817,(R (R Z7083 u24 24) u88 88)⟩⟩,⟨⟨⟨Z165,(R (R Z7639 u24 24) u88 88),Z165,Z165⟩,(R u37 (R u1 Z1677 1) 37),(R Z2831 u56 56),Z5636⟩,⟨(R (R Z666 u69 69) u78 78),(R u120 (R u104 Z2054 104) 120),Z3173,(R (R Z6491 u24 24) u88 88)⟩,⟨Z1005,Z2356,Z3445,(R Z6910 u108 108)⟩,⟨(R u91 Z1384 91),Z2590,Z3891,(R Z7154 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7235 u24 24) u88 88),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1430 91),(R Z2670 u56 56),(R Z5162 u78 78)⟩,⟨⟨Z326,(R (R Z7676 u24 24) u88 88),Z326,Z326⟩,Z1818,(R u121 Z2939 121),Z5778⟩,⟨(R u80 Z755 80),(R Z2164 u108 108),Z3258,(R Z6757 u108 108)⟩,⟨Z1112,(R Z2432 u103 103),Z3665,(R (R Z6978 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7333 u24 24) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1526,(R u101 (R u85 Z2736 85) 101),Z5375⟩,⟨⟨Z481,(R Z7829 u108 108),Z481,Z481⟩,(R u37 Z1885 37),(R u121 Z2980 121),Z5956⟩,⟨(R u85 (R u65 Z862 65) 85),Z2245,(R Z3285 u56 56),(R (R Z6824 u24 24) u88 88)⟩,⟨(R u85 Z1186 85),(R u121 Z2519 121),Z3754,Z7031⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7506 u24 24) u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1597 91),(R u120 Z2780 120),Z5407⟩,⟨Z580,(R u104 (R u101 Z1935 101) 104),(R u57 Z3106 57),(R (R Z6452 u24 24) u88 88)⟩,⟨Z931,(R u101 Z2322 101),Z3372,Z6881⟩,⟨Z1347,Z2577,Z3823,(R (R Z7108 u24 24) u88 88)⟩⟩,⟨⟨⟨Z191,(R (R (R Z7645 u24 24) u88 88) u108 108),Z191,Z191⟩,Z1734,(R u120 Z2841 120),Z5696⟩,⟨Z676,(R u121 Z2096 121),Z3192,Z6714⟩,⟨Z1031,(R Z2377 u78 78),Z3491,Z6916⟩,⟨(R u91 Z1390 91),Z2594,Z4946,(R (R Z7176 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7254,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1476,(R u120 Z2678 120),(R Z5175 u78 78)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z7680 u24 24) u88 88),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1838,(R u121 Z2943 121),Z5796⟩,⟨Z768,(R Z2169 u108 108),Z3263,Z6762⟩,⟨(R u85 Z1126 85),Z2441,Z3697,Z6986⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7339 u24 24) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1548,(R u101 (R u85 Z2745 85) 101),Z5380⟩,⟨(R Z506 u78 78),(R u101 Z1901 101),(R u121 (R u91 Z3038 91) 121),Z6020⟩,⟨Z883,Z2276,Z3303,(R (R Z6828 u24 24) u88 88)⟩,⟨Z1193,(R Z2537 u97 97),Z3793,Z7043⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7510 u24 24) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1631 u16 16) u24 24),(R u120 Z2792 120),Z5479⟩,⟨(R u80 Z602 80),(R u101 Z1939 101),(R u121 Z3138 121),(R (R (R Z6468 u24 24) u88 88) u108 108)⟩,⟨Z935,Z2341,Z3380,Z6896⟩,⟨Z1357,Z2581,Z3859,(R (R Z7114 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7649 u24 24) u88 88),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1752,(R u120 (R u104 Z2891 104) 120),Z5741⟩,⟨Z680,Z2117,Z3201,Z6721⟩,⟨(R Z1038 u88 88),(R Z2381 u78 78),Z3603,Z6929⟩,⟨(R u27 Z1397 27),Z2647,(R Z5086 u78 78),Z7185⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z7280,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u85 Z1487 85),(R u120 Z2686 120),(R Z5190 u78 78)⟩,⟨⟨(R u65 Z437 65),(R (R Z7684 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u104 (R u99 Z1851 99) 104),(R u57 Z2950 57),Z5850⟩,⟨(R u80 Z813 80),Z2226,Z3268,Z6777⟩,⟨(R u85 Z1130 85),(R u80 Z2465 80),Z3742,(R Z7016 u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7347,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1560 27),Z2762,Z5388⟩,⟨(R Z511 u78 78),(R u37 Z1911 37),Z3069,(R (R Z6122 u24 24) u88 88)⟩,⟨Z906,(R u101 Z2304 101),Z3313,(R Z6864 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2554,Z3810,Z7050⟩⟩,⟨⟨⟨Z141,(R (R Z7633 u24 24) u88 88),Z141,Z141⟩,(R u80 Z1648 80),(R Z2827 u56 56),Z5552⟩,⟨Z640,(R u37 Z1973 37),(R u121 Z3150 121),(R (R Z6482 u24 24) u88 88)⟩,⟨(R u91 Z977 91),Z2350,Z3417,Z6901⟩,⟨(R u91 Z1380 91),Z2586,Z3868,Z7118⟩⟩,⟨⟨⟨Z272,(R (R (R Z7668 u24 24) u88 88) u108 108),Z272,Z272⟩,(R Z1761 u97 97),(R u120 (R u104 Z2902 104) 120),Z5754⟩,⟨Z690,Z2135,Z3205,Z6728⟩,⟨(R u85 Z1072 85),Z2406,Z3620,Z6949⟩,⟨(R u91 Z1422 91),Z2655,(R Z5100 u78 78),Z7204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7232 u24 24) u88 88),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1427 91),Z2663,(R Z5158 u78 78)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z7673 u24 24) u88 88),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R u121 Z2933 121),Z5773⟩,⟨(R u80 Z752 80),Z2161,Z3219,(R Z6741 u108 108)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2427,Z3639,(R (R (R Z6975 u24 24) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7309,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1504,(R u37 Z2703 37),Z5321⟩,⟨⟨Z459,Z7767,Z459,Z459⟩,(R u37 Z1873 37),(R u121 Z2976 121),Z5861⟩,⟨(R u80 (R Z828 u72 72) 80),Z2241,Z3277,(R (R Z6819 u24 24) u88 88)⟩,⟨Z1141,(R u80 Z2477 80),Z3749,Z7026⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7501 u24 24) u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1591 91),(R Z2777 u56 56),Z5403⟩,⟨(R u91 Z555 91),(R u104 (R u101 Z1932 101) 104),(R Z3101 u108 108),(R (R Z6354 u24 24) u88 88)⟩,⟨Z928,(R u101 Z2316 101),Z3352,Z6876⟩,⟨Z1329,Z2570,Z3818,Z7084⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z7640 u24 24) u88 88),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1712,(R u120 Z2834 120),Z5641⟩,⟨(R (R Z668 u69 69) u78 78),(R u104 (R (R Z2059 u72 72) u103 103) 104),Z3174,(R (R Z6492 u24 24) u88 88)⟩,⟨Z1025,Z2361,Z3446,Z6911⟩,⟨(R u91 Z1387 91),Z2591,Z4731,Z7164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7236 u24 24) u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1446,(R Z2673 u56 56),(R Z5163 u78 78)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z7677 u24 24) u88 88),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,Z1832,(R u121 Z2940 121),Z5780⟩,⟨(R u80 Z758 80),(R Z2165 u108 108),Z3259,Z6758⟩,⟨Z1113,Z2435,Z3666,(R (R Z6979 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1527,(R u101 Z2738 101),Z5376⟩,⟨⟨Z483,Z7834,Z483,Z483⟩,(R u37 Z1888 37),(R u121 Z2981 121),(R (R Z5982 u24 24) u88 88)⟩,⟨(R u65 Z866 65),Z2247,(R u120 Z3292 120),(R (R Z6825 u24 24) u88 88)⟩,⟨(R u85 Z1188 85),(R u121 Z2523 121),Z3755,Z7034⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7507 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1598 91),(R u120 Z2781 120),Z5409⟩,⟨(R u80 Z592 80),(R u101 Z1936 101),(R u121 Z3132 121),(R (R Z6454 u24 24) u88 88)⟩,⟨Z932,Z2325,Z3375,Z6885⟩,⟨Z1350,Z2578,Z3824,(R (R (R Z7111 u24 24) u88 88) u108 108)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z7646 u24 24) u88 88),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1735,Z2845,Z5735⟩,⟨Z677,(R u121 Z2102 121),Z3194,Z6715⟩,⟨Z1035,(R Z2378 u78 78),Z3495,(R (R Z6920 u24 24) u88 88)⟩,⟨(R u91 Z1391 91),(R u99 Z2626 99),(R Z5079 u78 78),Z7177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7273 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1481 85),(R u120 Z2679 120),(R Z5176 u78 78)⟩,⟨⟨(R u8 Z354 8),(R (R Z7681 u24 24) u88 88),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u104 (R u99 Z1845 99) 104),(R u121 Z2944 121),Z5805⟩,⟨Z770,Z2170,Z3264,(R (R Z6767 u24 24) u88 88)⟩,⟨(R u85 Z1127 85),Z2447,Z3726,(R Z6994 u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7340 u24 24) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1549 u78 78),(R u101 (R u85 Z2746 85) 101),Z5381⟩,⟨(R Z507 u78 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 (R u91 Z3040 91) 121),Z6032⟩,⟨Z885,(R u37 Z2278 37),(R u120 Z3305 120),Z6833⟩,⟨Z1194,Z2541,Z3794,Z7047⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z7511 u24 24) u88 88),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,(R u80 Z1642 80),(R u120 Z2794 120),Z5492⟩,⟨(R u80 Z603 80),(R u101 Z1940 101),(R u121 Z3142 121),(R (R Z6470 u24 24) u88 88)⟩,⟨(R u91 Z967 91),Z2342,Z3390,Z6897⟩,⟨Z1358,Z2583,Z3860,(R (R Z7115 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7650 u24 24) u88 88),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1754,(R u120 (R u104 Z2893 104) 120),Z5750⟩,⟨Z681,Z2128,Z3202,(R Z6724 u108 108)⟩,⟨(R Z1040 u88 88),Z2382,Z3613,Z6930⟩,⟨(R u27 Z1398 27),Z2649,(R Z5092 u78 78),Z7186⟩⟩⟩,⟨⟨⟨⟨Z35,Z7281,Z35,Z35⟩,(R u85 Z1488 85),Z2688,(R Z5191 u78 78)⟩,⟨⟨(R u65 Z441 65),(R (R Z7685 u24 24) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u99 Z1854 99),(R u57 Z2953 57),Z5851⟩,⟨(R u80 Z822 80),Z2229,Z3270,(R (R Z6794 u24 24) u88 88)⟩,⟨(R u85 Z1131 85),(R u104 (R u80 Z2470 80) 104),Z3743,(R Z7018 u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7379 u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1584 91),Z2771,Z5391⟩,⟨(R u91 Z544 91),(R u37 Z1912 37),Z3074,(R (R Z6124 u24 24) u88 88)⟩,⟨Z908,(R u101 Z2307 101),Z3317,(R Z6866 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2557,Z3813,Z7051⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u8 Z158 8),(R u8 Z158 8)⟩,(R u80 Z1651 80),(R Z2828 u56 56),Z5591⟩,⟨Z643,(R u37 Z1974 37),Z3158,(R (R Z6486 u24 24) u88 88)⟩,⟨(R u91 Z979 91),Z2351,Z3420,Z6903⟩,⟨(R u91 Z1381 91),Z2587,Z3875,(R Z7121 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z7669 u24 24) u88 88) u108 108),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,(R Z1763 u97 97),(R u120 (R Z2907 u88 88) 120),Z5755⟩,⟨Z691,Z2148,Z3206,Z6729⟩,⟨(R u85 Z1083 85),Z2407,Z3632,Z6955⟩,⟨(R u91 Z1423 91),Z2656,(R Z5118 u78 78),Z7205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7233 u24 24) u88 88),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1428 91),Z2667,(R Z5159 u78 78)⟩,⟨⟨Z300,(R (R Z7674 u24 24) u88 88),Z300,Z300⟩,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R u121 Z2934 121),Z5774⟩,⟨(R u80 Z753 80),Z2162,Z3247,(R (R Z6752 u24 24) u88 88)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z2429 u103 103),Z3641,(R (R Z6976 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7317,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1507,(R u101 Z2732 101),Z5346⟩,⟨⟨Z471,(R Z7820 u108 108),Z471,Z471⟩,(R u37 Z1876 37),(R u121 Z2977 121),Z5862⟩,⟨(R u80 (R (R Z829 u72 72) u78 78) 80),Z2242,Z3280,(R (R (R Z6822 u24 24) u88 88) u108 108)⟩,⟨(R Z1147 u88 88),(R u104 (R u80 Z2481 80) 104),Z3750,Z7028⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7502 u24 24) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1592 91),Z2778,Z5405⟩,⟨(R u91 Z557 91),(R u104 (R u101 Z1933 101) 104),(R Z3102 u108 108),Z6362⟩,⟨Z929,(R u101 Z2317 101),Z3357,Z6878⟩,⟨Z1344,Z2573,Z3820,(R Z7088 u108 108)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7641 u24 24) u88 88),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1726,(R u120 Z2836 120),Z5656⟩,⟨(R (R Z669 u69 69) u78 78),Z2086,Z3178,Z6554⟩,⟨Z1029,Z2367,Z3447,Z6914⟩,⟨(R u91 Z1388 91),Z2592,(R Z4905 u78 78),Z7165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7237 u24 24) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1447,(R u120 Z2674 120),(R Z5164 u78 78)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z7678 u24 24) u88 88),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,Z1833,(R u121 Z2941 121),Z5786⟩,⟨(R u80 Z759 80),(R Z2166 u108 108),Z3260,Z6759⟩,⟨Z1114,Z2436,Z3668,(R (R Z6980 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7337 u24 24) u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1535,(R u101 Z2740 101),Z5377⟩,⟨⟨Z484,Z7843,Z484,Z484⟩,(R u101 Z1891 101),(R u57 (R u27 Z3003 27) 57),(R (R Z5984 u24 24) u88 88)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2248,(R u120 Z3295 120),(R (R Z6826 u24 24) u88 88)⟩,⟨(R u85 Z1189 85),(R u121 Z2525 121),Z3756,Z7036⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z7508 u24 24) u88 88),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,Z1606,(R u120 Z2783 120),Z5472⟩,⟨Z593,(R u101 Z1937 101),(R u121 Z3136 121),(R (R Z6456 u24 24) u88 88)⟩,⟨Z933,Z2329,Z3376,(R (R Z6889 u24 24) u88 88)⟩,⟨Z1355,Z2579,Z3841,(R (R Z7112 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z7647 u24 24) u88 88),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1736,(R Z2858 u103 103),Z5736⟩,⟨Z678,(R u121 Z2106 121),Z3196,(R (R Z6719 u24 24) u88 88)⟩,⟨(R Z1036 u88 88),(R Z2379 u78 78),Z3564,Z6921⟩,⟨(R u91 Z1393 91),(R u99 Z2639 99),(R Z5081 u78 78),(R Z7181 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7275 u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1482 85),(R u120 Z2680 120),(R Z5177 u78 78)⟩,⟨⟨(R u1 Z411 1),(R (R Z7682 u24 24) u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u99 Z1848 99),(R u121 Z2945 121),Z5840⟩,⟨Z776,(R u99 Z2214 99),Z3265,Z6775⟩,⟨(R u85 Z1128 85),(R u104 Z2463 104),Z3727,Z6997⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7341 u24 24) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1550 u78 78),Z2753,Z5383⟩,⟨(R Z508 u78 78),Z1905,(R u121 (R u91 Z3041 91) 121),(R (R Z6054 u24 24) u88 88)⟩,⟨Z896,(R u37 Z2285 37),(R u120 Z3307 120),Z6835⟩,⟨(R Z1199 u88 88),Z2547,Z3799,Z7048⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z7549 u108 108),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,(R u80 Z1644 80),Z2804,Z5494⟩,⟨(R u80 Z608 80),(R u101 Z1941 101),(R u121 Z3143 121),(R (R Z6474 u24 24) u88 88)⟩,⟨(R u91 Z971 91),Z2345,Z3413,Z6898⟩,⟨(R u91 Z1378 91),Z2584,Z3861,(R (R Z7116 u24 24) u88 88)⟩⟩,⟨⟨⟨Z247,(R (R Z7651 u24 24) u88 88),Z247,Z247⟩,(R Z1759 u97 97),(R u120 (R u104 Z2897 104) 120),Z5751⟩,⟨Z688,Z2130,Z3203,Z6726⟩,⟨(R Z1041 u88 88),Z2403,Z3616,Z6931⟩,⟨(R u27 Z1401 27),Z2650,(R Z5093 u78 78),Z7187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7282,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1496,(R u120 Z2690 120),(R Z5192 u78 78)⟩,⟨⟨(R u65 Z443 65),(R (R Z7686 u24 24) u88 88),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u104 Z1856 104),(R u121 Z2973 121),Z5852⟩,⟨(R u80 (R (R Z824 u72 72) u78 78) 80),Z2235,Z3271,Z6803⟩,⟨Z1138,(R u80 Z2471 80),Z3745,Z7023⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7385,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1585 91),(R Z2774 u56 56),Z5397⟩,⟨(R u91 Z548 91),(R u37 Z1913 37),Z3075,(R (R Z6186 u24 24) u88 88)⟩,⟨Z909,(R u101 Z2310 101),Z3322,(R Z6867 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2558,Z3814,Z7052⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z7637 u24 24) u88 88),(R u8 Z159 8),(R u8 Z159 8)⟩,(R Z1654 u88 88),(R Z2829 u56 56),Z5601⟩,⟨Z660,(R u120 (R u104 Z2049 104) 120),Z3166,(R (R Z6489 u24 24) u88 88)⟩,⟨(R u91 Z980 91),Z2353,Z3441,(R (R Z6905 u24 24) u88 88)⟩,⟨(R u91 Z1382 91),Z2588,Z3879,Z7124⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z7670 u24 24) u88 88) u108 108),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,(R u99 Z1799 99),(R u57 Z2929 57),Z5758⟩,⟨Z724,Z2150,Z3208,Z6730⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2409,Z3633,Z6956⟩,⟨(R u91 Z1424 91),Z2657,(R Z5138 u78 78),(R (R Z7227 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7234 u24 24) u88 88),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1429 91),(R Z2668 u56 56),(R Z5160 u78 78)⟩,⟨⟨(R u8 Z308 8),(R (R Z7675 u24 24) u88 88),(R u8 Z308 8),(R u8 Z308 8)⟩,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R u121 Z2938 121),Z5776⟩,⟨(R u80 Z754 80),Z2163,Z3257,Z6753⟩,⟨Z1095,(R Z2430 u103 103),Z3661,(R (R Z6977 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7332 u24 24) u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1513,(R u101 Z2734 101),Z5367⟩,⟨⟨Z480,(R Z7827 u108 108),Z480,Z480⟩,(R u37 Z1882 37),(R u121 Z2978 121),Z5872⟩,⟨(R u65 Z859 65),Z2244,Z3283,(R (R Z6823 u24 24) u88 88)⟩,⟨Z1148,(R u121 Z2516 121),Z3752,Z7029⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1596 91),(R Z2779 u56 56),Z5406⟩,⟨Z565,(R u104 (R u101 Z1934 101) 104),(R Z3103 u108 108),(R (R Z6450 u24 24) u88 88)⟩,⟨Z930,(R u101 Z2320 101),Z3359,Z6879⟩,⟨Z1345,Z2574,Z3822,(R (R Z7107 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z7642 u24 24) u88 88),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1733,(R u120 Z2839 120),Z5691⟩,⟨(R Z670 u69 69),(R u121 Z2093 121),Z3180,Z6713⟩,⟨Z1030,Z2376,Z3449,Z6915⟩,⟨(R u91 Z1389 91),Z2593,(R Z4906 u78 78),Z7169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7242,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1475 85),Z2677,(R Z5172 u78 78)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z7679 u24 24) u88 88),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,Z1834,(R u121 Z2942 121),Z5787⟩,⟨(R u80 Z760 80),(R Z2167 u108 108),Z3262,Z6761⟩,⟨Z1115,Z2438,Z3670,(R (R Z6981 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7338 u24 24) u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1547 u78 78),(R u101 (R u85 Z2742 85) 101),Z5379⟩,⟨Z495,(R u101 Z1892 101),(R u121 (R u91 Z3029 91) 121),Z5988⟩,⟨(R u85 (R u65 Z875 65) 85),Z2249,(R u120 Z3301 120),(R (R Z6827 u24 24) u88 88)⟩,⟨(R u85 Z1190 85),(R u121 Z2529 121),Z3757,(R (R Z7041 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7509 u24 24) u88 88),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1629 u16 16),(R u120 Z2790 120),Z5474⟩,⟨(R u80 Z596 80),(R u101 Z1938 101),(R u121 Z3137 121),(R (R (R Z6466 u24 24) u88 88) u108 108)⟩,⟨Z934,Z2339,Z3378,(R Z6894 u108 108)⟩,⟨Z1356,Z2580,Z3854,(R (R Z7113 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7648 u24 24) u88 88),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1737,(R u120 (R u104 Z2888 104) 120),Z5737⟩,⟨Z679,(R u121 Z2109 121),Z3200,Z6720⟩,⟨(R Z1037 u88 88),(R Z2380 u78 78),Z3570,Z6926⟩,⟨Z1394,Z2642,(R Z5082 u78 78),Z7182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7279,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1483,(R u120 Z2685 120),(R Z5181 u78 78)⟩,⟨⟨(R u65 Z434 65),(R (R Z7683 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u104 (R u99 Z1850 99) 104),(R u57 Z2949 57),Z5841⟩,⟨(R u80 Z810 80),(R Z2219 u108 108),Z3267,Z6776⟩,⟨(R u85 Z1129 85),Z2464,Z3729,Z6999⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7342 u24 24) u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1552 u78 78),Z2760,Z5384⟩,⟨(R Z510 u78 78),(R u37 Z1910 37),Z3052,(R (R Z6056 u24 24) u88 88)⟩,⟨Z898,(R u37 Z2291 37),(R u120 Z3308 120),Z6837⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2553,Z3800,Z7049⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z7554,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1645,Z2806,Z5496⟩,⟨(R Z615 u108 108),(R u37 Z1972 37),(R u121 Z3144 121),(R (R Z6478 u24 24) u88 88)⟩,⟨(R u91 Z973 91),Z2348,Z3415,Z6900⟩,⟨(R u91 Z1379 91),Z2585,Z3866,(R (R Z7117 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u8 Z261 8),(R u8 Z261 8)⟩,(R Z1760 u97 97),(R u120 (R u104 Z2899 104) 120),Z5752⟩,⟨Z689,Z2132,Z3204,Z6727⟩,⟨(R u85 Z1070 85),Z2404,Z3619,(R (R Z6947 u24 24) u88 88)⟩,⟨(R u91 Z1421 91),Z2651,(R Z5095 u78 78),(R (R Z7203 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7287,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1500,(R u120 Z2692 120),Z5278⟩,⟨⟨(R u65 Z450 65),(R Z7751 u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u104 Z1857 104),(R u121 Z2974 121),Z5854⟩,⟨(R u80 (R (R Z825 u72 72) u78 78) 80),Z2236,Z3274,Z6805⟩,⟨Z1139,(R u104 Z2475 104),Z3746,Z7024⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7389,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1586 91),(R Z2775 u56 56),Z5400⟩,⟨(R u91 Z550 91),(R u37 Z1914 37),(R Z3099 u108 108),(R (R Z6246 u24 24) u88 88)⟩,⟨Z918,(R u101 Z2311 101),Z3326,Z6874⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2560,Z3816,(R (R Z7056 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z7638 u24 24) u88 88),(R u8 Z160 8),(R u8 Z160 8)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2830 u56 56),Z5623⟩,⟨(R (R Z665 u69 69) u78 78),(R u120 (R u104 Z2051 104) 120),Z3172,(R (R Z6490 u24 24) u88 88)⟩,⟨Z989,Z2354,Z3443,Z6906⟩,⟨(R u91 Z1383 91),Z2589,Z3890,Z7133⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z7671 u24 24) u88 88) u108 108),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u99 Z1811 99),(R u121 Z2931 121),Z5760⟩,⟨Z739,Z2152,Z3210,Z6731⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2415,Z3635,(R (R Z6971 u24 24) u88 88)⟩,⟨(R u91 Z1425 91),Z2661,(R Z5139 u78 78),(R (R Z7228 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17928 ok17928)
