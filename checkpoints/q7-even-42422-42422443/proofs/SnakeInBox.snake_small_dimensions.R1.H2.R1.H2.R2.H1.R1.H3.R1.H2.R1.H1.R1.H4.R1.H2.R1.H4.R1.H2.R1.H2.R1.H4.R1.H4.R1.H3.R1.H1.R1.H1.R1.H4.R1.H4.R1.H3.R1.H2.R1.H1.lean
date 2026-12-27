import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s32188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 8265006124671490523280) (lf 783712106733486108) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1441187619047702576) (lf 846773490995847216) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13134604257418382426148) (lf 882802294725836848) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 684626317392527492) (lf 3539303) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1925283) (lf 711654511084814364) (lf 1925283) (lf 1925283)) (node (lf 1695939) (lf 15839158380) (lf 1695939) (lf 1695939)) (node (lf 202317723697232) (lf 120958090969136) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 14295474309) (lf 139651064135806) (lf 14295474309) (lf 14295474309)) (node (lf 1532083) (lf 1134993975838441502) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 8707502790911056789516) (lf 14295916741) (lf 14295916741)) (lf 8523849851)) (node (node (lf 103914654638235) (lf 1035935128759353396) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 936847138179645452) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344028) (lf 7674584203072756809742) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3326211))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 10773348927599102173188) (lf 1080956279210246184) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7121298999747529801888) (lf 882808885621522483) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307497435301) (lf 990900780410830918) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961593097067773902854) (lf 3539315) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12684927117) (lf 7895990175650529263644) (lf 12684927117) (lf 12684927117)) (node (lf 15906480269) (lf 8707502788712033533960) (lf 15906480269) (lf 15906480269)) (node (lf 958515) (lf 8117459212916736180292) (lf 958515) (lf 958515))) (node (node (lf 10671546515) (lf 1008913529384468508) (lf 10671546515) (lf 10671546515)) (node (lf 516153) (lf 9298113868637915480104) (lf 516153) (lf 516153)) (node (lf 12618104422856248672278) (lf 999887087602483212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727329366109)) (node (node (lf 8117414157133615939724) (lf 954870336271843392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 1112492471583473678) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612319) (lf 107761669537806) (lf 140202699612319) (lf 140202699612319)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 1135030261064368224) (lf 11745435815) (lf 11745435815)) (node (lf 1026932878448541828) (lf 13154803780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131956832239784) (lf 8191147092427720228900) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 114908697059465) (lf 3473789) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450033) (lf 1134992876326420508) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 90169080578056) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 8707800060372300988486) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 1135014319085289502) (lf 10805780631) (lf 10805780631)) (node (lf 1466519) (lf 1035951067651424352) (lf 1466519) (lf 1466519)) (node (lf 15034138776) (lf 7674728317161321299980) (lf 15034138776) (lf 15034138776)) (lf 16980353213)) (node (node (lf 105014166282383) (lf 138551552344136) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123837) (lf 990876586591281178) (lf 16980123837) (lf 16980123837)) (node (lf 123710025212113) (lf 891800697484918810) (lf 123710025212113) (lf 123710025212113)) (lf 3293467))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 11342766245) (lf 8264952076524132401176) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453701) (lf 1112511167710609488) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930661) (lf 103365904662576) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7674638247921714299016) (lf 107214464483380) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030849681) (lf 9298185919634883772444) (lf 132503030849681) (lf 132503030849681)) (node (lf 1080987069898670224) (lf 107761266884616) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980549813) (lf 129757271130206) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590957989897477251082) (lf 878300895061114926) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 1112503466297262088) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 6936669404126758780942) (lf 1810525) (lf 1810525)) (lf 17114734785)) (node (node (lf 106113677910161) (lf 1135030264486920288) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575611) (lf 1466528) (lf 12953575611) (lf 12953575611)) (node (lf 15101206689) (lf 107762474844186) (lf 15101206689) (lf 15101206689)) (lf 3408175)))) (node (node (node (node (lf 155655) (lf 3440955) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 1008892088102420508) (lf 11208532131) (lf 11208532131)) (node (lf 12953575613) (lf 1112503468981616688) (lf 12953575613) (lf 12953575613)) (node (lf 15906676963) (lf 11812470832) (lf 15906676963) (lf 15906676963))) (node (node (lf 756688309946753156) (lf 3260781) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1548465) (lf 6641584557038233780252) (lf 1548465) (lf 1548465)) (node (lf 1925315) (lf 6936606350433440595976) (lf 1925315) (lf 1925315)) (node (lf 1974509) (lf 7305793462074738245692) (lf 1974509) (lf 1974509))) (node (node (lf 954862087519273106) (lf 1008913529116033048) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 93091568025198314593337380) (lf 810740299956912168) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804037) (lf 7231817308207136849932) (lf 14832804037) (lf 14832804037)) (lf 8523833403)) (node (node (lf 14832345243) (lf 1144021519816441908) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 12013633548) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 7231916388498450808846) (lf 1826911) (lf 1826911)) (lf 3424519))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 15369314469) (lf 1080962876280012852) (lf 15369314469) (lf 15369314469)) (node (lf 680003) (lf 990895278289027123) (lf 680003) (lf 680003)) (node (lf 1612353544697692198) (lf 990906277968969808) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 96217938911367) (lf 3408249) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877964951692) (lf 783712105122873372) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6376005711) (lf 8707556831907562078216) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 8117504248913009967172) (lf 811091) (lf 811091))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 14429642887) (lf 14429642887)) (node (lf 417831) (lf 1144006672785539112) (lf 417831) (lf 417831)) (node (lf 14967038151) (lf 7305649320498383061004) (lf 14967038151) (lf 14967038151)) (lf 14020088513050675216444)) (node (node (lf 34636696870927) (lf 1035935129564659776) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658900736126696718364) (lf 936847138313863182) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8265145767599913156766) (lf 8707754993589701623822) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326223))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 131951059992688) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 1112503470458011718) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 7305793448880598712356) (lf 1925227) (lf 1925227))) (node (node (lf 88520417976457) (lf 3408255) (lf 88520417976457) (lf 88520417976457)) (node (lf 62126769446953) (lf 8855392004271011168284) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716473473078771784) (lf 7674638242969750470664) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8121131109) (lf 8707863110767084290118) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 864783491727163403) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 639585917299965960) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 107761535320076) (lf 6241869851) (lf 6241869851)) (lf 1720444884832141406)) (node (node (lf 122606218043535) (lf 116561319755860) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091037) (lf 12013748250) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 90170288537626) (lf 1843423) (lf 1843423)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 11879653541) (lf 8855446045267516456984) (lf 11879653541) (lf 11879653541)) (node (lf 1477224663142137864) (lf 13960110160) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1639378441399517284) (lf 8191237171017337569328) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1204243) (lf 13087408200) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 9372026939125384740892) (lf 12953460881) (lf 12953460881)) (node (lf 14430150867) (lf 8117504215927661133832) (lf 14430150867) (lf 14430150867)) (lf 1135041811574325428)) (node (node (lf 981871590655615122) (lf 954870335063883822) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622761) (lf 1112518859460280328) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 738678309348737038) (lf 53332555767837) (lf 53332555767837)) (lf 16980385985)) (node (node (lf 106113677893777) (lf 1144039662764933220) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325103) (lf 846766893926080548) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 114359544709146) (lf 6913040483) (lf 6913040483)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (node (lf 1859747) (lf 1144000076923781148) (lf 1859747) (lf 1859747)) (node (lf 12953559225) (lf 999895882286219312) (lf 12953559225) (lf 12953559225)) (node (lf 125909316706469) (lf 999902482107449404) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 1351821) (lf 8264898035527627112476) (lf 1351821) (lf 1351821)) (node (lf 14832771277) (lf 8117197971152999383048) (lf 14832771277) (lf 14832771277)) (node (lf 132507057660081) (lf 8707755018878469062716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 107212585238552) (lf 1237015) (lf 1237015)) (node (lf 12685090997) (lf 8264979106917989695528) (lf 12685090997) (lf 12685090997)) (node (lf 1745093) (lf 84671790792716) (lf 1745093) (lf 1745093)) (lf 16980599003)) (node (node (lf 12684894365) (lf 963877535123947578) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026781) (lf 87970460098574) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 8191147080333092323342) (lf 53332690001951) (lf 53332690001951)) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 123154966773832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 12617932860) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 14765260892) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837191354318991) (lf 3506553) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1360121175547961382) (lf 8412553052910864777244) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6375989263) (lf 882793497022201864) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 8191345268403510935620) (lf 2007267) (lf 2007267))) (node (node (lf 153935386189846) (lf 878304192522305566) (lf 153935386189846) (lf 153935386189846)) (node (lf 93696104730989123072213014) (lf 9298239976024551850036) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255893) (lf 7674638245168773726220) (lf 15101255893) (lf 15101255893)) (lf 16980599005)) (node (node (lf 10551960982613777399830) (lf 1144021520621748288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685107381) (lf 1062947927880466446) (lf 12685107381) (lf 12685107381)) (node (lf 9371950412022486253726) (lf 8707854072781503954958) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408153))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663433) (lf 7084261376612771282968) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821732469624815622) (lf 1062958375723958342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 8191291207615796346916) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817677) (lf 3539327) (lf 114909770817677) (lf 114909770817677)) (node (lf 1369155863667154984) (lf 8265105201110486532124) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1513271053890756680) (lf 7231970428395444469768) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8389566549) (lf 8707854109065387671632) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780617) (lf 954870334661230632) (lf 10805780617) (lf 10805780617)) (node (lf 1515577) (lf 806234502379896840) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 114358605185036) (lf 16846135515) (lf 16846135515)) (lf 17114816735)) (node (node (lf 8191210140627843104910) (lf 1026938375871692886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592303) (lf 103364830920755) (lf 4362592303) (lf 4362592303)) (node (lf 15101321377) (lf 8117360110635189665818) (lf 15101321377) (lf 15101321377)) (lf 3227941))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416589993) (lf 6420178592157042720796) (lf 12416589993) (lf 12416589993)) (node (lf 647179) (lf 1112511168515915868) (lf 647179) (lf 647179)) (node (lf 16175177957) (lf 8117459201921619902512) (lf 16175177957) (lf 16175177957))) (node (node (lf 1728659) (lf 125357412974692) (lf 1728659) (lf 1728659)) (node (lf 132504104607889) (lf 8264898036627138740254) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 8707854069482969071624) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 1286173) (lf 107214061633582) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 16577003528) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 936836692953399310) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139654889996480)) (node (node (lf 123705863905425) (lf 131954482544752) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325167) (lf 1112503468176310308) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 129752707727386) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 10773132748219717271556) (lf 1080950781652107294) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 106115288670369) (lf 11811577904) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443547845) (lf 999906880153960516) (lf 16443547845) (lf 16443547845))) (node (node (lf 1206980094170578948) (lf 3391859) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1941645) (lf 9371702679952213475356) (lf 1941645) (lf 1941645)) (node (lf 15906480325) (lf 6493893499862860808200) (lf 15906480325) (lf 15906480325)) (node (lf 16174948529) (lf 120958896275516) (lf 16174948529) (lf 16174948529))) (node (node (lf 2080563219) (lf 878307490923020316) (lf 2080563219) (lf 2080563219)) (node (lf 16443220149) (lf 864783495485456424) (lf 16443220149) (lf 16443220149)) (node (lf 16443416773) (lf 882793497290637324) (lf 16443416773) (lf 16443416773)) (lf 17114816699)) (node (node (lf 121508719763613) (lf 107214866939962) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 792711603165724686) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 103363622961166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 3154436131) (lf 1008923973939626070) (lf 3154436131) (lf 3154436131)) (node (lf 11953868501719538221060) (lf 936856486645727300) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128745) (lf 7231916400593078714404) (lf 16175128745) (lf 16175128745))) (node (node (lf 97316511015053) (lf 3375485) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 9371783744745506291740) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972615) (lf 10738532360) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 122058944790596) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 1008913529518686238) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 1008911877701107776) (lf 1515671) (lf 1515671)) (node (lf 15034138836) (lf 96766418878476) (lf 15034138836) (lf 15034138836)) (lf 16980549853)) (node (node (lf 105014166282395) (lf 125357412614216) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021021) (lf 792718200235491354) (lf 139100906021021) (lf 139100906021021)) (node (lf 193520556818524) (lf 129751902421006) (lf 193520556818524) (lf 193520556818524)) (lf 3162395))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145828) (lf 9297870665461944008728) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 963883583311200390) (lf 16577511494) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 8707854084876131860516) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 107212853870620) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783081) (lf 1008892086491807772) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898670284) (lf 7674728314962298044424) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7852433461) (lf 129756331606096) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 92367030345768) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 891811141637423112) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 122055186694156) (lf 14967070875) (lf 14967070875)) (lf 17114833137)) (node (node (lf 88521357631633) (lf 1144031966183538774) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523341883) (lf 135804585508958) (lf 8523341883) (lf 8523341883)) (node (lf 15101305041) (lf 7305757414586021543962) (lf 15101305041) (lf 15101305041)) (lf 3408169))) (node (node (node (lf 92918464454791) (lf 3359079) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433763) (lf 7895918118056491204636) (lf 1433763) (lf 1433763)) (node (lf 1695949) (lf 14899634270) (lf 1695949) (lf 1695949)) (node (lf 16980484301) (lf 8707800048277673082928) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147990681) (lf 131954482741360) (lf 12147990681) (lf 12147990681)) (node (lf 483379) (lf 8265006123018195828766) (lf 483379) (lf 483379)) (node (lf 1531287651155091538) (lf 129751499767816) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 206716307161204)) (node (node (lf 51131384569869) (lf 107214463893556) (lf 51131384569869) (lf 51131384569869)) (node (lf 67624059232283) (lf 882803942651101196) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103322218653) (lf 10738581518) (lf 139103322218653) (lf 139103322218653)) (lf 3162371)) (node (node (lf 8264866511433774596240) (lf 1008889889079164952) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738356260913) (lf 1062947929356861476) (lf 35738356260913) (lf 35738356260913)) (node (lf 64328745918533) (lf 990882088713158692) (lf 64328745918533) (lf 64328745918533)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 837755302262030364) (lf 1335331) (lf 1335331)) (node (lf 1441187619047669808) (lf 891809487940640816) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 13134568224772871192612) (lf 891809493980594224) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 756683911430455428) (lf 3178861) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1925307) (lf 9297870667660967264284) (lf 1925307) (lf 1925307)) (node (lf 1794255) (lf 15838666860) (lf 1794255) (lf 1794255)) (node (lf 202317723697200) (lf 8707863098672456384560) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 14295670941) (lf 878300893584719896) (lf 14295670941) (lf 14295670941)) (node (lf 1466531) (lf 6862999535715749363752) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 78074720927756) (lf 1745107) (lf 1745107)) (lf 8389615723)) (node (node (lf 121506840682651) (lf 1080971125033140276) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107355) (lf 1112503466565697548) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811278492) (lf 8707601871202370748430) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3514795))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 1134999474738790440) (lf 99517145063587) (lf 99517145063587)) (node (lf 1597507) (lf 882808893070671932) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 999907979665588294) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9961593105863866925062) (lf 3195253) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906349221) (lf 8264925057125391384604) (lf 15906349221) (lf 15906349221)) (node (lf 8707854109071898083468) (lf 78074452492296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007715) (lf 8191246189211708604484) (lf 1007715) (lf 1007715))) (node (node (lf 14429642899) (lf 1026927927893983260) (lf 14429642899) (lf 14429642899)) (node (lf 466983) (lf 1008898683561574440) (lf 466983) (lf 466983)) (node (lf 12618104422856248573974) (lf 1062937482385784844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68726792364093)) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 11658630518499585720348) (lf 882803942785318926) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202699579599) (lf 7674737325460087685134) (lf 140202699579599) (lf 140202699579599)) (lf 3211535))) (node (node (node (lf 1351813) (lf 3260753) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 1144037460319125600) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276495052932) (lf 13154312260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15436906664) (lf 96768029491236) (lf 15436906664) (lf 15436906664))) (node (node (lf 97317584773263) (lf 3539325) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737416622121) (lf 1144000075715379228) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434569) (lf 6936768480020026228744) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056518695862450) (lf 114362497499206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780617) (lf 878297596123529256) (lf 10805780617) (lf 10805780617)) (node (lf 1564839) (lf 1080987063925211232) (lf 1564839) (lf 1564839)) (node (lf 15034122392) (lf 8117450174931155845132) (lf 15034122392) (lf 15034122392)) (lf 139104127525053)) (node (node (lf 122606352326799) (lf 139651063988296) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472861) (lf 990890334647713818) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321437) (lf 990879889287249946) (lf 15101321437) (lf 15101321437)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3342685) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824393) (lf 8264979098121896673304) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 1062963873282097232) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 7305793455477668479024) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7674638256168252850316) (lf 107214867136570) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12953460905) (lf 9371972895929856196636) (lf 12953460905) (lf 12953460905)) (node (lf 1080987069898653840) (lf 8117459179931387346952) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16443547861)) (node (node (lf 85232590957988797898440714) (lf 878304193596047406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 990866690986631176) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817045) (lf 7231817309306648477710) (lf 53332555817045) (lf 53332555817045)) (lf 17114603713)) (node (node (lf 123705863954577) (lf 1144037463741677664) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575599) (lf 1310839) (lf 12953575599) (lf 12953575599)) (node (lf 1843361) (lf 7674737332057157451802) (lf 1843361) (lf 1843361)) (lf 3440943)))) (node (node (node (node (lf 286727) (lf 3522875) (lf 286727) (lf 286727)) (node (lf 1351843) (lf 1080949682140479516) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 990888681219186736) (lf 12953575601) (lf 12953575601)) (node (lf 15369789637) (lf 882808891795603516) (lf 15369789637) (lf 15369789637))) (node (node (lf 106507) (lf 3309933) (lf 106507) (lf 106507)) (node (lf 1450125) (lf 6862945485923151052828) (lf 1450125) (lf 1450125)) (node (lf 1925339) (lf 7231754255613330292744) (lf 1925339) (lf 1925339)) (node (lf 16175177937) (lf 107764756545596) (lf 16175177937) (lf 16175177937))) (node (node (lf 954862087250788484) (lf 1026927927625547800) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11363716799950966136882) (lf 9297969753449839362088) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443482325) (lf 7305604284502109274124) (lf 16443482325) (lf 16443482325)) (lf 8255266875)) (node (node (lf 121506572230797) (lf 878307492936286266) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 9396215820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 7305703364793423233038) (lf 53332690034775) (lf 53332690034775)) (lf 3490055))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 1026922979286351930) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 990895284127760444) (lf 811075) (lf 811075)) (node (lf 13208400238163494748198) (lf 1062963872007028816) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 783713206245908614) (lf 3424633) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1433647) (lf 9371729701549977747484) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 84671522357256) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 8191291225207982391364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 878294296917508126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417815) (lf 9372080988917983051816) (lf 417815) (lf 417815)) (node (lf 14967038103) (lf 90169349013516) (lf 14967038103) (lf 14967038103)) (lf 14020088513050138345532)) (node (node (lf 52228882915343) (lf 1080971125838446656) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559227) (lf 990869989521514510) (lf 12953559227) (lf 12953559227)) (node (lf 9371954918371161194654) (lf 108861181181966) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3391763))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1135039057157390448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848834) (lf 990900781685899334) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742819) (lf 107763145932836) (lf 7315742819) (lf 7315742819))) (node (node (lf 97316510998665) (lf 3441023) (lf 97316510998665) (lf 97316510998665)) (node (lf 1369129474381430824) (lf 954848890963263516) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513262256791076936) (lf 8117360100739585015816) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131093) (lf 122059079008326) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253513) (lf 864783491928686632) (lf 1253513) (lf 1253513)) (node (lf 2023591) (lf 693629112828510216) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 7674737324360576057356) (lf 6376087579) (lf 6376087579)) (lf 1720444884832141374)) (node (node (lf 7010483411371519295630) (lf 1135023667417153620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 16577151002) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321377) (lf 7231916395095520575514) (lf 15101321377) (lf 15101321377)) (lf 3522847))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524453) (lf 1008889887468552216) (lf 12416524453) (lf 12416524453)) (node (lf 647235) (lf 13959618640) (lf 647235) (lf 647235)) (node (lf 1639378441600868452) (lf 8707746005082144538672) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10109185075051814371347) (lf 116561319952468) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16174686353) (lf 1134992876326813724) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 8707800026287440527368) (lf 14698586323) (lf 14698586323)) (lf 991351)) (node (node (lf 981886983952629915) (lf 963877534318641198) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622745) (lf 9127223304) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 846764700405825550) (lf 68725987057693) (lf 68725987057693)) (lf 16175079617)) (node (node (lf 123705863938193) (lf 1080990367493259366) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325087) (lf 891811143516471332) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 8707854079378573721626) (lf 7181475939) (lf 7181475939)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 963857191340261406) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 1112511165563125808) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443613413) (lf 12617777212) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206980094170578948) (lf 3457393) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1941669) (lf 8855193845887406506012) (lf 1941669) (lf 1941669)) (node (lf 15906513101) (lf 76974940848136) (lf 15906513101) (lf 15906513101)) (node (lf 1974481) (lf 108864268189756) (lf 1974481) (lf 1974481))) (node (node (lf 1677910035) (lf 878297595318222876) (lf 1677910035) (lf 1677910035)) (node (lf 12416622757) (lf 837761897721184296) (lf 12416622757) (lf 12416622757)) (node (lf 2007253) (lf 738678309214519308) (lf 2007253) (lf 2007253)) (lf 16980598971)) (node (node (lf 14832378013) (lf 1008913531397734458) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311931) (lf 135800424611854) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 8707655914397899292686) (lf 69825498701855) (lf 69825498701855)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 131951059927112) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 16577429564) (lf 1859779) (lf 1859779)) (node (lf 1108012517094375590) (lf 1062971568588423262) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 927837191354310790) (lf 3539321) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11142112670088899641358) (lf 8855274910680699322396) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448519) (lf 936836692550746120) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 8707854102468317904964) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218440) (lf 107212987498526) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515699) (lf 9298239979323086733370) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 8117360102938608271372) (lf 14430150809) (lf 14430150809)) (lf 16980598973)) (node (node (lf 10551960982613777367054) (lf 116561319460936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399665309) (lf 9529876494) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 120955809267726) (lf 1843297) (lf 1843297)) (lf 3424537))) (node (node (node (lf 79187223900077411688054791) (lf 3473751) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 26940786647049) (lf 8264852997332330070040) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 13288128563) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941739) (lf 8707800041680603316260) (lf 1941739) (lf 1941739))) (node (node (lf 114910844559501) (lf 13086818315) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879702697) (lf 9371909845535072895004) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 7305757404690416893960) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 120960238452816) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1008913530189774888) (lf 12416458905) (lf 12416458905)) (node (lf 4362543157) (lf 846751500763291656) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 8707854071681992327180) (lf 14832853147) (lf 14832853147)) (lf 17114816703)) (node (node (lf 8191210140627843072142) (lf 1080981571400237142) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 135802974896198) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 8707655920994969059354) (lf 15101305041) (lf 15101305041)) (lf 3260709))) (node (node (node (lf 9740205152083657170950) (lf 3539297) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879653513) (lf 6862900449926877265948) (lf 11879653513) (lf 11879653513)) (node (lf 876611) (lf 1062970466325332060) (lf 876611) (lf 876611)) (node (lf 16980517101) (lf 8707755012281399296048) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403111059) (lf 126456924602470) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497287824) (lf 9297915704756752678942) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 51132995625029) (lf 120955406614536) (lf 51132995625029) (lf 51132995625029)) (lf 2089207)) (node (node (lf 33537051025421) (lf 1135014320159031342) (lf 33537051025421) (lf 33537051025421)) (node (lf 864792845361676440) (lf 806222408020246540) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12839492374438441861148) (lf 990879888481943566) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1144052859925168320)) (node (node (lf 123708011454617) (lf 1135039060579942512) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 990882084149420068) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 846766900637040676) (lf 1876069) (lf 1876069)) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 10773348927599102173218) (lf 1144001176435408926) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12953526449) (lf 12013928496) (lf 12953526449) (lf 12953526449)) (node (lf 16443547813) (lf 1062957274937262148) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537279629) (lf 3424627) (lf 10537279629) (lf 10537279629)) (node (lf 12685025445) (lf 6862972507520915324956) (lf 12685025445) (lf 12685025445)) (node (lf 13758931085) (lf 6936615357632695353352) (lf 13758931085) (lf 13758931085)) (node (lf 1007733) (lf 122058407919676) (lf 1007733) (lf 1007733))) (node (node (lf 5838725143) (lf 107212853280796) (lf 5838725143) (lf 5838725143)) (node (lf 16443154597) (lf 9298023796645367906344) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 891800696545394700) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 12684861581) (lf 1135014320964337722) (lf 12684861581) (lf 12684861581)) (node (lf 35738221977629) (lf 1112485874513608718) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 7305793436785970806798) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260685))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 3154436103) (lf 1144031962760986710) (lf 3154436103) (lf 3154436103)) (node (lf 11953940559313576148996) (lf 999906881429028932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175112361) (lf 7305703376888051138596) (lf 16175112361) (lf 16175112361))) (node (node (lf 114908697059469) (lf 3391869) (lf 114908697059469) (lf 114908697059469)) (node (lf 11745419407) (lf 8855301932278463594524) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 6936714436824497684488) (lf 13893165199) (lf 13893165199)) (node (lf 2056403) (lf 129755526299716) (lf 2056403) (lf 2056403))) (node (node (lf 10268893321) (lf 1026927928028200990) (lf 10268893321) (lf 10268893321)) (node (lf 2023609) (lf 9298239982621621616704) (lf 2023609) (lf 2023609)) (node (lf 123159665344664) (lf 7305757406889440149516) (lf 123159665344664) (lf 123159665344664)) (lf 16980549821)) (node (node (lf 122606352326811) (lf 126456924258376) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953559221) (lf 1112485875318915098) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818512) (lf 738678310154043418) (lf 193520556818512) (lf 193520556818512)) (lf 3195163))) (node (node (node (lf 13355786375) (lf 3195229) (lf 13355786375) (lf 13355786375)) (node (lf 10920688686960707141640) (lf 8264898033328603856920) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1035941177349128326) (lf 990906273405468723) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722712165) (lf 120957285662756) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 114910844690577) (lf 107212988088350) (lf 114910844690577) (lf 114910844690577)) (node (lf 97318524493969) (lf 9298167905236374257692) (lf 97318524493969) (lf 97318524493969)) (node (lf 1008921229322190992) (lf 8117450172732132589576) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 112434676557187076642734132) (lf 8707863122861712195676) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 50029859659795) (lf 107213658980392) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543145) (lf 1112497968739041288) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 129751768203276) (lf 14698569883) (lf 14698569883)) (lf 17114833121)) (node (node (lf 106113677910173) (lf 1026943873429831776) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 129753110380595) (lf 4228243487) (lf 4228243487)) (node (lf 123709890896033) (lf 8707709964190497603610) (lf 123709890896033) (lf 123709890896033)) (lf 3424553))) (node (node (node (lf 92918464454789) (lf 3408231) (lf 92918464454789) (lf 92918464454789)) (node (lf 1532079) (lf 8264852999531353325596) (lf 1532079) (lf 1532079)) (node (lf 1679555) (lf 14899142750) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 114361021104176) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295474329) (lf 9664659523) (lf 14295474329) (lf 14295474329)) (node (lf 417827) (lf 864777997927317534) (lf 417827) (lf 417827)) (node (lf 1531287650685304900) (lf 6493893502061884063756) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1693419988264583224)) (node (node (lf 1279072875734867994) (lf 954870335466537012) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 11585104751533025091634) (lf 882782500765073420) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053717661) (lf 6493992582353198022670) (lf 139103053717661) (lf 139103053717661)) (lf 3195139)) (node (node (lf 8265006124671624773784) (lf 1080947483117223960) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738222010417) (lf 11006271524) (lf 35738222010417) (lf 35738222010417)) (node (lf 59930162274341) (lf 1062939682751217700) (lf 59930162274341) (lf 59930162274341)) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 85771571232796) (lf 2617548835) (lf 2617548835)) (node (lf 1441187618913452080) (lf 891809491229130800) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 13134604253569890156580) (lf 936845490254381104) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 756688309476966532) (lf 3195245) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344124066) (lf 9371657643955939688476) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925327) (lf 16577822828) (lf 1925327) (lf 1925327)) (node (lf 202317723467824) (lf 122057602613296) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 810733705035399300) (lf 107212584845336) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1466515) (lf 7084360464600666636328) (lf 1466515) (lf 1466515)) (node (lf 121510330785989) (lf 720660612170072076) (lf 121510330785989) (lf 121510330785989)) (lf 8389615707)) (node (node (lf 10537361549) (lf 107214464286772) (lf 10537361549) (lf 10537361549)) (node (lf 12819325083) (lf 1112510063635562508) (lf 12819325083) (lf 12819325083)) (node (lf 9298154428528259072156) (lf 90169483231246) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3547567))) (node (node (node (lf 873787397950718084) (lf 3227973) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 864786795630952494) (lf 12148056227) (lf 12148056227)) (node (lf 565315) (lf 882808889044140092) (lf 565315) (lf 565315)) (node (lf 9003074083391570215076) (lf 1062958374448889926) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 96216999387271) (lf 3252619) (lf 96216999387271) (lf 96216999387271)) (node (lf 15906152589) (lf 8412499009715336232988) (lf 15906152589) (lf 15906152589)) (node (lf 1695823) (lf 6493947543058389352456) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 8707755023276515573828) (lf 1007699) (lf 1007699))) (node (node (lf 10671546503) (lf 1080949679992627228) (lf 10671546503) (lf 10671546503)) (node (lf 466967) (lf 9298167911833444024360) (lf 466967) (lf 466967)) (node (lf 14967038163) (lf 10738565132) (lf 14967038163) (lf 14967038163)) (lf 14020088513050675347548)) (node (node (lf 17044242358287) (lf 1008913531800387648) (lf 17044242358287) (lf 17044242358287)) (node (lf 11658900736126696767516) (lf 891811142040076302) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 140202699579551) (lf 8117459183229922230286) (lf 140202699579551) (lf 140202699579551)) (lf 3244303))) (node (node (node (lf 1613957) (lf 3293521) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 1080989264559079524) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 16577495108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16108011688) (lf 7231970443788607258660) (lf 16108011688) (lf 16108011688))) (node (node (lf 114909770817679) (lf 3359103) (lf 114909770817679) (lf 114909770817679)) (node (lf 62125695688745) (lf 8265096193911231774748) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 7231916385199915925512) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 8191345269503022563398) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 878300894658461736) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 2023475) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 8191237151226128269324) (lf 1794139) (lf 1794139)) (lf 9335178535360133824700)) (node (node (lf 122608365609119) (lf 1008922877850550356) (lf 122608365609119) (lf 122608365609119)) (node (lf 12685058205) (lf 999883785980239898) (lf 12685058205) (lf 12685058205)) (node (lf 123710025212065) (lf 10738679834) (lf 123710025212065) (lf 123710025212065)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3162463) (lf 13356032135) (lf 13356032135)) (node (lf 11879653543) (lf 8265006119719660945432) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453641) (lf 1112518864292118608) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639371844329750628) (lf 7674728336952530599984) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7674638256168252850312) (lf 105562780491840) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879653521) (lf 1080949680529866780) (lf 11879653521) (lf 11879653521)) (node (lf 5839167571) (lf 8707754990291166740488) (lf 5839167571) (lf 5839167571)) (lf 16443547829)) (node (node (lf 102815008792731) (lf 878307492130979886) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 990890333439754248) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 7305604285601620901902) (lf 68725718605853) (lf 68725718605853)) (lf 16980517089)) (node (node (lf 88521223381137) (lf 125357412778084) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575583) (lf 2023584) (lf 12953575583) (lf 12953575583)) (node (lf 15101206689) (lf 108861986488346) (lf 15101206689) (lf 15101206689)) (lf 3457327)))) (node (node (node (node (lf 548883) (lf 3178813) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 85771571626012) (lf 15235063971) (lf 15235063971)) (node (lf 12953575585) (lf 990888683031461936) (lf 12953575585) (lf 12953575585)) (node (lf 15369789605) (lf 891816091050360892) (lf 15369789605) (lf 15369789605))) (node (node (lf 122891) (lf 3342701) (lf 122891) (lf 122891)) (node (lf 1941681) (lf 7084306414808068325404) (lf 1941681) (lf 1941681)) (node (lf 1053962173398220994) (lf 7305541231908302716936) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16175177905) (lf 7674737350748855124028) (lf 16175177905) (lf 16175177905))) (node (node (lf 954862087519223940) (lf 1035935126880305176) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11363716797751741530148) (lf 9371756729744811786280) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810645) (lf 7674539165976971395084) (lf 1810645) (lf 1810645)) (lf 17114833147)) (node (node (lf 121508719730843) (lf 107214866546746) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 16577036300) (lf 1548349) (lf 1548349)) (node (lf 53332690034719) (lf 7674638246268285353998) (lf 53332690034719) (lf 53332690034719)) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 1080969473349779520) (lf 12148056197) (lf 12148056197)) (node (lf 1614019) (lf 1112510066856788028) (lf 1614019) (lf 1614019)) (node (lf 15504007367) (lf 13959954512) (lf 15504007367) (lf 15504007367))) (node (node (lf 927828394321764486) (lf 3449251) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941189316623) (lf 7822257242551085383708) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 738678308946083848) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 8707800059272789360708) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 878297595452440606) (lf 1253401) (lf 1253401)) (node (lf 516135) (lf 8412580087702768582708) (lf 516135) (lf 516135)) (node (lf 14430036119) (lf 7231916387398939181068) (lf 14430036119) (lf 14430036119)) (lf 14020088509751603462204)) (node (node (lf 52228882882575) (lf 107215269593152) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187741) (lf 990890333842407438) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 8117504219226196017166) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490067))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 999907980940656710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255283307) (lf 7674737337554715590692) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697043081) (lf 3473791) (lf 114908697043081) (lf 114908697043081)) (node (lf 1369155862660497448) (lf 9298113862040845713436) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1513271052884099144) (lf 8707655911099364409352) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8121131061) (lf 129755660517446) (lf 8121131061) (lf 8121131061))) (node (node (lf 1515673) (lf 878307491728326696) (lf 1515673) (lf 1515673)) (node (lf 2023575) (lf 87970057445384) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 108861046964236) (lf 14967087323) (lf 14967087323)) (lf 1720444884563509310)) (node (node (lf 8191075032088930599054) (lf 1144030866671910996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 90170691313700) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 7305703371390492999706) (lf 15101321425) (lf 15101321425)) (lf 3178789))) (node (node (node (lf 9740061028098481635332) (lf 3440993) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342749833) (lf 1080947481506611224) (lf 11342749833) (lf 11342749833)) (node (lf 745551) (lf 16577593424) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 107763951239216) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1237139) (lf 117660831580246) (lf 1237139) (lf 1237139)) (node (lf 106114751733905) (lf 1144000075715772444) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698602707) (lf 114358336749576) (lf 14698602707) (lf 14698602707)) (lf 1040503)) (node (node (lf 981886983818403986) (lf 1008913530592428078) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526441) (lf 12013600776) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 882793497424855054) (lf 68725718556701) (lf 68725718556701)) (lf 139654890127584)) (node (node (lf 123708011454621) (lf 126456924405862) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 1112497970618089508) (lf 17114325179) (lf 17114325179)) (node (lf 7181492323) (lf 120956614574106) (lf 7181492323) (lf 7181492323)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 1008893187614048286) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953559217) (lf 1062946276330856496) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 936856485370658884) (lf 15906676933) (lf 15906676933))) (node (node (lf 147335430619140) (lf 3482023) (lf 147335430619140) (lf 147335430619140)) (node (lf 1548429) (lf 756690507358601244) (lf 1548429) (lf 1548429)) (node (lf 14027432077) (lf 5682236760618164142088) (lf 14027432077) (lf 14027432077)) (node (lf 1974449) (lf 114361826410556) (lf 1974449) (lf 1974449))) (node (node (lf 2080579607) (lf 878300893853155356) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 9297996775047603634216) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 792721504743063564) (lf 134705007206597) (lf 134705007206597)) (lf 17114816747)) (node (node (lf 103914654638221) (lf 1026927929907249210) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 738668407637180430) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 96766553096206) (lf 69825364418591) (lf 69825364418591)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 3154452519) (lf 1008922874427998292) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 891820490371940420) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 14899478622) (lf 16175128805) (lf 16175128805))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 1360121175480778766) (lf 837755300651417628) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14966989007) (lf 990879888079290376) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 120959433146436) (lf 2007219) (lf 2007219))) (node (node (lf 1261038683667218440) (lf 954870333990141982) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564857) (lf 1008911876090298432) (lf 1564857) (lf 1564857)) (node (lf 15101255833) (lf 8191147079233580695564) (lf 15101255833) (lf 15101255833)) (lf 139105067180253)) (node (node (lf 88521357615255) (lf 117660831105096) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 12013649934) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 8707863079980758712334) (lf 53332690051153) (lf 53332690051153)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 8412426949922274918424) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 13289021510) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925347) (lf 114360215797796) (lf 1925347) (lf 1925347))) (node (node (lf 97317584773257) (lf 123158389325835) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953460911) (lf 8412724189696705167388) (lf 12953460911) (lf 12953460911)) (node (lf 132505178579089) (lf 103363220307976) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852564565) (lf 8707863116264642429008) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393353) (lf 1026927928699289640) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 846775145363636232) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 120955675049996) (lf 14967070931) (lf 14967070931)) (lf 17114587327)) (node (node (lf 8191210140077751713934) (lf 117660831383638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 114359947362355) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 96767358402586) (lf 1843421) (lf 1843421)) (lf 3309861))) (node (node (node (lf 9740205152083657170948) (lf 3391845) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416524425) (lf 711654507863588892) (lf 12416524425) (lf 12416524425)) (node (lf 876635) (lf 14764703795) (lf 876635) (lf 876635)) (node (lf 139104127590605) (lf 108863462883376) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147957907) (lf 131951059927051) (lf 12147957907) (lf 12147957907)) (node (lf 1466419) (lf 8264979101420431556638) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 8707863076682223829000) (lf 64327672045637) (lf 64327672045637)) (lf 2023655)) (node (node (lf 51129237069837) (lf 878304193998700596) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 1112467182681440268) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 999887087736700942) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139654084690112)) (node (node (lf 123708011454609) (lf 138551552344184) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751483038) (lf 990890335318802468) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930162520133) (lf 882795697656070180) (lf 59930162520133) (lf 59930162520133)) (lf 3506485)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 783718703803252776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953526433) (lf 11812134960) (lf 12953526433) (lf 12953526433)) (node (lf 15369543845) (lf 13154648132) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095555379332) (lf 3473779) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879620749) (lf 7084333436405832597532) (lf 11879620749) (lf 11879620749)) (node (lf 15906611405) (lf 7305550239107557474312) (lf 15906611405) (lf 15906611405)) (node (lf 958563) (lf 129754989428796) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 954870333855924252) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 9371810772940340330536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470535) (lf 936836692819181580) (lf 52232641470535) (lf 52232641470535)) (lf 2072701)) (node (node (lf 14832345229) (lf 1144021520219095098) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311925) (lf 846754799298174990) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195679) (lf 8191237152325639897102) (lf 123710025195679) (lf 123710025195679)) (lf 3293453))) (node (node (node (lf 1155205) (lf 3178833) (lf 1155205) (lf 1155205)) (node (lf 6912598055) (lf 1080987065535823968) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565910645915652) (lf 1112511166905303108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16108011748) (lf 7674638258362913259556) (lf 16108011748) (lf 16108011748))) (node (node (lf 88520417992841) (lf 3416479) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819226767) (lf 954848888547246108) (lf 12819226767) (lf 12819226767)) (node (lf 14966972559) (lf 7674584199774221926408) (lf 14966972559) (lf 14966972559)) (node (lf 2056371) (lf 8117504250012521594950) (lf 2056371) (lf 2056371))) (node (node (lf 1253527) (lf 1080971123556745246) (lf 1253527) (lf 1253527)) (node (lf 1564851) (lf 1080987063388209224) (lf 1564851) (lf 1564851)) (node (lf 123159665344664) (lf 103363488743436) (lf 123159665344664) (lf 123159665344664)) (lf 16980484317)) (node (node (lf 88521357582479) (lf 131954482479176) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 846761396367941658) (lf 139101174472885) (lf 139101174472885)) (node (lf 193520556802128) (lf 846764701211131930) (lf 193520556802128) (lf 193520556802128)) (lf 3244315))) (node (node (node (lf 10134610055) (lf 3244381) (lf 10134610055) (lf 10134610055)) (node (lf 10920724715757726105608) (lf 8264925054926368129048) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035945575395639430) (lf 999913472794427443) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 122056797306916) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6493974569610265067656) (lf 107213659177000) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 132503030849705) (lf 9371954881531346681884) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080978823360118928) (lf 8191237149027105013768) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549861) (lf 122060555403356) (lf 16980549861) (lf 16980549861))) (node (node (lf 85231410240267290920763402) (lf 1135014319756378152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543129) (lf 936823494652878856) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 6051225688587089690638) (lf 16846119067) (lf 16846119067)) (lf 17114833089)) (node (node (lf 88521357598865) (lf 1035951072684589152) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341871) (lf 129753110470764) (lf 8523341871) (lf 8523341871)) (node (lf 15101304993) (lf 103364428267546) (lf 15101304993) (lf 15101304993)) (lf 3457321))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (node (lf 1925295) (lf 8412426952121298173980) (lf 1925295) (lf 1925295)) (node (lf 1794253) (lf 16577708126) (lf 1794253) (lf 1794253)) (node (lf 1974385) (lf 8191345257408394657840) (lf 1974385) (lf 1974385))) (node (node (lf 12147957893) (lf 13087408248) (lf 12147957893) (lf 12147957893)) (node (lf 417811) (lf 1008893184392626206) (lf 417811) (lf 417811)) (node (lf 1531287651155091524) (lf 7231763265011608305676) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 206716307161144)) (node (node (lf 10805813403) (lf 1008913530995081268) (lf 10805813403) (lf 10805813403)) (node (lf 94905178124558541550665754) (lf 891811141905858572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344076) (lf 6936714440123032567822) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3227907)) (node (node (lf 8265006124671624773776) (lf 711654512695427100) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11806208975238779568176) (lf 12013830180) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 64328208785445) (lf 11007164452) (lf 64328208785445) (lf 64328208785445)) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 954848892573876252) (lf 6644080675) (lf 6644080675)) (node (lf 106115691421857) (lf 936845484885434416) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604257418382180388) (lf 1062946279820984368) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 756688309946753158) (lf 3244397) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1450149) (lf 6420223628153316507676) (lf 1450149) (lf 1450149)) (node (lf 1794243) (lf 720652915320127496) (lf 1794243) (lf 1794243)) (node (lf 1657386792527724592) (lf 129754184122416) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 954848893111255172) (lf 963877532842246168) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1482805) (lf 8264952085320225423400) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 6493947545257412608012) (lf 14295916741) (lf 14295916741)) (lf 8389615675)) (node (node (lf 12684861595) (lf 1135014320561684532) (lf 12684861595) (lf 12684861595)) (node (lf 16845889723) (lf 9395658764) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976408625308) (lf 6936768483318561112078) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3383707))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 12148088997) (lf 1080959577745129518) (lf 12148088997) (lf 12148088997)) (node (lf 581699) (lf 891816088298897468) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 13288865862) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3375481) (lf 96217938927759) (lf 96217938927759)) (node (lf 15906349197) (lf 8855220867485170778140) (lf 15906349197) (lf 15906349197)) (node (lf 5436465223) (lf 8191047997842755108872) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 108864805060676) (lf 1007667) (lf 1007667))) (node (node (lf 14429708439) (lf 107212853674012) (lf 14429708439) (lf 14429708439)) (node (lf 516147) (lf 1134999473396580392) (lf 516147) (lf 516147)) (node (lf 14430134471) (lf 6493992581253686394892) (lf 14430134471) (lf 14430134471)) (lf 14020088513050675347516)) (node (node (lf 52228882915351) (lf 1026927930309902400) (lf 52228882915351) (lf 52228882915351)) (node (lf 11658900734477227950108) (lf 936826793187762190) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9371954918371161194702) (lf 8191246159524894654478) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1135032460087623780) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 936857586157355078) (lf 1630279) (lf 1630279)) (node (lf 16107995304) (lf 103365099356196) (lf 16107995304) (lf 16107995304))) (node (node (lf 114910844559503) (lf 3383707) (lf 114910844559503) (lf 114910844559503)) (node (lf 62126769446959) (lf 8412670146501176623132) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 7305703361494888349704) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389599349) (lf 120959567364166) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319065) (lf 878304193193394216) (lf 1319065) (lf 1319065)) (node (lf 2023615) (lf 1112466082901360648) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 8707745985290935238668) (lf 6376104027) (lf 6376104027)) (lf 2089087)) (node (node (lf 122606218076303) (lf 1026937276360065108) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091061) (lf 10335182874) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 6493992588950267789338) (lf 15101321425) (lf 15101321425)) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3211615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 864774699392434200) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 13959299123) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441600868458) (lf 8117450194722365145136) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7674638256168252833928) (lf 107215269789760) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686377) (lf 9298239962830412316700) (lf 16174686377) (lf 16174686377)) (node (lf 5704933395) (lf 108860778528776) (lf 5704933395) (lf 5704933395)) (lf 16443416757)) (node (node (lf 837756402579759250) (lf 107214061240366) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 999897532694511624) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 84671925010446) (lf 68725987057749) (lf 68725987057749)) (lf 16980517057)) (node (node (lf 106113677893785) (lf 1135032463510175844) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 792723697793630244) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 8117504225823265783834) (lf 1859683) (lf 1859683)) (lf 3522863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1134992877669023772) (lf 1368227) (lf 1368227)) (node (lf 106115557171361) (lf 999895880608145456) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497681093) (lf 990895282852692028) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 1548453) (lf 7822176177757792567324) (lf 1548453) (lf 1548453)) (node (lf 14027432133) (lf 7674476113383164837896) (lf 14027432133) (lf 14027432133)) (node (lf 16175177937) (lf 8117459208518689669180) (lf 16175177937) (lf 16175177937))) (node (node (lf 954862087519273092) (lf 1080971123154092056) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 103916265447589) (lf 7084387486198430908456) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416773) (lf 8707556834106585333772) (lf 16443416773) (lf 16443416773)) (lf 16980599019)) (node (node (lf 10805813389) (lf 954870335869190202) (lf 10805813389) (lf 10805813389)) (node (lf 35738222026805) (lf 693632411363393550) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 8117360104038119899150) (lf 69825498701911) (lf 69825498701911)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 117657408553032) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 12616958003) (lf 1630403) (lf 1630403)) (node (lf 15504007335) (lf 1062970469076795484) (lf 15504007335) (lf 15504007335))) (node (node (lf 927837190414786694) (lf 3473785) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34637904994319) (lf 8264979100320919928860) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302181903) (lf 846764700003172360) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 114362363281476) (lf 2056437) (lf 2056437))) (node (node (lf 153933305790472) (lf 878300893987373086) (lf 153933305790472) (lf 153933305790472)) (node (lf 516119) (lf 1008905280631341108) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 7305703363693911605260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599021)) (node (node (lf 52231030431759) (lf 1135014321366990912) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 999877188910473230) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 114358739402766) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3375385))) (node (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 6641539518842936737816) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 1112511167039520838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726115) (lf 108862657576996) (lf 15906726115) (lf 15906726115))) (node (node (lf 97317584773261) (lf 3506559) (lf 97317584773261) (lf 97317584773261)) (node (lf 1369155863667154990) (lf 9371900838335818137628) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1513271053890756686) (lf 96766150443016) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389566565) (lf 8191345275000580702288) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349897) (lf 107213658587176) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 738665109102297096) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 8117504218126684389388) (lf 14832853203) (lf 14832853203)) (lf 14093884496544902398014)) (node (node (lf 8191210140627843104918) (lf 1008923977362178134) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 96767761080368) (lf 4362592315) (lf 4362592315)) (node (lf 123710025113761) (lf 7674638252865355120666) (lf 123710025113761) (lf 123710025113761)) (lf 3195173))) (node (node (node (lf 9740205143286557491204) (lf 3490145) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716705222793) (lf 6198817663272125448220) (lf 101716705222793) (lf 101716705222793)) (node (lf 876623) (lf 999920075568562268) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 7674737344151785357360) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 123158389719136) (lf 1269907) (lf 1269907)) (node (lf 132503030800529) (lf 9372080982320913285148) (lf 132503030800529) (lf 132503030800529)) (node (lf 8043744303020015894674) (lf 8191345235418162102280) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974951)) (node (node (lf 981886983952621714) (lf 1026927929101942830) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 9127780360) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861204) (lf 891800696679612430) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139654890127552)) (node (node (lf 106113677861009) (lf 1135033563021803622) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819226783) (lf 936838887815667748) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 122056126218266) (lf 15504023779) (lf 15504023779)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1026907586123563038) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559201) (lf 1062946277069520944) (lf 12953559201) (lf 12953559201)) (node (lf 15906676901) (lf 990899680899203140) (lf 15906676901) (lf 15906676901))) (node (node (lf 147336437276682) (lf 3359091) (lf 147336437276682) (lf 147336437276682)) (node (lf 1941693) (lf 9297915703657241051164) (lf 1941693) (lf 1941693)) (node (lf 14832738501) (lf 720654014831771656) (lf 14832738501) (lf 14832738501)) (node (lf 16174948529) (lf 8707854098070271393852) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 5838675991) (lf 5838675991)) (node (lf 12685058213) (lf 9371783751342576058408) (lf 12685058213) (lf 12685058213)) (node (lf 14832804037) (lf 846764700271607820) (lf 14832804037) (lf 14832804037)) (lf 17114816731)) (node (node (lf 121506840682637) (lf 1080971125435793466) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 806234502782550030) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 7305757407988951777294) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195149))) (node (node (node (lf 1122437) (lf 3162443) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 1135023663994601556) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 1112497972765573188) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023721) (lf 15839002732) (lf 15504023721) (lf 15504023721))) (node (node (lf 88520417992845) (lf 3219847) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879702671) (lf 9297996768450533867548) (lf 11879702671) (lf 11879702671)) (node (lf 14027448463) (lf 1062937482117349384) (lf 14027448463) (lf 14027448463)) (node (lf 2056439) (lf 8707863109667572662340) (lf 2056439) (lf 2056439))) (node (node (lf 153935386189832) (lf 963877533244899358) (lf 153935386189832) (lf 153935386189832)) (node (lf 1515687) (lf 8855446067257749012544) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 8707655913298387664908) (lf 15101239449) (lf 15101239449)) (lf 16980549869)) (node (node (lf 88521357615247) (lf 123158389325896) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107357) (lf 738675004706947098) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457348688) (lf 122055320911886) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 711652312061558808) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575865442498) (lf 13288529990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056427) (lf 8191345250811324891172) (lf 2056427) (lf 2056427))) (node (node (lf 114909770817673) (lf 107212585435160) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879702673) (lf 8855446047466539712540) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353681) (lf 7305793433487435923464) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852564533) (lf 122059750096976) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 92367030124555) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 882803942382665736) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 8707863078881247084556) (lf 16846151899) (lf 16846151899)) (lf 1148555360443547838)) (node (node (lf 88521357631641) (lf 1135024766928781398) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 120957017227315) (lf 4228341791) (lf 4228341791)) (node (lf 15101304993) (lf 7231970438291049119770) (lf 15101304993) (lf 15101304993)) (lf 3375401))) (node (node (node (lf 84122371432583) (lf 3457381) (lf 84122371432583) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 7822131141761518780444) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328519692063621130) (lf 14765416540) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980484325) (lf 8117504237917893689392) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295474323) (lf 131951059927107) (lf 14295474323) (lf 14295474323)) (node (lf 434227) (lf 837756400163045406) (lf 434227) (lf 434227)) (node (lf 1531274456545771588) (lf 122054918258696) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 2023639)) (node (node (lf 51131384569883) (lf 878307492533633076) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638710399003) (lf 882782497342382092) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766869) (lf 1062937482520002574) (lf 139103053766869) (lf 139103053766869)) (lf 138554573062336)) (node (node (lf 7084274890716363292816) (lf 139651063988344) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1581121) (lf 999889283538378788) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 936838893184614436) (lf 55531981545509) (lf 55531981545509)) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 864783497096069160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953460897) (lf 16577331248) (lf 12953460897) (lf 12953460897)) (node (lf 134706081079493) (lf 936857584882286662) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1171471) (lf 3506547) (lf 1171471) (lf 1171471)) (node (lf 15906349233) (lf 7822203199355556839452) (lf 15906349233) (lf 15906349233)) (node (lf 14832738445) (lf 8190993954647226564616) (lf 14832738445) (lf 14832738445)) (node (lf 958547) (lf 7674737355146901635140) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 1008892084880957468) (lf 14429659287) (lf 14429659287)) (node (lf 466995) (lf 8265096200508301541416) (lf 466995) (lf 466995)) (node (lf 52232641372183) (lf 990879888347725836) (lf 52232641372183) (lf 52232641372183)) (lf 68727732019293)) (node (node (lf 14832607389) (lf 107215269199936) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311901) (lf 846775145766289422) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612375) (lf 8707745986390446866446) (lf 140202699612375) (lf 140202699612375)) (lf 3326221))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 123154966970464) (lf 11342766243) (lf 11342766243)) (node (lf 954875284410613892) (lf 13153894451) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131956832239784) (lf 8117360116132747804708) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 97316511015049) (lf 3441021) (lf 97316511015049) (lf 97316511015049)) (node (lf 855780697969049742) (lf 1008892084880998428) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 8707601867903835865096) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8191291226307494019142) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 107212987891742) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 123153356161096) (lf 1466535) (lf 1466535)) (node (lf 14363033752) (lf 7305793435686459179020) (lf 14363033752) (lf 14363033752)) (lf 16980484285)) (node (node (lf 122606352326807) (lf 13087211592) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953559197) (lf 936833390257528858) (lf 12953559197) (lf 12953559197)) (node (lf 15101321437) (lf 882793498230161434) (lf 15101321437) (lf 15101321437)) (lf 3277083))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 10920724719606218145800) (lf 783709906099617816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489704943750) (lf 999913478498795600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478821) (lf 129753378816036) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7674566190327676371080) (lf 107214061830190) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106114751783057) (lf 1026906485001322524) (lf 106114751783057) (lf 106114751783057)) (node (lf 8855446076609906966672) (lf 8707745983091911983112) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980549845) (lf 129757136912476) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590831888008332066826) (lf 1144021519011135528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 936847137911209992) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 6493947546356924235790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114734817)) (node (node (lf 106113677910169) (lf 123158389522528) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341855) (lf 1310771) (lf 8523341855) (lf 8523341855)) (node (lf 1843409) (lf 7305793443383040573466) (lf 1843409) (lf 1843409)) (lf 3506473))) (node (node (node (lf 6198790635083801870468) (lf 3457383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1532067) (lf 8855148809891132719132) (lf 1532067) (lf 1532067)) (node (lf 1925325) (lf 15838576691) (lf 1925325) (lf 1925325)) (node (lf 62129722499121) (lf 8707854091473201627184) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295670937) (lf 138551552508028) (lf 14295670937) (lf 14295670937)) (node (lf 1482931) (lf 1008893186003435550) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 7305550241306580729868) (lf 14832804051) (lf 14832804051)) (lf 2056315)) (node (node (lf 88521223397517) (lf 1026927929504596020) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 1112497969007476748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8265136760400524181660) (lf 7305649321597894688782) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3252619)) (node (node (lf 8265006124671624741008) (lf 756690508969213980) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1441187619047702584) (lf 11006828580) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13134604257418382426180) (lf 846773497706807344) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p32188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e2812c4ab0952369c0dd8d65034611c4236815f01d2000c004818f007a407c6d28575204a13c464e8143020d409623685750ae613c42608107025a01ba811c47102e6025a810d01b0952389c0e18ecaa03f153424f819d0b86407a42dc8b710b5407e286857ea03712ac6d584a51c4e403467384a920363b2a80ec87d115a232a80dce27094a174480c80b7015a017c02e8c5918aa3f9c0c781fca0333b348058d4ca02f02dc8038011015940562548ecaa0071534801501380aa02d40565011885a126c020861d0881403e0778f52a01b015405e80aca01700a47ff500981de15640b45007893e02dc0cb809ca00b00a478d50038b7e16b27ffc46f1fc13fc637b86f30b611316260847108d616cc2c18581098a13c47e64fdd88fa11e47e8c6f70de6169a79ac02900e137061c1816a898b3f447ee8ff11e6a125c6e08ffd0936129c76384a7098a11c42378d4d1fd63b327fec4a71d25370624d84a7098a1304255847108de3ff46a6847d1ffe36ac04b817102ea37047a28de49fff1e74434888b1ffe15ac8014dc18386071c6e050038cce3b327ffc79d10d2222c2d9847d08f2389c7668dab082e070c2d486670cca159c2f98fff0a222af4800c1e50a853ffe23d8479015a07fc008853308853ff624b8ffb894e3b1a79acff1094e3a9a3dfc88f0f7d0586286819f0b0104660b0816302323cd40d94ff984160a127f8cff11fb93fde01d80849feb1ccc39d86c29fe7016c22d4ff1895616cc23e847b08f214a42d3845708b21bcc3aa824900c2018c6bc8bb5069e054c2a04fa59106222c45a88690f721e747d24fe19fc23c6a7eecfd31fba3f627f7c511020d3fae3918fea9fdb051c28880ef008a041a7f5c1791fd3199c78080969fbb14447ee4fe7881a10741a74fe588f63f8e182830300493f8678086669fbf094c10c4fdd8b663f6e0a385429fb312a471a4fd78a1a14f27e8c49909523f4475c4fd590d21fb27e8c4991fa2129c2948ea69fa712a475c4fd1893212ac2d9847d08f216a46d081c31c393f3e0e185a89f9b00c47ce4fcb9f92099c1a74fc984ea05240424fa1808a125c7d04fc7893a3c8a7e2c1bd03820d3a771c2371dc53f0e434888a8b5f011c22145ab8b5e120c2d54fc1890a122c2d44fbf8076110a7dec7010e971bb43a54fbb8d26137a7dcc339066a07527dbc5c50b0520ee41d84769f6b208c41f4fb380623ec678d84cb1f031e7c40988468f2322943c848c59f0223127d7c8b711090df67b5830a82b30be40ac837c9f5b0be41be4fab918e23127d4c54b0356057a7d3cf9b1e353e96049800302bd3e8e3d18823916e208a7d0c509087d3e7e78287949f3b024c21c8f9b8f3e204c4154f9990ca22d441e4f978dde3b8a7cac14b01011fc645687f0900b231c402431d8dba0db417f83bd04560c727c9c6090d853dbe7b7830a9f2305440404f8f8a5216a27c6c15103f53e2e27f86c29ee31bac1ac8f709f13051c0824f878296042a7c2c0ff0afd213637586cb1dfa1bec7c0884c9e1b09641988f0d0fad3cd61988f350f8d1fde11a8f7e8f0b1e143fb430b85ee0c2a7c1c8bd1091346e68d8d1908c234727c0c8c7114d3dfe1b18f758dd63dd27becf7304bd1f7644a87dc9ef72064455c8ad11553de609a8f778f0622c27bac25f0df63dce3ee8895115d3dc637d83091edf1fbc45441d187e6072a0e6c1cd068a074240ec78510393db62e9857e9ecb3d9409a47b3915a1eca429c85310ff225443f47b1917a1ec244bc7af02611e1e3c388970d553dae40b87ef917a1fba3fcc7870ff20cc27b4c8190fb722b43ed4879918e21e27b3c13106623c343d74f658f6622b440c4893912a224a7b1c70d0d852d660a880848f6b11845ac47838f061ed27b0c3010de61c643614f578dde17a47ab4f5f85fe0c727aec14b01093d6e383837b85f20dea7acc879118e1eba647c8c71099322e6478c8b08c232327abc4490c553d562eb814703260802125c20904953d4e2a981689ea32a345828395161d3d3e36f87449e9b100c1988f0d10293d2e0c98f498a2e15fa7a3c1bb1e8b03bc0b44f43808202727a0c18f1e7f00f404e441b8836102c1a74f3d8a52116279dc8871e73229441245238de2148a79bc49f007a067404e4ef780823bda79ac8ad0ff9116e217845a8fcb0db41b881fe85671bb41ee874d0566233444a87e49e6700bc798cf1b059a3cbe3cb88b70fd53cb605680af0106020409383ef1e570dc477d477f9e361e643bf882508753ca63cd8f27911e217a792c4250bf600cc21d4f238ca61232790c14302091a4634884de9e3f20a43eac8690fa93c761c081b902cd1f4601787d11e37022c04a4f198066094c2318f17809a01c278ac08d01453c4e15b80ae9e2309cc041484f8a421aac4278f0f917a2262416c8b510593c3646387f89e17013c0514f0984da020a783c7950f4322d43d0413f827e0d3a782c8b50f713c0e3dd88b70f453c0644588690f391f4610e879909c722943e844e189c211e42714eff8ace1b44394486f90e221ba77ec4e50a413bee37a8243069d3be61f6871907153bde24d84409deb0f4c2014ef38de63bc612386329ddf08f41584b2d86b20d7c5964eed8a5e047c2a14eeb8bd21802774c2e51dcf026c154427184e209941a74ee586a60e3c1fe4ee38bd218a237cc6eb0df1) (ReplayFast.packedGroup 6 0x3eea805c54d0afd3eee7dd90371a053eee6dc900b204636cc25285cf1f75408e238846f08da1c8c33388891116223c434885f0f3a15d404c84f1004e00c48128da0a01711c423780d71fd6328c6d9900b092240fa0e3c0750232131425684a5038e05c46d280c520be408c6ac505f82e205cc0bc8def1dba41560db900e9b4b03142e781c303fa136c2e7847d0b5a1d8427041c7823201d426284ad038e369281ec7230ccd3d2e2f284e09b4b0314238846f08da3b846d28edd0e46199c444888b111e21a442f879d0aea13c48118d590132009c01890251d71369606284a51e95071e08c8693038d35d615e834e838f046403a80c50b9e138203ac4c5095e12b40e38d75023201d426284ad038e369481e504d806e01fa81ec47108de3b747708feb1ab1369608c85d31b49409e1f2902703a5402618083eb0715369682a8118838f046426284af094a402481e81c69a0b36940bc81771a09369668f81731b85071e0b8904d20be35e424a80bb038e369282fce3120bb05dc6e2504d9c6205e4692503d8a9a35e481e8d2501763cda81ec17102e637140e38f44a0770c041c5502786721082812c42d091e10fa804c119098a12bc252846f08da409480484951aca36e46d987230cce2224447885f0ae616cc82350099c6e409481390091a49409e3918e30a04b04642e09054a01311bc333888b10d21e7482d48858cae1b0a08cc4c5094e3a5426284af094e04646d747ed831e40f208cd025098a12b42538885094a13142539025023202dc80b87ed015a004400c8fa51da605dc6f447eda04a131425684a70fda22160e18ed68fdb409408c84c5094e1fb243ec8ad10f91fb625280b7015a02c4155805d00be405c237846d1db231a46368ed30e46199c4428889116e223c3f5885f0ae616cc15e834f204e054c0ff4119a04a046426247b982e21ee46a78177201234323dcc17102e605e482f43158306403a08cc4ad094e11c42378ed91aa23b5c0e18feb1da604640b8817320b9046623784a71db2354425284ad1dae070c8068ced00523c6c3ce8869111619942f98797116e1e3c3ca88b50f7220443f6900b08e23fac76990030ea21d542a685c50b521c746368c6902320b3c16882ab049a094c0598e550022006c02f805d046240ec1a783150afa41341fcc4e90d85046625684a71dae17140268c6718d612bc238846d07ee0fec1c983f920c60464128806d025a064c0fd50639bd2060c82e489991321aaa830c03d030a03bc086505fa012379a3e4c8710f9141768078de8a0b711c404b5051a09a1b0a812c4c5167b129c71640758bbe01d2235c46b0872159c59e482590b620fa262c4c51d2501d624a84a520a101ce03a800100e513167668825098a40927ddc4911f753e76018847108d6160c2be817109e23e72262c4c50ba6415426250598a2e415e21680450889415624884a5208d414e455886ca0a302ec7dd4851915a2142827c20b0461413621986550919412632b9048a09710cc1088024a093195436150478d261362821c055016a02ba262c825098a3b34812c7231d8d3ede2a68fb6898b13148128824a083015401a80b50105409624f871d033a175482044c5a04a209471384c52085411628b8586a0871c742ee8193208314342c3503f8e3a15342e281930b0513162628848a0673f9c3bb44c59c4e3b0c76684ab1b5640cc2e284a5038640346a684c502e240f60a381f8a0673b342558dab104a171423e871d017a353426281710a1a1602262c4a50386339c238846f012e1e74434888b0fda204433285f3098a0b3c16882ab049a02cc008801b206640ee23f8231060e0e8c1ba8284898b11c404b8797116e1e3c3ca88b50f721e7c4098847094a070c41285890e3a0fec1c983f9207602cc0248029092e3a9c262846704a201c281dc471012e1e5445a87b90f3e204c423879d10d21fb42c482ab059a0944262c4ab092e11f4238846d18a6315c753811908ce37942688183098940e6216803b0881378e00d82849093405476147b18f622122412ce931c4e378c4129037892a03447a04825904a3b0a80cc12d020d3fa62ac816a9d3f08441424e8d8d621ae43a24de39c4e20947468de31d3e12948128f4b8922176c26d4e9f9c4e20947468de301ae40626f1c47108de3b046a58fe91b463ffc7f58173096200c475e8de31d7e3a7c2a985c5092e3d2a81ac4330d8540ce67382531c9d40c604d81049f4b05fc7d2809ca05f0dbc210502d860e0882815c313021540a67f381fea04712547a04fa588fa05a2746ce271d1a02dc4128ec3092a17942528fba9d1b389c4128fa51d2234ec746900b1ffe0314669802700aa3e427d2ce271f4a408c0db8d4d02e63792813c3f7059d3e967139023034606dc238846f08da3b346a68de51f4a199a811d0231c4d4096238846f1d9a35347f58ec6a04712948069018a043051c0ff5019a032339a80dc42d1f413fa6238846f1d823fa46a54da5815a004404e4d65892a02ec2528d649adf13c42ba4d658d26173426f4cff821614340d0480f911e203a64ec8130f3d209623784ab203640846d48d970cce222c434879d1112223c42f8887114a209444288b70f1e220c45a87b9095612a46d3846b1ade06ec6b2902319fe40940b881771b4a17142a6849f1e6e3d2c2bf80c91b3613c464e8467005a)) (q (ReplayFast.packedGroup 6 0x82610480248c4705f477146118c22188c3615047835a0e2a822c6270c7940fe0219066801b3c142a4800d02bd405627885709f9b3c142a48163001b00343fd46ab8d56202c1bd4fcb805202627e4c14320993ea624b90589ee30adc1794f3d80960282796c139028a0d3a77ec04b1e293bb624b90449dcb12ec03080b29dc703bc08348c784da0212137c1ab11360024050426384c609bc1a748bd8976018405648bb80961e543d08f14916f00dc7e548b580aa3cb2456c08b1f991dfe018877e914b1bdc776488d894e2232445c4a71115228e3668f709143109481f489f8bbe411a44ec0371f91226e0478fa891331bbc771489589723cf2315c6ef0c5518a637786288873109421c443d884a10f221dc42508750dfe17c837e8a431bc429048778de23bf237ec6eb0df91bee37586fa8e9b1bb43a647498dda1d223a7c6ed0e9d114e213845282bb023c0ae4163811e058a225c427089511462138450889f109c227415f811e057a184c2f706110c3617b830c81430234050444d884e1132438c3cf1dc9025e04580968133022c04c481f82fa4152238c4711027129c80a480b903e202a3f3c81f0fcd1f2e40f87ca8f6f207c3db47ff915a1ffa3d5c8ad0f55014e45680528f03204c3c047a990261ea236dc8b70db511de45b8476801f22dc00747cf916e1f3a075c87101d51dee438877a90ab21c442a484b90e2212a3e1c8710f8521d644a8876906b225441a4869917a22623c4c8bd0f11219645e88ba907322f443a4807917a201a3e2c8c70f89204643488108efb22943be4831914a20c23fdc8b50ff51de645a8778906f22d443246db91461b6a355c8a10d55200644f86aa8fff226c35547fd913a1aaa23bc83908ed1fee41b84768663200419847ad8ffe0cc23d5c7fd06611e2e3fd833081d71eb407547898f5603aa029c78900a51dee3c58052801f1dec00747818f02003a3bec77d001d1de63bc800e9e1712bc0468f0a9f7f10b47df506d87ba3ef22d7c42d0b5d117e217845e88af10bc22b47578de61d5a277c43109dd10fe216843e9de31bd477846338dea18ca22ec42f08b9116621784588be310cc2f84445885a1112221c42d0885110621684408a5f1bdc2974ef7885a3bda835c4f10afd41a6061806109763c4a13fc01f04fe05b2833c34f028a0c4c082506590461e3a831c6950ee93d262eb8f48898b15442624fa1885e3e827a4c4971e91417e25c8f8ea0b711e4241857ea09f182c30c86c29f9f12f42a685c51f9d3c3606a80888147013c04684270f1e1e8c417806f00e20284051844d022e0f6c11a8f0ca07f00c42fd877ea02f02343c787a300de028409681a303f1400e02b9002911b022c4464ec981923b22801c059069d3c3679a806f06c23c327f8c71d0be619aa7ddc3310ffa22b43f182b09e1f3cec3324ec9893e065c748c0350139024e230803101261332446c02911191e4e4098792911b222c049c83f1856024a445c465099902260a88273010f021c0088088909310b424b8509008e10fa401c7230ae502560268f3480eb025403a8e94838f0cc43558f0f0ff501d603a84a70cfe3a4204ac075012a071c23847e584d60d3a3dcc6dd0e891e7e1b48104898b153c3614471909212b476b41c7894e12a433f8ec8812b12940e384c5038602b402e805f016201d47dd80950ba201d433e8c6918da3f9c3ba85d10eaa1d441a790330fca1d1435886dd1de218fa04ac5d1094a070c056805d00be403433e84710a9a405c8018ff10eaa33b46348ed91aa200a41a780950fca1e7c81988130e3a22323cbc275069d0e2e198881f1005071e26280bd016e070c1c580750ba23eec3dc81c708e211bc2368ed31db235446768723012e00a43ce879f0f2e21a440988b711162044431878f0cd215d42f984f1207e09341648253075239541838043209d40fe026806d204704b42a14fbb80ea129c0e347bb916e1eea74fc6551d3d3cae1a7805f057602ca707c5430c8e3cac31e4d658c8e19142f78632911b11bc4468e0e871713142e280bd016e01d433e847108de071c2538ced1aa23b6401480950f3a1e5c43488b711161e3c6b2824d04a639541c5871d1c1f19a46d2c5f30c8d0e2e252854d094e31a42e281c31fe20e2c0c18169003203cc05982bb20650e2e2e284a50a9a129c63481c30b5a1d443aa838b041636947db81e90eed3696252854d094e31a42e281c30b523fc423f8285057614ac8194d65809a01c40368463025a3abc59ec5090a85131603a8b3d038f3b3433f8ec280eb01d426284af1b3201d426284ad1d36129408c81c702e2369403a8e129a2f345c70781751b79071e03a84c5095a071c74d4c2d8f1e30ae45b87968bb3176426c446b985630b41a741c7823235940e38075023211ac2624f9d8b8e136277cc4f10a85217e2168047088111ae252846f1d3a34f474c905b0f3a1e7c4348813111620ac33385cd208e123c74580310d2611ac23184e1018233520e3c4c5023201d42a685c1092212942378e9d1a7a416c3ce88691116199c38e81c719aa030426d41c78afa217c23181c690bf15f47ce81c78a2e3a2a03ac4c5038e01d425684af1b6d01d603a8119206e3eec0e38075098a12bc42f488f86023be242fc1711a0605cc0bc8d671b6606ec807482790be223c4134fbb823213142578075038e) (ReplayFast.packedGroup 6 0x489e8018084912b10bc8af889500c20372912c67f099d247e48f865d0ff5488e025909ba1361e52910c1a30b51487e0c8841703f5487601a80c90101486e7948570a433151c2548476a42f1e646158f39107e10e426584f10b66160290ac4ab1e79161e027844e8b03160423e8586a427125426e52118102020c1209130a41f013c226520d8ab206ec2d4520b904e15d2904c5e3082e0802903c4a11e7d1e9e7c084ce82930524188810480031e743d38f1b00020282902c04d0899480e7da8438a40305d48ffc031013147f600c855303161234141816c9ed30d6c7b451fb81de47e61c1816ca3ef1b2437c4f7f80d63dfa7b4c25f1ed2100a09ac11502691c3e3878711091947d60ee80a703a547ce1ee874aa3e3118426551ef885a125c24651ed893e065c2bf51eb884a119c3bf45db8922176c26f51e98d9a1bea7d6c7091f59479e1f0903aa3cb1b442b68728a3c7018425d80aea3c31b441ae91df873a0c2a8eec05b08b214d404051db8d9604c47bb86faa3b30f541ff51d787a60ffa8eac48f20713e660b29008899312a42648f990b2d474e1e991d186be1bec7bd83fea39f178c29e51cd88de210426651cb8cfe222a8e4c4ab099a465478a51c78d16471624984d8a38700bc78d51c18b6a13228dac4cb049e045c8da51bfa31a222a8dec3f30ead463e2ea918ea377012405651b9a0de18a28dbc71d0af946d62da91b38d062244428c87d10a2455631486a90a411fce3ee87f28fb345547a2460184b21f6430051b18186070c0ff518b8a9a462a8d7c5530afd1f6641c87d8a35b122c2bf51ab8df63dec1fe51a989fe142c88451a7a322132a8d2c55302d9468e84d878c9e8f05f47a351a18c2a3ea28cfc77d0f31467625e81c30159466e39e85dd0b06122c33d5199883e08028cbd09b107946563d48846a3271fec41e51918f26211a3c4c00f0f121e2a8c7c73d0af946364188840a31712f42d44f019e023c6a8c4cf811e35461e2a48476a16b070c85a47e98f421fa28c2c631069d460e3d09166a3030064042517f8ab2074a8bec49b215145ee11781089f4700b425784631e7a3e8c21d51618dca45820a6c14d020d087621d882910561f543c9821d22f3002c038516f88c600b48b751778e2640ea78fcf1f043945d63c98070a2e7172429e5171839202b28b7cf190bf6419232bc5570cad45b601e849b210d45ae2ab848ca2d300cc2fd843ca2cf013c25780a0a2cb14b422c5019805a10e480c806ea2c717242a0501989e240628b0c22f1ebd404e80983ef208522d625d805b08b622d422c515f80b6455a8aec49f031602728adc3590df505560aa8d74a2b301848abc42f112945561f5816c8c3f2194393460f8c1e187c36146578cae12328a9c61d04614546020849b229f142421f514d8b7e15f23cbc2670f2d44c60aa9130870b082c1c28284a29715347e35149886e269a7aec26d1eb935d615d8d74a28f1e3c6158fcaa28b18742d751438baa15f2815c14d20554506319863ea27f017402f834ea27b1264854513b8932421a89cc01b046144de0a6813d069d44d630a9056a26700dc7ae4ee383123b8a898c13b069d44be032834ea25b03bc01b912b8a1a052c08351298a4a13ba893c0a11e0e0262892c6270c85448e025806ea243443404c511f806a032404e511d8c62117288dc2110be144662eb873d0b05442e8858f0a844703bc08282230049445e08286e7020d44563899008a227070c25e900ca223120c806510f8a1a0422886cf9b0875442e3d18c2b1e354426328864f0d85441e0828107220b1b9c7af502d89e210dc8168108a207194432790b2a20313143618651091943fe2168499091943f62ae838902d943ee2588efc9fdf01147f750f98932185402284408c43126431050f78d8643d6316863ca1af12c486b50f3841a18b42f846218c42217a86ec25321ba0252878c61704d2191a087c3070213043c0098108a1df094c876d005185a3cd2875c153040143a60db80b28ab7156c36150e7809a00a43ca8799105a1e4479c844f012a10ec21c85e9046e18a436a90e590f620e430050e3836e419a39ac49d0c26182426285830afe1cd47c550e1836e413483350df9e3243766169004a1b71e8c86ccc2b2009435e0d580a0a1ab13ac2ab86c2a1a700dc04250d18a3614ea867cf071e15429601d90a4a19b1cdc36150cb893a432639e867aa18f178c3bb50c58d1219ea861c71d0cf543062f190bf8eee42f63ba90bb8e1a1d5a85cc0af03b202ca7c9c3ed0e321d5a43fc6131f251ff630088750ff91eb643f87aca16f02b402e834ea16b12f42d650b38a02143c361414f8a92058a09fc14f027d42c641590af993a0262856c439105a2082855c52d025542a601d9086a14f20b43c650a580b60202851c4f12143051c84fc5e30a85427605b8f36824b04840928024a1371e84050509988c6113a84bc5d70b0542560a385e303f1424e3718624a1230064040508f81923d02846c441087e422e28086e30c161b0a844d03b1d3d421e288843ea10b016c01250838a661162840c52908ad4196832843aa0ff1b94117836b1ebd41f62318438a0f705440435079a00601fa7a1c49b1e8541de0ba8096a0eb146c839c5e30a8141c60a88542a0df21a443d506782fa3d1282cc5cb0b5141561ff8807102d413624182b70161))) (q (q (ReplayFast.packedGroup 6 0x3bdc2f986650cd219f433f872318ce31d425985d8800302345c3800116d6012c7c8879d20093e4601487d510220c545fd828f052630bc63f92db25e631d42128849187d0c5617d82f71fbd00065c382c1013e0bec17b8f91000230bc147829717f631fc01791c323aa1e7462987d500b6087c10c85fb049a30fc01d8ff70106050c07140019f22319c25590a90f3a000404b81a302f205cc5ef8c75062a2f1a854c81117be050c8548c5323aa00c40178c3f17f60a4c63f92db18ea3ea428b819322f54b6e17c82f702f21c8c1d351d5809e109c04692f2a1a70bec17b90d2a1532f7c0a187d505f60bdc02d90a9187e00ec042824d04da2fec869c02f043142a602d8bdf0faa0bec17b803121522fec10c824d02a2434a854c03925b53e468ea8bfb007242a4629805b17be035c7c850a9811a109c02792f3215200c461f52f385fa0bec97951d5811a0bf417d802f23aa314c213804f25e5475601782fb05ee475401d8c3f1e361e743ea821f043217cc2fd824d18fe4d363458646a3ab016c2598459005e0bec17b8f1b0f3a1f5410f82190be609348ea8085187e17ec63f8535238d4d2e026924ea693129c2329298a29b15348a64f1d83023c72854c48f21514d1e01b8f90a68b12d494d5343a2620212895c14b22554d0602a80bd1f213c4601d8f10a67f12cc22c533d88c23c92748c0cd1d214cee0b4848301591a462498690a02f012c80b533981ea009299bc4a90b6a132a99ac4f124654cce2948fcea06b10c481a5331893e067401e80ef0aa641840838585265f1b841b582911ebd4cb62138547095a1fea7a3c5591e8d4cae2a38574a26b126489a5329807610fa8a7c497229d4c9e410882b1e721e843c988411e2a01c416284cca35f127c8d74f1f9e3e10ea907c463241d4c96077816ea64712c40505175a2ea20aa990c4b509bd4b0e25a92c2a63f03bc0b34209885e01941044e118a5616a26decdbd0356384298ec7070e51345e36b830a9a0b341468b531b8b224a2298cc23d1f2d4c5e1b186faa62b0d9492c531386c61bf2976c3d925d94c4609381d49ecb04541ae8f6523ad4c3e4028f5aa61b0d6c985c6cd23554c26035825ea60f1b1c37d53058da60c2a981c6cd06114c061b392ff8dc23d7a97ec7010e9d488e9118fcaa5f720547d5874aa5f31ca497bc86511514bd60188f1b1f3645a28e8c6c723a14bce8cf8f1aa55f15249578f9f012d4bc63a08582a5df1c243a751478052012c8a38070a5db1c242c9874ea5d709b406e52e981320e9c407879aa5cf1f6c12c52e58f2201b2971c8ef00493e960db817f1f4a027400c847901594b8601b8f94a5bf1d540e285aca25700dc8c0912aa5bb488441e52db84da2d6296cc179012d4b5e01a8055016a3e527aec0391eb9092e1308631049547e62a991f8a5ab14342a14dc18aa606346e052d384a60b42968c253059947ee0c391faa59f018401252cd830a3cfa930c4b124c14b2e0a390728fd31fa416652c986e209da95ac04d08ca4ad2963c4bb00c222f422c81a30a361662962c34904ed4b0e2e784daa56b4ad4445508189724202412c8250ae549ee77e823500960284014806f022a0f6c93d52c18296021a95fc4b31fe54af625984daa57704b403952b9834604b42d981fea56f12ac02584cd256b464403852b383220802958c0f3036a05a2957c17502bd4ab67948096a55716d425484ce861b0d6418652a985f20f5c1c552a7846e18aa952c3df0e9918ae2f4862aa44312bc91052a38d16124c26e52a1805a119c21c5211a086404c908529f806210e294ec5e90c9a41bc7cb5221905a1e84027920f0142146c910529b8922176294cc04d089d198e38e8662a0d705c483552978922227a413c439104e15ba94ac0ad03fe017402f8fe6a527171c94752918bbe1382947c69309c14a363498776a15f177c2a148638ae642bc431528b81b613828c7c4930b9a1a3c26c469f816e070c45e44fd893a463a27bc4fd0d3e13da944c11b10ed04de2b386d109f904be09b8325025d1d2638087489d2312547485287805249da88ec065223944be031912ea50b126c21f51af831646ba941c26f0f294a0625984b50a5d49fe2a684b90b4d49f6233804b09561e543cc87a10f223c540508071249e04541ed823524f70d847b3527982e609ba222c041088949de02584ab234f469c03752758296150a939c8a50a7149c6026846300dd49be12c926d9ee61bea8f4c30d0fde22a48f4526b80c212ec22c526988ce132a933c01122714996257920ea4c712ac265526183563cf292fc49720ad497625b80aca4b7067c08452598d961bea308c611008e11128d1c04b234601c23dfc7bf02c5492618082ff2491495e39c8776a4ab00b4832924ea4a7105c0fe47e78fce2202928c1930a2e0114086524f88ce00b4037524d80623c6a925c4ab1e2949260cc84170e820f2a137cf050f4212c41375247985620fc26652458c360aa2304c6090989490e37b853ca483012c0278c8ca24300c489041238246009291fc50d0b011efe3df879b013148f626287390a1616027b4c3d1058608d47b4523b8a16131291ccfb50999456e366915aa46f22ac4485235900a22e2919c0311f4e10e2918c4a7099948be0258070a45b05cc04b522b808604123bfc4250efd48a631e8f03845209da44dcf031135) (ReplayFast.packedGroup 6 0x3142ed415d80a615742364053852e0ad40188f1b0f3a1f54236805317aa1efc18a829317dd014e15a873d00623c6c615883f084a022c17d82fd0f2a1de4782879d10221f5415a849d0ac2000419586a706520c9c35082f905ee19642e28b4b169e0e9c1d18725117e22e43e28b5302ba0a4c5db831521a6014c1648b5d88c248c20aec16302ba152c0d94b5383062d725a5c5c50062109404582fb05fa3c6c3ca877900920ad424e81711f6e2d3c0b98b5d178a12a490b877b08ce2d2a5a7c5c500623c6c3ce87d505262fa418a90d316a60934423c0bd20f5171615a849d0ca60a4c5e687cd0be64312236c297056a2f3c146846c863f194c33d42b5856a0c7c0629284863f0c7c15a855d8aba0a4c5e6455d80623c6c3ce87d5062a157218fc2b5096e0c7c14b80c5051a211a18fc2b5052e303c5dc80311e361e74408849305f20bdc329828d18020e9c38e85c50d1619ea15ac31f05f20bdc0188f1b0f3a204415a8297169e316c74a888902f22efc1d18147036e05f41fb85e303f52d3e5b1888900623c6c3ce88110faa0be417b8293169e2f045de8be707463f2416490d2969f0a4c5b180311e3630ac41f879d0faa2f5c974871d180e2d3c2338315266e3d1c5fb4b4f8526194c5a787cd21c617cc23e90c4980f06dc806848321c52f5e0db8be9062a438c8888b5296c70a4c5b142b5863e0a5c5ea8bd717724bcc38e8c2f00623c6c3ce87d510220a4c5e690d3185620fc3cd8f27084a022c17d82fd0f2a1de47ea800105f20bdc1d183f705921a2415a85b30eed0c7e5e782f905ee00c478d879d10220a5c1468c0b180e4d3c60081790b8a0c7c8718653074e19f423e90c2979f0a345e74c0f851a302a5f9c18322592d762a990968f7f0bf417c80311d2a2d748898c5d103e2efc0b9854b0f7d176e34785da97832f04444817917792f0661481731781211e212808b1802302c9a78179036e46ec4234be797e622245db4bd18bbe13625dcc17917a12d36077818700860c5c086455d969a0304942455b8aba156a3f1c0550ef702f49a345c58be61f3430b8be688db0bf417c8031180211b45dc817301321e54782815d02c6068c2a2854b181e12f42e2446d82ae154c980431f80623004605934f02f23d1c9868098856b0cac18f8329064e133c268846d094e119c2b880530ef610dc3f187df0f9a0ad412e82cca6a3007c0b34fc996c622245db91c30f3a30ac3ea883f062a4aac5a5911317892d8e17e82fb05ee00c4212808b17e6470c3ce87950faa1de418a821900922d8c12680bd1f914d3e5dc888918154c366158c0f260720fc95552e985f20bdc01892e8a603438c5dc52f385f20bdc0188bd717a24ba60bc92e8a5df06e4104903e975f3d1c5d752df8f4e026296dc4bd038602c2957c6e51ebd42de7e290b6a5471bdc093834ea50b12dc9514fb588763ed499b4f1f80663c7a7e6c08f1f990036047800ca4ab0b24986520f82ea4aba8fec49f23f947d62339254a3b70d948ed51d38d8e474a7f5c08b1fd50c560158314a3ab12bc907519f8ba24b7a8cdc6c90df5463e1f791f481d70bf407548a385ee228a8bdc35926053e9605b8fa48b0f12bc2c3512987b24bba186c6cd0619447e25a918e9f5b0f647d6511b8aaa44a2843c045210d3c3e787843aa1530ef4980506b80824a12222c49b0889195632a911a976700045d94fdf9fbe1332807c49d23353f7e7da843a8f9b00c43e64f9f831244b27c8c11d03a53c8e02d91328d23036c34845c58b8a0be48a585ad111e064c48b4c75897210bc8a54c67893a175c39e8c538aa6060c2c14c3f87c60afa3e6cf1b0f3a1f543e64bfb84da021a5efc5470b312f1e21784b309263c8a45bc68f09c1088e02d9133085e052c01b80ef02fa445c1118105113a3d7c78e88b70a5a06d409548b780b6227445b8efb0dee11725b5c5e1028e036c0fc488789e2221a430c17510c12d160be81b9263e22b61f081fa911305d49008f9f10c1221e01b81430c45218617e82f9029d211e17e82fb0062467c8ff480f8b8a15fa3e9c5c90a52144429c47cd85f60bdc017821e8f034a7c83591fe8bb3109445644e383261602131c03b1f7e14cc04241498956109404682fd05f6012c233802d099a1e044234001811a000460c814916d6012c13182fd05f60bdc0148f1b0f3a1e543ea88110ef2109461f828705120a345fd8c2f18fe087c96d85f31f5231d217ac189201d098e1458b868293000460c8149050e2fea0a4c001183217640008c1905162e1c017814918ea0bec17b82630f3a1f5410f85f30bf630fc24b903884c7000460c828b23862e1a0a4c00118320a2c5c38b4505ea0a1c5fd84e302e205e40ba8c2f17be2f1c06a8413028600dc07781f702923c740da826320f1138e0008c1905162e1c01780990f3a138c2ecc28d18fd138e40892db051230ba000c001052a0a641488c2f18fe2fec2ec8b6b006a1f342718033187e126c80d8c75087e13c43e98171223e2f7a3e9c72305f20bdc1d38811101e2184444857508ea19a2271c001053231fc1488bfb052a30bc2ec8b6b0f9a0bec17b821f09c61c8c63a8ec917bd138e27188870fa6203c17c82f70cd60e9c33f81711d22319a3e6c5f30bf630fc24d90388bb3023417e82fb009600ac18a87cd09c61de4443842508e6109c61f8c530936)) (q (ReplayFast.packedGroup 6 0x4a820cac195242200b47d2900716920a5474085470b6a12a42128dd51cc2023c39181770ae6216442e8f270ff63ce4421843b0cb6430a5a4c195016e306c60f8b491d09065601e9211177219fc01681950952133441f8823087617d492984a9099a151c2da883d106e02dc8e68291258e393a0cac2950cfe496c0ca82912259496e5dc9253a00e48ee1488e5a97bf146c0d18bdea42300f4908417f8022004c05b81b702fe4cea908c0b7200e484476f92398bc628c62da8a30a42302dc6408c851dc22d2625e81c3233a2d2496d805f057a3cb481451cda66e20f441684a9240a4cdc4208791107a20b401692b526924d2c28f825704a247066538628832b19fc05b81c30d3e172c8ce80492382133403a819524a5470601688410f2201bc096818f03f140a62f19028a2030ad415d9101199e0ad464582baa3770c4c1b951858952171434f8cf6a2034404645803d0cfe401c14a829119e6330479285fb10523f0c8b88cd4a2f31bdc37985aaa2e31c8c335512d9cba3a6c888cf250bf61c8c6005101991633e2872c83f266d0c461888372a1c7054c6ba4c8b806a4d0215dc2b519160aea869c797027e021a645c467191612ec03084590a5a222464980bd02a2403404381c117121e5a645c4350fc6322a15dc2bb1a71303e0c9810685770aec25384a9181d3a660a3885783220c5c08442bb9d320ad415d8d5b177219fc266883f10464a84278885710b6355469585b50a8e051c0218623051e344469e8fcf8e4605dc2b94f599132329e7ac813090af19fc42b8c0f9a9a21de8ac8d5890af133441f8823254221043c8883d105a00b495a9205269621dc12b811710ae1edc0984c07809a301a15dce99056a356c15d8061181e129c6a64c0f809201846a6867f099a21043c8924f025a20fc41192a109e220f441685d721a5301e0168ca700e10aee60382bb094e12a46ac93331a990aee33f84cd181e175c5c48b8d107e208c95084f1057a0aec7968542981f3f3c33f84cd0bae20fc41192a109e2438c41e84251a222e2c5c383270c92303c6a6820b051e12ec7728285217240243898580a1c706dc0c1905b0165434e86892049f9f19fc266883d105a3f3c6ac50c58976116a43bd2052696045c43b4fcf9f9e146c29492051a99329e902844f2696045c65350c38952470274cce991925410613d83ca9f93099c95185409d331f8c15a4b53a5fe042215acb53056a3a647e490411cf5425e38e8580a08333b476c82911caa3c7e0168f250bf6094c4158f1f0f2645e2427c4f509e6213a7e4ce991aa134a62818d289f3714345bf4e9996a63a646924f9580c212a48ab8e849d333a647044f0fa4723c9274cc2911c6e2ee46fe4dbb8baa14f2694c0f12235329e43b8853113131761298e5e98b708342f84c0f809a303a628c251185130be1ba83a4985317a48728628981f129c016883f107a2104411882d0f224a8421d9299240a01c436a823709ca4a72603cd2b177319fc5dc42b5856a38b2463c039118d30064148fc30cd52fde1f283bf08412fce1ce88a281e703cc0124bef860a0bfc0854beb8c92199a15ad2d705692f162538ecc856b356c69c8b53178a129c33f82b5107e208c7928bcf1a552fa60c3816c97cf04741a74bc58cfe2f145a98bcf177234a25e7c0551eb903b601280ed1ae904ae09d80ed02552f1602a842f1a4a02d401a8fe311692ee679280330bf63ce48e68f0e970722748c2845a970316943b84b7f862e496a5becb611dca0f941f9877096c30fc41f1877096a72d4c5be888916b72d6c5b0846318912d6e233846116b5222625d888896fb2d4c02a8b7d17722e0a5bec6f70dea015422e846117722dfa5a9cb5316fa2e0496b8b5f08c6311c2178061007a3f8a5dcc0b5006a3e525bec46708c22db436086b5086a01545dc8b7d18a202d401a90411fc609b45f586250bf623c25dcc055085e3f8c01a8b8896a72d4c5dc8bc5179d16c62d885350b592f5e760846319d52f5607680f10a5d1fae3f5866a979f3b0c2318cec979b14349984bc5a5ae2ee46a847e584c21f925e0c5b324e92efe2448284977311842338b5319ce4b5c5dc4bbd80aa4b825dcc4611a9a2d4e5a98e2c976f3f0c33447eb85a23ebc3f54baf81de06140834bab81de061c9154ba78baa2d3a193c08f064d2e662ac932496a72d4c5cc4b9d8baa46ba5ccc46719712e561488cc097230fac0e74b8f8bf619925a9c4bb16a634925b1c0611eb92d4e02a80b5006a48425a7c583247616025a5d32503412d2602e9170917315240ba857291131bd437b806108bd1f363e6817302f237b23e6cddd02ea3a623dfce1302f238c2353c0991f3610e2350c0c30572070405545db8a92151c65345c5894e339a2aec03103934624266413d80ba072429580ed027a04aa236c6f508bd0e8e24e91008657127433d848b0af90ca625483278a961fea039c12d049a01ca18ac305060205b20aec1751b75014e000805302ba0a4c5ca415d80623c6c3ce87d500a600040ae8ba70f9a434c2f9824d26990576018815d1e3630ac41f879d10221f54000805317220be417b865305260a5c5ca8b9d062a1f348698b490be60c9c1d383a30e3a0b24344867b093a2eac44492ab175e2e3a193c17902e62eac5f98b8e856b1184266415d80a600041468b9880a7014c25b82b502ba) (ReplayFast.packedGroup 6 0x12c0188f1b0f321e442ee8695083e495c32c8435050e1dd43bb870d20120934036812d0a8641cc2bd81fb0b4a46f2804c6470c8a17bc3124ffb80623c6c9198ffb0f321e44018804b00de13c42ee90229ff722841438d849f4b1a542f2c5e525153e2e240847b09bd3cc62858f8a8d4f00c42be858309e205c43534ed18d264a425e2c553031a160a5d5c6930c8d221618b8baa8ef71d543ba42cf8d26177c039419f850a3a7c44241619c5617ec6fb40ab833e1602054c0ab1cf602a401881611e361e747ea877b1da2222425d8061178a02ac67690c522b218c422c81470a5a3e941558f31059a0b3c1298e54859f0aac16783f7059a093463491bb1ae93cc6634867d0bc63f9c3ba83f11e613e960a38c6900623c6c3cc8f390f3a1f5425d80611dca42e40db8ffb1bd23e9472a4ffb9e3e45a4129902c9f4b06f40e081a3028e22247e2903f062603a4084920f0a1a3b4a798cc691e613e6e2f187749f2b105c0c081fa9e6319f42f18f099fce42f48194ef98bae48fa768c0ab1d863b44054803102c23c6c3cc87910f2a02ac231916f009a31943bf806f04ae09442fa8ef900ea0a3c72a4ef9905a4a64902811723813b465e280ab19d9394e0c883b10209322e0a385d7032616040fd90a90211303e0a3850d181d3196231809498bb0f040fd4bf9808640aa193c4ad064d2f163f1877b815638b22a5c433041a0092261c5c90a5615020b0ced90157058423380ab199e01543bd80ab1c1112962ea82788157058423380ab0cfe33e4055867f02c2130c26380a900aa2f1425d888922be1164770852d17f23e9405e8151201a021c0e081b7094a470c3ca8837258e152c6f84bf981562f5e33f8e36978b02ac33f816108c23b325a4c8c50e951346274852e815702a40b0846108ce00c426880ab1692018425d888908b214b45e28f1b0f3230ac79c883f17f2133c5eb85b318ba2db4660916909e2438c2a14c5d8b663b948f181dd19823be48b44bf989521a7a5ebc4bb00c2116c31884590a5a222426785b30d3e4aac5eb8b6d19e6438c96a4bd791123b948f181c103ba07845b690091f892f1623080ab08ce33e25b1c30f06e52d26054816108c21344055846719cd02ae01880bd02a2021c12680ab23c60aac79844a597f21e5a055c24d02a202f402a80311e361e746158fd5107e0b3415580af015612940e084cf0b6609d462a8fc889a305842338cb9015200c471b8f1b185620fc3cc8f390f3a3f0c02a84d10976457c22d8b491c6a12a426785b30c6222246fe8be10bf645a433584f10a861c745be913096932d8c26844e382963e6a268c16108c2389a13cc14b25a90586054827902c2138c268867d199e178c01891eb1e3648cc2f9879909e21e44039c54300e6191a42cc1dd0a8515de8c4923089c7058470444d1815205842688f950aba02a2268cb490ab9058605485770cfe00c478d8c2b107e134491984cd1ffe159c38e85b3095248c4278816110b245642718edc90b301d476381990b01058605485770cfe00c478d8c2b107e134491984cd1ffe159c38e85b3095248c40b091591c69204e1478e9a8d3f456467b416180ea204c0b08ec68aef02a413c8e370aee33e472f8c5d0bc6470c3cc92330f2213c495d85428aef38dc054869f00c212ec44485770cfa320486291590bc618c422c852d0f833f9c3bb87750e1a1d5c8de83f11dc915de01885768d3f084c05482790d3d1ef61b3834e8aef3c6c615883f22b215da34fcbc51d9a33e487390048bb74cd42a142798fc602a413c8e071142176c721427984f201548af80a9006238dc33f88a11e3630ac41f84cd09523d7472e45db96c609e22bbc4cd0ae312a4770427980aa02a413c8e0711423d7472142b584da191a13cc0a9006209e433f8f1b246630ac41f84cd09a23ffc03a85b30e3a159c4098ffb02c315340b04279978a02a40cad2331f6613c45e0417f80723c22054c195015239ea0afc4f1213d02a615a85db02fe06546f482b50152176c0ca8571007a322c84e8ced08c602dc1488ec3085e018425d888908b622f48f18fe3048e068c0e08f2d052a3a540168e551da6094c2a48177031e09e401280e902be1f043de87d51e7240b48b44571856a02a42ed8c8b016e06546318c6517ae33ac217806109761a7c86288bd23c600b476a86310c5a068c0e08fc50a963cb41488e5304a615dc768803d031e0a5474a81770522394c13c802501d2057c3e08f050faa216481685710b661074100457784fa15da821c18303f540263f291ba9f4b00e49a0417f82fe3e92054c0a9056a176c05b85e30fd902a615a8195015206dc6f440a98bb600f415a90c30bb606548038ed3052239ec2a481a3036e02dc7a08147031e11e423d847f052a3a540bb8723201202a413c802501d2057c3de8f391e4a3952804d043015e006400d8105220e0a146768e5506d240241298713152d44060c78104a187065476c4867897a070c05945db832a35422ccc181091605aa15dc5130636042a0cac2b50576065401e85988aef127c2eb8197169e12342bb85428b33118423380b71f4a4d048039185218644046738061097622f422c81a30a360a5467b8cf30bb616d42cc88671956216c7e78cd4a2034d0434f8ce6a187119c9a08cf8832b0ad415d819522012d262538e74832b00f40ca484389e2)))) (q (q (q (ReplayFast.packedGroup 6 0xbc7f48bb4a18b0184862510f8326051c8874bef806e2fba9aec03d031e4ea25f7c2ff060a050c9ae4b7396e62fbc62053a985fe0c147c4539389563bf2790c0371e412dce9d4828d16e506ee2ac8301060a06ea628cc5118c92dce5b98b6d17c2051c8808b8917c2057e0a3846702be48ca880c2ff060a00f4880534180920aac43352cf86060bfc0218230a3e3094c79950c986060c1421792ce96e700dc5b95085893a17cc8644ba583064e4a5cbc52f20e52dce9d4829917c24ed4149934117c22e5c5b991c3185620fc8428ba5094e11848f8923320e316cc2789070a76b4ea404f93b4a79313c49e3c151213d4f1605f80a897df01145f0814717dd4f0e324926ea78349443a253bf816e126c7a053bd825a41ca0ddc1bb02dd4eee288810ca7731d5c3b653b79de6191290bc03122423c6c0b89216a6fb00b49be53b58606194c1808285067a0cfc15f4c5198a24d229d9c46117714ec62338bb8a75f19dc31253ad87362c0a9d5c67f25694ea619f833d06660d0464053a796da094c5fe53a588ea15d29d1c46101b1460e8c18794a2a70c0c17f9152a74318749c0539f822a3eea5f7c51117dd1ed63da8b5708ca30d23dac4670f694e7619f833d06660d045e5508586060c142179084a73714449cc4fe380aa3f8a9ccc03702962fba9cbc6d326394e56369837ca727154c18a539180ee00929c7c7551c1d4e3623e91faa717119c3a353898be613c422153878dca1b0a9c2c775217e1d4c36150e588ee43929c1c29319e118263098608a70301142888442a30b14348c285d50a9e153493951b7898a46da9bfc61d0c8d4df60268461107e20f44208823105a1e4421d934900e217cc8d4c627049a18fa195c5d50e7a127419591a90cf5198e2f98662a6f722ac8fb53798ca643fa8a5c4bd22954dde7fa877697d303bc5f44da58d2a36929bac36304b14dce01d9340a6e30a2c6924fe3885a00ec7f14f439e8600dc04080fb20d54dbe0178098a26344c4040536d842e228a690c5b51a413a5e2548d5899033204642834e8b87153424e85c31d2d461628684fc9d2f1cf43534d738f4e3c6a5e0cbc11ae537ae0c887431df1376e6ed817302f237aa6edcddb02ea3a5a8bfc19323093e3e8bf816c8f030f1408545c189223e3c2e0879510421e027b6c50d1ed94cfe02d933ea6d7129c8f84211842218ca9b4d26926cf436441f51c18d2e4cea896c17504dd449625984d89f1f12d42e091c089cf0d840258efd014208d42734f67a6a601646b2480f8a9a064c4074bc182f235aa5dec4a7180d036614680d882c3189c32240d982c22ef413980d904e61d1c0188f1b24661e543cc8c2b09e220b479c883f087617cc5e0913300b63b04892858697bb00c478d87991e7210ec615883f0f2a20b43d0923310a6498a5edc7a1105a214a06cc0d9258105861438160859f4014018927c82c3058416787471f4a32da517c5c709663e3a273c11507b63d9a0b0cbbd0e8e139c0b08cb68f6314a451741618e8e00c480287991e7210ec5ed816117ba49f2273c74709ce33e2107c20f0509139e018900526ce1e643c8922f049a10d420f912c8227139c08984f90f6204c29b3c0310e8e19f47f48ed8a377010c8dd53658be62eaa9b1c50d26c3174c82d929aa0171704805535f81de4d760be810497832f04931535b8e5e1b0a9acc529239d2ef63a38db890a7161c93291671e1608f47cb8853263502fe05f8bbca6af061c7a2535584e63c8a9a9c6f50c894d3e06c91f984e64b020c6c18d23f14d361f985a6a67712cc94d533384e2191a998c5c709c11ef617f87bc859f00c478d87990f2248cc278877f0be60b3a26ec69709b94c9679a824d17554c364168794a6031a5431f52f39f561d3a977c6950c8d1d1e4508419050e37f220cc74708321a542f1841f0eea1ddc38680c325b642fc7c991bd25d31a84058801b090a0a1296bc1b702dd4aee4169204a4df0c0418182849bcf05e40b98de6a07f05f481f4419856e1d1a15cc0c325b60ae42e581c322f2467402f84bd083146c61b1926e88333cb485b841923614a2e0619285856e4b6a92dc1bb20bd3936726866a97972f245e5834ea4a712c43fd523f80360054040445d80b61172918c62d0ca948460c98ef8a407151c2b751eb9e5a15028e6c4750add2d4e0a381930a1a2d4c77c503f81de40fa8e0c54d244146ee0778c0ea31340146169122a30b154c95881930086154c83380ef25dd439e2788622a0571bcc3ba4fe989560722780c1bb03020e0c7f44e4d80623c023c3c787102a100a3a3cf0d1c9a1d1c34a85e519d91d1e1438e4d0d2a107c81590e7095611840188f1b0f3a1e543cc8fc3106e3ce42f187750eee1d1c38e8cc119ce17ec8b4866b0cd213c426384750a72146c294859719ed44b62f190bd0eed439e7268ca2a0570a1c72688a1198140362788ffba4061332726cfa51ff640ac726900ca1c7068c82f4e4d850e012c23184670d2a107c32c8031086a40143cc87911e72178c3ba87770e1a42f4126806d025a150c83984f11e9e45a472681910a5246f40fd50bda0121b74323500da056119c806502ba17a40aa861c12d02bd40ae81588a11b0940ae81590bd809600c480292330f3213c43c8806f2173178c811502b84d21a548068da523d540367d28dae9ff73e947fd84671b5e) (ReplayFast.packedGroup 6 0x9c49808f8f048a2efc848518988f6121c2bf516b846a4dd41b186cb24d9290e3198642947316549444a15948628e42ca8a1495831bcc3b6484d823616544264abd957a2b042b38abea21b33bc76284631d611ef637983e70f793e3e1f186f5048e1ef20e5c1cb1f1e059a848c245212109961f0836b04ca43560a3842095a315b42b589c484cb0f841b58ad11ebe1ab43de92af04c9424612480fc84cb09949774ffd8052462251ac56d0ad628d27b9d3750d8e3dcc37c4fcd86c6510a568c36b07c2051c143842094f329e47e68ad10b2a2b727e6c5930b222b4a53cca7b14f2163c5424a4180be497251bc71323cd283e5078a370ad229027a1ce6d0cfe3aba6ffc45b0a5d03f607e93389adf090405393da998700b4258914701321e643c887950f4249ea3cfc08721221e7c9fe4c3382a2016c90e4c279856470a430c0551e851c8627892748d571cf4908400d8a52003482f465f8bae051c96a45c18906227a006c1c50019130624a889e88e712d494b442b8a9a1702214c02d221a4012006d11d23d5001e0ba80970f321e443ca882d0cb216cc0068029000e3a4c2538465009a4814037851b2815001e014879b1e4e1e643c885b51d3616cc0ba8549088e455c29480490a8214e409684f100de15d42608006801b1964006842919aa3c34709400d99aa19fc615883f0f363c9c3ce8fc30cb216d474d85b3097e05d42a4915f0232003426685750cd613c42f984370a863efc0a88e0a88531e6c79385b51d3605d42a48cc31bfe457c0a88ffd213e35bc006c0070b6605d4047944b111a024c66a94411d15001e00385670b6a3a6c2d98e9d02ea152404790770f2a1fec6188e931c2630cc32f91570a52420485880650a8214e43168e8b0a1e4352003ce9d0b6a3a6c2d98175084a001c2398427085610a404c87951e0a00347e6886103460f5c8bc86ab22ae14a482f84b900223f0423e8e8b186245aa355c71f0e42309c355544b9d3a19fc73093f51c25512625588211e721e84416884122ce49942c884caa88f1e843c884e71e694f6611393d8a88b0e34393544387ba1bec462874c9b0f361c4428d5ea883144493a543f8bf642c293fc241057d16fe80d8e7683a316fc2a6852922ae417c93f806303a146b63aa83ef0b591a6623f91ac8c3f1b348ad82218c3e22a210dc02b00d9001611080050435173634c85cca87b1abc35c8624a46f48dc37d4dbd8e121d2a6b5cdbd1ad54c863a58685112623322e6c5cd264150ee1a1833504ed1f0e39187c2a87314a40a385cb0a8150b62ec9121185650b441f936a901f14344075437816a22d2a1ac50d173950ce40a8805282550c691890b2a4b7172c2ac925aa34f01348d3542f896a1362961c495258550b65ed8794a85711f48b5c42d22d64232a14d3b502ea4a0a91bd2370d09509e35c86bb0a5e0d2431953d986d24bfa396c24127b11cae395869b0e593d36377835b046e3d3285dc2ff06d20d3a202c3f1217510062028321080150960fa8420a84712dc26c43898712067aa10caab058a2ba2a0fc6cd283b3dbc8ad541b9ef6456aa0cc06123c6219c0734f178056094c78b54178076505602d8084a1d7178c8755119893a44629cbc397272d322e1ae91d6916b432445a4327884e0c9a15dc04305752fde2868c8a97df076c5fb422397de088a8fec01d23f902e605d80b88fb303bc3ec5153808e454aa09c3d9279504ae02b812aa60f0d8c983518f823a463a631cb7318c5028e25780a2a53b17e494e502d806640b2a08c5df2579503e27a8c289faf174c7eb540d896a227aa05c12d0a814b96129802923861f443cc800b25c9502620f90c6a80f051c28893589e2303547885405808a051c2888622a80713c4a00c147007a188a9ffc50b2011465e255804b232e49a2856c51b09e242b493252bb8b224aea9fec0872122441c1138104a1d710748754b8380b62e0a6ebcf471bad4fee288909e97bb11845ee53f9806211842bb508380b609b430e8ff720723efc23c9082a7ef016c0bf513b808244ea8c8c6170c7d02e605c80a8a24713348c89122a7eb1c749f9c41f0d2a431a9f8d38b01514eae12993aaa34f129c23291a6a7df121433d53ed8d1e177c8e253eb8966227a812c04520494fa62e984910a1a42a29f3c4b3252d4f962978540a7c713c49f0c1470bc2150a9efc0d70d263d2a848c01321214f760d1817103f14f6e1f782bea7b30fbc95150b1806242c421e47e98fd23c529ebc07109ce448a812c511204942a62a981890afd1ff62f587fc9df33d540c9910f21523be29eac5f308894f4e14580a8a7a302a407053cf8062109404585490ff61e549da4a23a2ae00448a747f382ea3f2a3e1ca970136288a076c20b01d905ee185817b0f861fd212ec3090fe60972327c64f0be14f3605783ef015944e601c913901094f2e384837aa783063c07253b582ea0262991c17301314c8624a9320a4c7175497844df896e137a50fc04b264528765108a1f058e28728dfd1bf2691435679681c521aa417a2d7c4f10b5d2f265f08b7308322f245fe8c412493011c134915297934ed433e8bb516e600bc78d8c2b107e498c2d9879b1e4e2f8420c8c41083e4f049248c77266e31e40dd8f0d17922db43bb854902ea462438e90c30ae94f062d9877716e619645f086bd0d6a0bfc18293c0a76b)) (q (ReplayFast.packedGroup 6 0x4bfc109876901fa1a6c0d38fe70ece0acc52182a509422a045768adf0b2608ac12d44a181fe0acc34d8a43034e1b2c53b8acf158e4bb411588cb151e22ac98942b3958a1b2c56c42a5940e1b2c50640fd84e203d43b486e101fa03e422a909107ca0d1c7c787bd04ca03fc17f82a51fce1d9c15984f70b1229e40a580e701ba3b9425b9361238a128227bc6e101fe052c07380dd097e3b9425b86f9142e22c443785b70ac214e422291c7094314bc35d8744888b2854a1742b393fa27fc50142a588aa03e456c845521220f9407c87bd04ca3e3c07a83cd04e22ad45408aed0b261c241b592ff04264f6450081ef0ece096a07ac0ff04ca1ef484883e508aa03e41b59161056603d45588a7d15c62b1c56f8ad50b260a9450940f581fe115407c80f5034f1b2436a8aca81eb03fc13282710f7a42441e683e508aa128407e80f905663e3c1b59161088a233407a8a090eda069c113822d8d120aa20d3c0ff034e1bac1168a11150108b607f822d155a13dc566422d81fe28444938ab515d61c1c97685671192281443284bf0e4a19641548a0d041608b49c880e694231be450988a7156e3eac97e46eb95da2b3c57786f90ace0be6458886f0b71069e07f8581146a284411a8a470b262bb45678ab90dd61be41b1856705f2229c3fc81a71b85291e07f8a77150229d437c843711523e0c09b4a119532164c5374a0984ca1ef484883e508aa03e415981ef140627f4500ca0d13ff284c50848cd958a2b6456d8add0daa1be44538fab1f7913de56584f7151d111654f8a7115362aac5528aa30daa164c5098aa885670dac8b080fd01f2115484883e5079a3e3c3de827104ca03fc0f9876b0566111454f8a7115562aa455286d5119a2a1c98b88a71f564bf42ca853515412336113943b00fa2802222c36b01fe0f348b082b3088a2b8c5638adf20da0a94112444586d60f348b082b30d9e11145728ab314fe2ba427b8a93044e50ec03e8a0a89ef1c1c17c8a08888b0dac1e69161056613dc2228ab889ef1b3c1e682f9088a2bb454286eb09ee2a6411a8363262e229c3fc811b0a6a2b4a27bc227287601f450844458cc241b446588cd1156224c3408683097e0b148fb8a0d152a01f407342b3956e2bbc5708aeb0e121d2c9bd88ca854b1b2c3688aea844b231437c40fd81f20acc22a80fd01fe42441e687bd04ca17542c08aaf15ba4f6438489fe81fb0acc24f856108aa42441f283cd1f1e1ef4138826501fe0dac2d985810afe462479b92ff0a9e07bc8b093d9044a084c152876701fa29cc03b844515162a3c5238a94888b111427b8a7b156a2bb4384825a94f70d8c92c44f7915222c47c1886f09ee16dc05c84bf01c9111654f8acf15962b1c1b186c928850ace22a909107ca0f347c787bd04ca03fc1b584450dc203e497f8213054a1d143b487670dfe4f644ff8a43056629dc54f8acf15962b2454792ed046a0d8c16292e7119527fe56e8ac515b22a443658b49262d0ace22286e101f20dac97f82a50e8a1bfc35d87670ed20bfc84883471fce084c22a83e5079a3e3c3de827104ca27fc52193d914e6291c12dca8115da2aa45728a9525da08d416288cb26420acc3ed84bf013e096c03480e4948f1b2c5234a738b1229e4297814b1dca039424a9124948f1be445388af1f561f748948aab1532508411a9374948729cc55c8ab50b261d3c46588ab23ee4c4c558822b151527fe07c93d9141a1b2c5008a1113fa3f344ff444582961112504c2350dda0d8c98b88a7100a3eac3fc837f034e4bf2222c36b04e211141138276888b0bfc84883471fce128422a83e5079a3e3c3de827104ca41fc50484450b5614a474f8a4294573a5466884651d11281646588cf115621bc37c85b70ace2b2a222c36b01fe03e42228e0b1756281451a8a7b159e2b745158a4694f71bb45418ad9155e2b1453d8ad515462afc54891f706c60be421b8235114e1fe40d38dbe9507164c53b8a7514fa10dc523c5671c2d28d656d8a830b262bba502ce9b140a28d45758ab715de2b8450791f6940b33bc7588ecf0152119c0728a04946b2af43918cf51d76119c76a4a2b959e2b0c21b8ae294131dac32344a181f212824feca0913fa164c5084a1795b22abc56e8a138df2283e46291288943099484883e5263d115613884550ed612841b5916108aa1dac113864689430dac8b08647029609da22ac17121220f947c7826501fe0dac0a3931f08aa34142c0869923cd1156132909107ca09c40a38f8f0f7a4cbc58f84a11dca052c0b8931f01fe16041b58445146a03945078f3f240e28548b08e2f14260dac8b0842f01fe17ec6fc8225044e14e407e84550c85284e5158a17148e0e646b54445a2c21112250c14b09411ace03e864289432c7c0b880ff265e1604132909107ca4c7c0a387bd04e20dac92e847b0942126c50a8a35015203940338a0f01fa08947af86b30a5e284c72b910d1cfa3b3c5dc8edaa4bb05c42c08f3f01ca45842228a350152382e344876c946b382c51a8e16963f4cbc3de86930ed928d60bb8dbe941f05c451a8a0e947739840bc81771a0d286e58f856d1649285623c847d0b59284e50a8a3b1436163c50951e79ff24bfa51dc5910b2628ea848c27106d643527c7c27106d60f8c86a4bbf83be0f940e74271850e0dac7af86ad05fe106c20592af04ca) (ReplayFast.packedGroup 6 0xf841f18284955328344d64aa58e5e1cdc81a4aa388ce0876016821c954308d416293748a0b141492f4a9f823e37fa54dc3e503a52a6611a82c304b12a5e1e891d0952b123c82b41d183a2455c25c91fc9523151c5214a8f88ca4372545d2b904352a2602584ab005a119c9934a8588ce4cdc4168bbc82b31c1c0ac4a8386da090413b4a8188c2208479c9221108216cc9b54a7d972622245e941cfa79a073a53bc02d20ca48ba53acc29269129ce06e8ed094e3124c9f544a1a56e472426684a1049e095441e87a101420f6c9cf4a4784e6032c9604a43811a494a076c04301d928d60988f7722b51b462b583a10da101de03b80e694370fbc5f343098da60e7418448cf8aae169a425c59507be28e497e8855119d1fd617f80f507760d241a68f2d205d04a605381cc824704a40914785877245da368c6d106161fd43c2884b118613e43528728942f13c49ea40838106016402b90d2810702040418267027d22ee2f989fc8dd7118c06c45e588c64a621a0c5e518360cfc19e833306820a3464045e5983617945f04327983605bc5f0832718d231045b985e588324d745c443278652306c2f28be082df4e6c812816e860713c485741bb896a3e720b7cc1b1176492450d816f17c2030c1818301142e4e7478d8795056e0a1483492db0c9231541938c7882df306c5f088bb0dd628d45af8ba90376317c258802906020c1478d87950f423bf40b78a1e946b06ec5d288bb06020c141438a1b148602643ca87a1148e29c45d68a3509563bf40b7c1a3055605bc245926e94e306ec9fa8c7914df151c2da8862948f2dcc0dd8ba506020bfc5b28b670a8e16d4431871d0e46107c5aa81810795290e180830502e205b423e9086946b2fd45d68c6f2386281e7838a1e8dd72f8463486eb02e20bfc182804527751bae60d88bb050e286c17f830501321e5414486eb140e49445d68bc304de501c6374a07983622ec5e482890dd6281c5b2846518951bae45d8287143622ec5e4833f067a0ccc1a08bcb0a921af42b086b516e619643a280990f363c9c194830105fe4fd443185750b66131c00384f10dd6292c5988b33071e07a459d4a1b805200bc5a84a17818606dc8268301060a4b5a504c41f1ee1281e17f830524a122ee1458b888f87012c503457791764012194c69506510e5601483951e350ca6349832918d10e566168c6486530ca4126867d067e0ccc5f08b730c7218ec1ca82770f8643149c0865901524d742bb47c3867e0cf415f8b6d1412310402387c3088128260168467256e2ed24a5c467256d0e561368bfd067e0cf41ca8c411fc640e415f87c388fe49ba1cacc1b16e6196419f833d06060c0405482bf17720a1423084851fe63152194cc6917c219f41948c1b072a11ae17f910e872b2f843e1846b17c20e549d3894985fe0c1479047c397c21f0c0c79101072a050c9d347c396e631dc391838d0cb22e240bc80970f3a3f0c33582a90be64b3a1cac04327510ca660d867d18d22f845b9865906520e541c687c30426063c15447c3871a05c45b9865917c21af435a833f067a2ff48a98c4101520afc4a48b89032e1d143e18c7692934f0c5b980970f3a3f0c7ea866714120b42235c19118610e56618819117c10ca633e830306020e54194864918620a3c1428bfd05560a547998b88872b0c0417f8a171ea20e54235839707322a22235c30105fe2c0c1d08a8a86530c0417f846b06522c3c5818a8b0ec21d9c3b58b1716262c5458887010d9a456c2b592f8865311ac5b98a1b146a0ca4521832107b2507c58c876116510ca633e871d0ece1d64333894b12922c7458c88831f5a456c1948a0e948711ac50d8a3514863d6c58d4a438ec2504c7ad8b2a946b202440588ab1186456c58c876716322a54593876b272e15ac5914a1b85fe2c1454487610ece1dac5868b0916162c1c38483d90d8e15ac1bd92350e5111ae18082ff08d62c0c1e78b0906be25661ff881912af22ac37e446b96e619f41a9846b079e0ffc40c8815115620147d5915b14361c743ac866712ae256459488831f5a0ca48944a1b9eb62c9a235c3f7067e0cf4199834106020bfc5458a1b162a0f2c5218a3508d5290e1fb830117c2286c5b986590bba0c0417f83cb0d7a0cf4589877111461d5c1098fb7093e0aa251ac30117c215ac2f18b1094370d4c3ac8b171626506c8ec4a1786020bfc50b83912759285e18082ff15120e3c5454a118ad61ca2506c359283d0e561c6833d06660c0417f87610ece1dac2108b2b162a2c2c5938b25072a456c54b88a703b63eac9768af294130c0417f8393073a2c0a503c7a124951fa625587e88aef2d5c5bc8c39186a11940148576940b1e744fe8fc309e2425c3354a0387b604543fc4a0188ce12824ffc04b23e9138634b84e081eb0eec07a49fd80623e9c21e48cd8e3640d23ded30706c63df2375cac915ae159c573469b8dea190a2aed2f7263913de07393c501c51286255912288ab02a473543d788aa0f5c2b58567151d11565908b250ad22a5a1ebca1b15210be63238efb0c7901de071807701650ace233855c84e323e446f82c511b905661eb815881eb09c41b580f506864352152c59307be4bf2132c3992639096e17c86f8834f414c2dd40fd9236009207ac0f908aa42441f283cd068e3e3c3de827104ca03fc1b582ff01ea))) (q (q (ReplayFast.packedGroup 6 0x10bc093852e9f4f0d9437d49d786ca0d744d649418da61b1c4c2472d875a2362173c241187d0b8e4d6837b133102be17180af0ec22402057c2e311fe0b9c1f0863b0c720b4c38080af24fe23cc47888df263240748f940af85ce0074240827b015d0b9e171836d0c7618e4194876b0ec2240417389ef13ea279c4cd89e123ee229c43c8fab263244a497689730b1e250439689d685cf18ec171836d0ed61d8448087010c720ca40118017003a008447988fd11e2238c97183d923ee229c43c8fab26321d3c15288df0b1e236c39688ec85c70b8c344801d0902239c17380af04f623fc7be8b0e86f71c1c1e7839306f52c3e47e88e306be1bec1e78393161d0b9e47382e30d1218ec31c82d311fe23cc47e88f11efa0d7c37d88a710f220147d3824105ba0afc1f4890105ce238a7d6ce650bf639e27d3d31911bd3e761af8403103222ac37d86c70d92279a7c7c42d085e398c2fd8e729ef336242308d8c970310c421781270a5e17245c04bf38eaa1dc2179c42d085e38f471d84611c710b9e1c9941285c7089c47388ff11c2084c5f988fc85a70bcc1608433085a23fc173826911fa1b1c37c88af1166224c40e8f791f1e196431286e505c60b4c47088e711be0d4c1ce8af29f1f0bcc16088ff05ce23f436386f9115e224c34188f89ef323e447886610d051a1e1968dff1f7a2402179c8ff11ba1a5447e9307114e3eac34382f30ede240483682d511bd0bce34a8433085e1d8c9db82f29bff10cc2178235046e237c77988f28d0f23fc34a876d0eee107c20a80230042005c00e92e311ba23e447e847b090213744748dff098e237c11a9307115e224c16086870cb21b1c8d882131ef23a5434387231c513df6219842d0d8a1b3c363862513c93de634a848708f610b49ff91429eef26fc4c68979072e28327b8c11d15353dbe36393170e020f7c2ca92f3114d3db610986590c493d6e1ce839312e92c461ad83cf07262c427a8c3cf07260ff279fc945073a2532799c5df1f15024e0458092919b0f9c4664f21805a49c2303c6510c0d2afe0cc8abe9e0f1b641854a9986b62a6270bc4bf1c2d35ce2e58d729df700c421d4ed58c1a43ca42fc61d10bd116e259845a82b30e640ac4d6f8922402a5d7c03d175d0b6e16d8d6e9d9f0344961424b80ca092a16ec2dd1869028e01480a29d630e5c9ca4e7d84ea3f2272bc02d24f935969a98d648127129c0494e178cb24fc2708cba522fd382e05480e49bff10cc21793b698ab31544e24dc3835637126dfc42f1c4135ce2438481037e38426b5c23d11bd33be67781ed03ea2362677c023002e0074010892103d24b8a466c489090e0d1c1f088cc9903272c21b89e698df270c4f48437139925be4b7843712d124d649d84371269315621b89da98970a544474c3587e249fa4f5c44913d530c6372862496cf008c00b86dd16cd30b623d801705d20272603c0170042041429b810c97eb12242438431068e0f9c1f0871b10fd2f9e219842f1de12f4e00b801d16b12f2e5b98c3897930f841424bc38de61c3481a430986a60c225dfc56712412ef62168cdb085a10bc75484651d412eb60358ce097271b8c47545b1890e12042d84b79848618ca5b3c6e104612d964bb839713152d5e8a489a096ab23841c788e296a3239c47f839d11c12d3e1288257005a2a2421c843b009e12ac33f91cb029246fc8e4883d10821bbc44c82af0f4220b43c88c071102411c79e4b3b88c250b48ff4a758daa09444168a7486e73cb41b94b3382a24872598c72301323ca42ba4b2b8062426c78d4b299232262c1cc89ae8efb016c22c44ef805a119c7da423b8022004c29384ef0906116211cc23b04721df250dc37114352846363870114211d2605383350b121d22593c3e503b61082592c35f23362c867bd8af2963f0f8c16f8b16963b0b2412c832d08052c6e1b2941e962f07bc8174b1587ee19f41648a1c96271c4c3a2432f8d8e474437d832f1ef103ce02b80f286fb0df420047f9822a0f4c3fc4a8385b22a0a588c2c907f92c3e98788a68f7319dc3dc4b0d8dce150a585c35f0df91e161af8f6e87d715ec7a7416582ca0fac3c24b09878e4f623cfc0370f3d2c1e08a8130960b079c8174b0386da0b8c2104af387a20ff2577c36707761082576d02f071a228a575c3e307820b542104ae786be100c7bd919a90ab08dc12f4523a48e025a198c6f1066221542914ae586ca466a571c797244d2b8689f80b295bf0d5c982425d8dae085c12e4add8dde08f45014adb9156456a56cc115255104e609c80f495ab345433f8d2295a7195c8284acf823a2efa34ec4911ed9181e344872f0cf5180e301869d0c0d2b3637b854089b7120c23e84da89bf031426f4a1b8482286a565c4f113f92b260e181fa958f105c8634ac5828e4fea561c4ab1ae52afe2ee92f0956f44643448ab683e307c40424abd88f2120c93147a78f4e470a55ccf1b1f02489255bc609201d2ad637b853888af1bdc37a84569567106474e4ab18d1612cc8e24aaf882e1cfc86347358cfe2dca2f8d04f1f51153e24b854f0aa2413c82b85150be100362eb854d001917c6241848b098a18b455785f08c9f12743a18735169e160c31684830c9e2abe00d845a866b0ce419a81d282f715a40bd46758ace4e5a336c66d0cea12323c0c781020d2ab624480231557) (ReplayFast.packedGroup 6 0x3ec47541db8d0e072c0ed82d511d6235c16988fd11be040c1b294430d9a23820edc07f0786076c1f086ad0d0e10cc2188aad08422bbc19d8333154a0aa45b386c30e260c8a356c3c306da2c0c5758fc88d0f01fc3ae890087c301fc1e1847b259a0f84081875d146e1a06480832391c20b4c4718a0f06450f860e588ea83cf1b7c5e141db83b6079c0e588eb11ae236c081811511c20d5c09887b711660c8e8ad88fc8397072c03f8023002e0074010875d0ed2240497188fd06c61b2c169944314263dfc46f42d99fa231f2169c2d30645072e278807f0046005c00e802111ba0db45bc83e111f21da47c592e311fa1b2c37c88a7115e21e47d5889305b223c436e807f0046008400b801d0ed24b8c3ae8433085a10c424088e9098e31b463486851d5e14e42a18ff5154a1b0c1608a9f0b62047c054871307ca077c59381ca85b32de4479807f0eba240400e848126323e5c46f832d05b20f8c93f874d05a602b21f0c76700fd04e619e8420815f0d8c11b8f7480ff02bc46e813900fe23fc1f088df0d0209ec47e86c710711a0647e88ff0d8e02bc46e83630df6229c7d5807f0046005c00e80210ec21dac48092e3054a236c16991291efd0f860118017003a008416188e70ec21dac48092e311fa0f741b186c70df6229c7d582a525fa0b4c46d41ed88c63cfa09cc07f0d2623fc05788dd00fe008c00b801d00421a2447e83630dfa229c45788a9116621e47d587dd10ca2074343825f1ee607b497183e10ec2240415288db0272238c89482d38b12163c7db88ec827323fc03f876112020b4c09c8e6114221cb209cc213015e0b4c216838d0272286c642943d1f3104e61f2801700420d9c7af8421164e1b9c09c810687c3084c05788dd11fa0d8c47f82d311ce1dc477a88db1ea2238c34083e116a11a06579827b11bd0f8623d80170e320ec47cc809d055107b610988ff00fe19f4169842d0ed61d7c473890107aa0ff45a883930fea238c4788fad1f1e09ec46f9319237d01fe057843308620f8403f81ed11ba23fc47c88e706b61dbc47e86fd115e22cc449881d1622238c7b086e50d5a1a0a1ccc22f0fe907b61f083bb03da0f841b382ff015e0b4c219842f08420d0c46686e5228107b605783e103da0d9c138807f05a60e6415488dd11fe237c10982351ee623f21ccc47b1e8107b61f0836705a60f8c0f6842084e3122423d91610cf507b603f83e1015e10cc21788dd11fe178c3b688fd1bfe3bcc7b9863f04264aba03fc0af11ba23fc1f080af02760d9c1698489090e11ec00b801d04e20f8c57783bb22c219ec34088f104f63a7436788e307321c1c46c8cef02062fbc58281ed11d6236c03f88d70afa159c1b08cf10e4a31cc1288ad911850f8647e88e107c22832805c6590c3d0f861f080af04e2238447f83971eff09ec47143e185a623fc47e88e112823dfc46b900b071a32145a88397160a0f84471500b91fa28344704f7f815e237447f9307114e3eac3438f7f11d13f8e0548d949e7f11846644f338d9a3ef2775c82d2531321647f88e107422362618cf3f12b92e4e4f3897f073a269a50dc8dd11c2085c47846ad8d0223fa191c59311b504ee46e88f90592239a057c0af11fe0c8c09d82290d0107ce1e7905506f504ee191865911fe02bc219842d02761ad431286808277286c0f98a8307c60c8c32c8433085a005c00e8b930c4a1ab4040813b0f2d2e4e47f80af0d020c8a50dca1b11fe0c8c32c8f7d1071286e13d81f28feb10cc2168c30864702bc244847b064619ec50d87f516cb0da48b047f583e609ec47f89410fea20e250dc2970645202e219843105fe4e1a191ca1b071a1fd419188ff03e609ec47388e30e0e0dec40588c31efa1c9a50dca1b1d3a1fd447f81f306d209ec5874a1b9726318c50d4b0f9eb62d9250dc01d03e60904169832304ee02bc3fa8c35002e1dbc1f8913090732c3c47347f583e60b4c191836d15060f8c47f8017003a23f404087f511c220e41c683ab0c3e1c1c471483987c600749a38420864708a447f81f3015e10cc2178a1b064620e4779876e986b1bcc3b748398426235c47388f111e60d743678eeb107222a48cd88fc95cb02a475d432383e60f8c1b68a1b042623fc05782d3086610bc46b88f10d9e0c8c779876d11fa24043808ae50bc622a421088652889286e5c98489015e11ec33d81f304820b4c00e8481186a286c0568c3e86471b3c4798eeb11fa30a441c832311521bf250dcc63190a286a61acb93091202bc23d867b18c607cc00e84810ede1bcc50d80ad015e1dbc1698c3503e52e4e0578f328d0323c433088f88b6f2d248ad41f3815e16dc5bc82d311fe240446f88f320da232c43e88ab263223c43b7876d11fa1b1c37d915b06ca238446b82ff0dca07cc4668aee8b6f02bc2db83e70eaa23fc80588e68b6f02bc47f8fe30ec63e2c379801d0046005c01088df11f24b8c47e86c716f21a0447985890ea21be445388b110f221bc98c88f10b6e131c47445b7886610c463485b70d86159c5c946818d8e10cc21687570d5e2de447986f9114e22bc43c8893263223c411486250cb223a4263868096f310cc2178b789fc723fc05788e71fc6402e46f88f9058e0f4447e835f0d8e3e4c471839323553f8e2e480af0eed3f360d691da9f9312240118bc89f7b0d648f44fb78862)) (q (ReplayFast.packedGroup 6 0x30d43b788a911661fbc40e8b11131a1c647b0880b0dc625e44d9839d1e0d0c564df876b0eca1d7c4cf89c113860d7c363870107aa2d2437d41cb8ce20e620d0c9c9027726fc21b89e4827308a4312409d84524eba03fc09d00fe10cc21887650eb6072c0d0862711fa0d7c18a82ff0dc204e448083d502760ff41c68323154a1b0c37f874b119622ac8cd868086470cec60f92ff04d208bc31f413b903222ac0e58b0b11f904e618a807f013a1d9409c813a862b027403f875b120223f40e5809d00fe1d941ea8323062a1c242db88e0864723f419188e106fe2b6c465437f83960f5447e81a111c61d2c8ad86a3114e21e4314827b1ad50c8e0e583d511fa23841af838f261506860d088fc861b0bfc37086c28343068403f809d0eca23e20d0c8f30dea06845bc81cb013a01fc3ad84330862240447088dd07aa456c92a88af16aa1f74180871304f61b0c46f86dd14362a8209dcb090275068604e807f0eb6072c37a86e1086610c417f86c30e260b6437f81a1114e3eac3a5890083432c2c0e5409d8272239c04e807f0e7a027403f83230af623ac21984310e721cc40d088e106a60c341c788e3060205947b086c311b6240437b88ed109a23f2186c07f013a1cc439c8741085a0c32191c09d00fe121c23d842d11b215fc36f87410e621cf40d088e107360c361918c231d3a0ca41a08f8b11f219fc74a41a180fe02743988739086610c417f86c30342143492141a1890e11ec07c8f8482af26748f98962813b01fc00b847b02ae02741e48487004610c400e8481004210bc971837f0ce623f43ac81a111c20c348ad871302ca229c1f588db0b5a323c475931b114a23b20d0c15706fe01fc23d8017013a1d64480813911ce0f2447e86730046008400e92e30dc203e4081874511ae23ac37f81a126290dfe09c807f1f1640ac1bf88e105fe1b845e1877486ff04e447388f9078601fc00b847b013a0f2418a838f06fe3a520abc3e102ad1a061cc88f087c304e4160807f0786238417f86e11786418a1e1c13911ce23f41af807f22b622cc40e8ef510e2236c471816511b20e6c20042d38e9626220b6d2fb10e1055e09c88e70272055c8158f8b02da01fc1e482d31cc23a5447c837f8cfe3a745b98aa485a705b40ab82d3062a01fc1e488e30e2605943dc88db11e20f4c57388fc862b238c47c827b058e237a169c13902ae40ac03f838f062a0b4c55282ff11c10b4e0ab807f02da0f243a2870d11f201fc0b683c90552084c1c78023002e007401092e312020b4c470912901f22c2446588d111ae23743ed881d06ba2c72186c023002e0074010868125c50b661ea83cf1339076e219842d0cde18920abc1cb00fe1d640b683c90ce60aa410981570dba0e6458981db06be1bf445487ef061a23820abc07f02da0f2433982a903961d64011801702ae2d9c11887450dfe040c47e835f11de0b648cd81a112010b664f48955138e29ec0d0c3d5114e3eac169874e82af01fc0b683c90ce60aa410981cb0c722c240ab89df13b625f44ee835f2336228c453838f10f2264c98c827b12d9055e03f8b090c7205b41e486730552084c0e5875902ae04e40d087131f322c4c0ff86c511fa00742408431090e16b454f835f0df6229c7d588ed12020f542c7874c8343076c1af81a112fe26544f4838f23b23dac8bd41db930a27dc4cc8353071e50cc8ec41a186be466c45388a911663eac3f7881d03420c344ba41a1879e0ffc1c78dbd1311055e47e82d902da04e403f8be117861dd41e481a103b6055c4d289e30ce60d7c1ea8b130e8a0aa44c986ff04260dfc40487f111560c348cd897d0732276a0edc16d0342055c16c8be1027201fc5e1877503b6121c3398b130e8a2d2c37f83c3100e238c1e7837e87870d7c46488a924b20f0c4ce83d50e9e16242c78fb713210f0e40b88c9079e0ffc1c783c305a644a21e1c989020627320edc07f178604e424389b1078606840ab867316261d145a5898b0dfe0f641bf8807119244a42c48fb703b50f0e1e4807e82f705ec4bb42d985b20c5603f86e111c10b6647e807f0e6e1cec362817b9f7a084c154416d802e00840bd9117027205ec1008be100fe121c2408bc311de2364480816d05a63f445ec416d886610c47fa816d0d85072e09c88e682f705ec00b81cb27522f820e5c0230042005c00e92e3039601fc2438433086212047fa8bc31fa22404169814717b1072e39d807e82f704e403f84870046005c00e80210396055c18a90fd11ce236497182d911c20d4c1cd83230d8a1b7c0bd88ea8647008c0108017003a4b8c03f8487086610c42408bc30d8624047e882d31d350b660118021002e0074971807f090e10cc218848101fe1b844758bc30d8615a44808fd105a631c20e5c1470395076e4d1858f1361072e68288d8834f22cc37e4139839601fc0118017003a0084475813901fe1d7446b890111fa1d9c3b4836511f24b8c16988e9098e069c37e413983b604e416ac01700423e2209cc07f039623ac36f81db11b20b5423d8017013a0f04219843102da0b64361833302710b6619d834708410b5623d801703b602740e5807f090e10cc0118431003a120401082c10eba1da420f8415064e23ac971890111b21b7c169816d05b21b0a0b6c48700421c4c398816d1a09076e0ed807f0ed223ba0edc1cb03b6) (q (ReplayFast.packedGroup 6 0x22a443286c70cfa234c03f848708f6108c0118017003a00840ee80fb0b0603f42b5839f0e5216f42dc8e210e061c14254919316b90eb64df89c1133e0d7c4db89b30ace4964458886f07590f0e5c08538875b26dc218842f0b721624939434d8a86267c3ac89c1086610c41a6839d072625e44c686e71ec10d364df899f0eb2270436389051f4e22cc40e835f152e0ffc4b383cf04f626320b2c99f13860f544df877106be25644e189bf06be0ca42438431090210bc1a683ad136649644538c8f078603e44bc838f131a05942d68933114a28e44da43c3871a121c23d8023002e007401080fd0afe0e6c1c88979131a1b843398b12875b008c00b801d004203ec07f80fd073625e21a6c4330046005c218801d0042150c36f8acd0d861c4c4c6838f072225e408180fc864724cc7db89b4862b056408e8775062a056408e8776862b0c540ac899f023a26f44df835f2056120423d84d90866008c00b8431003a00845e18aa51fea1b7437089b912f2456c459881d0646263413d8967058e2c9477a839b1266059407e4323a2b622cc40e838f10e23a7474a8bb911450c560ac899f137a26fc219842d085e0bfc18086b5068225e44c682c7071e259c77988a304264ebc31e415982b21d740ac8767075a056403f89bf07820c5417f8333067a25e458b842106b224140f08933022a28d218ac159138626f44df83150646259c162894f16f22c244dd8979047a456c45388791f5618a435191f2864705641d6811d136e0f041a6836d06450d360ac811d136e120423d84d9075a01fc2198017086200741e1431582b2270c08e89b7090211ec26c83ad00fe10cc00b8431003a0c541a683c3a6a62a947fa80a9163e0c8c042841d01c90d361b6843308620c8c60f8ff486470f8c4df807f163e108448281e106ca1bf449988a70b263eac952431582b2270c08e848108f6136437683ad086610b42188967183e30645528ff50152365418a824d16f218f42f986dd14ee18941368cce862b26fc4de807f085a10bc4a78d65217a08d41b183370686084c2108b171542078448287d7140624ca0acc3ad023a0c54240847b0ec21364191896702b210bc2198ef3069a0dc61208644869b30fc14b80a882b327044df8761085e10cc77986c707ce01fc58b89051f4e229c402815908420db4322432393820c544df86c70ec20f9c03f8323162e24147d388a7100a056419dc42106da0cec322415980fe121c0118017003a00840f081e9126603f40b48159111e263219dc433085e0cdc3194323862a26fc1f3841706460dc448243238646270418a89bf0ec226f4240811d08f613641f389b7090e10bc0968533023e0d344d9857d01ea253c2b38979058a08d47388e7715da085c3de804d23e90c8e4e08315137e1d844de8481023a11ec26c83e700fe10cc217832313763bcc4b3854103de0d344a782c5046a1ef4034833b075b0ba403f4323862a04743b0848108f613641f38323069a15021b8c38d15de2c6c4bc434d80fe0bb403e81ef067740bc07280e7054e02a2191c627062a1d843224315938204744db807f13861c0418a89b50b1e26fc3b686c705e21be44538fab23e60f0c97e912912ce24cc1e6898d03c21d241d58420862b27044e18701136e01fc0118017003a00844df876d0d8e0bc437c88a711523eac43291f3054a259c4998b6103c23edc3a484210b120e348948a11131a0eb407e411d862a0c8c4df833b13860d1c1af836506b2267c48289790ed214dc07a89c11366047c08e89b5109624ca1a3c9bf138601fc1a3899f05da07d43b4836d13821b1c37d88a71f5641b44b383e308422bbc1d58f76868f26fc4de89c307ee1dbc37e88a7116621e4402881d06e20e341f0898d06021c4c1a6834712f10d361f0898d0e260e340118017003a00841cd80fd0af209ec3dc896713722de498c89ba868f10cc21886e106d24bfc361822b069a0d1c17c43e1871e2c244bc437187aa0ff4163896704f64f2c4c6433b864626fc3ad87631382267c363835f0df622a43f783e106760da41b88979120a0e7456f43e185ca01fa19dc32300fe0cec03e89bf062a26f43b1899f06be1d6c4e086c7086610c437d88b3103a0f842db86170c2609dc7b08241131a259c1638f508b6f0c544df875b13821d8c4cf86c706be1bec45487ef07c20e648ef897887c326fc363835f0df622bc44983e113790cee4df8315137a0c8c3b1899f06be1d6c4e086c7067626cc37d88af11260f844df875b13821b1c3b1899f06be1bec4548865086610c43718f61131a1c1c1c987270cb20e647bb433b920a267c4e089bf137a13c498a88af1152224c3f791e112f20cec1f0c9b90cc226f4219842f0c7a3bcc4b382c70d050cee00b802104561e049574323937e0c54323894f0646267c3b487631382270c36393070e02229c4548fab10ca41b44b385df06750f0e1ef859525f90cee1f1807f05be27040fa83150046005c00e802106761c9c32c84f701360dfc07e86e323ca26ca1bfc42d0522402219dc9c100fe07d40118017003a00841c68b17284a02141b380e712f20e8404d80fc8647253c1b18315137a10cc21882c906820c8c4e086dd0eb6270c1ea86fd116620741fe9353154a1b0c398833b073225e219dc38d0dba0e3c4c6867716250c8e1fb8363137a10cc218871d260e) (ReplayFast.packedGroup 6 0x1c647b0880b0dce072a07cc17b01fa047407c8941027605641af82e1283a25f2170c11d01fa05ec07c813b02b20d7c243847b0eb2160c21786fd116221bc17089150ad616f42308ec685c303f408e817b01f204ec0ac835f0dfa22a43f7894106150566243847b0eb2160c4a0867d085e277c49389850ad60d4c0ac91d707fe24fc1e88b8112e227545f389ed08924104747415986a6206440b87f110ca3c1c18487290e561c0c0ac413b82f603e408e86f3086610c409d82eb130a0c544cc8f610dc62794170811d00fe0f4c1e8893f12e22f9c16d8642862b0f3c18a89e505c30d4c07d8d1712221fbc40b82e0862b0f3c1948433085a10c437186c304be084c18487ef102e0b8407d891085d705ec07c8941023a0d7c37d811d027605ec07c89410f0a22cc40e82eb12ea0f3c17080fb12050bae13d8a9712c105668b48f3b171d04ee0bd80f9128203f408e8759086610c4175843702b21ba462a813b165a3d842b386fd0aba0b8a0acc0af023a05ec07c82eb00fe056445f87f111560bcc8f0915b1222079434482c100fe1a4c04d84f685e72c2c4c24159823a05ec07c80af05d6250431d815912fa25142b382c3263a258413d897482b328344ef895b0ace0b0c9cb815885d725044e4897b06be507212fc689287903e60bd80fd023a03e412f810318aa0bcc4e4835f0d8e1bec45388b3100a20741bd82e30e320baa179c0fd02761b2c1af86fb114e22a4459880510ca20741bd8eff05c61bfc175c3b31f32475c49a42e3931e10dc4ca425f81f205ec08e825f13be249c16e8999027627942b583cf13921b3c98e80ff1186244440e82e193ae0ffa12fc11d0eb203e40bd835f0d8e1bec459881d05c22c3419486f3086610c47b086c30dfe097a170c35f01fa03fc8eb82e08397247421b892281f305ec07e811d0eb21bcc243847b0c6a202c37f87510e3203e42c181cb04bf0b8c12f899285c71b1c1af86fd11522194394856b122e097e1e791d08397277c49389990ad60f3c12f89ed00fe10c400e8481085e2a7c4ea84491b7e3b140ee8591127d03e608e86f310161c640bd80af0582072c07c8999079e097e48889d707fe205440282e283971bcc40586ff0dca01fc219842d002e00741af86c701f21bec45488650e4e1964312822b0d26021405493c127a105ee08e8759015e27d41af86fd116620740bd81cb05d6097c4cd42eb8eb21bcc38c880b141a261a0e5c75905821bcc03f838d0396266c38c880b130e0e6c494867104f6026c4b982a9058608a44ae41cb871e072c4c3417b81fa1d644fa835f0dfa22cc40e88a7086610c44f38437139605ec4c386e71ec2266c12f8391020624a212fc3cf07fd05ee3ac8a0d10f20e3c4cd827b12e60b0c4ae8639263227ba08ec32901fa04744d781e7065a2d5a08ec9a501fa26b4057871d0d8e04744d3843723ee268445388a90fde21940bd898b05e60c541d6417b90f2269c21b89a1086610c47b086e712ee09ec4b2817b22f6085c4a68639263226a20bdc9770d8e0e341d0868900fe246404d82c102f504764d286c70e3a0b04379807f086610c437c88a90fde219417587191ec2202c371897713420d642b386d1123204741c683c2823b0b0403f917b0e56084c32c83b71dcd02be19480fd090e11ec2198431085e04744d289ad04be18d44d4832d135e1b1c37c88a90fde21941758f610dc626842be85670c761a544a68e7108c602ba1e1c67101364912175c9af03960baa1d6c7071dfe4c744d0856b02062462175c98b0e0e25dc587900b12ee262c219842d161e19d48bd89a10426424a12fc11d01fa26b44d38437134247dc4548865075a269419484371342079c8fb88b110de22a43f789af0de601fc17983ed1f260bac12f43ad8652079c4d789ad0d92269403f843308621b9c7b0898b05d60c5498e8e610ad60f1448c431582062ca2179c97713162c3c383917b0bf6187a170c3c31269047619480fd023a277c1af82e105e6271436586fb1166207418a432d8dba2f0a18ac40307a20f3c4b6827b13250bce4ef835f086610c40f386e313c23d8436389930df63dec7a842e193be0d7c19489db086e1b244e281e71f3a1bec19683d307a2229c49c896d10f22e045f389cf1eae277208ec759023a0d7c4eb835313ea24444c282dd13321c1c1c98401102e219477f80ff13910b76379843308621c647b0880b0dce068208ec759023a100477a8403071a0f441e782dd12e624b44b1839f0e323e6448942dd81fa1d6408e840307a20f3c0ac86fd116221bc1e68ef506521bcc03f82e104be3e4c4988b81231e150212fc42f0b1216ec23084671c06331c0b2cd730f2e2f4a0acc97104f6266208ec0fd103221f445587db0dfa047407e89e5086610b4217815913da18e4779895b0d2a1a24349897115323da42338fac82b3059423192a702b1059642a815992b601fc177842d0d121a4c05482dd12e208f4315846103da3eb413682f2823b1d6440c88ab0dfa27d440d886f0fb610bc31a89ed023a056442a863b12b5056623384630d26387a08ec07f0c76256c11b930904be244423381e50b7a15ac49340fd823a056418a8165133e26fc1af875913820d341d686fd1166207407e893323ae0e7407f897881fb04744db8159133e0c540b289bf0eb227041a683ad06be10bc37e88b110de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc0ac82210ede068412d82ef01721a2413680b900d210bc17081390bf60b7209cc42f02710b865c9810301f10b7672a84611c9d096e00b801d010a4bbc05c41a1834214dc09d42218342072e3b580ae834301dc0ac876d00fe1dc417880b9071a122401181a1163e2f2458b41a1890e1db403f877105e2005c218801d090210bc042836d08420d141f285ad27c902e603f80e701ca1a2405c415980ee178c3b68771085e10c42f18487090201dc03f81e10b5a07bc2a0852f0692056403f841d05e210cc217868927a218cc321829104ed056603f81e903de008420e838d002e00744639106827704ec2f18158827702bc34980af0d1201dc09d81a101fa320436380af18de1a5437c80a900fe039445388051f56072c0f5c01d2265072e380826723e625bc15f8c3f07d22d5c1bd82e282b301dc218842f24e601fc243848110b216b209dc1a101fa02bc3b38b570eca01dc6378431085e14e4452858907aa0d7c3a68957119504e671284610d2638aa057c13b0c8d01de03b80af027204ee5bc863c827301dc0578646826b04d4231846119d504d667284671d8104a63cb864681f3279c4d389e51216248c1af839f065d02762198431061901de0578077013a03e43ae89aa81f301dc1968301015e02744cb86f30e1a202c4c180f90dba11ec240838f025204d43ad84d8825310cc2168b731eda228a04ec0af01f201dc19683410de61c3440586dd08f610cc216848102520b243ad84d90e6a04e404e8944827303f42178c4708c62d7c09a8279071a1ee209ac6dd086610b44518e9504261cfc3124129825203f40578077065a11ec240842f0eb613644d284c7188e118c5af86dd086610b400e8f5d275d04a63ae807681f301dc1968341015e03f4196830113321bcc386880b130a27c436e847b086610b4240875b0eba13644ef89ad098e0b241c78e9512b61cfc09c4077815e01fc2438433086203e418380770ec604ec1c681cb026a27c44d689f513920d4c3718f6113320f2c0f58537122217247588c8b02b22fa449f812912e104d609d838d0269072e09d838d01f201dc3b18aa9015e03e409d86d9071a0d4c0e5941d13e1072e07c813b03960e341a986d906f9072e07c80770ec604ec0e5807f05820b1c164822112e2256c120822904ca244412d8f6b23c1099603e92c884b713c41c68911191624fc5c0853e84430e3450641cb871a28344fa4159858e2bca09dc0af01fa03e403b8763027627cc4fa89af06b228348ad838f1166266c40e827b12e60b1c1e8840282771d8c183813b135a0e742ef842f0be601fc00b80211d2a11842338cd302b227244fe8537206234ea0acc017004213c47c3413b8da60c1c03f801d090228341ce83a1161e246438c827b1f3207ac04d80b312ca177c07180df05820b9403487f7186104d650680f880ef03e4057847b090213643bb807713ea1b341ac915b11521fbc09d83e7060e01fc00b802105d22c5c082811d80fe0ba458b8017003a096a03bc0af0eee0f9c240847b09b203e403f8017003a01dc4ef835922b622a43f7811d05d22c5c98283a1124233bc110411da2b622a43f783590da604ea03bc0f90da602bc03b89f106b21bf445487ef027602bc03b89f101f20d6437e88b10f061ddc08e80fd08ce02bc1f3807f05d22c5c4878135127a078419d4077815e1ddc1f3848108f6136407c80fd00fe005c00e84c702b2072c74a83a1072e249c4cc81e901361c6413d82e91606039c7cc80770109072e2638777090e11ec20b83bf0b06249c2b58e2882b303e436980fd22b622a43f78359098e047409dc38d06150476057877707ce120423d84d901f201fc00b801d1d2a0e841cb82e9162e047412d8916823b10cc2188f610dc6150a07cc0af01fa11ec240813b01f20f9c3b184d9023a260c4a0897d130a131c37c88a911622194437815900fe005c00e82e9162e072c48a825b83d2088604d8b03010a039a0e5c56b0b7905661df83ab122a25d42b58264823b03e41dd836722c103e6057811d02b203e44bb4159823a072c4c2811d02b2072e05780f882f70cdc1b48d6482b304ec1af86c7023a02bc37980fd00fe10cc218898302b20e7c587891506021c647b0827b10fe186c4b08ee9058e251411a817a82b3260c1af86c70df6229c402807f02b20b9473082c712c209ec110411d827604744bb80af130a25041af86fb115221947c188a7100a0e34219843102b2072c38389751ec21b8c4bd825b0e5615b41db891484b725ec352871f09f1072e1c68433085a072c32c82290c4a1b8c4bd91e5122a0edc110c37b12e905664c28983086610bc4a2864505923bcc0ac896083971b1c1af82210df505ee3de8467246d0566363835f16421bea09dc0af130e03e408ec297073103e607c916106d2191207cc433085e18cc19b9160815f1d843af811d02f603e41ce8393015e261416e8998815f03f40bd811d01f20e741c9839f027602bc1fd838d0eb205647ad82f304f6229c4b08879058630c431c8981047a3e5c31d8b9282b31b1c0e586fb114e323c081815883971bcc216880b045e097a0acc6c701fa10c42178c5505c61c647cc893502b210dc2b3825b2636162445289d082b31c647cc888f058201fc00e8481013609ec4b480b3058625441138ee902fa1a3c071413b8de610cc2188915122e) (ReplayFast.packedGroup 6 0x2147558cdd094e132c322883d0c4e3baa09cc43308621c343b18f611382267c4c683cf07264742099c0af01fa14dc48289bf06ca14c44da85e303d626f40ac81db206a1bfc03f8017003a270c1a38595010a253c4999313114e3eac8f98967014e1d2c07283d505be267a07ec1eb015e26f40ac81db206a01dc21689b703e2079c38989c3131a04cc07e8eab0b1e164c19140fd8b1203f48948533119626fc48288ab044104ce05781eb137a05640ed903503e21c4c4c681e713862a944db81330b6a44a446588ab027203f429989bf120a08861b286fc827301dc2168e191d6e19fc09c8e6883e302bc4db81eb137a05640ed9035026601dc03f842d138215ac48d81f1044216d470c81e9218d08860578159085a04cc4db89c10ad6246c081807700fe38540f4817d0322267c3b9888f1eb63a520f8c7510ed9056623d848117a104ce286811d80ee10b475a411180ee10b408840af885a02bc03b8111885e3a9a057c47b0902044429b84d9015e04745f08bd303e9047632386e30c8a11ec240853709b210bc29981eb086640d407e8d651de20d0c85f814b00fe07bc299903501fa008c218801d090203ec08e80b307122b3a08ec07f01ca30b406f40af88f61204088853709b207ac03f848900fa07d40578aa505ca1ddc33d8bf503de2c5c15380e6815f11ec24081110a6e136403f807d023a14cc03b8433085a144c05786250c6e09a47a181f0823b01dc216811c8223044437180ae823b337c2328eac822311ec240811109b2047403b842d1d5d047623d848102221364099807703d607d481a842d0a8205640f387750e2611941108cb116120472110c645091210cc011842f1de20a120acc1eb08f6120426c81f5206a10bc3bb876d0ea202bca1381590c8907d603b842d085e1ed461c415980fe0bb41b68431085e14bc1a48f02826711ec240811109b201dc219842d003a231c28980af0c4a19645e581eb0a2640d400b801d010a10cc2168f5d113a09cc312872f0eee2334099811d082e09c2099c0170042108457783bf0209044603b85df085a3abc03b842d08ca33842f18be103d6144c81a8531003a44cc5bc846502b2275448383650dfa229c4588fab0f0604cc0888115126e1bfc03f82db12d647cc4ec87530f2d0566232844913da24341b281590df907c64f589d283d701dc2168c4483b701dc2168c390e6a0c9a0e5c4a726d6463422741a1894e4df4265419b805a28020b6c2171e65055e0ab89cb125215a44f0415795a22efc48e413b802e00846074139883e1dd207ec48709021d442d340b98c2e181a03bc0b901fa1a5403b866f073203f405c869500ee19bc349807f0272055c9e8809b0275055e07e80b90c762f4a09dc2d5027303f405c869500ee19bc36e81db0d2601fc14884f680ef11ec240889f01fa1a2403f80770276055c705813903d5055e03f80170042178c3b881ef03d2041209dc0b907321a2407e413981fa18ec05c411d80fe07a416a40fd817217cc03b80fd086610b4217819b0dba19dc312811d0eea04e414e85e3027613c44fe85df1a3504ee05c819b0dba10cc216867700ee047409c842f0c4a08a4322807f05ae18cc119935308620b041a086c30e261bfc10983990276257c4a18947129a25141ee816c827704ec4d689a122d6259209dc2d906b609643eb87db1f5620640ab887105a504e623d8481113e01dc08e8775017210cc0cd86dd085a19dc312822906fe04e208ec0b90866066c36e842d0cee18941148399027611ec240842f0ed213646b2807f05d20cdc1a18421023a0b520cdc13b00ee01fc24480230ede1db40fa819b15562c0a0cdc07f027601dc3b7876d05d2066c2178d6483370cdc1a19424827701dc09d876f0eda0efc03f81f5082a10245778c06827702e4219842d0dba1cfc312829b00ee0f043ba80b90dba10cc216873f0c4a11ec240889f0e7e178c03f82a109ed04e603f8017003a13dc0f893d081f300c488540b981721a4c24080b908f62f4205cc13b00ee03f403f84890866008c00b8431004210bc07c86df033604e40d0877506521a2434a80b927a22d6c3618713028e063c0828b090c862f9c14241a181f21d94057419b81f2068437a863d0eca066c03f41a1834203e403f8433002e10c400e8021154a3fd444e913302963d74774910683430ca4057419b8dea1acc56641599162045c3c18132827303e43b380ae81f304e403b813b01fa01fc24384330046005c240842f01f21db43b882f10d1202a40cd80b900d20564299807d0b4e190c7b88633069208cc07a8231034208840e589e513a2279c4aa8f6f127508864c3898512fa25144978f7d054a231498b41cb8dae072c4ae895b12a624ac11282a483970d5412e41a193ee27a44c4936d12bd056607e8077027203e43b8876d0336096c07e807701f21dc403f876d05e204e434480a90336122401182e7179205620cdc42f082e3a542308e9282b301dc07c877100fe1db4178868906da005c01084f70842066c577810481f3072c09d853701fa01dc09d85e30ede1a5403f868909ee04e412d80f9052a3a7207cc76f0d2a178c05c806904da09d41948489090e10cc218842f02b203e42fd81a10dce44141d8871b0d862fc42308bec8343008400b810482b31dbc34486950bc601fc27b809b00fd04e603b813b01fa)) (q (ReplayFast.packedGroup 6 0x3ce1398695054d02d62ce85a10ee901de70480f305b60b7c25f80b501c6065403b8cb905c203fc6fe42e1832a01dc65c84a705c103ce0ca8077197244f471b4017802e03ca179c0170cd90bc600b8ad2824b005c0924123802e048a177c017229503b600b80ec85db005c1d142eb802e1c3a174c0170cad0b9e00b8fc685c7005c2464025802e009216fce0900ee065416d82df197201547ae84a71bfa0b8601782e115710b7e16d819500ee0b7c5e782e285cb05d46e242e385c644f470342e3894e44f46fd8bd7238630ac41f84cf05c316cca2042dfa1f232da07fc61d04da05fc5fd8fbf01fe499a16ec26d179e038c96042a58cfe07220cac2db00ee32e41528e1d094e065216dc0b51a490b66230822e854f3d9c899422f894e3ecc9fc867d045d032e44d90d6816b032c05a91f903e9032e14c82a703e902d605a80cb03e90b5e5d3923d0e623cc42bf42d5899e16cc13c4185806a0614077814b113a441a169d195266d02d605a84bf01ca0a64153d17d1c12389c70e8e3708c22ee411242a588c2387205ac28b016a45f40fa42a18a8e16d42b940b5897e02d432c80a91c3902d605a807705420a644308cb6854312fc0fa8299278a386a0fac077197102d603b80b51971058634490ca80ef05840fa802b1c4e0134253846500ee3492138c83d048a20b4377934884bb481428490d084b7348468f42498b224812122c08d005601342538465084e20fc41e88410f4220b43c88f0b22ce4d249028071047a0f6c08d82550f560e2c3e388810c5217b423b92190a9206c2119c02b009a129c232843b23ea20844158f39105a1e4c4209349240a46d4038416185160582117c5b3027107d66fe828702c107c67ef8ffb0daa30a20b0ce27009a129c23281f1045e07d401582331a2a01de87681c900ee093433e8160846700ac547825315aa4ad20face09094e119471b867f239620fc41e8841185620b43c89005240a344c9d081f484631e0c09841f5a37e0134253846503ea346495a806f0453095c08b8228845f389c0f8916d044a382401584a708ca12fc05782530f1e1e343c892b51046210433f84cb1c3602a421d843917b635da114cf591fbd08961488dfc83e343e414c8e2703e238245478d2483e319640f88e0883eb00a40168d1883e301342328e1d1a4a4934214879521da29d491941ed84aa329a0f5c1791005079e02584ab005612820edc72f2199071e2a181330a8105b60be931e82cb0d14297415985f60bf43bc4157878e4bfa09dc3db022a3d3209cc73d093a1a9c90b848b210904de0d584b102ea449a099c6e307f1047e016843c823b39a40548d90822346941da8bc4821b07b47378467198d03f600b82450492009205cc35d0ff2225a057c4651e2d02760d481c681370e0c0c09351050901fe1e0842080ef4d249869004804316d47334017802e0ca4010809b00ee121c24085d11fa2467c0b24077813a01dc216842f00fe3a9c216807708ca338203fc0170172008404d80af0ba201fc243869501c242d43b08147069902e603f8021016e026c04e85d1002e19f403b8487085a12042178ea719c2368423292dd111502ce0ee9072815f1a4c00b409b8136027600b8077085a1a4c757409b8136008428d92ca8137008403b842d0bc63ae400b8077085a026c3448eba8137005c34a809b00420274218842f139e14bc0a089091f6e24e446a84a9084604ec912811d107e20f42a38477106e19342cb83df0e96232c455822113bd02762da813b0239026e03b842d1cd9005e00b85e30041008e1a48d64804301dc2168e1c803b1194731401780ee02bc243847b156a120426c80b9013a450c00b807f0862007421785390a861ddc3b688a5023e0dbc0f787550b4a0d3c0108bbd02ae008c059809b01bd008e219842f1de60dc2010c0af08f6120426c8ab5017202743b68431085e14e445287550a861ddc03f843300fa4edc03f81ef06de1224011802107560a12010c02100fd02e600b80af273207d204ec0af086210bc04e90350dba14e42a188a5023e4e3c24384810eea16b41b783e505f1027621884331fea1c34057807f086210bc29c85430eea22942d8836f03de0f94010c2e90841005e057847b0862120421789b3137a07ac04e89bf0d96005c26c81db206a14e407e88a517861c4c2c489c31426263200bc0af136626fc36589bd013a07ac0ac86f903b6229c81a8fab0dfe005c5e18713138626341ec874a802f02bc4d989bf0d9626f403b86f9115e21d42ea85c902b2234c244847b085a108c21789c1002e19ec4dc86610bfe3a947568eb71d6617ac253854721c9005e4e0809d086610b400b8625042602bc4d989bf0d9608bc7de8978802f02740f589bd02b2076c81a86ff015e26cc4df86cb00ee1be445488651f06172423d801708620084217865901721c9c1c684fb09ca26d429a852f02160ce495740fd936e02bc4d9848708f627048a18567023902764df86c50df222a47c188af10ea26f436281eb015e26cc03b8017004213ec35484e5136a02744e08137136e14d408586e5137219842ff409d937e1abc36286b500ee01fc21980170862008436e8aa51fea02744dc810d12f218140b682131dd2253a057c513015e26f40ac81db03d601dc2168017003a044481a80fd0b66172429b89bf120a0d9409c83470266) (ReplayFast.packedGroup 6 0x11941bb43878066111c1c3807686f30d9c1bc4397824a074a1c9c41f21810de6019844706f201da1c8c5b51d710e1e7868ce086f33c34670804d08ca00bc2538f1b185620fc87684cd049a19f46d080c314110dde027802f0116109c78d8ffd21da1e5412a824f0f4220b40ac8f0b22ce161c1ed81150dde3eea16dc2c1064e0ae42eb80c3083e3e6c85f83f107e60fb497440af81863be2019c033015e033c69c414f87520e9c1bc83770f0d04ce92687991e723bec2f98795105a0e548d49298815f04cc9fc867d08c2129c7d99233249a16cc27887950f3214e44168f390a363bec22585f3208900ce067814f1a5604cc0a78033088e01dc23080cf192602bc1c8878f0a36208c95084f1028e473a019c13308c22ee4223814f00ee0b6c019838708c205442f193c7215a1502186c0cf06190e1e2308bb916e6033c1868d031aaa444c05e92391ab10c365c68193156d0b6e0678d5a829f04cc186814f198208be92687990f221e54416846124661dfc36a84a700620a94628414f888e01dc09984a708c200c41528bdd061a470c3cc879105b6014c3bf85fd0bee48cc7d98c2b107e1e544168f05151e08bc0458427070e15a499b85630ff6014627984f116de33dc0a38f4722e632ac28d844d08960024028814f0c521c2c8374387951e33ca117c13317ba0e1c253813308c200c415284bf045e02a46c14387861a129c099846100620a948e187991f6607245ee87910b6619f409c82da861b04cc223807708c248cc25390711f650b6e25f80a905b50b5690c930282670d9c09942758b161fea099c1331cd9080e0a981411e5504ce0998367088e080c33f91851d75080e1b3839707362a3c6708133238630ac41f84a705a904ce1b38eb5088e0e5c1cd8a8f19c2470c615883f005e1e543ce8fc302663aec416830d040636843f1807684072a3c67084a7238631146208795105a1e84223804f1e2a0b1403b86890bc6054484f85410a3613a422986270c8a18f413a85f310fe1f443978203006e1ddc091840d15c50c363448c451882129c22384cf255616cc03b8eb902a2444c2618541061a146c292804f08a6189c322863d04ce1e5c43f8fe70eaa097e397876e8267129c75a8c45188220b43d084470cb219fc55c92ab00ee16cc75c81512226427c2a08da10a36013c78a916708a60aac0d18627070e191416f864304be17cc099866b1d3e1c8c01b8e531d150e1e0a884c304ce1e5c7f387551f1a0fd43b883b9070e3d3a0f9c39303e50e6e1b38e4a87331c8c9d28fea872f0d9c0678d488723129c057838ba14e48121bfcf81266d0df6253846500520a9213cc5d704f10dee3a08ac686e3499428d815120e50dbe16290ce86db111c03b802908ca129c9b384cb0b66436480b436b8b6a3ec21b4d0b30a850d9e223835b958a01da041c083213e40a483981c509a10d662a385b5104a4aaa13fd1a325761e32122c245266d081e22a8d9283633cb494a41a9858a48ba047c04f011e109c99e88210f4220b43bc91671e16161c1038205035209fa08dd1671e16161c93283db047a046c0d888510f8d0d5604784a7084e4cf441087a1105a1fec8b38f0b0b0e192c0d48353847a09fe77787e70c51078e410882d269200b4026882b0f2601c411b924f094e481408b8a89236504463d1882f10a5032e02780ca819f033ca1a835280cf00f480382f5173a03bc2a9819d1e6e127c01e8ec9256207740f1810502220a4413f9105004a0cdc033435386760a4401e80cf200e0d1a1a6d10f078e48421a3c49f052a0c5219dc44700ed0cb65e68315901e2fdc7dc8b5285b7364c65080af1b050a7664c80a9198909c6958903e8453129c266883d105a48148df88410f2200b49a58229256907de230846519b507c639191cd2079033e223807703ee07c4067829919f107de0c7827083e30a2c32c80cf088e01dc0c7803d097e45b49d481f703e2118414e41f7816e02a47a08ce1188a11e4423901304ea099c85b41f1a2da111c03b80cf03e20b6c0fb8ccf211e11e423e8315267a0a447214315a8922a0474241f7888e01dc0c780cf094e19fc9d984cd108a20f47ea87a122ce068c5ca8143019207dc1fb82d1049a41ea16dc18f053b09c467041f19b4236549d981f084e3050c06482950f3d033e145916d019e0a6425f829d015239b41968270853b033c8b6804d08ca129c5d9829d1cda36541488e430bf64cf48fa8a7710420d843d0882d1e16459c902934902362b7444b429d88ca0cb433f81f1067609c61488e4a83e30a446c240cf853245b42238077097e3aec76f8315028e31fc0c7803d03e23a1c14e80cf1cbe09c49b585b3233107c6253802d028e320c63f8465084e07c4544867d254210ec2788623020e473c0d08df101d2146c5ed8569240a1e3441780af0f7607d40a7870b05b507c601691bf256a094c0f8433b969e00b495b41f1805a119425392b5046e07c2195c68906550cbe8d08d48864717cc2ea868906450cae195860909f90cb601593aa86471cf4560832a862b4f4c6dc430da27a3682185c67f1a710c260a580ef030e3fba095c52b02550bf66dc93c51d750bee205877a85c31bbc378844a85bf004c8c042db887610e436a84f30ff90a9e5d7906106d64bfa0fac08f230d065633c82e280ef01dc71340ff8e4629ba03bc1f500ee))) (q (q (ReplayFast.packedGroup 6 0x24c23284a71f9601343cc87911e6a09343ca882d2532189c446867d00a23aec117d191001d024e1aa8051848a053c253846100620144049822f054a385c73081791b1d08be049814f001e084c1ce813b829e003c109822e8127053c0188461010a129c25f80930cb2040e152829c8127021400784bf05260dc2028c14f0062118404284a7097e024c33e80510cb20a94099829c80a3053c8ff8085001e084c028813b19e5014604284bf020601441b8c0a9194101460a784612242022c21384a723fe1e542ec8c2b107e4dac2b187fb0bd6111c03b9337020620b478286d5010a014c0284355810a3382197c14711090c5691985691f650916147800e845312fc5728d9e827708bc1cd410388c2053c8ff8795185620fc3cc879122422a142ec40858342003c9d08103001e09b4042814f048a050c09d817117ba08a48958e66845305e40ba8228827702140a78103167639b2081c00f04da02140a78447020604ec42480770286211c1978d8e8277040c007826d010a04ec32c8039029e12fc22380770286211c7bc8d89065e0c541aa8e6102e648cc8738d5e86ab4cd45bf432f82f205d46c343159b1e4f147334103801e4e84007826d010a053c25f8245108e3de46c493c90bb1021609d800f0072053c136824502860c5419788490c3a454c04282df20723efc34d913900360b7423e85070a320c4c08190030fb20d543e6809686ab129c3ca8c2b0f4220fc7859167244a0aac0d185b3115a067a197c13b029e050c007826d0cfe4fe401c82df181e0b741978eb502f23a2a197c00f028609b416f8039181e04ec0a7867f27f23ad409d814f012e1e6c793800f028609b416f82dd0cfe4fe49e384f107323a2a18ac00f048a4e84007814f027619fc9fc826d108e368216ec317032248aa122c00f019e12fc16e422b8a223fbc1228fbf04560b7a07ec0fd0c650c3e147888e861b19fc29142fd82f2398216cc2d9029d04ee00793a102750916288814b021104ee09d82b904890b6e136803902a2231c9138059081e0c3c1b942b997ba053a09dc13b1d7509760bc81751bae3a6a122c4bf02760bf2119c143110908a66e588851cc1085e398914283db1bb437884c883c716d490141cb8a22215a0d0c287001d053e0078287029d056e2a48fce829f033c007815b08c2053a0adc0cf0276356c69c844700ee056c681830b001e129c266883d105a4e846a4822906e2324a0adc0cf001e12fc054814fa742352209dc293001d046e30790568227324c05f8d028223127428690a90629023e3a08eec8067372c6628f9f1ccd003e067800f06ee34aa007c39f088e0ddc03b8033001e044c08d802b011e044434686590b12013423282c1019e2abca04937d170e2e2c69e8d5503421c745ae823303c617dc2fe92a109e615a45ed878d101a3d1c0388d1104aa085c0a7411b801e00cc1bb844700ee0e7c089808f05820c9c186408f8582033c088808f1ab504461608327019e0442089c44706ee01dc0678ac51a91044615c8d02801f0e7c1bb80cf039604ec0078d58811f003c01584651e4a20843d0882d22ce046c1aa815b011d003e046802b009a11942538427289210ec00787a1105a05641248f0b22ce4a649b581af035a1bbc11e88410f2201c47cb82550f59003e232802b289210ec95086d5011a0134213878d107a4d2c038936b266e095410a81110226003a09dc1cb088e0ddc03b80cf04ba04ec5628d4482770e7c019844706ee01dc12282c103da19f4015804d08ca0b0419380cf094e04ec265933704922e143c6841f28123e6c03780710e1a04b4126909f21164bba09dc08d0056013423282c1094e109c41e88410f4220b40ac82490f223c2c8b3929924ee01c420f85e302762cd2122c465019e2dec5bb82451a8509761bb80cf04ba406c6a2425d86ee033c19781cb00661a54223837700ee175c1cf802b009a119401980cf094e107ca0492570e3a097412482db0f1a351c0378509204509762eb804d08ca033c2539277099604b441e87a1105a09741d042db888e01dc2eb839f0056013423284a704921e34037812d167a0e7c232802b009a129c124878d00e2093c037812d0066111c1bb8077083e175c0678b7b16ee0e843d2883105b60c1c88743a1a2ce435c0d190431a110b6e126824911064a6490286270a3614742c893011b76459c2f9862509e21e8c33485e70c9a18a443d887910d2229c98986da84931e84416824922cd07b6046802b009a119421391bf11161bbc41e815903cd072e1cf802b009a11941bb80cf094e0e8416d8d591aaa4cdc2da883f107a21040e591a7104620b43c8843b240a01c444c851f03d90b6e1d180330d2a0b6a1d1c37707450e861cf84650066111c1bb8077019e0e841d18d59019e030c2f18a311aa90e8e0678d0287430e841d142db8066111c16d80768747111c77c8076874300cc1bb844700ee0b0419380cf018633f45ba85d71f52142430c860b098a40047a4439f8066033c1bb844700ee3c34649439da49a0e6e23084a70f2a1e6441687911e724a64632934b253e3bec11b83610bd21b543004377888e01dc019837708c2036492682c1068230ac41f936b16ba19f42d980c30572107ca0487750e1a46f4810437786ce0dda1c3c5111fb50dde725836706ed0de636e933286ef0de401982c1070e) (ReplayFast.packedGroup 6 0x85a227cdf904a64b4c51083f7089d11b6254884908da11dc912883f196a30ac96c828f195d11de2da8cb488db21242548029157216d47184465a4d62f7c77242718fb209c222ac5e3218e3fc4323844fa87642fa226c777080a1dd2225c53723ba11e49944423911e3fe21c0c17908450bae0bc92ad03d505ae0dc838102d5071e25d926b218a14c429985ef05d6071a1becac51c59099619c8153172d090e2f1909f025a050497285f30c8e50ec7074103a13e18f4323824304c902060a8810280ab015405e8080820741cc2f193c700760e74133805b20361bdc29681031fce431c219908d1e9e11e41be44338ea61dd2211d171073217cc2d741bd9d0a06f477044219512428c95041bd837a108c2108e351dae10cc33f8cf71b6e12ac75c8467005a066c8618ffa8893050429690728867003c01a80c916660544619805900ae31346278082837b108c76b84211c6a02a461e8c3b016e003c75184bb00c222f49e681bd218a178c3188f08884745b4210cee11dae108c217843301c219fc2104433885e02a475c41179fce045a211cee11c6a108c562805b02a2231c6ac8eb91cba4f1c2fd8aca886300e4136839c8847108c76b442f958a38d2216c0e51e6d0e8601a943685d70bac298876d0e2a0e841714423801e3b2a210ca331d72119c67b440b8baa0aa41be8abd077f1d041df877686fb115c3be8ff30a4e18c43168ff50eee1024208837c8477175410bcfa90a12453c3058619042e2ad411d86c2880341248f743fd829642921fdd3c922d10fe60a182dc87eb00b42338fde87e3222462c43e981c628f21f1c00f1cc50f860bc835887bf00bc56143dd8332175c32743d9895238fc693803125be003c0ba8e3b0446371a122c00f1d0239d411182451ba90f5650390048223175c08843d19d72368467092611bc10f360868e6482d706040b543cb805200c466c41d5943a0f2c58a81d4879728b41618a26879311e49f743a98a4a0ea21c4c6bb07110ea625e83a886db1bcc1b643c580c642aa115c14b0455085e2a8821687871a2455743af875e28da055c50d01550f0637b8ae287772b0481943b58de2213a0e8d15903a10e2635b838887671bbc94e43b186c24c221d6c123239d08be1178ebf0962368a09fc26d0072489c801813f01c605fa0eac2c51449049609281d487570eac0bc81771a150eae69d8dd902ea3a3a1d4c1c320b10e9e03b8e1e8747103420e8151244d0bf669782fd1ce10e8637987170d8613b4275853e873f377c0b98e888247048c297439d80b62d621cdcdc31ae10df602d836f86de0df21bfc45706fb44bc8b2834e86ef07a407342c985922aec54982c3154d0b2616482c7058a2a32164ca8705922a721b9c51302110dc602180ef041240fa1b7c6f708d9097e12f90cd0edd06860d08e9486db1b7c7b141a19bce06846a7436b8ab605a2114c229266d073e10a81ce86cf4a0c991435580c2478c87480e6862b401487681c90f2a0b143e142df828e482216cc17704dd0ae6126806c842b06ac2da9196839f119c212802b009602342da9337232e20fc42081ad035e208c3c892a1087648bc2798255049e08543c440ad839e02b214ec009224d09d602d92e084bb00dc012425986fe47fa122c17525064802118c107205a093416f422f895212ac6d34229907e216c0f141f782f205d46b0412b837e04aa0e5c5b51c8104ce2318132834305dc686414f836e05b209dc0ef02fa441a08bc71d218d040e3cb934281e30f2462e40cf81e203bc2af402581de0092051c02d22ea10ea049cee11e8e37c2007c367001d023e7948398810b051c0e5406f8baa023a028c1751955003e0a78051200a053c028808506fa00a402684650116003c10984a7084e1e543cc8c2b105a1e4441f920525323cd403784cb06c208dc08b82590fae21e464786290d52192c13a8520810b014404280cf029e00a402684650116003c10984a7084e1e543cc8c2b0f4220b40ac8791107e3c2c1708f35099a0b1405140858126053c0288029009a11940078213094e033c3ca8799105a1e4490292991e6a01bc11b8361022e040c11482c10109040e067805108ca129c3ca882d029e30ac41f84cd0cfa4a6402687990f223cd41268627045d033e0289005029d024e028814f012630ac926409388ca053c0078213094e1e3c4178c652696481494c811706c208dc09d808584b208c43ef4051810a3384042814f094e11840188093013e01449d18cf9054a333a049c14f08c20214253805101261d1c67c4093806212fc081837080a30b64028809305723ad2049c00f03ee0a6c02881a1012605c40a7809f010a033c25f80e106d907de0a780510342024c0bc81f7088e11942538077009e09746128c210b6a4cdc943883d288e2102049c465029e3f2c446809306de451a0fbc465094e053c18a8b3a8343014404f8085029e068466d81f701b2053c0188085001e129c66582a527050686028808519c2027c0a793a3029e2cec23081790062003c2538293051e39841528e9c80a306840284093829e00a40268465001e084c2538fcb0f2a1e64615882d0f2220fc90292991e6a01bc99b823706c2045c12c87d710f2323c8aa405180a23ad4028814f048a024c04284a7097e111c0bc807719a228ac12e802906d5024e028814f097e024c4468f43029e)) (q (ReplayFast.packedGroup 6 0xb661368039073a17740d3c03902a2231c00d81228207129405ec03b017a3aec05e8edf020602f471b4103837a040c2da84a9015202f416c81a70b6a178c67c802d08ce2a248cb927708723f3459f41a7994213bc23392690be620fc42088230f22210c121412f825e0d943db81a685b302f40818c63045e0efa153c217025108be0a885e3159a4f1c2248f2304ce1e5c7f3821708660b540c88f4e82770e5416280f882073b6405ec03b02063ad41178103007638740de813b020619fc01d80bd255621147ea82a705b219fc1d08da1016e478c1558ce125a2392a1d0c00f1d4d0b660078ea707423682153c13b037a040c01d80bd054e06f433f92ab108a3f5441f8faf00763384725825305a20fdc22a42a7852a0324619867f255620fc7d7885b107a003c2da8e890e460b640f88a4b1bbe13c415343fb88ce28ca1f3c00f1d8d090e2f18072820702f4148813b0206090c72d93b119e5090e08180bd02fe38c2081c13b037a02f41f381031c160a5433f92ab107e3ebc5198467195e45c42fd8cac82070f9c09d81bd017a090c14a867f255620fc41183fb197613bc23392a10be613c408143fb8cfe4aac41f8faf10b616d48b881f10be613c421b8103820628ca121c67f255620fc411824287cf04ec0de80bd07ce0a5433f92ab107e3ebc709867f22e217ec6fe43e782fe02f209dc03b02763aba091c5430246150209dc13b1c590f2e0d680b881d302a46d740cb88c6012c16c81770f1a208406580e9203104ee09d822f852202f209dc0bd045e00ec05e838d015204ec1e5420f815204ee22485e318d231b401e818f028e428416a85130a06103420e8fe72012412493f813b05f2083ca1e903a87970e341bec03d031e0c5e0a390a120e6140c5ea8265220d0c26816916882ff30cc0bf42b58be60ad2117c2951d29085e3bb83e70ed905fe06480350267178c0a893c70a8248fc091c4e9024502f601d81bd017a04cc117817f061212a40078ea119ae16d410b422f826602f401d81bd02fe08bc184c00f1a7d08be33f84a9001e3a842da854725561e9c55c82eb107e01dc72480271d1230ac0a1831726be025c0ba8dde82ff04cc0de80bd00de12a4018800f157216d476341339aa23b4c716817f037a04cc117924d0f323ce405483cb0f2908be92685470f363c9c1478e9502f21c8c0e6d3c90ae904ce6a8817f0152109405e81bd011649343ca8c9d0266151c11781cd08de0c241be8cb31bee437c1d3437da49a1e6c79381eb051e3a52184ccb3074e0df46b8413399d236b475e84b1026507360bf924d193a1e5404593d10152109405e81bd045e073405483fb037907360e6830887f71094045924d0f2a3274117846f1d8633b46d7837d88c60922117c547265a08bc41d41cd8cb6428c4fe417f80763aba05ec4311aaa05fc21880bd06fa073433f81bd255620fc41183fb09ee09d21fdc3fb1a5505fe1be817f017910c605e837d00b607340de84a900622ae42da817f088649340f1c7991e720fec72d417f80b610c427b817e817b00ec6a4837d039a06f401d80bd1d6a01a433f84a90b6a151c95587a7107e20f46fa8c2b106e050c96c81e31c8902f675a867f255620fc61592d9012e05d405e844f08ef038c13a444f9d1608cc6f040bd817a38721bec1cd0cfe06f41be93d1089e28cc2338c9288db16d4184444f8cfe12a401882b3157216d4679437d807635240de81cd00763ad425485b5157200a467041cd839a016c01d81bd06fa3abc6a8844b815249343ca87991e723b4c1e5844389ee4b821e5cdaf225a39546f4888722d10df60e6805b007600e4136817f1d5e0e7427b40bd807202f445a41cd807606f41be8e2d1d5e02a49e88d511d5e0f2c78d87950f323b4c79c81cd197a090e8519168839b051c12183d5225a068c6f485e30399090e6c08ba9048645a21bece2d007606f41be80e11aa23abc1e58f1b0f2a3b4c67685470f4210940a38daf09620f5477e8a4303460aac12593c318da1124814437d807602a475741cd82fa07e201dc1cd00760df41dfc00f1d9907368b681cd0076318c11d41cd877e07321f4c5b51c5d0efe843847927023c8c31b8ff285ab1dd485f83f303f5078e2f18417166e29a47b2812f06ba166c3c1881b23b1073601d8d5b158a0df40e68bd701ce0df401d81bd0952133c3d3883f1856216c52481e31d3a4b641df41e3871a228c51481e3062e39620f1c1e31bf5090e278824283c723dc47a82d5086a011c30e8a450886180c278887503c6230438186cf0e4d0efe6a9900519e10c262f18a3c839b0df401d81bd0b6a2b14717403ba2da00ea0aecdc3039a28620aad171142e07c201dc37d02ba00ec037c00f1a9900ee037803b229e05540ae8ac51a3d05560ae8ac500de0df433f856102aa038c18490a482ab06f41be85b500de2b145f0867f09524aac422883d1faa20dc232926b0a5a0aac44482cd049a0554a0b430981c600ec12d844b07d10576037803b229e01bc0de837d158a0efc718867f095216d495587a7107e30ac04b92d902ba0c246f943bf86fa2b1403b908300df2b140378d248477125c11d406f86fa2b14073806f0379085e0148ab880df01dc33f846d0552085c22785d5077e01ba227c4a908ee1e9c65642178cfe11b45f084a9200a00a43ce8ab91faa16cc2da844f092e) (ReplayFast.packedGroup 6 0x74743403d80760074703801d007606f401e803f06f6040a01fce790bba12a419382071cd6027c01f8ccd27a2062c69b803103064364076403f801e03d4739403d837a00ec00e8ac51cf239fc2da8d37182a305c19382071cd6051c2f1803d199a4f44233919727ba330a01ec00f045e39ca00ec03b1c1201548b6803f037a00ec02a808b003a197c733401d803a00f419380cb199e178c08682c51d02065c7408c1f093e0b5a086ce430bf60874740824d093e065c19640cb88ce197c665408b837a00ec02a803f007a0a5404540a7816e22f48758fc4811739b473080a70e4616d499b8229107e2104278885b0f22056c045802d1f6a17cc12140a788ce333a00ec291007a00741f180a9014e003c71d40a78bf63c9441087a1001e331c6018c051b16012c5518a1f2496093c12a81af035a3eea045d40119490076086801d198900fe0bf8054807b45b414a817f1cca02a46c68e61007a0a4401f408184963f9a01fc20f1cc900f62f18cc9009612c47328c09064e39bc1e6803d1cee127c0cb82d70bce00fc3d0882d22ce3c2c84c81af06a500fe35f8e6f005a1e344108f211e4a10e40968e3d09e200fc10683ac807b12c401685470e46063c01e80cb028e373c5d784f1104e10e4124882080ab015401d8e0880cf003c73a405580ce00ec1bd8d390bc60e1c01d85e300aa019c20b81bd0102022c2548191028e029c0fd93d101c206dc6628e671b9600a42a385b50fe605d453792df123e1e5202ac06700760154193837b045d01560de803b00ce020402a8085801e34ba02ac37b158a00dc0a18055064e08bc0078e63048a362a040c08100763812040c03b00ce06f40408084814f051c9594085958a34c466480291cca02a49e88d8d009602141bd8e76810b04dc6e7818105bd020601d8067037a34c405385bf1a62029c04283270101021669880a71cde178c0a893731b1a075c0428e3c83af013c8e1802f0f2a04dc3d08dcf22ce068c7ca40a786f6029a0a2c47909062afa053ce650152363473b80a71cde0c9c11740a78062013c09b8dcf0bc605447ca81a322ce1e8c61591c3046638f2033c03b037a019c0538145203638020a2c65f014d040e42482a881ff0c9c11d40a7814e34e407f8e61017a2b1473340ff958a3992033c03b1c12197c03340ed88ce405a074ca052499019e01d81bd00ce029e7028d391cc202f4740406780760c9c0de8e7b00ce08bc05340bd8a8e16d41754067837a00ec73d93d100ce0c2c730924d0f3630ac793883f017a4cdc74040bd88ce131c665854703d5019e033846d1a65019e2548e610566019c66540a7801e398417e8d2f1ce200c407f40678e460f8201dc03b01d23aec033803b01d23872033c0bd014e427403383490076040c07480bd014e003c0cb849f05220be47534067817a029c24f8197069200ec081867f0522019c2ee8c530e3a154c9588ba505b20cb2053c03b01d2387405e837b007603a46a480bd06fa00ec074834b069206f4081800f0bba19fc25480a702e20c3404b879d1faa03b475388bd23c6075c15589fb175a0b32076c37703b23a9c2268ee4814f003c19a867f014e0aa45058043073e01848f190c921d603b2053c00f066a177415480a7073e05140e081e1217d051602190c900c23b94076841d028a07ea053c08b0cfe025c56b8795072e29fc0f080a715762a9c1618a93044e443a1cbc9250952164c2c68ae90ff6223c3248ff9080a48421bec34b103e02f21a5c0bd06f6040c07080bd031646ec1544349807603a47574335911230da0ead2790f2a48b20aec0a91b7103a60ae80e91c6d057632f80bc824300b44a540f580b6054446385dd02a24f1c2248acd0a16402413387971fce085c2bd82d481d3048414880f5020603a433f80a903aa382c5198467192d03d60908291017a04840de80e90cfe040c0ea80a91c1603d40ae41d5817a0484054837b03a90be61be832d287611241bd85dd24fe42fc20e827705f20d2ca1e908905ad0cb632290bd26a618b45d342d9a87609342ee90bf07ee107417c85f30fd5075624f832c831b370c0504121837a03a4090818d03aa13dc33f83fb190d075633f84a9056632e20c6c0e9024202f40c68be100ee0a3c205418d81d2048427b82a927ee01da0c4c03907dd04860c493d1024202a405e91bb031717740c9850d028e3d5429e81f9081a4c420c4c12105b202f2090c0bd06f60aa207ac0a91c160482074c0f501d10486148818a81eb03d408180bd037a048414881bd01ea040c054818d037a02f407a81030242062417a41d38fb23e4444241898152082c2a9804303121f641cb41219c163cdc090418ba2ba062c00991a51ea60cd40e9834904ee0a5481383be824302a4090818d873632cc1ea8d1c824302a470582a91b82074c090818c83a7074c54d943b03a910c6136860d0c8d0fbe136941483ab0fbc0ea43bf84f607520a0cc0122d103d607480f505220502162c60d21e9050605e80f5020600ec162837d06f6065c24f85dd18da050416b437d86660cfc35a8277201105063588140858b0dec1be41418c5a402431e8b65221d03d60de80bd02064f441df8d5106f63a5410985dd00623c6c3ca87990f4249e43c88ced07aa012c87d81a301ea060c6f440f583fa07e4096814101ea01b41628a491e6628a21dfd3d11df1)))) (q (q (q (ReplayFast.packedGroup 6 0x1a5408640c981923522065d1570a52032a08cd3f514dd04362e4917905f603d68ab852900ca03a689b8540819701942e5907305f63cb2064c289064e0a342b084bf0946003c2b08c451d4e3a2c70e8ebb017a3ae425c85d105d21a5420f8775218e1d5422483790e8902160078ea720d2387202ac68d21e100e60e99356806b1c8c2fd9169006a20a423a8bb6806b482c8b4403389720ba2010c179012e1e743cd8fc31e4e0082017c6390c763fcc23c9038804305e48b893890731005e56280078fc601543448007006a362473280550cfa0544019800f1cc6016c619915f118e34b47348e39002e00bc0108ac28067001c01a8e651cd636240348e61001e398c619915f1a5a39a405e81d5006500d602a8329006a04fc01c40838a9205d490d92008073020c0428039000e003c06480171a5d032604280830072003c00384e30bae066402a867d002e38ec0748e72802f05442eb8acd03320154194909f082e1d040a280168107001c69c803901ea05440428039000e020c103812b1af5020e02a867d001e032471f8e3b22be072c04140c980aa19f400781510322043473f8e730266457c111883d1d0644b46e94085800e34c401c808501ea38f2042c151000e04ac73c403980aa1a2401c408387b2390201cc1270196001c02a81510106046469b80c91a4e00e404240c999f612ac33e8f0e8107054409380cb000e015433e808319f634cc25580c8810700c4041803907de003c7f48d8a824f129406580071a720544230812700720fbc73a412782a2118402a867d249a1e646158f39107e04cc84f84f1024d04ce73f8e732556457c7414127a2d2390a08cc1510bae176a065c0071cf5032600784cd1a5e20f4111915f1a0e28ec1378d34811f3fa46ca40839cc200c47f482071af644446c740578952032a00bc77d1fe613a431c86310ee2457c2858f8d073a3e4c1f98015057e067a003c27900ae1f8c0038eb5000e3524003808f0106015433e8016811f020c00380550cfa00dc0a183a102ca0fbc31c8e4b07be16d47f984b91d71005e0078d9b22be088c6ce8d6325563e0483b4007811e355402a8689000e03d400b808f811e001c0c88143006e020c02a8329082e178c9e381fb159a140c08c806e811f04fc003808300aa105c0078191028600dc19480f50bc64f1c7c68acd0a06032408c808e8193178c20b81911f1a068c0a18541024e4f1c2818acd006e0ca40648119873a18ec73e83f30ee248c47fa40c9895614bc0018f470301023e6d4810d1afd001e09f8007028600dc04183e707de355400bd24d03c63b7a003c143006e001c1f782a8800f020c00780550cfa046400b83ab011e3a7469d8dd90062001c96f408f80aa003c766800f0cfa353439192d90192023a00bc055065204cc1058016826700dc0be8f47062d03260188e4d1ffe10dc1864017828600dc00b825d0bc601645a28acd207d020e099805780aa0ca401acb3300ae032483d826702a230cc01a85e3159a020a0b2c0370739056e21b9170826704cc09fc68900a904ce7578d51278e13c40a8813f00b6457c4638132827f4f149e384f102ca056c45d80550bc605442a086f7065200e413683a3118e016432192670c6603d41898e8d17e604fa0adced91caa056ca1f4165a78e178c0a8854109d213c40d3852f00ae04ce76c844b13fa17ec728412b83220432094c3b508a502161f78084821b49343cc8f390f3a1f5401b88a122d213c411840e98bf603a207ac151118e00641fc405581ea05fc02a40f582a201542e8810d01ea19645b98037025634a456681330e5e21fc0948755081a3e6a07ac05502ca03d20c5c40f080e0d3a0b2c5cb2881000e0ba920f00060a7207ac16500aa050c2e88191082e07ec0e281bf2056252407a82db0f2e40220b2c2a900aa050c8af81648303003c6f2417f8ba203240a1818f0402105c0bf410d821a0a54086805502ff05442e880c9006a1fb48808f411e8e04ac0c781c508fe3f7410090eb1fce41e4120823f050a312c88a876c821b04346a84133a18e085c3cb83a2821b043402a813302e205fc2a6911882ff04cc02a815b9da605d40ad4133821a0154099854d03264462099c10d227a015409581430ba2056c5668eaf0ba200c404c879b1e4e31a47698549278e13c42ba90b10e3a04ca0adcf471bd104366a8810d02b50596463826d1ecd056e76c8ed320363abc92687991e724f1c278916913fa0ad472a410d821a06446a88e95021a05c402a8ed90e463d1c04b8de90f36152479381cc821b01540ad810d02a2172c242848b1fa20aa4140827d050634a44a4819f0a260c6c084415b9aa201542e584171f1a068c780915f222637a40ba8ec3007e36ba099c5f3054d04362b08d51021a128c11582a8821b3a540868055055200e48af812b12923b0c0bc91131b5e172c0a8803f03463e342d5840d083a0f02086c0550b96054408682e30b3e1502086c5cb02a2168c2a040f586320dca065c4ab1b6d015602a805b02a200742f18acd20e6112484f83c3118e149c791889d0a2603d4182833d019503d613387971fce10cc43f90f68197032c85f40ed81323cbc16540cb806e4d1c0f4910680ab015400e408b842e4ee202ac0370266178c0a8805503d241cc84f90bf09d2059202ac0370bc6069c1e18316807f460c04b401d8076) (ReplayFast.packedGroup 6 0x3fec5be81a785da19f435c93b8829f2224193832a823b12fc06f8055029e069c08e842c834f15340cb9118829f037c00780550026119c63a85c31a5d047617780df81be03fe02a8e0881bf047402a80df181a302c07f801308ce12fc0a780a91b1e06f40f382911c7d047606f80ff00aa004c0a78435021a00b423384bf028e069c08e8dd5175e13c40db8ffa823b085474240df80aa004c0a7800f1cea069c25f80a901be04720d3c4bf1fc5053e14c80fe823b14a425c832722ae05fc03280630cfa115c8398fe71e5a1d547cd40ff80aa03fc704410d897e12ac254811c81ff03fc1e1801300aa069c0168467021a34cc69a9337107e208c8518438821b01547308013021a069c25f81bf001e071473884bb038205cc6e8835504f6053a0e0c467038107160df846702f207068ff85d922421e6461584f10be61e4441f84cd0cfa090a0dfc4a91d09069e07f83c3021a003c02a81bf034e456473841bf801e456469741a780260154730817908ce1764278810d001e12fc1938e750ba2070c8bc84bd00c214a4a0c85ab08be1d5412381279e5a14f2086c4bf01fe015400980e1078604342338e61024e363c67d8d9102f20962093ce6108ce049c02981a702f247fc6158e57107e4cdc60841a780a630341674139835605cc893412788ce34cc69a85b5037e465c68381a30089043600794391ce234bc6c58c051806395c7a387f31b9903fe0098055097e3f8c60c8c1d059e34e202ac28b051a0152057c467027216cc9b4405581fe01540098327021a02bc03b80c3056e1a541c98127038212140584127856e107c34a83931f361a847c98de2815f0a1c093802d08ce02bc8348e3311124314318862d24d614b429381a70cfa175420d92572709069e25481c8815f02bc6914127a71641a4692410d8026043400781271d9904368ac80ff8516004c23380d91a4a197c02a40b5864e12e47e8800c80ab0a2c02a80ff051a38dc00790691d990156009846701b22ecc07f8013064e340c6ad80b500aa34aa05acd55001e35345c581cf1ab2455c0318529223a12e422b868d0b92043420d877705f64ccc05a82f282ff00b42338ffb033613c4096935881ff004c07f8127a71601ba07fc0ff0026049c9c58d5500c200b4233826922ae35646d28fb4824f004c9c580ff005a119c6aa8d0304d24bbc2f989ff1f6a04b40938d5881ff004c9c5806f002603fc9c5802d08ce355469585fb1f6a21da07fc013271635545c38b8b1a0634ac0e785fb1ab227fc294812d20e6349201ec00d03a1004e009803d1cd9021622b854f080100f601e8013001e03fc73a403d802600f47404013810a004c6704085807a004c042901b001e338a042c013007a03fc6794015a2da0e82009c28b002602140098e1d007a004c75a8d49002a0a1c72540159b4212ac00a413382fe003200ac04b04262fdc0d180a1184e1e8a009c03d034e004c01e8015064e12ec444854f23de49ac7d485270c32412200ad0691c61004e01e8327026607141f38013001e36aa009c06f001e316424b90050f2a1e849c982ab1f5214248a68619087e004c00a911b033e1c4c2f841c58fa604ce01e8133034f406c1f34133807a0c9c09981a6828b125c28b8fa90cc61612099c327047636cc0a28d551dba40143ca87a124c238c40998dec828b19646aa80291b66401402587990f22051471841a7834e08ec14f8ede834f08ec1468d531b6200a402582871cb2470c3cc8791028a38ba08dc615226a1264303863d0dea18b485940bd87d23b6a01ec0bd007a333a056d04f20ad00f605e8067007a02f4736404582fa425201ec0bd034e222419390c5007a126c77b906b0c3218d40e3403d897e0c9c562811b22b249ac86286310c5a12ec030888901ce22f49e680ad254600f40b88044823749ac29390c50c5a12ec444913b226a046c073850f21fe156c056403d807a07149558e84838b20fc6158fcb1a71046e24c86512206046a0dfc2d324c106f625f81b6834f02f48b681a6836f19f400e41a79c1243e4193812b1d0a037c2c485b51a7200f49b384ce807b12fc33e803c81bf12ac6ca40bd81be02f40644199995233d465f85b526de1e6c79393f5117103260078ce6817b032406f828b064e0a2465c8cd5025643e405e414d895633d40a68ca8817b324c67c80bd19ed046608c8cf4829b06ac001404581de011487e90b3029906060b881771fda343a0bfc6f52101050e2d990e282671a5420985e327e60e4c8158132825712e48ab85290b96115c0328143038a47aa06fc0c901be2b140c09371158a04ac8ac8e350b6a151c1758e1302fe0a6c6fe417fa3860adc0bf418186b603220bfc5b509521e5441b846482d7030c8704165895216d42a392c681bf032456280de82671ccc09941518b6a151c0f64145a7e61a5420f8f9b0e1a3d3c3a2909f0c3204b415c92ee826705ac78e847d0265050e25c85cb22ae14a482f8011027f3f04a1541338026423206fc12b097e45b406f83271af234945f28077009612ac04685112702451430c860b1bfa470c3ca879b18561e84793883f0142068c0998e351b8604fc077817106d504fe2da854725560a840f5865d1c261fec20a88fb23a62392099c5290b9214e2095d0f91c6d032e34a80ca815b12ec030852d0a5202b2093c52922c5032614580c8821b)) (q (ReplayFast.packedGroup 6 0xf475d8d5b16e64014615883f00ce08ec0068edf25563b82033cb73025638da01ecb73011e0a5c01e8d490052012c2558e8b1d7204e48028de10f2a1e8479e81a3008a387201ecd490526012c80287990f22392c129821b0a524ef470e403b807a0a5c6dc8067007a0a5c6ad9159051e431401d8ac51bf500ee0048013001a18c44448b73058212fc8f882ab23c63b9401d80e71f8a07840ee86390621019e01e829700123aea029cfd300a6133a01ec009002600f403382c102063aea033c03d00ce00248d08da080cf194c5b9888909760b9c3048160807b0024009803d00ce3a742b8800d017a34046d88db5005205e42da92de817b0024009800d0ae23a745b982c1097e22248628631017a351c6a98d570a8e4aac2da883f107a216c41b92c708ca039c15e81810bc63cb480a8542817b00342b89005185620fc2678ebb01962b1405e40cb8b6a2b147194067807a2dcc033808f8d12046a033c0091a9240140148009097e004c1608795185620dc41f8da1188a3ae475a8e8b218a49ac2a381650b6a4aac0bc852d0c62039c431867d022d014e1c88eb4807b2dcc01e91591b7100f625c803d26f2185489a855708ae50c201ec00922b23682004c03d0012197c65c4009801200f465c4009807a33cc0478067001219fc029803d19ee16d4955883f10b63ebc065829519aa056c0f840cb8012014c01e8bb91729019e01e800f2872339a004c03d001233e2029c053095600f400480c919f2324c679808f00622ae42da8cb9287233da029c009007a12fc04782c10152328a01ec009097e00f4160805300ce382c06c8f370195036625f803d058200240338e0b00a603b406c800d0242094c128825701bd0366233804b0956003c2c48bd7029204840cd84cd04a2095c41e87a124963cf41578115066238dc3d880d881db00f403380530197032c6924067807a014c0048067001a2a2495084f12172066a06fc4ab08ce133441e87a11e7a012c925819b029248ec08a846702621ebc501815118f5032e02584ab005a119c18a4067807a014c00480670cfe032c06cc467095600b415293b1001e393c148806e819712ac0bf4067801e50e47664053807a12fc160800900a602a46bc401f8bae064c7aa850d028e3be4021810703f23b8c00f83e50249014e0048467005a00f403380cb0cfe12fc16080a900ae014a065c009097e00f416080a9001e50e46d54067801212fc01e82c102b9003616084bf0cfa00ea004c00901920a640064055852e3352006c0091972002432c8b7316e201541ee805500122dc4649865916e63354926879500ce328c0068cf724f2319c655406780aa19645b982ef0bae431406c926a80ab12fc0048cf3011e0b0402a80e1287233dc2da814700cd015600484470cb22dcc065926b218a14b42f1805481b314b402ac8890c621a243e0400985320154004806e80ab015406c8299001200f42108d0280ab015406cc0090532349202ac8890cb22dcc22490c524d618c4316805480a7428c7fd400981b20024029800f200a36ac62b8e568013036403b800901b212fc06f8471034d037e1778009807a036400784671d8e19645b99005246630ac278883f266e3b2c0048077027a12f41f881c3028e0a8c2e581911c9e07ec0848253080e103c0c583bd07ae09045704009807a03640078ec708ce4014615883f266e3b2c0168e9302f201dc7a38de50a9200241498e4e801343bc9a0800881b30364233865916e60c8c21440d9807a03640168467200a1e543cc87a10f2203b46d98467200a30ac41f9337005a1e543d087990f2203b46db923309e210a42f985c901bd03b67f481a92725036614b846702be45643df8fcb224217643cc8c2b0be613c43c8883f01b216cc06fc68900e503667ec926880133f2c3ca8f050f3a1f5412990ef01da002c0048219071e058a05ac4ab0952327a047c0b50512023a05ac0b5007a32e2065d15919cd02d632f80b4818705cc65540b5811e0a2c05a808f007a004c06580ff018603646498031083205e408c40d9897e4a2c06c800f01bd036620c80d924b604d207fcab31911030e009803d011e02d40658327018603fc6498419029a328207fc03d011e027c0898013007a023c05a83270196030c20c8ddb007a004c0478419050e0662065cc91083233c2061c4bf01864a1406540c3897e030c065c00f01fe043420c8b4701963232086c13516d2032a07fc0d91925037e92d8c8c816b0a3404740af8bf60502047c03d199d019e2f189f9025e28fa02ac52721421a247f3851326b6431a01ec0ff00aa12fc00980af0152037c0168467086a0c9c2ee808f032e00f4086801d0cfa3fec26683f509e220f42f991af23da16043d08739016a13149188066816b2e6c6099261177500f62ee83270a9a019c25c8fd10079023e02a84bf002602bc05a801d0cfa12fc054802d08ce023c69c40b580aa037c2ee854d016a019a057c29900aa04740df80df0026053c3558d15005a119c057867d011d053e02a811d001e037c009814f1a5e01dc0df81a7832600b423385dd0e7a02bc2c0867d2019053e02a84bf023a06fc06f8013005a119c1938889097601840a780e7279a1cf42ea81c109e213fc28581a71ff50706444832a829f015408e80df002612ec44481bf005a119c19385dd0e7a053c27884ff0a16) (ReplayFast.packedGroup 6 0x2401e809f097e11da00ec01d001212fc01382c1002e38da013c009004e00ec0048f0d004f007400484bf002e381a00ec009004e00ac25f93c5003a35e40068009097e1064003402b801a12fc004802b0582005c70e402b801a002425f802b017e005c700401d813e009c048800f058212fc004801701c609d400782c1097e0074004402b804e024400782c1097e002400b80e304ea0102007c02f00124d540078e75005601da020c00f001a3a9a013c0410522009a017c009097e005c7044027804e0a54020402780ae00bc02981bd00820024030805b004e12fc00480171c62384c3918359030a4172030c4bf0012014c00e4057805e014c25f8009002e38d2029c041148e0022020c041097e002400b8d24808300241398f2300dd00f6015800900774d5403b4033847a1eaa017c02f097e002400b915f00ed00be0048a470012457c037402b9e1a0022013c4a500110096004800d097e001c06a8009001a12fc0448006803b005c03b400d801212fc006807700273c3400b400d801244f40068025097e004c006801d0012016c25f8f11002d007625f8025004e0074071402787fa0022012c00900b609cc8998008803b0074004906b1dee016c01786351fee14cc22e4013803a0024862926b00b618e431a826280230af4772400da2be0026004800d00223382006c011019200340088b6d197204ac67b85b5047633ca006c011001a004c254869f0b89004e012800d8012004c015800d002219fc033883f18563ebc04b80270022003400480130cfe019c41f8c2b0122023c0078ce716e2025c019828f19aa0bac0618e1119e5009e0b884750a8a199c2b2814519e500960048013001a00ac912883f1856025c55c80270cfe1e9c007801119ce3304030820b051e00940618cd48067004465c402b80560044064402b807600cc01e8041229e00440158cf3002216d467b402b802202d414a8cf3002200ac66a4033806600f60088c92806700cc0088b6d025500ce24d84b900662f8477b906b08ae422a01dc01122b2015c64940158e3a2faa008c053002201bc029803d2742014c01e8fa1001a0024009867f00220054029803b1ab212fc16080e11a0634ac6aa804b04a64aac6928845107a21047ea87a10f220b4490a821b07ee068c09685e303fd00ee0088053001e3534029803d2742014c01e90c50976005400480130582003432c84bf00760074194863524be141428a80848077014c01e8011002a00ec562825a8077014c00880151d2e0024009800d0cfe4894422883d1faa20dc0408d2b1aaa094c01d408180a6004400a8d5880a70a448b68081002a002405380530cbe3872029c0cb001a0024009867f0096392c12987e91766310c02982ad108a20f44208fd50f421e4416892150796086a053c08122da00246d04081a2da020400483a08103431431880090026003c8b68335002a00341608659097e020400e8329031e029a065c0091d71015e77b800d0012004c1608659097e431431a801c802b004402b8015007a2e240958d2480af00540048057019607446208132819700545118057802a50e402b80818012387202bc057002a002400982c1001a1964020849b08821864040829500661d1429490810b9604ac88e8635067a150415f926f1f82077c86340818082005424d84410c1612e422b843f17c200cc8594057a2b20056008800f1a9a002400a402b801a0024009867f244a20fc42d8faf02a900460488011001e12fc1d38091158a00f2008c00d0012004c01e82c1097e032c07080110056212442f914508f211fc22b8ed5200a30ac41f879b1e4e1e543d0879d1f8619fc06c93930a1e0aac02b8edd18ee4984859820b071237b202bc67f07024aac409402ba00a30ac41f87990f221e543d0879d1faa3f0c014867f00ae020455c91f10b660aac01584971f5214242f9860b0c322ad4332866b278646da015c0d9005638d49558e3081b336cc9558db6802312fc00480130582032c070800d200a1e543d08029007a19fc008885f08fa03642558ac302863cf206ccbb5025635e2008c4b908ae40143cc87910f2a1e843ce8fd5005219fc8ab8529002203645f08d7909562b0c79e85b3034604fc82f40d982562ff45da802b84a64b4c1fb802a819700f49d09159007a00340048013200a30ac41f867f058212fc04091f10556478c56280e6810319fc5fe8e5d255608ec72d403d8012003c75380091a92002470e8009002612fc160803d01c2032c06c80090026003433f9005185620fc3ca87a11b423104622805700a60f4479e93930bae060c2a981a3055607f4958808081b340143ca87a11b4212ac79e93930b9614a492d81a305563f042d5828f084500f60048d4900123874006800900264014615883f0cfe456401e40cb8012003c75380091c3a0024009800d058212fc06580e11c963524129867f200a1e743ca87991faa1e843c892d307ee3684015c02b0956012c79e8a8b1585032e0048e4b001235240048013001a19fc16084bf200a47c461582ab107e506401ec65f00a5003601e800f001a3b3205ec0b7233900f687c8009001e3a9c006c03d001a33e2047cca319260f7c660403d96e60034047803c80cf133c2558ca2807b0024670403b859a0aac232400d801a45b40048ebb053200360048013058212fc01d809f01c2))) (q (q (ReplayFast.packedGroup 6 0xb52022c029285200bc05a8091013e0b0407080830089004606a841900de06dc008802b08c6050a01cc035000600a402a803900da02240508dc51be2051c20c8dd51e361e743cd87d51e4e030c0c8828f027e3722061c5470ac237743e68723214615d2050c003006a015401c806d011200a405080c31e361e543d08a1f0346419c23e85c08187109425880290002023471b8be31bfa49342fd92f50f3a1e543cc84f309ea0f542bb87d5152206bc0d6864d0c9621a440087e101d608e4158878b04a64b941ab80048143000c01c8091013e02841438a728143010c0be93a9200a026e077817d028e48ac18982bb0bc22d1402187950f42287c0d18f45159a044c2a5820d225e048a044c0290a8e387475d8de1028e02247258043065e188c74584f102f22cc2044c17d0bc2051c802879d0f2a3f543d08a1f03463d145b581fb090611f473683f701ce4b4a036ca71000600e402a806d1bca389c2f0817d238e120c7a2808383460f52036c0030072015401a829300da38746f08e4b028e17840be8b4501de470c3ca87a121fa0a5c8e38a1f0eae3a2c24181a302f20482036c09f00da372486f86eb1ba901b6231800100da2ffc6618179052e391a036c09f21be436c3758a1f1c12068c2f0817d1e8a120c8e34039806a000c04f8eb9007239740368ee114e23b2c86f86eb1d0901b604d80a11d36020c8ff87990f221e747e1804b18f60004014812d1e4201b4765825314e23b842fd943f0e460222050c08323fe1e643c8804b00520284096806d04a60a2474240a181360a5c770409b81060c0ca1f4083809605c40bc8e351d36051c7d28e8521de470c129879d0f321f5479c8297205a45a4770403980aa37bc077803902f238d474d814705b900e601c82931dc100e600180351d7247fc3cc8f390f2a1e843ce8fc3008601546f780ef18f200a404f8083224210f423184f11d962fe4259820906fe00e4334846f0c923bf415583848107000c01a8eb923fe1e643c880551bde012c2f9932523fe1e6c793804301de31e463e809f08c610dc76584b3041200e42ba854501fe38d201cc7231d360cbc349803880ab00d400180010052012c09b8175276a152463d8c791d721e643cd8f391e4e012476584b300aa13c4041811f0aea16cc2f9871d15623b842fd8e5d0d262eac10b826b04c20dfa02ac0030052012c09b90a11c69012601493b50f321e443ca87a1095e3c842738c64806b000c014804b006a012409b842e8093409480d803a806b00d4812802e806b4094a0280b4800732e40018cf9006a015401e93e919e640946708031092605e404c87950f4229c46739167034617048334035807a4094670803119ee000c67c8cab285233cc6f58cd501860d9a001ccf7096200d465581ab03aa335465c8003069a33ca01ac03d27d233cc8128ce1006212c465c81470bc205f478d879d0f2a20443d0803519ce459c07c81a30556053c0b681fb01360dd41fb8cd502f20e9201ac03d204a33840188f1b0f2a1e843ce87d50bc2051c5a293e919e603bc5b88b6d0092028478a81a30556026c1e2854319aa0dc42788179006a3302024c03d0966409467085e1028e2d140be803116e22db4005804908b214b41b88cc125ea17ec10f84f1021d058634b81ba82bf123c0dd415982b23b420aec68f09fa120c94d415b8c9619348dc4159a5d62eaa090c12114f105562788ed10d2642bc0f281ef025a0ae4164415188c610aa00ac491096a4d142a6914d05c619f400a409b8706166404d414f8e3a1c8c66a8693158d053600b803c829303249df8052817f144405cc1470b96150a047c06d01720b42008c06901224f4402281a3037206d480283d50f3a1e5404780bf1f861e841b881b71e7a00442378b8e828b2f540854143809e12bc0188425011a3c6c919877f01f21e5436a85f5055a20b40ac82e124ca161c2728f97076621ec7f087fb0e0a21a20a0d3df002d04fe97a88a104a640b209ec5df1da203740a585408113393433484f509e6022209cc17109e242c209ac1930a1a35ba039c4f10be601ca099c3030ae904be2978265258903b63d187cf10460c22044c64d0c961ffc4488088807322145a680390a6e03b2095c5f3049a028a08ec463095e00b479e8fa323461e942f9824d106204743204125813e1baa090cbd502d1047631385e4823701a408b4119849a4d9208bc09f14e5034624a85e101a24af2089c55b0602059a086c723185d04260ce8e908073061c01c40b9822a02e2083c4b10319040e2aa83a881ff05f413840ed88fa1362073c67d09b1038e0d182f51b85037e30a8a94800f001c0d040d9800e31aa06ac0071db1032e0038e948193001c6a840bf800e317a05ac0071c59029e0038c68812f001c636408f800e3182044c0070d09021600385ba8103001c7604077800e11a2037c0071cf5019e0038d4e80c3001c7564057800e3aa2029c0071d5d01060038ed6807b001c676403b800e3b4a017c0071bd100ae0038ec2804f001c6a54025800e3af200ec007189100460038e50801f001c72a400d800e3502004cdaf000f002425f8011004a003400484bf001e35e41608006802302fc00b8025003a19645b9833b00ee29f425d90c524d618b4293852d1e462e0c31c8011003a19645b983f307ca097a012c02505320072012c02500ee) (ReplayFast.packedGroup 6 0xc0178d488097000c649804b0006490402484630c7a04ac322404b8d26002a024c0031a9900fe3c6802d245d000600080dd2525008e0978022806f3b445d580dd0c7a01f4133807b0422048a01ac0031a4a002c00180351a920004018862102822e345c484930d1e29c406f86150c0e1404859863d175609943178276806b000c0008d59096200c469c81411926002c2f0802d006e00fc38e803514e2353423182931a56094c13f8f18807f000c00585e1007e34ac34586170792471a01fc003006234e40a08c930096002c2f082530d162ac48e38d4d0792118c2f980a2806f000c42e8791052634ac78c8ab11a9900d600180011ab2151c25880311a720504649800b0bc215cc2b784f1028e00d46958ab10a76353428d8f1908c60e2a01ac14700863a643118d3d02ee3442018c00300163e94692402fa04a002e00f80b5006a002c017800301920a5406587230cb200c414581b7006e50140294037801e500c057400b806a000c0648037006201040d584b100060324007800b01aa02d414580030192063c0a3806f029a3c7c79e825301d900e614c80c8806f45b402940358522005a018c0010169007e00580d48033118c21d400b8532005a000c0030002002c064401780060322005c00100160046145806e801750e400082c10282002c01e802b08c60a440078f1f05320352000cecf0006000488f8d5a800300447d280031a720004a1c8d4c8003000c5c58001001600b421284af08c63d1c6888017105e20cc41181f50f261ea421d84390c9a192c790922f1e7a17e4279811504a2095c04e40178016051c83a91d48023000c9ef8c92801702fc0018053206e3522002c5c7096a50e422b800501ba136a002c5c7096a14a4517934d01e9000e00080050006002c25a8589011a00445b78cb9204a04d47a385c719c233cc6558425006201442a48017199e4ed43ca879b0f4220b4793911f287233e4673814f095e013c78591670aea1fec15681a509e613d4326864b02b604a200bc691083233e2008c0110016007c008800b000a000c88f8fa50052012c000808d204a04d47a38ebb1cda310c75a8de1200a50e40ba85490f3a1e543cc879b1d4e00fc7ea88110f421e447938427095e3bf43fd82ab055a192400b808f04a60b0c725828f1ff2043474540179f4a39b432e80388023004400b80050006002c2e38529028e150200bc011000a000c00585c70122027c00b80dd251d005e5f0915700ca12d422b85290b8e1a5c892847d145e169c1f980e88023002c00881251f4a389a008c00b000a000c88f80110016001400185c70032389c7638ecd002e3d1c80284f11bca1e6c2a481751e4e15d438e87231d26105c9464019806a382400c8e36806b000400280030b123d1c01a80191dbe024c6418048806b00047408c1d0092375200cc4630276050a00bc00b27c2389a008c00b000a000c0a881351c4d002e002803d01b200040058053002e00ac257846321b2004200bc005000634a404b80a70a5212e488e90810c5a172429c85410a2644dc3618755119d002e00280030a2202e405a4005800a4d540798005828202d40a5803700160014249911f0d1600d400b850d00aa3f5c0418144802f005c002800b006a1a2c88f80190ca6124c0a0803100b213c492687990f363ce4793843d0be619ec14b871d1d8e38347118179265501660a590ae806b1a2c88f86530926052c01b805b006a4cfc5e3933b1562227433d8711019e14c40ab810a8033001414b80050d16447c2238493029600dc00581410122027c041801900b22f5409e405999fe016200cc017000a002c24984470d16020c88f8653029600dc0a08f9f01de0164085801902e213c42f991ff0cf61e6c38e8f271c6a4cac718408382f64bfc957831e80b304140bd91068033041409c810a80170a4c002c069000a4f7c0a64005802e001471b8dfd249a1e6c79387950f4202d45f08be5029606247ae8e270032006c785916705760aac0d1828f00b238d469485c70016067c44786930889016670980b501c638c43df80158a8e1c8c099400b82963d7400c82bb0b8e12d46948559173216b47b086930861001600b80050bf638da002c059002e00040a580371c6e2f8c05a91c313fa1f443ce879509e2002c1028fc30faa1e844168005060e1b6408580ef1b8a041c71a915f0b8e0054713853b1c6212bc28d93cf09e6056c2294059849a052c00b809113fa13c404384f7226601640a580871e4649d426b8d64802f020c00b80b481074f7c00f406d8a1a057202ac5d300a900d67918637257d007e8128e1c802300a4025878f0f464f5a001c0350006004400f803b1d6a31dc76e8e31028e1784036808302fa0f540d1906716d6120c74090050f3a026c3ea8e5b027e471c76f4083896237b43e681ab244501b603680891bd901b67188383010605b200fc035013e01b402980b50122007c90880e1083203543a18293022101b628685d31fb6000c01a806d1c6a12c42e993e90a1a02840d180e30aee2fdc0a3819324220aac10581fb0d320ebc14240a180962caa044c1ab07a901b69f48eb91bc249843d18c2b00da3a2c0b98fca80db174c05583c7221e387202ac7430155011606d801e807305542ba4011806a000c01480390082014ca1480b5005e051c0be8011008a01bc34685e3083e)) (q (ReplayFast.packedGroup 6 0x11c37e8a6b14ce0214439881d23ae100c1c682c7045a29b2023c3db116222cc437881d010a29948eb8403071a0b1c1168a6880670f6c02387c70f961f2445587db10e6206c042803300a24c4c11a8a6b16722cfc16183b0806722aca1d90bb04ee0d4437e8b2f16720bdc019840316820b1c31c8b4280671bbc01940519646088452d404787b602e2017c02f2516009c2958025038617448bc84bd00a602a4023859f0042021a023c6530d12009c29581c30ba245e425e919f05c63cac19b8679077500be08181c30ba245e425e8543008e02b42ab802f2169011e0a98103038617448bc84bd08fa28548cf87511e5a2b848278241048e190a013d073038617442d58755097a45e410140258ba212f406292db004a136c8d64025818a17440e19179148212f40d84007838617448bc84bd000e0314001929509b6467c06281c314823cb2003c00700a10086206841d1e55001e02b8509008e001c294861d00420c14360832901fa18f2010c1c30ba2217c50a8751097a11f48cf847f0c3a404402b80070c4214cc945852b0a52444c01e80470a3645e41b487e518b64dfc313862f0cfa1d841a78b63019600840268075105e30ac80280c88043009c0128021010101d6229807500dd015e8a28051a516015a006c02d08c6114404a8439087608dca074007838617448bc84bd0b5216ac23e85570aaa1d549458007001a1844028919d018a015e02982930151014602f8126801b0ca426f80a6800f070c2e8918b251601448ce80c5222602f425e85a90a8a11f4906800d019213c401e800700f20a4c42f93d100ad01e601480cb01321e6c79385750e460a4c9e8885f00c101462e881c3097a16a423e85ab00363f04906917900a20c3c1424051814a0a4c02884df06521d8494a80fb03f90146054885f00a5008e25b80bb2425000e194800303760ca4001815f266201e4011833f06660144914804a80f30b0406383410139014600183292662125423e86c1067e18cc44a8529016628ba011c0030b8e0ca425a833f2662457c26c8d6500f601e47f240038bbe008c0b78c1b0682000c04e402380460b0419e85df0d7a1d5c194833300a201fc0454023858211ac2ef833d0d7a1d5c19486b500a2022c20b874500464fb2022d3df058202440028044806f428c99540238d1e0a4c9ef84b3028e4284281907300464a02005c68f053201b4044807d0ac2002c14b803701aa17cc39090b081130a6403480dd116d021e3448f9a8107409402a401f88c601340514001892211f400082e523f60352000c17502f211f406b8001011a47ec043400181b605e40b880df09a611f4802879d0faa02247308001003e033c0a380ef027e150c87e80830a06144c36180ff0c1a18bc32a4089a00a1e743ea817502e24e340478147027e0a3c04440df891e015200ec889003903662888052800300040fb40d580022f02069c0011761033e0008ba0819b000465040c38002328a05cc001036502be0008da8815700046cf40a1800235da04fc001193102760008ba2813700046d5409780023662049c0011acd023e0008d5e811b000464a408980023572043c0011935020e0008d7c80fb000464b406d8002340a033c0011b6d01960008d9480c700046bc405b800236ca02cc0011b2d01560008da0809f00046c44045800236d2020c0011b1500fe0008db8807700046c14035800235a2018c0011afd007e0008b9e801300040044017851a0352008c28b019100362e481c3028e487a005c001227a35b2001c0c709c10006001800100160044006803f1db90046001806280170154001c00b002e11cc00680031ab2002e80f800d001601040848cf68017004400f800d22a23ae40188ecb22de002a018c00d27ce0102008c031001a000c0088d391ab20324248816080630034000800300763a046aa80351db900360188045001a40dc02c40318a1a01140ce806d001b011400682c1006201a4000809f00763cdc28680e5173a0d1c109805a808b000c06480550cbe0034160811b00610036000800300220194022806720360032022c01100ca013c2c480010006027c8128d43008a3462032c04f002200c42c480010006027c0648d55008a038c34b91c1023a3532027c011000634e2008c011009e0192036c5d320b61302032c28b00023a02018c0030062324c2528054806300c401e8001094a00ea018c04f006200046794063800200ea02dc291001d01463498774803f007c14c805080b30004718401f80023b7c00f805100b6120c02c405b80a2130400f4059833a1a72028c00300a2356a02ac00100063552028c01f000600040368d54809f0674349936280971a4c322403f892a503201ac0d30b9900be2ab871505c5002e1488e5c800300040179037001500be0008225000200bc1458e08805f00bc70e80351972002c0008495007e38dc8b793eb1c4d00fe14c8000806b00040058031819a3b42000c00b00024f7c01a40018062000201ac0031a490006005803f009212cc001809f1712012c000803480970ce41a2806306dd0126032863108b500d601a80030096002c01f84b308ae00bc024404b822e002a024cb890bc21a4c44f8fe7218e113485f847f1f360fb47fc943b217900fe0018c93009e012c313800b005a012425784630bca20bc416803f104609349b28018809f) (q (ReplayFast.packedGroup 6 0xe54926824d0f322eac79c8016801f00040078e36801b0004001804900321024208800c804b0004016882f1066208c3c9843b023201c2001c003000100763ba8777089a1c3400e4021801e000200cc0350a4e177c001869300324dda00ed1bd004d001e00380008037002c71840198c5a00c2002c5c7000a349492687990f22006400d8463005e0014713401b89aa48cc039842880331a4c01d40078036001a006c00d06fd005e2f9801880273b440004011a04a0002007c0171da10026004800080170004248800b113d002600593ec80030004007802a800302d400480350a5a149c018862d0c62003c000868900210026850800901b1004600880310c62001400982ff06661af401b910f0bc60f0c021808b00421ee432340119fce076c863400f816a00440048293004a2b14029801d0026001c86f800e803b2b1400e80390012018200ec659001200f2000c01d0001008e0118000807b0524000403ba846000201bd0c9000100d693580008013000400480a8806722240004031a18a0002017d1590001009e7728000804b00240374021801209da00dc0c10001005e0628000802b02ec000400d89760002005c4b7000100260048017001a002c20c8011958a014a005c0b50d2e002a006c0110d2e00049b88011018e3d2a005c001018e12dc99884dd08fe000406384b700160adc78980b1003601745c882848017002405a816b0001002634b8001018e4a42000c001001a002400a93df269e177c010911f14e2002a010c00927be0282006c0010012003403685df24ea13c401092f50012177c93a84f1269e4f7c006806d13fa17cc0ac80348043020c00440158002129402d4001800201b4006c009206e018a000c009010600240008065000e003401f86eb14e2026a006c065001a015420c8062801b4094004400181220b04000802500cd00061608091001229cc0038021007e40143cd8f27002a025c004800d082e124402d8ed10d260004863871d006d008604882c10012124c0068a72802b0b040488009204a0154926879b1e4e009c033802f007e008406e800d028e124402d8179002900be0048493001a018a013c0910582009600280dd00433b44004400d8bc2001c80287991e7200a40a3902500aa1a4c857912509e241f404d4007818600f465c80c51da10016002911f004d00160068007005e0c9c01393df0042010406880048043001c0138021206e01b2010c00d005e001c01393df013e02fc0278463001a00bc0038021004e02fc0278f47011e05d49f185d8801b3d1c0068007012500360128047000e009c81b806d001a40143cd8f270f323ce40148069004205d42a4802f000600149f084f1287e41f42ba80310e460a3c02c4025800e00cc061400d800e009c81b806d017e1624055800d004a034c2318044801b001c05f80ab0042009c81b806d02ea0144278802523fe1e543cc882d0f223ce401d8213028e01a400380bf0156034c0108027206e01b401785cf000a02bc29d804d0a36003201dc069000e02fc05580d3004e40dc036802f0076437c00280ae80a302ac81b85d900d9011602280ae808f02fc003805480674f7c013402f9f4a009e00380088043001c0048473004100969ef80cc8043016c003c0210006001a010c0a7000f009c0128007038617448bc9113097a1624295928b005e14cc94a80b7004200cc02386fd115e22c4459883510de20740428afd14a6014434480a900ee01ac578943b00ea2b2457c82a9071a0edc02b4051804e00bc29981c3004217442c484bd222645e400380250a564a2c01980470dfa22c4437808514a62bf4459881d115e20d402880a900ee01ac578943b00be01d620e8a8315c1017e2e881c315922be47cd87770ea20fac1c683b900af0ffc1e78af480a300842c484bd0386444c2e89179000e0094013852b251600bc2998033008e1bf4458886f010a294c57e8103007a01ac578943b1e560cdc20e83bb1f361b7c33c859f05e1011e2c484bd0386444c2e89179000e009c295928b005e14cc0108033252a02dc0818aff010a21cc40e80511fce2b2457d80471f361ddc3a8859f0dbe15ec02b87452212065202bc38d07720ffc1e78af6808f1a2415480f1076e2c040f98af680670d44019808510da22ac0238a5700a20d841ae8fe704ee2c62023c36322b647dc37c836506be29543638a4d149e294418e8a588067294c1b28afe8043070c2e89179097a009c01785330a561624010835106420c9405c87cb10e60214019840d1e5500ce0198b3906ca2992019c35d06be29aa010c033038617448bc84bd004e14a40178533252a02dc295928b000e162402386fd116222cc3c1886f103a02140108b0714ba29948eb838d055209ec6ba868914c605ec1c78a60808f070c2e89179097a009c01785330a561624023805700422ce202bca6b022a0f4c05c87c70f6604c2023c1c30ba245e425e80270a5601447f3804680a30cdc1a18f2a808f009c01785330b12021443587c510da1ecc02380b907a604c45334047804e00bc29985d1159216240428873103a00cc0e19179097a4a5405b928b0206001c08a8a6714be475c05280470d12021c3bb836d01ee04048254047871a0aa2019c1c30ba245e425e8027005e14cc94a80b70a564a2c00391130b120aac1ed886700be3f9c0198325022a) (ReplayFast.packedGroup 3 0x4c003800100420042000c0030052008c0028d4d000a00a40118001001212b46ac40058042000c00b8e26800300a401180010025000e0178033000a005401a800f00520034009801900423494802879b1e4e38d4709800b0a8e1c8c2ba84f1003a00b40018b1f07ca009a00ac0210035003e00a802b00610026231804d004a179431380370c7a09342f9801e800b00240074001800a0002011c023000100de0258000806b01240004003800644da018d411000100b685780008017002c3df402b892a0002008c0111c3900a63498000802b005400040198bbe000200bc0010052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32188 : (runProg 6 (evenMask 217) (s32188,get4 s32188 0) p32188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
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
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h55 h74 h85 h86 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z829,(R Z4754 u8 8),Z829,Z829⟩,⟨(R (R Z1630 u16 16) u64 64),Z6449,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2563 u52 52),(R Z7424 u16 16),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z189 u100 100),Z3792,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u86 (R u85 Z1075 85) 86),(R Z5070 u124 124),(R u86 (R u85 Z1075 85) 86),(R u86 (R u85 Z1075 85) 86)⟩,⟨(R u101 Z1894 101),(R (R Z6702 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R Z7676 u55 55) u119 119),(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R (R Z2880 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u74 Z503 74),(R Z4048 u8 8),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5310 u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z6898,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z700,Z4452,Z700,Z700⟩,⟨Z1476,Z6070,Z1476,Z1476⟩,⟨Z2378,Z7087,Z2378,Z2378⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z909 u22 22),(R Z4795 u8 8),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1653,Z6493,Z1653,Z1653⟩,⟨Z2586,(R Z7455 u16 16),Z2586,Z2586⟩⟩,⟨⟨(R Z322 u8 8),Z3841,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u86 Z1138 86),Z5107,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z1941 101),Z6745,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2918 57),Z7735,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4164,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),Z5388,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2193 u44 44),(R Z6941 u16 16),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3175⟩,⟨⟨Z721,Z4520,Z721,Z721⟩,⟨Z1519,Z6128,Z1519,Z1519⟩,⟨Z2424,(R (R Z7135 u55 55) u119 119),Z2424,Z2424⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),(R Z4887 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1761 u100 100),(R (R Z6562 u55 55) u119 119),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7507,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z386,Z3877,Z386,Z386⟩,⟨Z1201,(R Z5155 u100 100),Z1201,Z1201⟩,⟨Z2016,(R (R Z6804 u55 55) u119 119),Z2016,Z2016⟩,⟨(R u121 Z2943 121),Z7773,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4248,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1385 91),(R Z5844 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z6993,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,(R u128 Z3200 128)⟩,⟨⟨Z758,(R Z4584 u100 100),Z758,Z758⟩,⟨(R u86 Z1541 86),Z6269,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2463,(R Z7298 u16 16),Z2463,Z2463⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1019 116),Z4984,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1819,Z6612,Z1819,Z1819⟩,⟨Z2764,(R (R Z7641 u55 55) u119 119),Z2764,Z2764⟩⟩,⟨⟨Z402,(R Z4000 u8 8),Z402,Z402⟩,⟨Z1237,Z5181,Z1237,Z1237⟩,⟨(R Z2062 u100 100),(R (R Z6846 u55 55) u119 119),(R Z2062 u100 100),(R Z2062 u100 100)⟩,⟨(R u121 Z2979 121),(R (R Z7846 u55 55) u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z642,Z4372,Z642,Z642⟩,⟨(R u27 Z1402 27),Z6000,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,Z7057,Z2329,Z2329⟩,(R u128 Z3299 128)⟩,⟨⟨Z811,Z4668,Z811,Z811⟩,⟨(R u91 Z1580 91),(R (R (R Z6342 u16 16) u55 55) u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2479 108),(R (R Z7360 u55 55) u119 119),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z859 65),(R Z4761 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u128 Z1636 128),Z6464,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2568 116),(R (R (R Z7432 u16 16) u55 55) u119 119),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z193 u100 100),Z3814,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z5075,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u101 Z1899 101),Z6720,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7688,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R u74 Z508 74),Z4096,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1329,(R Z5349 u124 124),Z1329,Z1329⟩,⟨(R u108 Z2154 108),Z6922,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z704 74),Z4468,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1493 85),(R (R Z6094 u55 55) u119 119),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2382,Z7108,Z2382,Z2382⟩,Z3343⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z922 86),(R Z4834 u8 8),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6509,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2616 u52 52) u55 55),(R Z7462 u16 16),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨Z343,Z3859,Z343,Z343⟩,⟨(R u86 Z1147 86),(R Z5112 u124 124),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u37 Z1960 37),Z6776,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2926 57),Z7742,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4184,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1368 27),(R Z5416 u124 124),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2201 108),Z6950,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z738,Z4536,Z738,Z738⟩,⟨(R Z1526 u22 22),Z6138,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2430,Z7142,Z2430,Z2430⟩,Z3390⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R u91 Z982 91),(R (R Z4898 u8 8) u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1773,Z6572,Z1773,Z1773⟩,⟨Z2700,Z7522,Z2700,Z2700⟩⟩,⟨⟨Z390,Z3882,Z390,Z390⟩,⟨Z1219,Z5161,Z1219,Z1219⟩,⟨(R Z2032 u38 38),Z6821,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2948 57),Z7788,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4269,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1390 91),Z5957,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),(R (R Z6999 u55 55) u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨Z768,(R Z4612 u124 124),Z768,Z768⟩,⟨(R u86 Z1546 86),(R (R Z6286 u55 55) u119 119),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R (R Z7318 u55 55) u119 119),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u116 Z1028 116),Z5038,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6622 u55 55) u119 119),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7647,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z406,(R (R Z4012 u8 8) u100 100),Z406,Z406⟩,⟨(R u86 Z1241 86),Z5189,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u121 Z2093 121),Z6857,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z666 u69 69),Z4388,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1422 91),Z6020,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R Z7068 u16 16),Z2342,Z2342⟩,(R u128 Z3306 128)⟩,⟨⟨Z817,Z4692,Z817,Z817⟩,⟨(R u91 Z1590 91),Z6357,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R (R Z7375 u55 55) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4767 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u128 Z1645 128),Z6475,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2577,(R Z7439 u16 16),Z2577,Z2577⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨(R u86 (R u85 Z1127 85) 86),Z5081,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u101 Z1933 101),Z6725,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2901,Z7702,Z2901,Z2901⟩⟩,⟨⟨Z512,(R Z4112 u124 124),Z512,Z512⟩,⟨(R u74 Z1345 74),Z5356,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6930 u55 55) u119 119),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z709 74),Z4484,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1503,(R Z6109 u16 16),Z1503,Z1503⟩,⟨Z2389,Z7113,Z2389,Z2389⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,(R (R Z4861 u8 8) u100 100),Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6526 u55 55) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2630 116),(R (R (R Z7477 u16 16) u55 55) u119 119),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3863,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5132,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u37 Z1973 37),(R Z6783 u16 16),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),Z7754,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4208,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u27 Z1377 27),Z5648,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2250 108),Z6974,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 Z3187 128)⟩,⟨⟨(R Z747 u16 16),Z4552,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u86 Z1531 86),Z6158,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2434,Z7160,Z2434,Z2434⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z995,Z4926,Z995,Z995⟩,⟨Z1789,Z6590,Z1789,Z1789⟩,⟨(R u101 Z2734 101),Z7541,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z394,Z3886,Z394,Z394⟩,⟨(R (R Z1227 u8 8) u22 22),Z5165,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6829,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2952 57),Z7805,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4280,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1394,Z5974,Z1394,Z1394⟩,⟨(R u101 Z2310 101),(R (R Z7014 u55 55) u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3240 128)⟩,⟨⟨Z774,Z4628,Z774,Z774⟩,⟨(R u27 Z1558 27),(R Z6305 u16 16),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u128 Z2471 128),Z7337,(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3763,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1033 116),Z5059,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1881 37),Z6656,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u86 Z2792 86),Z7654,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4028 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1247,Z5201,Z1247,Z1247⟩,⟨Z2117,Z6871,Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z671,(R Z4412 u124 124),Z671,Z671⟩,⟨(R u91 Z1428 91),(R (R Z6024 u55 55) u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),(R Z7074 u16 16),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z821,(R Z4712 u124 124),Z821,Z821⟩,⟨(R u91 Z1597 91),Z6372,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,(R (R Z7395 u55 55) u119 119),Z2537,Z2537⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z904 u22 22),(R Z4780 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1649,(R (R Z6485 u55 55) u119 119),Z1649,Z1649⟩,⟨(R u116 Z2581 116),(R Z7448 u16 16),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3835,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z5087,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u101 Z1937 101),Z6736,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u128 Z2905 128),(R (R Z7721 u55 55) u119 119),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u27 Z524 27),Z4148,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u74 Z1352 74),(R Z5370 u124 124),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2163 74),(R Z6936 u16 16),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3144 121)⟩,⟨⟨Z713,(R Z4504 u124 124),Z713,Z713⟩,⟨Z1510,Z6121,Z1510,Z1510⟩,⟨Z2404,(R (R Z7126 u55 55) u119 119),Z2404,Z2404⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z947 27),(R Z4876 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1734 u38 38),Z6538,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2680 116),Z7502,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z382,Z3873,Z382,Z382⟩,⟨Z1182,Z5137,Z1182,Z1182⟩,⟨(R u101 Z1995 101),(R (R (R Z6791 u16 16) u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2939 121),(R (R Z7761 u55 55) u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4228,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1381 91),(R Z5735 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R Z6980 u55 55) u119 119),(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,(R u128 Z3196 128)⟩,⟨⟨Z753,(R Z4568 u100 100),Z753,Z753⟩,⟨Z1536,Z6245,Z1536,Z1536⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7170 u55 55) u119 119),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1011 u52 52),Z4935,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1813 u100 100),(R (R Z6596 u55 55) u119 119),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,Z7554,Z2753,Z2753⟩⟩,⟨⟨Z398,(R Z3980 u8 8),Z398,Z398⟩,⟨Z1232,(R Z5175 u124 124),Z1232,Z1232⟩,⟨(R Z2058 u100 100),Z6840,(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u57 Z2956 57),(R (R Z7815 u55 55) u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,(R Z4303 u124 124),Z621,Z621⟩,⟨(R u27 Z1398 27),Z5994,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),(R (R Z7029 u55 55) u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3292 128)⟩,⟨⟨Z805,Z4648,Z805,Z805⟩,⟨(R u27 Z1566 27),(R Z6332 u16 16),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u128 Z2475 128),Z7344,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3509⟩⟩,⟨⟨⟨Z173,Z3784,Z173,Z173⟩,⟨(R u86 (R u85 Z1069 85) 86),Z5065,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R u101 Z1889 101),(R (R Z6682 u55 55) u119 119),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u86 Z2799 86),Z7664,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4036 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5261,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6881 u55 55) u119 119),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z691,(R Z4432 u100 100),Z691,Z691⟩,⟨Z1457,Z6062,Z1457,Z1457⟩,⟨Z2371,(R (R (R Z7080 u16 16) u55 55) u119 119),Z2371,Z2371⟩,Z3317⟩,⟨⟨Z825,(R Z4744 u8 8),Z825,Z825⟩,⟨Z1608,Z6390,Z1608,Z1608⟩,⟨Z2558,(R Z7405 u16 16),Z2558,Z2558⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z830,(R Z4756 u8 8),Z830,Z830⟩,⟨(R (R Z1631 u16 16) u64 64),Z6457,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2564 u52 52),(R Z7425 u16 16),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R Z190 u100 100),Z3810,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 (R u85 Z1077 85) 86),Z5071,(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨(R u101 Z1895 101),(R (R Z6703 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),Z7679,(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u74 Z504 74),Z4072,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5340,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6899 u55 55) u119 119),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z701,Z4456,Z701,Z701⟩,⟨(R u85 Z1481 85),Z6072,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2379,Z7092,Z2379,Z2379⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,(R Z4797 u8 8),Z911,Z911⟩,⟨Z1659,Z6494,Z1659,Z1659⟩,⟨Z2587,(R Z7456 u16 16),Z2587,Z2587⟩⟩,⟨⟨(R Z323 u8 8),Z3843,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u86 Z1139 86),Z5108,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1957,(R (R Z6746 u55 55) u119 119),Z1957,Z1957⟩,⟨(R u57 Z2923 57),Z7736,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4168,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1364 27),(R Z5400 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2195 u44 44),(R Z6943 u16 16),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3178⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨(R Z1521 u22 22),Z6130,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2425,Z7137,Z2425,Z2425⟩,Z3384⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3692,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z971 91),(R Z4888 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1762 u100 100),(R (R Z6563 u55 55) u119 119),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R Z7510 u55 55) u119 119),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,⟨Z1206,(R Z5156 u100 100),Z1206,Z1206⟩,⟨Z2017,Z6818,Z2017,Z2017⟩,⟨(R u121 Z2945 121),(R (R Z7774 u55 55) u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4260,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1387 91),(R Z5847 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6995,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,Z3204⟩,⟨⟨Z759,(R Z4588 u100 100),Z759,Z759⟩,⟨Z1542,Z6270,Z1542,Z1542⟩,⟨(R u128 Z2464 128),(R Z7301 u16 16),(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1021,Z4995,Z1021,Z1021⟩,⟨Z1822,Z6618,Z1822,Z1822⟩,⟨(R Z2774 u38 38),Z7643,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z403,(R Z4004 u8 8),Z403,Z403⟩,⟨(R u86 Z1238 86),Z5182,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2063 u100 100),Z6850,(R Z2063 u100 100),(R Z2063 u100 100)⟩,(R u121 Z2980 121)⟩,⟨⟨Z643,Z4376,Z643,Z643⟩,⟨(R u27 Z1403 27),Z6005,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2330,Z7058,Z2330,Z2330⟩,(R u128 Z3300 128)⟩,⟨⟨Z812,Z4672,Z812,Z812⟩,⟨(R u91 Z1584 91),(R (R (R Z6343 u16 16) u55 55) u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7362,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3596,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4764 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u128 Z1641 128),Z6469,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2570 116),(R Z7434 u16 16),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3816,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u86 (R u85 Z1124 85) 86),Z5076,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R u101 Z1901 101),Z6721,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2897 116),(R (R Z7695 u55 55) u119 119),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u74 Z509 74),Z4100,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1330 u10 10),Z5350,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2155 108),Z6923,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z706,Z4472,Z706,Z706⟩,⟨Z1496,(R (R Z6095 u55 55) u119 119),Z1496,Z1496⟩,⟨Z2383,Z7109,Z2383,Z2383⟩,Z3347⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,(R Z4843 u8 8),Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6510,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2618 u52 52),(R Z7465 u16 16),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z347 u69 69),Z3860,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1148,Z5114,Z1148,Z1148⟩,⟨(R u37 Z1962 37),(R (R Z6777 u55 55) u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),Z7743,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,Z4192,Z560,Z560⟩,⟨(R u27 Z1369 27),Z5417,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2203 108),(R (R Z6957 u55 55) u119 119),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3182 u64 64)⟩,⟨⟨Z739,Z4540,Z739,Z739⟩,⟨(R u86 Z1528 86),Z6145,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2431,(R (R Z7143 u55 55) u119 119),Z2431,Z2431⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,(R Z4899 u8 8),Z985,Z985⟩,⟨Z1786,Z6578,Z1786,Z1786⟩,⟨(R u37 Z2706 37),(R (R Z7529 u55 55) u119 119),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z391,Z3883,Z391,Z391⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5162 u124 124),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6823,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2949 57),(R (R Z7789 u55 55) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4271,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1391 91),Z5965,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),Z7001,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z771,Z4616,Z771,Z771⟩,⟨Z1549,(R (R Z6288 u55 55) u119 119),Z1549,Z1549⟩,⟨(R u108 Z2468 108),Z7333,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3467⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨(R u116 Z1030 116),(R Z5039 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1878 37),(R (R Z6623 u55 55) u119 119),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7649,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4016 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u86 Z1243 86),(R Z5190 u124 124),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u121 Z2096 121),Z6860,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z668 u69 69),Z4392,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1423 91),(R (R Z6021 u55 55) u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,(R Z7071 u16 16),Z2345,Z2345⟩,(R u128 Z3310 128)⟩,⟨⟨Z818,Z4696,Z818,Z818⟩,⟨(R u91 Z1591 91),Z6366,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),Z7385,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R Z4776 u8 8),Z883,Z883⟩,⟨Z1646,Z6476,Z1646,Z1646⟩,⟨(R u116 Z2578 116),(R (R (R Z7442 u16 16) u55 55) u119 119),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3829,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z5084,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u101 Z1934 101),(R (R Z6729 u55 55) u119 119),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7703 u55 55) u119 119),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u27 Z515 27),Z4136,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u74 Z1347 74),(R Z5360 u124 124),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6932 u16 16),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z710 74),Z4488,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1504,(R Z6112 u16 16),Z1504,Z1504⟩,⟨Z2392,Z7115,Z2392,Z2392⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z4864 u8 8) u100 100),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6528 u55 55) u119 119),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2646 u119 119),(R Z7480 u16 16),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3864,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1173 u55 55),Z5134,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1985 101),(R Z6785 u16 16),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2933 121),Z7756,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4216 u100 100),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),Z5703,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),Z6976,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z749 u16 16),(R Z4556 u100 100),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1532,(R (R Z6161 u55 55) u119 119),Z1532,Z1532⟩,⟨Z2435,(R (R Z7161 u55 55) u119 119),Z2435,Z2435⟩,Z3434⟩⟩,⟨⟨⟨Z113,Z3721,Z113,Z113⟩,⟨Z1001,Z4930,Z1001,Z1001⟩,⟨Z1791,(R (R Z6593 u55 55) u119 119),Z1791,Z1791⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7543,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z395,(R Z3934 u100 100),Z395,Z395⟩,⟨(R u86 Z1228 86),Z5171,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2052,Z6830,Z2052,Z2052⟩,⟨(R u57 Z2953 57),(R (R Z7806 u55 55) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4288,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1395 27),Z5985,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),Z7024,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3241 128)⟩,⟨⟨Z775,Z4636,Z775,Z775⟩,⟨(R u27 Z1559 27),(R Z6316 u16 16),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2472 108),Z7340,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3493⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3764,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1034 116),Z5061,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1883 37),Z6663,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u86 Z2794 86),Z7657,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4032 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1252,Z5206,Z1252,Z1252⟩,⟨Z2122,(R (R Z6872 u55 55) u119 119),Z2122,Z2122⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z679,Z4416,Z679,Z679⟩,⟨(R Z1446 u124 124),Z6030,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R Z2353 u38 38),(R Z7076 u16 16),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u128 Z3314 128)⟩,⟨⟨Z822,Z4716,Z822,Z822⟩,⟨(R u91 Z1598 91),Z6377,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,(R Z7400 u16 16),Z2541,Z2541⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z905 u22 22),(R Z4783 u8 8),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u128 Z1650 128),(R (R Z6486 u55 55) u119 119),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2582 116),(R Z7450 u16 16),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u86 Z287 86),Z3837,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1132 86),Z5103,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1938 101),Z6737,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2915 57),(R (R Z7725 u55 55) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4152 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u74 Z1353 74),Z5371,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2170,(R Z6937 u16 16),Z2170,Z2170⟩,Z3155⟩,⟨⟨(R u74 Z714 74),Z4508,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1512,Z6124,Z1512,Z1512⟩,⟨Z2406,Z7128,Z2406,Z2406⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z953 27),(R Z4882 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1735 u38 38),Z6550,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2686 116),Z7503,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z383,Z3874,Z383,Z383⟩,⟨(R u85 Z1186 85),Z5144,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1997 101),Z6795,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2940 121),(R (R Z7766 u55 55) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4232,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1382 91),Z5748,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6983,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z754,(R Z4572 u100 100),Z754,Z754⟩,⟨(R u86 Z1537 86),Z6248,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7293 u16 16),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1012 u52 52),Z4945,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1814 u100 100),Z6605,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2754,(R (R Z7555 u55 55) u119 119),Z2754,Z2754⟩⟩,⟨⟨Z399,(R Z3984 u8 8),Z399,Z399⟩,⟨Z1233,Z5176,Z1233,Z1233⟩,⟨(R Z2059 u100 100),Z6842,(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨Z2972,Z7834,Z2972,Z2972⟩⟩,⟨⟨Z631,(R Z4304 u124 124),Z631,Z631⟩,⟨(R u27 Z1399 27),Z5996,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R (R Z7034 u55 55) u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3293 128)⟩,⟨⟨Z806,Z4652,Z806,Z806⟩,⟨(R u27 Z1570 27),(R Z6337 u16 16),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2476,Z7350,Z2476,Z2476⟩,Z3510⟩⟩,⟨⟨⟨Z179,Z3786,Z179,Z179⟩,⟨(R u86 (R u85 Z1070 85) 86),Z5066,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u101 Z1890 101),(R (R Z6683 u55 55) u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,(R (R Z7665 u55 55) u119 119),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4039 u8 8) u124 124),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5265 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6889,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4436,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R Z1469 u21 21),Z6063,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2374,Z7083,Z2374,Z2374⟩,Z3319⟩,⟨⟨Z826,(R Z4747 u8 8),Z826,Z826⟩,⟨Z1617,(R (R Z6393 u55 55) u119 119),Z1617,Z1617⟩,⟨Z2560,(R Z7408 u16 16),Z2560,Z2560⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z833 1),(R (R Z4758 u8 8) u100 100),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6459,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2565 u52 52),(R Z7426 u16 16),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z191 u100 100),Z3811,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5072,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1896 101),(R (R Z6704 u55 55) u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R Z7680 u55 55) u119 119),(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4084 u100 100),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5341,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2148,(R Z6917 u16 16),Z2148,Z2148⟩,(R u57 Z3111 57)⟩,⟨⟨(R u74 Z702 74),(R Z4460 u124 124),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1487 85),Z6080,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2380,(R (R Z7093 u55 55) u119 119),Z2380,Z2380⟩,Z3339⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3635,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u86 Z914 86),(R Z4815 u8 8),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6495,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2592,(R Z7458 u16 16),Z2592,Z2592⟩⟩,⟨⟨Z332,Z3854,Z332,Z332⟩,⟨(R u86 Z1140 86),Z5109,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1958,Z6767,Z1958,Z1958⟩,⟨(R u57 Z2924 57),Z7738,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4175,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1365 27),Z5401,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2197 108),(R (R (R Z6944 u16 16) u55 55) u119 119),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3179 u64 64)⟩,⟨⟨Z735,Z4528,Z735,Z735⟩,⟨(R Z1524 u22 22),Z6134,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2427,Z7139,Z2427,Z2427⟩,Z3385⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3694,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z977 91),(R Z4890 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1763,(R (R Z6564 u55 55) u119 119),Z1763,Z1763⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z7512,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨Z388,Z3880,Z388,Z388⟩,⟨Z1208,Z5158,Z1208,Z1208⟩,⟨Z2019,Z6819,Z2019,Z2019⟩,⟨Z2946,Z7782,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z603 74),Z4264,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1388 91),(R (R Z5946 u55 55) u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z6996,Z2276,Z2276⟩,Z3209⟩,⟨⟨Z760,Z4596,Z760,Z760⟩,⟨(R u86 Z1543 86),Z6273,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2465,(R (R (R Z7305 u16 16) u55 55) u119 119),Z2465,Z2465⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3750,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1022 116),Z5005,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1825,Z6620,Z1825,Z1825⟩,⟨(R (R Z2776 u22 22) u38 38),Z7644,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z404,(R Z4007 u8 8),Z404,Z404⟩,⟨(R u86 Z1239 86),(R Z5187 u124 124),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u57 Z2067 57),Z6853,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2981 121)⟩,⟨⟨Z647,Z4380,Z647,Z647⟩,⟨(R u27 Z1404 27),Z6006,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2339,Z7059,Z2339,Z2339⟩,(R u128 Z3304 128)⟩,⟨⟨Z814,(R Z4684 u124 124),Z814,Z814⟩,⟨(R u91 Z1585 91),(R (R (R Z6344 u16 16) u55 55) u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u128 Z2481 128),(R (R Z7368 u55 55) u119 119),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3598,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),(R (R Z4765 u8 8) u124 124),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1642 128),Z6471,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2571 116),(R Z7435 u16 16),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3817,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z5077,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6722,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u116 Z2898 116),Z7697,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u74 Z510 74),Z4104,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1331 u10 10),Z5351,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6924,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z707,(R Z4476 u100 100),Z707,Z707⟩,⟨Z1500,(R (R Z6096 u55 55) u119 119),Z1500,Z1500⟩,⟨Z2386,Z7110,Z2386,Z2386⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z926 86),(R Z4855 u8 8),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6512,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2623 116),(R (R (R Z7466 u16 16) u55 55) u119 119),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3861,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1154,Z5129,Z1154,Z1154⟩,⟨(R u37 Z1969 37),(R Z6779 u16 16),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2930 121),Z7745,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,Z4200,Z565,Z565⟩,⟨(R u27 Z1371 27),Z5602,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2205 108),Z6972,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3184 u64 64)⟩,⟨⟨Z742,(R Z4544 u124 124),Z742,Z742⟩,⟨Z1529,Z6146,Z1529,Z1529⟩,⟨Z2432,Z7146,Z2432,Z2432⟩,Z3408⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z4921,Z989,Z989⟩,⟨Z1787,Z6582,Z1787,Z1787⟩,⟨(R u37 Z2708 37),Z7531,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z392,Z3884,Z392,Z392⟩,⟨(R (R Z1224 u8 8) u22 22),Z5163,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6826,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2950 57),(R (R Z7794 u55 55) u119 119),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4272,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1392 91),(R Z5969 u16 16),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),(R (R Z7007 u55 55) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨Z772,Z4620,Z772,Z772⟩,⟨Z1553,(R Z6293 u16 16),Z1553,Z1553⟩,⟨(R u128 Z2469 128),Z7334,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3488⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3760,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1031 116),(R Z5051 u124 124),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1879 37),(R (R Z6624 u55 55) u119 119),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,(R (R Z7650 u55 55) u119 119),Z2784,Z2784⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4020 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1244,(R Z5191 u124 124),Z1244,Z1244⟩,⟨(R u121 Z2102 121),(R (R Z6861 u55 55) u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4396,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1425 91),(R (R Z6022 u55 55) u119 119),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,(R Z7072 u16 16),Z2348,Z2348⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z819,(R Z4700 u124 124),Z819,Z819⟩,⟨(R u91 Z1592 91),Z6368,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2499 57),(R (R Z7386 u55 55) u119 119),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R Z4777 u8 8),Z887,Z887⟩,⟨(R u128 Z1647 128),Z6481,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2579 116),(R Z7445 u16 16),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3830,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1129 85) 86),(R Z5085 u124 124),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u101 Z1935 101),Z6732,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7710 u55 55) u119 119),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u27 Z518 27),Z4140,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1348,Z5361,Z1348,Z1348⟩,⟨Z2160,(R Z6934 u16 16),Z2160,Z2160⟩,(R u121 Z3142 121)⟩,⟨⟨Z711,Z4492,Z711,Z711⟩,⟨Z1506,Z6113,Z1506,Z1506⟩,⟨Z2401,(R (R Z7116 u55 55) u119 119),Z2401,Z2401⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),(R Z4869 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨(R u116 Z2674 116),(R (R (R Z7481 u16 16) u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z5135 u124 124),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u101 Z1986 101),(R Z6787 u16 16),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2934 121),(R (R Z7757 u55 55) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4220,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1379 91),(R Z5710 u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2256 108),Z6977,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3192⟩,⟨⟨Z751,(R Z4560 u100 100),Z751,Z751⟩,⟨Z1533,(R (R Z6162 u55 55) u119 119),Z1533,Z1533⟩,⟨Z2437,Z7164,Z2437,Z2437⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,Z4931,Z1003,Z1003⟩,⟨Z1811,(R (R Z6594 u55 55) u119 119),Z1811,Z1811⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7544 u55 55) u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z396,Z3946,Z396,Z396⟩,⟨(R u86 Z1229 86),Z5172,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2053,(R (R Z6837 u55 55) u119 119),Z2053,Z2053⟩,⟨(R u57 Z2954 57),Z7809,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4292,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1396 27),Z5986,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R (R Z7025 u55 55) u119 119),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3247 128)⟩,⟨⟨Z776,(R Z4640 u124 124),Z776,Z776⟩,⟨(R u27 Z1560 27),(R Z6317 u16 16),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z7341 u55 55) u119 119),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3495⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3776,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1035 116),(R Z5063 u100 100),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1885 37),(R (R Z6665 u55 55) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2796,(R (R Z7658 u55 55) u119 119),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z488 74),(R Z4033 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1254,Z5251,Z1254,Z1254⟩,⟨Z2134,Z6875,Z2134,Z2134⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z680,Z4424,Z680,Z680⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨(R Z2354 u38 38),(R Z7077 u16 16),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z823,(R Z4724 u124 124),Z823,Z823⟩,⟨Z1603,Z6378,Z1603,Z1603⟩,⟨Z2547,(R Z7401 u16 16),Z2547,Z2547⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z906 u22 22),(R Z4785 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u128 Z1651 128),(R (R Z6487 u55 55) u119 119),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2583 116),(R (R (R Z7451 u16 16) u55 55) u119 119),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3839,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u86 Z1133 86),Z5104,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u101 Z1939 101),Z6739,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2916 57),(R (R Z7730 u55 55) u119 119),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4156,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1355,Z5372,Z1355,Z1355⟩,⟨Z2181,(R Z6938 u16 16),Z2181,Z2181⟩,Z3158⟩,⟨⟨(R u74 Z715 74),Z4512,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1513,Z6125,Z1513,Z1513⟩,⟨Z2412,Z7132,Z2412,Z2412⟩,Z3378⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3689,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z954 27),(R Z4885 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1737 u38 38),Z6552,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z7504,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨Z384,Z3875,Z384,Z384⟩,⟨(R u85 Z1188 85),(R Z5148 u100 100),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1999 101),Z6798,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2941 121),Z7770,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4240,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1383 91),(R Z5770 u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R Z6990 u55 55) u119 119),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 Z3198 128)⟩,⟨⟨Z755,(R Z4576 u100 100),Z755,Z755⟩,⟨Z1539,Z6249,Z1539,Z1539⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7296 u16 16),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3745,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1013 u52 52),Z4972,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1815 u100 100),Z6609,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,(R (R Z7559 u55 55) u119 119),Z2755,Z2755⟩⟩,⟨⟨Z400,(R Z3988 u8 8),Z400,Z400⟩,⟨Z1234,Z5177,Z1234,Z1234⟩,⟨(R Z2060 u100 100),Z6843,(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨(R u121 Z2977 121),(R (R Z7835 u55 55) u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z639,Z4308,Z639,Z639⟩,⟨(R u27 Z1400 27),Z5997,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z7054,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3294 128)⟩,⟨⟨Z808,Z4656,Z808,Z808⟩,⟨(R u27 Z1571 27),(R Z6339 u16 16),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u128 Z2477 128),(R (R Z7351 u55 55) u119 119),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3512⟩⟩,⟨⟨⟨Z184,Z3787,Z184,Z184⟩,⟨(R u86 (R u85 Z1072 85) 86),Z5067,(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R u101 Z1891 101),(R (R Z6684 u55 55) u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2859,Z7673,Z2859,Z2859⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4040 u8 8) u124 124),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5270 u100 100),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6891,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z698 74),Z4444,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1470,Z6066,Z1470,Z1470⟩,⟨Z2376,Z7084,Z2376,Z2376⟩,Z3321⟩,⟨⟨Z827,(R Z4751 u8 8),Z827,Z827⟩,⟨(R Z1628 u64 64),(R (R Z6394 u55 55) u119 119),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2561,(R (R (R Z7409 u16 16) u55 55) u119 119),Z2561,Z2561⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z840 1),(R Z4759 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1635,Z6461,Z1635,Z1635⟩,⟨(R Z2567 u52 52),(R Z7431 u16 16),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z192 u100 100),Z3813,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z5074,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u101 Z1898 101),(R Z6716 u16 16),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7685 u55 55) u119 119),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u74 Z507 74),Z4092,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1307,Z5345,Z1307,Z1307⟩,⟨(R u74 Z2152 74),Z6920,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z703 74),Z4464,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1488 85),(R (R Z6093 u55 55) u119 119),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2381,Z7107,Z2381,Z2381⟩,Z3341⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨(R u86 Z920 86),(R Z4822 u8 8),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6499,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,(R (R (R Z7459 u16 16) u55 55) u119 119),Z2594,Z2594⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨(R u86 Z1141 86),Z5111,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u37 Z1959 37),Z6774,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2925 57),(R (R Z7739 u55 55) u119 119),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4180 u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1367 27),(R Z5415 u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2198 108),Z6947,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z737,Z4532,Z737,Z737⟩,⟨(R Z1525 u22 22),Z6137,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2429,Z7140,Z2429,Z2429⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z980 91),(R Z4892 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z6570,Z1765,Z1765⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R Z7520 u55 55) u119 119),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨Z389,Z3881,Z389,Z389⟩,⟨Z1210,Z5159,Z1210,Z1210⟩,⟨Z2028,Z6820,Z2028,Z2028⟩,⟨(R u57 Z2947 57),(R (R Z7785 u55 55) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4268,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1389 91),Z5956,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z6998,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3211⟩,⟨⟨Z765,Z4600,Z765,Z765⟩,⟨(R u86 Z1544 86),(R (R Z6285 u55 55) u119 119),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u108 Z2466 108),Z7308,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3463⟩⟩,⟨⟨⟨Z139,Z3752,Z139,Z139⟩,⟨(R u116 Z1025 116),(R Z5009 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1831,(R (R Z6621 u55 55) u119 119),Z1831,Z1831⟩,⟨(R (R Z2777 u22 22) u38 38),Z7646,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z405,(R Z4008 u8 8),Z405,Z405⟩,⟨(R u86 Z1240 86),Z5188,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u57 Z2074 57),(R (R Z6854 u55 55) u119 119),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z665 u69 69),(R Z4384 u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),Z6010,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,(R (R Z7066 u55 55) u119 119),Z2341,Z2341⟩,(R u128 Z3305 128)⟩,⟨⟨Z815,Z4688,Z815,Z815⟩,⟨(R u91 Z1586 91),Z6353,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2488,Z7371,Z2488,Z2488⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4766 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1644,Z6473,Z1644,Z1644⟩,⟨Z2573,(R Z7438 u16 16),Z2573,Z2573⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3823,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z5079,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u101 Z1932 101),Z6723,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u128 Z2899 128),Z7699,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u74 Z511 74),Z4108,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1344,Z5352,Z1344,Z1344⟩,⟨(R u108 Z2157 108),Z6929,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z708 74),Z4480,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1501,Z6105,Z1501,Z1501⟩,⟨Z2388,Z7112,Z2388,Z2388⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z927 86),(R (R Z4860 u8 8) u100 100),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6525 u55 55) u119 119),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2624 116),(R Z7476 u16 16),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3862,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1156,Z5131,Z1156,Z1156⟩,⟨(R u37 Z1971 37),(R Z6782 u16 16),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),(R (R Z7746 u55 55) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4204,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u27 Z1372 27),(R Z5635 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,Z6973,Z2222,Z2222⟩,(R u128 Z3186 128)⟩,⟨⟨Z744,Z4548,Z744,Z744⟩,⟨Z1530,Z6149,Z1530,Z1530⟩,⟨Z2433,(R (R Z7150 u55 55) u119 119),Z2433,Z2433⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,Z4924,Z992,Z992⟩,⟨Z1788,Z6584,Z1788,Z1788⟩,⟨(R u101 Z2732 101),(R (R Z7537 u55 55) u119 119),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z393,Z3885,Z393,Z393⟩,⟨(R (R Z1225 u8 8) u22 22),Z5164,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6827 u55 55) u119 119),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2951 57),Z7803,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z608,(R Z4276 u100 100),Z608,Z608⟩,⟨(R u91 Z1393 91),Z5973,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),Z7010,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3237 u55 55)⟩,⟨⟨Z773,Z4624,Z773,Z773⟩,⟨(R u27 Z1554 27),(R Z6301 u16 16),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2470,Z7335,Z2470,Z2470⟩,Z3489⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3762,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1032,Z5057,Z1032,Z1032⟩,⟨(R u37 Z1880 37),Z6654,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,Z7652,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4024 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1246,Z5192,Z1246,Z1246⟩,⟨Z2112,Z6869,Z2112,Z2112⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z670 u69 69),Z4400,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1426 91),(R (R Z6023 u55 55) u119 119),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2350 u38 38),(R Z7073 u16 16),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z820,Z4704,Z820,Z820⟩,⟨(R u91 Z1596 91),Z6369,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),(R (R Z7390 u55 55) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,(R Z4778 u8 8),Z898,Z898⟩,⟨(R u128 Z1648 128),Z6483,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2580 116),(R Z7447 u16 16),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3833,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z5086,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u101 Z1936 101),(R Z6733 u16 16),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u116 Z2904 116),Z7720,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u27 Z522 27),Z4144,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1350 74),Z5362,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2161 74),(R Z6935 u16 16),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z3143 121)⟩,⟨⟨Z712,Z4500,Z712,Z712⟩,⟨Z1507,Z6114,Z1507,Z1507⟩,⟨Z2403,Z7119,Z2403,Z2403⟩,Z3373⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3661,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z945 27),(R Z4874 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,Z6536,Z1726,Z1726⟩,⟨(R u116 Z2677 116),(R (R (R Z7486 u16 16) u55 55) u119 119),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z381,Z3868,Z381,Z381⟩,⟨(R u85 Z1177 85),Z5136,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1988 101),(R Z6790 u16 16),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2935 121),Z7760,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z4224,(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1380 91),Z5734,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),Z6979,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3195 128)⟩,⟨⟨Z752,(R Z4564 u100 100),Z752,Z752⟩,⟨(R u86 Z1534 86),Z6237,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7165 u55 55) u119 119),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,(R Z4934 u124 124),Z1006,Z1006⟩,⟨(R Z1812 u100 100),(R (R Z6595 u55 55) u119 119),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7552,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z397,(R Z3976 u8 8),Z397,Z397⟩,⟨(R u86 Z1230 86),Z5174,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2057,Z6839,Z2057,Z2057⟩,⟨(R u57 Z2955 57),(R (R Z7810 u55 55) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,(R Z4301 u124 124),Z618,Z618⟩,⟨(R u27 Z1397 27),Z5990,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z7028,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3263 u119 119)⟩,⟨⟨Z804,Z4644,Z804,Z804⟩,⟨(R u27 Z1565 27),(R Z6325 u16 16),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2474 108),Z7343,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3508⟩⟩,⟨⟨⟨Z172,Z3780,Z172,Z172⟩,⟨Z1036,Z5064,Z1036,Z1036⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6666 u55 55) u119 119),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u86 Z2797 86),Z7661,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4035 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5255 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z6876 u55 55) u119 119),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z681,Z4428,Z681,Z681⟩,⟨Z1450,Z6061,Z1450,Z1450⟩,⟨Z2361,(R Z7079 u16 16),Z2361,Z2361⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z824,(R Z4728 u124 124),Z824,Z824⟩,⟨Z1606,Z6381,Z1606,Z1606⟩,⟨Z2551,(R Z7403 u16 16),Z2551,Z2551⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z908 u22 22),(R Z4788 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u128 Z1652 128),(R (R Z6488 u55 55) u119 119),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2584,(R Z7453 u16 16),Z2584,Z2584⟩⟩,⟨⟨Z300,Z3840,Z300,Z300⟩,⟨(R u86 Z1136 86),Z5106,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1940 101),Z6743,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2917 57),Z7733,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4163,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1362 27),Z5383,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2188,(R Z6940 u16 16),Z2188,Z2188⟩,Z3166⟩,⟨⟨(R u74 Z716 74),(R Z4516 u100 100),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1516,Z6126,Z1516,Z1516⟩,⟨Z2420,Z7134,Z2420,Z2420⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z964 91),(R (R Z4886 u8 8) u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1760 u100 100),(R (R Z6561 u55 55) u119 119),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7506,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z385,Z3876,Z385,Z385⟩,⟨(R Z1199 u119 119),(R Z5150 u100 100),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2011,Z6803,Z2011,Z2011⟩,⟨(R u121 Z2942 121),Z7771,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,(R Z4244 u124 124),Z596,Z596⟩,⟨(R u91 Z1384 91),(R (R Z5771 u100 100) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z6992,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,(R u128 Z3199 128)⟩,⟨⟨Z757,(R (R Z4580 u100 100) u124 124),Z757,Z757⟩,⟨(R u86 Z1540 86),Z6261,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u108 Z2462 108),(R Z7297 u16 16),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1014 u52 52),(R Z4976 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1817,Z6610,Z1817,Z1817⟩,⟨Z2758,(R (R Z7564 u55 55) u119 119),Z2758,Z2758⟩⟩,⟨⟨Z401,(R Z3996 u8 8),Z401,Z401⟩,⟨Z1235,(R Z5180 u124 124),Z1235,Z1235⟩,⟨Z2061,Z6845,Z2061,Z2061⟩,⟨(R u121 Z2978 121),(R (R Z7840 u55 55) u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z640,Z4312,Z640,Z640⟩,⟨(R u27 Z1401 27),Z5998,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,Z7056,Z2325,Z2325⟩,(R u128 Z3298 128)⟩,⟨⟨Z809,(R Z4664 u124 124),Z809,Z809⟩,⟨(R u27 Z1572 27),(R (R (R Z6341 u16 16) u55 55) u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7353,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3514⟩⟩,⟨⟨⟨Z188,Z3789,Z188,Z188⟩,⟨(R u86 (R u85 Z1073 85) 86),Z5069,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨(R u101 Z1892 101),(R (R Z6701 u55 55) u119 119),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2875,Z7675,Z2875,Z2875⟩⟩,⟨⟨(R u74 Z501 74),(R Z4044 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5295 u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),Z6892,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3105⟩,⟨⟨Z699,Z4448,Z699,Z699⟩,⟨(R Z1473 u21 21),Z6068,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2377,Z7086,Z2377,Z2377⟩,Z3322⟩,⟨⟨Z828,(R Z4752 u8 8),Z828,Z828⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6395 u55 55) u119 119),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2562 u52 52),(R Z7423 u16 16),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32188 ok32188)
