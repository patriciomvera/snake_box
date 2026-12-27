import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s40747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 878304193461829676) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794243) (lf 9298276000423524368428) (lf 1794243) (lf 1794243)) (node (lf 15638257833) (lf 122059079008326) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288457229) (lf 3227973) (lf 3288457229) (lf 3288457229)) (node (lf 9002839869819446395028) (lf 1135006071473012788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 10737836064) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753462198504) (lf 9445399576558056931342) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12684894349) (lf 3285391) (lf 12684894349) (lf 12684894349)) (node (lf 68723839311917) (lf 1026937272601968724) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 129754385449002) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249018089) (lf 999883785980215322) (lf 17249018089) (lf 17249018089))) (node (node (lf 1351717) (lf 756691608145297438) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901280) (lf 9371720695450234617886) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1876069) (lf 120956614574106) (lf 1876069) (lf 1876069)) (node (lf 141304358756543) (lf 103358119936042) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 1116999921515298860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832738501) (lf 9298023803242437673012) (lf 14832738501) (lf 14832738501)) (node (lf 16040943843) (lf 140753058660456) (lf 16040943843) (lf 16040943843))) (node (node (lf 2080579607) (lf 3375445) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 1035935129162006586) (lf 1466535) (lf 1466535)) (node (lf 15101255881) (lf 16577691740) (lf 15101255881) (lf 15101255881)) (node (lf 2023603) (lf 7231970431693979353102) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165851) (lf 3219847) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953559213) (lf 1117010364661170262) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 90169349013516) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846250171) (lf 1153009474127347744) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412526037914533249156) (lf 963857191004717086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 9297942731852075089960) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132933) (lf 130852622024736) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590849) (lf 1044943972181000234) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 963865987097739310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695887) (lf 9371954901322555981888) (lf 1695887) (lf 1695887)) (node (lf 15906726061) (lf 6936714439023520940044) (lf 15906726061) (lf 15906726061))) (node (node (lf 1261038684137005078) (lf 3342685) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8120705081) (lf 1026927930309902400) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227720) (lf 846775145632071692) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7852564565) (lf 8560009907512451268628) (lf 7852564565) (lf 7852564565))) (node (node (lf 7010483411371519295630) (lf 711652313336627224) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 1144037459110920259) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329633) (lf 9529802766) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768221) (lf 8707745996286051516448) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10920724719606218145828) (lf 878296496611885096) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489704943750) (lf 9371846801737359360040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273482279) (lf 13288128554) (lf 57731273482279) (lf 57731273482279)) (node (lf 141304224751809) (lf 1044956066809086000) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 221195) (lf 3391803) (lf 221195) (lf 221195)) (node (lf 1482931) (lf 864790093830291508) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 9150621006130030886998) (lf 1744981) (lf 1744981)) (node (lf 17114718439) (lf 7231970430594467725324) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550660251) (lf 3408231) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665770) (lf 1026930675532202056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070875) (lf 1112510064977739808) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 8560136008302017871892) (lf 974951) (lf 974951))) (node (node (lf 6510092321) (lf 954846693215076376) (lf 6510092321) (lf 6510092321)) (node (lf 70922862567457) (lf 1144040762276560998) (lf 70922862567457) (lf 70922862567457)) (node (lf 17248821469) (lf 103364025614356) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131196) (lf 999889283538354212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 90068884478223274941366282) (lf 1008913530189774888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876621) (lf 6862999537914772619308) (lf 876621) (lf 876621)) (node (lf 66527500755045) (lf 107764756545596) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 9445777908613570691140) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3490073) (lf 548869) (lf 548869)) (node (lf 33538124849165) (lf 900827139401121836) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 8265006131814288850990) (lf 1925259) (lf 1925259)) (node (lf 136904835899561) (lf 140750776959046) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (node (lf 417815) (lf 864793392365174842) (lf 417815) (lf 417815)) (node (lf 12618104422856248672278) (lf 12013830180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 958515) (lf 720654008523685902) (lf 958515) (lf 958515))) (node (node (lf 14832279693) (lf 3359091) (lf 14832279693) (lf 14832279693)) (node (lf 11658900736126696718380) (lf 1117009265149542484) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 9298167940976811344076) (lf 127555362160688) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056315) (lf 738678303040503840) (lf 2056315) (lf 2056315))) (node (node (lf 55528894341157) (lf 783713205909569566) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 6420241649148895789096) (lf 680003) (lf 680003)) (node (lf 59930162520101) (lf 130852219371546) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445881521099734106302) (lf 127550328537130) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3424553) (lf 1597579) (lf 1597579)) (node (lf 61026184060971) (lf 1144008872681259052) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832738445) (lf 9150449853951027707962) (lf 14832738445) (lf 14832738445)) (node (lf 59930565189677) (lf 8117206980551277395980) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671562903) (lf 3539285) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1135014320964337722) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 16577790056) (lf 14430052505) (lf 14430052505)) (node (lf 1859795) (lf 8781532962685419290638) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615247) (lf 3441021) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971885) (lf 1144031962425442390) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245099679) (lf 107761535320076) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889607277) (lf 999887084515098656) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 3154452519) (lf 1008913529518686238) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172895966150788) (lf 9371783751342576058408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134706081079493) (lf 103365099356196) (lf 134706081079493) (lf 134706081079493)) (node (lf 14167680482238421270592) (lf 1153049056546455594) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 1026916381881040942) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 9298276011418640646208) (lf 16040845519) (lf 16040845519)) (node (lf 16980484269) (lf 8707601870102859120652) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 3293535) (lf 10805780631) (lf 10805780631)) (node (lf 12953526453) (lf 1116999922857476160) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253129368) (lf 98415820488718) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114405) (lf 8117306064141126238228) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 774702708119928856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 1117018061242564708) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088922144) (lf 108861181181966) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105067049149) (lf 8707854082677108604960) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10920940896786848227366) (lf 878300894658461736) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13490512069) (lf 9298167911833444024360) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118569510) (lf 15838576682) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 17249018081) (lf 1062977062656868400) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1269899) (lf 3277117) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 954862086377865268) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 9372063005305799114848) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773485231) (lf 8560172032700990390284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805797005) (lf 3211625) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 1117002668079775816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 98417296883748) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 8707745989688981749780) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910169) (lf 1008889888743620632) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 1144050657881211000) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2105569) (lf 122055723565076) (lf 2105569) (lf 2105569)) (node (lf 9445872510601273245884) (lf 7231970443788607258660) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 26941055131685) (lf 1035935127954047016) (lf 26941055131685) (lf 26941055131685)) (node (lf 745539) (lf 8264979109117012951084) (lf 745539) (lf 745539)) (node (lf 66527500754985) (lf 127555966140476) (lf 66527500754985) (lf 66527500754985)) (lf 3195149)))) (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 963877534184423468) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167947789) (lf 9371846805035894243374) (lf 5167947789) (lf 5167947789)) (node (lf 9150634525732254580904) (lf 130856648556636) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10182981044251920580612) (lf 3342663) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 974871) (lf 954865384912748602) (lf 974871) (lf 974871)) (node (lf 14967038151) (lf 2023472) (lf 14967038151) (lf 14967038151)) (node (lf 811059) (lf 738668407435853838) (lf 811059) (lf 811059))) (node (node (lf 990879889287708812) (lf 3375481) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685107381) (lf 1144030862913814612) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 1071960077420576828) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 8191093047033168429088) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044227608580) (lf 837756401438113822) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1728707) (lf 8264916056523206393896) (lf 1728707) (lf 1728707)) (node (lf 57731139018789) (lf 10737811488) (lf 57731139018789) (lf 57731139018789)) (node (lf 2105473) (lf 891816085010481194) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 837765197531136046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 8265042170506912530496) (lf 7449731143) (lf 7449731143)) (node (lf 13429788191944845590604) (lf 7231844329804901122060) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14429708439) (lf 3473751) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 900827140743299136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239449) (lf 16577839214) (lf 15101239449) (lf 15101239449)) (node (lf 2007157) (lf 9445804900524521013262) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 3408255) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 1035951068926492768) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 127552744914956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492573) (lf 7231970441589584003104) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15503532199) (lf 1035935127282958366) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 8486367057400671240232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 122056797306916) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002337) (lf 990899676335603760) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605737) (lf 1116988374428614702) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679561) (lf 8486529204579442917448) (lf 1679561) (lf 1679561)) (node (lf 69826438291503) (lf 999876089398771724) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416458905) (lf 3440993) (lf 12416458905) (lf 12416458905)) (node (lf 12953526441) (lf 1144021520621748288) (lf 12953526441) (lf 12953526441)) (node (lf 6241869851) (lf 846775146168942612) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 882786895388868628) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749209) (lf 810731505138958360) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 1144039659006836836) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212065) (lf 129751902421006) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224653533) (lf 9445777888822361391136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101166412513444) (lf 878307491728326696) (lf 101166412513444) (lf 101166412513444)) (node (lf 15638012103) (lf 9298185926231953539112) (lf 15638012103) (lf 15638012103)) (node (lf 131407143526599) (lf 13153894448) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162371) (lf 8707746011679214305340) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171471) (lf 3375425) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1008905281906409524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 9372081023002843512934) (lf 14295916741) (lf 14295916741)) (node (lf 16040960233) (lf 8707854071681992327180) (lf 16040960233) (lf 16040960233))) (node (node (lf 12684845205) (lf 3244397) (lf 12684845205) (lf 12684845205)) (node (lf 35738222026805) (lf 1144024264971190283) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715726983244) (lf 999897534573559844) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 13872528070710259515496) (lf 8560289130689348747284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15100813465) (lf 1035911486507892760) (lf 15100813465) (lf 15100813465)) (node (lf 106115557171361) (lf 7084387477402337886232) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 140747421515796) (lf 1859683) (lf 1859683)) (node (lf 70927023595583) (lf 8707709969688055742500) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 33538124898341) (lf 1135014319756378152) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695949) (lf 8412580083304722071596) (lf 1695949) (lf 1695949)) (node (lf 57731139051561) (lf 108864805060676) (lf 57731139051561) (lf 57731139051561)) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (node (lf 103365704188044) (lf 1026927928967725100) (lf 103365704188044) (lf 103365704188044)) (node (lf 1679557) (lf 9371972905825460846638) (lf 1679557) (lf 1679557)) (node (lf 7449960491) (lf 130856782774366) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 1008908580441292858) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 13288128563) (lf 15101255893) (lf 15101255893)) (node (lf 2007267) (lf 1044913185855193102) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853150860) (lf 3473785) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16980091067) (lf 1026938372113596502) (lf 16980091067) (lf 16980091067)) (node (lf 105785658228184424664186958) (lf 78074720927756) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980598971) (lf 846764694902751264) (lf 16980598971) (lf 16980598971))) (node (node (lf 125906229502117) (lf 900806796221415454) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 7379481348182792060968) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108474425541) (lf 120957017227296) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808609) (lf 1071960072789655594) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 104465350049934) (lf 900815592314437678) (lf 104465350049934) (lf 104465350049934)) (node (lf 7449731087) (lf 8412724209487914467392) (lf 7449731087) (lf 7449731087)) (node (lf 110016824868412175078228012) (lf 8781370831999322030092) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10330428900450345598996) (lf 3195229) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 963877535526600768) (lf 3825639449) (lf 3825639449)) (node (lf 16711950537) (lf 1112477078286237708) (lf 16711950537) (lf 16711950537)) (node (lf 8121131061) (lf 720657307058569236) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 3211649) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 1135030260728823904) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 81373390077966) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68726792364093) (lf 8781496943784004911136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15503515783) (lf 1135014319085289502) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 8412616109902717845544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074083391570215076) (lf 140748495257636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249067233) (lf 990900775847247920) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681343016) (lf 1144009972192886830) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167571) (lf 9298194951023394340936) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538181550126) (lf 999876089398820876) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10404368998033136959498) (lf 3391845) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622825) (lf 963880284506996808) (lf 16711622825) (lf 16711622825)) (node (lf 16846135515) (lf 135800423841824) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 1044916484390125588) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293663) (lf 864774700667502616) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 1135033559263707238) (lf 17114325151) (lf 17114325151)) (node (lf 17248821471) (lf 87970862596116) (lf 17248821471) (lf 17248821471)) (node (lf 139104664527037) (lf 1071946878649974820) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127555698237604) (lf 954870334661230632) (lf 127555698237604) (lf 127555698237604)) (node (lf 15638012101) (lf 9372080988917983051816) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 15570108464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326211) (lf 8781695117560772362300) (lf 3326211) (lf 3326211)))) (node (node (node (lf 927837190347636870) (lf 3522881) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103915996881045) (lf 1035926879670681652) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 16577052686) (lf 14832803989) (lf 14832803989)) (node (lf 2105583) (lf 6051198666989325418510) (lf 2105583) (lf 2105583))) (node (node (lf 14832607387) (lf 3162479) (lf 14832607387) (lf 14832607387)) (node (lf 68723570860085) (lf 963886877818667092) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441812044) (lf 12012879914) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 13872528070710259417144) (lf 9445453626350655242266) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1335331) (lf 1134990678310223896) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 9371846792941266337816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15772459235) (lf 10335158298) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711701987074490430) (lf 8560280132286187012132) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 59927477723179) (lf 878297596391964716) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695939) (lf 9371846803936382615596) (lf 1695939) (lf 1695939)) (node (lf 13282196222757233557544) (lf 129755526299716) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3326223))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 90117) (lf 90117)) (node (lf 33538393350157) (lf 864785695783780396) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 9372062976718496792620) (lf 1925315) (lf 1925315)) (node (lf 16712016101) (lf 127556637229126) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288604687) (lf 3260741) (lf 3288604687) (lf 3288604687)) (node (lf 9002857884217955877012) (lf 1135014320561684532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 12013797408) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007733) (lf 693632411162066958) (lf 1007733) (lf 1007733))) (node (node (lf 14832377997) (lf 3309935) (lf 14832377997) (lf 14832377997)) (node (lf 68723570810925) (lf 1026937276360065108) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305045) (lf 130853897093162) (lf 15101305045) (lf 15101305045)) (node (lf 17249018041) (lf 1044919782925008922) (lf 17249018041) (lf 17249018041))) (node (node (lf 29140078370853) (lf 878294296917508126) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 7084333437505344225310) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 122056126218266) (lf 57731139264581) (lf 57731139264581)) (node (lf 140204578824415) (lf 107756703318058) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597575) (lf 3326245) (lf 1597575) (lf 1597575)) (node (lf 1062952877763625100) (lf 1135001673426501676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480325) (lf 9371846808334429126708) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 130857722298476) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838675991) (lf 3391829) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 1116994971498381370) (lf 1466519) (lf 1466519)) (node (lf 16711950551) (lf 14899634270) (lf 16711950551) (lf 16711950551)) (node (lf 2056419) (lf 8781496933888400261134) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165839) (lf 3375485) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 1117010368419266646) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862871) (lf 9395585036) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846119099) (lf 846764694902800416) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412526040113556504708) (lf 963877533244899358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 9371729708147047514152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134705812644037) (lf 140748226822176) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889394241) (lf 1071977664975962154) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 963877534318641198) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 9298185939426093072448) (lf 14966972615) (lf 14966972615)) (node (lf 16980484325) (lf 7231862344203410636812) (lf 16980484325) (lf 16980484325))) (node (node (lf 1261038684137005076) (lf 3162463) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 3825541145) (lf 1035933476740448320) (lf 3825541145) (lf 3825541145)) (node (lf 1008923978503880856) (lf 990890333708189708) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 7852564533) (lf 738671705970737172) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191075032088930599054) (lf 878288798956634136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 1144037463741677664) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313249) (lf 9529851918) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224768189) (lf 8781532972581023940640) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 89464347826477860678582308) (lf 783718703467708456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1646665) (lf 8412724196293774934056) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 14764703786) (lf 61029942616135) (lf 61029942616135)) (node (lf 17249050849) (lf 1071977664975962160) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 352267) (lf 3440955) (lf 352267) (lf 352267)) (node (lf 1532083) (lf 878307492533633076) (lf 1532083) (lf 1532083)) (node (lf 51132995510293) (lf 9371972933313251541088) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911023) (lf 8560136003903971360780) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698143899) (lf 3457383) (lf 14698143899) (lf 14698143899)) (node (lf 94905178124558541550665754) (lf 1026930679290298440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 999897534305124384) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 7305793440084505690132) (lf 974935) (lf 974935))) (node (node (lf 10805829785) (lf 954870333587488792) (lf 10805829785) (lf 10805829785)) (node (lf 70922862469153) (lf 1135043454868357240) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101304993) (lf 107762072190996) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345000124) (lf 1044925280483147812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 90068884532267570048622602) (lf 1026913083346157608) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 745551) (lf 7084360466799689891884) (lf 745551) (lf 745551)) (node (lf 57731273498697) (lf 108864268189756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3547567) (lf 8781695136252470034526) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3522841) (lf 286727) (lf 286727)) (node (lf 59927477723173) (lf 954857688331354156) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634058124478226382986) (lf 8412580084404233699374) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16712016073) (lf 122060555403356) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (node (lf 516135) (lf 878307492936286266) (lf 516135) (lf 516135)) (node (lf 12618104419007622332438) (lf 1466410) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007699) (lf 720654008926339086) (lf 1007699) (lf 1007699))) (node (node (lf 14832607381) (lf 3391859) (lf 14832607381) (lf 14832607381)) (node (lf 106115557187765) (lf 1117009268907638868) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 129754385449008) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 6936714450018637217824) (lf 8523849851) (lf 8523849851))) (node (node (lf 88253503491431971867082756) (lf 878297595452440606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 811075) (lf 6641602578033813061672) (lf 811075) (lf 811075)) (node (lf 55531981545509) (lf 140747824168986) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445881521099733975230) (lf 129749620228138) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 1144021519279570988) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480269) (lf 9298023806540972556346) (lf 15906480269) (lf 15906480269)) (node (lf 68726792478765) (lf 6051252709085342334988) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429659287) (lf 3359063) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 1144016569262653498) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 15839158380) (lf 16711868569) (lf 16711868569)) (node (lf 1859763) (lf 9445615749340171108366) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326811) (lf 3539325) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980091061) (lf 1144031966183538774) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612319) (lf 108861046964236) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889607261) (lf 1044923081459892256) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 6912548903) (lf 1026907585788018718) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 7379562412976084877352) (lf 1630279) (lf 1630279)) (node (lf 134706081079461) (lf 107763145932836) (lf 134706081079461) (lf 134706081079461)) (node (lf 14167680481138641207360) (lf 882808885621522480) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622121) (lf 1026927929101942830) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 9371900862525073948744) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590573) (lf 76969035513868) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715631349909) (lf 3318163) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622761) (lf 1135012668542779456) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867118911640) (lf 98415820537870) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114389) (lf 8191093040436098662420) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 878296495538143256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1117018065000661092) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088905760) (lf 120955809267726) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 141304224719085) (lf 8707863089876363362336) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10920940896786848227364) (lf 837761898996252712) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13490512069) (lf 9371954888128416448552) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777095) (lf 15972810794) (lf 131407277777095) (lf 131407277777095)) (node (lf 17249018049) (lf 1071984262045827120) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1155085) (lf 3309885) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 954870335466537012) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 9372081019704308629600) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203773452463) (lf 8707745985290935238668) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684894363) (lf 3309929) (lf 12684894363) (lf 12684894363)) (node (lf 1126003273486450842) (lf 1117002671837872200) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605909) (lf 98417296932900) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023639) (lf 8117459186528457113620) (lf 2023639) (lf 2023639))) (node (node (lf 123705863954585) (lf 1008913529116033048) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 1144052853146370172) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1843361) (lf 127553281785876) (lf 1843361) (lf 1843361)) (node (lf 2089087) (lf 8117414159328276348964) (lf 2089087) (lf 2089087))) (node (node (lf 33538393350187) (lf 1116985075893731368) (lf 33538393350187) (lf 33538393350187)) (node (lf 876611) (lf 9297996777246626889772) (lf 876611) (lf 876611)) (node (lf 57731273269289) (lf 129754989428796) (lf 57731273269289) (lf 57731273269289)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 1008900883859898412) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315628109) (lf 8486511175887282241582) (lf 7315628109) (lf 7315628109)) (node (lf 1925227) (lf 140752253354076) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645083369476) (lf 3408201) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123072213014) (lf 954870335869190202) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 12617932860) (lf 14967038103) (lf 14967038103)) (node (lf 111830139851395718072385586) (lf 8781388847497343172622) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990895282853200020) (lf 3408249) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139100906021045) (lf 1144030866671910996) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001951) (lf 1071978769118249054) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 8560027928508030550048) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413531813) (lf 878304192522305566) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 9371720700947792756776) (lf 1859779) (lf 1859779)) (node (lf 59930162274341) (lf 103364830920736) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841401) (lf 990895278289027114) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 878304193596047406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302181903) (lf 8486403099391829803072) (lf 5302181903) (lf 5302181903)) (node (lf 13429788191944845590572) (lf 7305631306099873546252) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642887) (lf 3490135) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 954868683447631936) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 17181335680) (lf 16711852233) (lf 16711852233)) (node (lf 8389599349) (lf 5903651739295679725588) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326799) (lf 3441023) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 1035951072684589152) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 129751768203276) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889492541) (lf 7305757417884556427296) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11745419427) (lf 1116979578335592478) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 9150449844055423057960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 127554355527716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304359002305) (lf 999906875724562480) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 3288703017) (lf 1116999921649516590) (lf 3288703017) (lf 3288703017)) (node (lf 1843405) (lf 9150611991234194735176) (lf 1843405) (lf 1843405)) (node (lf 13503584176538450182222) (lf 1062926485121482764) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 828750302635278484) (lf 3490145) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 954873081494143048) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 846775146571595802) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 891794094777827348) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793625) (lf 878300893584719896) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 1144039662764933220) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423)) (node (lf 141304224653501) (lf 90163175047204) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1044936279962468516) (lf 900812293779554344) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012103) (lf 9150620980841263448104) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 13288128560) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227907) (lf 8781532987974186729532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 3154370575) (lf 3408193) (lf 3154370575) (lf 3154370575)) (node (lf 93091568007182266614972436) (lf 1008913530995081268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330785989) (lf 12013633548) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248936173) (lf 8707863078881247084556) (lf 17248936173) (lf 17248936173))) (node (node (lf 14832328853) (lf 3260781) (lf 14832328853) (lf 14832328853)) (node (lf 35738222026797) (lf 1144024265844047944) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839366271999406669900) (lf 1062947929356861476) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 113643749955258445950943288) (lf 8707908119275567382548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15101075617) (lf 1035935126880305176) (lf 15101075617) (lf 15101075617)) (node (lf 141300197728417) (lf 9150449835259330035736) (lf 141300197728417) (lf 141300197728417)) (node (lf 6913040483) (lf 87971265249306) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747998) (lf 8117450188125295378468) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 24741897609229) (lf 1144006673658003496) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679555) (lf 9150449846254446313516) (lf 1679555) (lf 1679555)) (node (lf 66527500509225) (lf 120959433146436) (lf 66527500509225) (lf 66527500509225)) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 129754989961380) (lf 1035922481624170540) (lf 129754989961380) (lf 129754989961380)) (node (lf 1810637) (lf 9371981913024715604014) (lf 1810637) (lf 1810637)) (node (lf 16040960235) (lf 140752387571806) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295670933) (lf 3260747) (lf 14295670933) (lf 14295670933)) (node (lf 1515671) (lf 1008913531397734458) (lf 1515671) (lf 1515671)) (node (lf 14430150857) (lf 13289021510) (lf 14430150857) (lf 14430150857)) (node (lf 2007251) (lf 882783596853985294) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 1026938375871692886) (lf 106115557138605) (lf 106115557138605)) (node (lf 105784551419033653416149022) (lf 81373255860236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816747) (lf 990879885126090784) (lf 17114816747) (lf 17114816747))) (node (node (lf 6641602578041397330052) (lf 900827138461597726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 8264925063722461151272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497681093) (lf 122056528871456) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023808577) (lf 891820483057057834) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (node (lf 130854635823270) (lf 900827139535339566) (lf 130854635823270) (lf 130854635823270)) (node (lf 1695943) (lf 8486511185782886891584) (lf 1695943) (lf 1695943)) (node (lf 13429788191944442740780) (lf 9445453618654073847820) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1261025489527685140) (lf 3244381) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8120639541) (lf 1008911878976176192) (lf 8120639541) (lf 8120639541)) (node (lf 15101141145) (lf 98415686270988) (lf 15101141145) (lf 15101141145)) (node (lf 8389566565) (lf 720657307461222420) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592731) (lf 3277185) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 1135030259721961539) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 84671925010446) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 7305793446681575456800) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8486285992611741450374) (lf 1144001176099864606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 8486403086197690269736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041038983332) (lf 393258) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249067201) (lf 1044943972181000240) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 891803995751956615) (lf 3506487) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1466419) (lf 1144021519413788718) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 9371981927318366765128) (lf 14430150867) (lf 14430150867)) (node (lf 16040943847) (lf 1044912086343614476) (lf 16040943847) (lf 16040943847))) (node (node (lf 10404369013426501148682) (lf 3457381) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16711622809) (lf 1008916277022687304) (lf 16711622809) (lf 16711622809)) (node (lf 14832853147) (lf 846775146974248992) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 1071938082557001748) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4362346521) (lf 878307490654584856) (lf 4362346521) (lf 4362346521)) (node (lf 1581121) (lf 1135033563021803622) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 90169885884436) (lf 15101321377) (lf 15101321377)) (node (lf 139104664395965) (lf 846766893926055972) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 32438747504683) (lf 963862688562855976) (lf 32438747504683) (lf 32438747504683)) (node (lf 1908937) (lf 6641611587432091074604) (lf 1908937) (lf 1908937)) (node (lf 9076870068535266164902) (lf 15838576688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3416479) (lf 8560181070686570725444) (lf 3416479) (lf 3416479)))) (node (node (node (lf 927837191354310794) (lf 3547567) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 6936804533563976614036) (lf 1035935128759353396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 12013699092) (lf 16443416773) (lf 16443416773)) (node (lf 1941737) (lf 6936642382528994508814) (lf 1941737) (lf 1941737))) (node (node (lf 10805747853) (lf 3211631) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 963886881576763476) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305051) (lf 103366105989162) (lf 15101305051) (lf 15101305051)) (node (lf 17249018101) (lf 7231862351899992031258) (lf 17249018101) (lf 17249018101))) (node (node (lf 2885984291) (lf 1135014318682636312) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545760) (lf 7084306415907579953182) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772475619) (lf 103364428267546) (lf 15772475619) (lf 15772475619)) (node (lf 115457101795695841518534718) (lf 8707854084876131860516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 59926403964941) (lf 810742500255236140) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794255) (lf 8265105209906579554348) (lf 1794255) (lf 1794255)) (node (lf 15638257893) (lf 130855037943876) (lf 15638257893) (lf 15638257893)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 59927477755949) (lf 878307491996762156) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 9372080991117006307372) (lf 1925339) (lf 1925339)) (node (lf 15638241481) (lf 129755660517446) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288604685) (lf 3293509) (lf 3288604685) (lf 3288604685)) (node (lf 466983) (lf 1144013270727770164) (lf 466983) (lf 466983)) (node (lf 9003002017000365523092) (lf 10738393120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958563) (lf 8781343811501069385742) (lf 958563) (lf 958563))) (node (node (lf 14832607393) (lf 3342703) (lf 14832607393) (lf 14832607393)) (node (lf 11658630518499585720364) (lf 1035944471856726100) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 16980386013) (lf 103366105989168) (lf 16980386013) (lf 16980386013)) (node (lf 16712016057) (lf 9445777885523826507802) (lf 16712016057) (lf 16712016057))) (node (node (lf 55528357437477) (lf 774706006654812190) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 8486403080700132130846) (lf 565315) (lf 565315)) (node (lf 57731139264549) (lf 127553684439066) (lf 57731139264549) (lf 57731139264549)) (node (lf 140203773386943) (lf 120952453464106) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3375401) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1135001672419401772) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 7379562422871689527354) (lf 13758931085) (lf 13758931085)) (node (lf 1126030764565946594) (lf 140753327095916) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5838725143) (lf 3473749) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 1116999922454822970) (lf 1564839) (lf 1564839)) (node (lf 15101255833) (lf 16577708126) (lf 15101255833) (lf 15101255833)) (node (lf 2056403) (lf 7305793436785970806798) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 3391869) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980123837) (lf 1135024763170685014) (lf 16980123837) (lf 16980123837)) (node (lf 123710025162911) (lf 9395634188) (lf 123710025162911) (lf 123710025162911)) (node (lf 9372081034554964132026) (lf 882793492458635296) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8412526040113757855876) (lf 1008893187278503966) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7822338331541218279556) (lf 7084360464600666636328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705812644005) (lf 11006197796) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926620958785) (lf 1062977062656868394) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221601413) (lf 3326257) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365801) (lf 1008901983371526190) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 9371972915721065496640) (lf 16040714439) (lf 16040714439)) (node (lf 15906676909) (lf 8117306059743079727116) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954929301) (lf 3211615) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639529) (lf 1035935129564659776) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227672) (lf 1044933529236733964) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7852433461) (lf 6936714443421567451156) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843104918) (lf 756688309610414104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 1035953267949748324) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348640) (lf 103363622961166) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067180253) (lf 8117459193125526880288) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10920940892388331929636) (lf 878297596123529256) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729259987013) (lf 8486511172588747358248) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 14898937898) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249050817) (lf 1044957166320730160) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1155211) (lf 3178813) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 900818890849321012) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879364) (lf 9371981940512506298464) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114718415) (lf 7305793435686459179020) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618172539877081226) (lf 3539303) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 1035937874786959432) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119067) (lf 1112511164489383968) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 8117450179329202356244) (lf 2040055) (lf 2040055))) (node (node (lf 12953329823) (lf 963853892469833752) (lf 12953329823) (lf 12953329823)) (node (lf 96716463925156082222497824) (lf 1135043458626453624) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 17248821469) (lf 108861583835156) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513899808129212) (lf 1062939679261065252) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90068884532266470469812234) (lf 1026927928699289640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 876623) (lf 9297969755648862617644) (lf 876623) (lf 876623)) (node (lf 57731273498665) (lf 120958896275516) (lf 57731273498665) (lf 57731273498665)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 954870334929666092) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241755205) (lf 9298023799943902789678) (lf 6241755205) (lf 6241755205)) (node (lf 16712016041) (lf 127558113624156) (lf 16712016041) (lf 16712016041))) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 516119) (lf 900822189384204346) (lf 516119) (lf 516119)) (node (lf 12618104422856248573974) (lf 2023466) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007667) (lf 8191075022739054264334) (lf 1007667) (lf 1007667))) (node (node (lf 14832607373) (lf 3539315) (lf 14832607373) (lf 14832607373)) (node (lf 106115557187757) (lf 1135023663659057236) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690034775) (lf 130853897093168) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389615723) (lf 7231862355198526914592) (lf 8389615723) (lf 8389615723))) (node (node (lf 88255274378863047984037892) (lf 810734803673841694) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 7084324435803647606824) (lf 1614019) (lf 1614019)) (node (lf 59930430971973) (lf 90170691190816) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881518900173848766) (lf 130849266073642) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597587) (lf 3506473) (lf 1597587) (lf 1597587)) (node (lf 61026049810447) (lf 810743599766863918) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 9371810782835944980538) (lf 1695823) (lf 1695823)) (node (lf 68726792429613) (lf 720652909414711308) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546515) (lf 3408215) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 1144021520219095098) (lf 2023591) (lf 2023591)) (node (lf 15101239497) (lf 16577822828) (lf 15101239497) (lf 15101239497)) (node (lf 1728691) (lf 8191345238716696985614) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 3359103) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091053) (lf 1026943869671735392) (lf 16980091053) (lf 16980091053)) (node (lf 140202699579551) (lf 120955675049996) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 1062937480237809696) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6912598055) (lf 1026927928028200990) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 8265006128515753967656) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497435301) (lf 108862657576996) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002361) (lf 1062952873400696880) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1105927) (lf 3473717) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 1035923581135798318) (lf 3288719401) (lf 3288719401)) (node (lf 16040714383) (lf 9371909869724328706120) (lf 16040714383) (lf 16040714383)) (node (lf 9298226494919463764140) (lf 846753699786473484) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780629) (lf 3375457) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 1135014321366990912) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1071955127135223822) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 8560027921910960783380) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 783709907374686232) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 1135032459752079460) (lf 17114341567) (lf 17114341567)) (node (lf 15101321437) (lf 122055320911886) (lf 15101321437) (lf 15101321437)) (node (lf 141304224719069) (lf 9445732852826087604256) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128104447402149) (lf 878304193193394216) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 8486529186987256873000) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777063) (lf 17180917802) (lf 131407277777063) (lf 131407277777063)) (node (lf 17248821441) (lf 7305793462074738245692) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9887797121270128132100) (lf 3326269) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538661720085) (lf 963869285632622644) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509764628) (lf 9150621013826612281444) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140203773255855) (lf 8781532961585907662860) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14832378011) (lf 3178861) (lf 14832378011) (lf 14832378011)) (node (lf 1126004372998078618) (lf 1135017066589290568) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 882803944261713956) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 8191345242015231868948) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 1026904287253135384) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 1144052856904466556) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248821409) (lf 129752305074196) (lf 17248821409) (lf 17248821409)) (node (lf 70927023726687) (lf 8191201135623248773156) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 26941055131661) (lf 1116999921246863400) (lf 26941055131661) (lf 26941055131661)) (node (lf 876635) (lf 7379562415175108132908) (lf 876635) (lf 876635)) (node (lf 66527500738633) (lf 130854501072956) (lf 66527500738633) (lf 66527500738633)) (lf 3260685)))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1008913530458210348) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241755149) (lf 8486529190285791756334) (lf 6241755149) (lf 6241755149)) (node (lf 7449976939) (lf 127558247841886) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147957909) (lf 3162443) (lf 12147957909) (lf 12147957909)) (node (lf 1515699) (lf 963872584167505978) (lf 1515699) (lf 1515699)) (node (lf 14430036119) (lf 13154803780) (lf 14430036119) (lf 14430036119)) (node (lf 2023669) (lf 78068547141646) (lf 2023669) (lf 2023669))) (node (node (lf 990895282853200012) (lf 3424633) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12685107373) (lf 1008923973604081750) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701855) (lf 1062977067421630568) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599019) (lf 8707601881097975398432) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905692598437) (lf 864777999202385950) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 6641611585233067819048) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 107762877497376) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841377) (lf 1044938474622779434) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 864786795295408174) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862223) (lf 9298059838636526469184) (lf 7449862223) (lf 7449862223)) (node (lf 13429720636300764741676) (lf 8117288045344570212364) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7895918115861830975622) (lf 3539287) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 954870336271843392) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 17181892736) (lf 14295834777) (lf 14295834777)) (node (lf 8121131109) (lf 6051225691885624573972) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 3506559) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 1117015862219309152) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 130851279847436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889361469) (lf 8191201133424225517600) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15503515811) (lf 1116999920575774750) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 9298023796645367906344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8707908163813707907236) (lf 129753378816036) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249067257) (lf 1044942872669356080) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 1135002772938129454) (lf 4362477613) (lf 4362477613)) (node (lf 1843401) (lf 9371972920119112007752) (lf 1843401) (lf 1843401)) (node (lf 13503516619794991923246) (lf 846753699786522636) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 954873085252239432) (lf 16711688377) (lf 16711688377)) (node (lf 14967087323) (lf 135800423792672) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 990873288056373268) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362346527) (lf 837753102903230488) (lf 4362346527) (lf 4362346527)) (node (lf 12819226783) (lf 1117019160754192486) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 140747018862606) (lf 17248821471) (lf 17248821471)) (node (lf 141304224522429) (lf 882795691481841700) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 127554691580068) (lf 900827139132686376) (lf 127554691580068) (lf 127554691580068)) (node (lf 1646789) (lf 9371981909726180720680) (lf 1646789) (lf 1646789)) (node (lf 9076870068535266394310) (lf 14764703792) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293443) (lf 8781641074365243818044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 81605370723245044522893318) (lf 3440961) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103916265447589) (lf 1026919680415924276) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804037) (lf 16577036300) (lf 14832804037) (lf 14832804037)) (node (lf 1958125) (lf 8707908114877520871436) (lf 1958125) (lf 1958125))) (node (node (lf 12684845197) (lf 3309933) (lf 12684845197) (lf 12684845197)) (node (lf 68723839311931) (lf 1144024264971190339) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861196) (lf 1071955128611618852) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 13872528070710259515448) (lf 9445777882225291624468) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123708011454617) (lf 1116976279800709144) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 9371810764144247308312) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181475939) (lf 90170288537626) (lf 7181475939) (lf 7181475939)) (node (lf 115457138711704186634747966) (lf 8191237164420267802660) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 59926403964965) (lf 1144021519011135528) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794253) (lf 9298023798844391161900) (lf 1794253) (lf 1794253)) (node (lf 13282128667113555558440) (lf 122058944790596) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 129753983254668) (lf 1035935128222482476) (lf 129753983254668) (lf 129753983254668)) (node (lf 1941709) (lf 7084387492795500675124) (lf 1941709) (lf 1941709)) (node (lf 15906726115) (lf 129757942218856) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230218758660702340) (lf 3293515) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 1026927929907249210) (lf 2023609) (lf 2023609)) (node (lf 16711868629) (lf 16577511494) (lf 16711868629) (lf 16711868629)) (node (lf 2007219) (lf 999877188910448654) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454295) (lf 3539321) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953559221) (lf 1035945571368353878) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664121374) (lf 84671790792716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 999887084515049504) (lf 17114816731) (lf 17114816731))) (node (node (lf 8412526040113757855906) (lf 954849991749959710) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 8412499016312405999656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681061) (lf 127554087092256) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023611969) (lf 1062957271447273514) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 4630683653) (lf 4630683653)) (node (lf 130853629116558) (lf 954858787842981934) (lf 130853629116558) (lf 130853629116558)) (node (lf 1827023) (lf 9150593972437638709312) (lf 1827023) (lf 1827023)) (node (lf 15906726117) (lf 738667307521572876) (lf 15906726117) (lf 15906726117))) (node (node (lf 10330428900450345598996) (lf 3277149) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 1008913531800387648) (lf 4362543145) (lf 4362543145)) (node (lf 16711950489) (lf 135799081615372) (lf 16711950489) (lf 16711950489)) (node (lf 8389566549) (lf 8117288049742616723476) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 3309953) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1135030264486920288) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 87970459942926) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852565098911132447113276) (lf 8117450185926272122912) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1384489) (lf 1144021518340046878) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9150485872852442087464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 12616957994) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 1071965570347876400) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 106507) (lf 3522871) (lf 106507) (lf 106507)) (node (lf 434227) (lf 837768496066019380) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 9298276015816687157320) (lf 14698602707) (lf 14698602707)) (node (lf 17114718443) (lf 1062926485121531916) (lf 17114718443) (lf 17114718443))) (node (node (lf 10404369013426299748362) (lf 3539301) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1531963) (lf 1008916274136809539) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 1112496870838009888) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 7231970434992514236436) (lf 991351) (lf 991351))) (node (node (lf 6509830169) (lf 900803497686532120) (lf 6509830169) (lf 6509830169)) (node (lf 35738221944865) (lf 1144040757645852683) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345490593) (lf 9932455956) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104127525053) (lf 882795691481890852) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 58827831861283) (lf 963877533915988008) (lf 58827831861283) (lf 58827831861283)) (node (lf 647245) (lf 8264925065921484406828) (lf 647245) (lf 647245)) (node (lf 9076870067985174806694) (lf 15972810800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 8560280149878373056580) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7600842271574514024582) (lf 3178821) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424759972) (lf 1116991672963498036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 9933086740) (lf 14295802005) (lf 14295802005)) (node (lf 2105581) (lf 7231790287708884205582) (lf 2105581) (lf 2105581))) (node (node (lf 12684894357) (lf 3244399) (lf 12684894357) (lf 12684894357)) (node (lf 35738221977645) (lf 1008922874092453972) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832853205) (lf 122057803939882) (lf 14832853205) (lf 14832853205)) (node (lf 16712114409) (lf 1071941381091835930) (lf 16712114409) (lf 16712114409))) (node (node (lf 11208532131) (lf 1143997877564981272) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151776) (lf 7895981169550786134046) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15504007331) (lf 107762474844186) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985951) (lf 8560289139485441769508) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 33538393350181) (lf 878300894926897196) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925327) (lf 9371909854331165917228) (lf 1925327) (lf 1925327)) (node (lf 16712016103) (lf 140750642741316) (lf 16712016103) (lf 16712016103)) (lf 3227925))))) (node (node (node (node (node (lf 286725) (lf 3473689) (lf 286725) (lf 286725)) (node (lf 59926672416781) (lf 900814492802809900) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794187) (lf 9150422825756193669166) (lf 1794187) (lf 1794187)) (node (lf 15638241449) (lf 130855172161606) (lf 15638241449) (lf 15638241449))) (node (node (lf 1204243) (lf 3342661) (lf 1204243) (lf 1204243)) (node (lf 466967) (lf 1144021519816441908) (lf 466967) (lf 466967)) (node (lf 1761367) (lf 16577200160) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 9445426598155821203470) (lf 958547) (lf 958547))) (node (node (lf 12684796045) (lf 3482023) (lf 12684796045) (lf 12684796045)) (node (lf 11658900736126696767532) (lf 1035944475614822484) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16980353237) (lf 135804450734128) (lf 16980353237) (lf 16980353237)) (node (lf 9445854497302812360888) (lf 738678302637850656) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 55528894308389) (lf 878296495940796446) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 9371846796239801221150) (lf 581699) (lf 581699)) (node (lf 59930162520133) (lf 129752707727386) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106334) (lf 122052099309610) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3408169) (lf 1335435) (lf 1335435)) (node (lf 26941189349391) (lf 1135014320024813612) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906611405) (lf 8265006138411358617658) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 140753461313646) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 3490133) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 1135009370007896122) (lf 1564823) (lf 1564823)) (node (lf 16711868617) (lf 15570722920) (lf 16711868617) (lf 16711868617)) (node (lf 2056371) (lf 8560172033800502018062) (lf 2056371) (lf 2056371))) (node (node (lf 86441664369572614550765582) (lf 3416479) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058221) (lf 1135024766928781398) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862815) (lf 103363488743436) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 990879885126139936) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 1008893184392585246) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 7084387486198430908456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 11006246948) (lf 128108474179749) (lf 128108474179749)) (node (lf 14167680482238421467232) (lf 1071984262045827114) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 1008913530592428078) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893165199) (lf 9371981922920320254016) (lf 13893165199) (lf 13893165199)) (node (lf 16980484301) (lf 8560027917512914272268) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 3277151) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 1116998270033264704) (lf 8120639513) (lf 8120639513)) (node (lf 1117010369560772760) (lf 1062947927746248716) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980582645) (lf 7231862348601457147924) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104910) (lf 878294296514854936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 1035953271707844708) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450695200) (lf 107761669537806) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180221) (lf 8560280130087163756576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10920940896786378440740) (lf 810740301231980584) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 180324806475844) (lf 9150593959243499175976) (lf 180324806475844) (lf 180324806475844)) (node (lf 108203214755541699262988326) (lf 15570108458) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224555201) (lf 1062971565098647600) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1171595) (lf 3244349) (lf 1171595) (lf 1171595)) (node (lf 1466515) (lf 900827139937992756) (lf 1466515) (lf 1466515)) (node (lf 12544200348022960848916) (lf 9298276029010826690656) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114718383) (lf 8117450174931155845132) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805797013) (lf 3178857) (lf 10805797013) (lf 10805797013)) (node (lf 1126004373065261234) (lf 1035937878545055816) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675162) (lf 1112518861070893088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 8560172037099036901396) (lf 2089207) (lf 2089207))) (node (node (lf 15100813471) (lf 963877532842246168) (lf 15100813471) (lf 15100813471)) (node (lf 96718788228421268288241712) (lf 1144050654123114616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101304993) (lf 120956211920916) (lf 15101304993) (lf 15101304993)) (node (lf 9335178535360133824700) (lf 1071946878650023972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1417261) (lf 1035920282600914984) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 7084387488397454164012) (lf 647179) (lf 647179)) (node (lf 66527500755017) (lf 122058407919676) (lf 66527500755017) (lf 66527500755017)) (lf 3178765)))) (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 963864887586111532) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315497029) (lf 9371810776238875213870) (lf 7315497029) (lf 7315497029)) (node (lf 15638012073) (lf 129757136912476) (lf 15638012073) (lf 15638012073))) (node (node (lf 46732801155093) (lf 3293511) (lf 46732801155093) (lf 46732801155093)) (node (lf 319511) (lf 900827140340645946) (lf 319511) (lf 319511)) (node (lf 14967038163) (lf 1466416) (lf 14967038163) (lf 14967038163)) (node (lf 811091) (lf 738668407033200654) (lf 811091) (lf 811091))) (node (node (lf 846764701211852940) (lf 3252619) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12953559227) (lf 1135023667417153620) (lf 12953559227) (lf 12953559227)) (node (lf 53332690001999) (lf 882808889044140092) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389615675) (lf 8117306070738196004896) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414894044026257412) (lf 878300893987373086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 7895981175048344272936) (lf 1630403) (lf 1630403)) (node (lf 59930430971941) (lf 10737762336) (lf 59930430971941) (lf 59930430971941)) (node (lf 9408965512754617893054) (lf 882808885621522474) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 878300895061114926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6375989319) (lf 9371846811632964010042) (lf 6375989319) (lf 6375989319)) (node (lf 59930162339885) (lf 6936696424625011425292) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14429642899) (lf 3424599) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 900825487919087680) (lf 2023575) (lf 2023575)) (node (lf 16711950549) (lf 15973376110) (lf 16711950549) (lf 16711950549)) (node (lf 9224480056518695862450) (lf 8781695092272004923406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326807) (lf 3383707) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697964) (lf 1026943873429831776) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194702) (lf 122055186694156) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889558125) (lf 1071944679626768416) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11745435815) (lf 1035914785042776094) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 8412580081105698816040) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134705543946405) (lf 120957285662756) (lf 134705543946405) (lf 134705543946405)) (node (lf 17249067261) (lf 891820483057057840) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4764852231) (lf 3506485) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 1035935128356700206) (lf 4362477615) (lf 4362477615)) (node (lf 1843407) (lf 9371954905720602493000) (lf 1843407) (lf 1843407)) (node (lf 1957999) (lf 882782497342308364) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 3408225) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 1144019867797536832) (lf 16711622837) (lf 16711622837)) (node (lf 6376104027) (lf 135799618535444) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 81367082024980) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214846489) (lf 878297595049787416) (lf 2214846489) (lf 2214846489)) (node (lf 12819325103) (lf 1135032463510175844) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 127552879132686) (lf 15101321437) (lf 15101321437)) (node (lf 141304224719037) (lf 8707908125872637149216) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 128105521160357) (lf 864783496760524840) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646791) (lf 9150611973642008690728) (lf 1646791) (lf 1646791)) (node (lf 128108608413863) (lf 12616958000) (lf 128108608413863) (lf 128108608413863)) (node (lf 9482770506747171569856) (lf 8560172059089269456956) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 918828891447050372) (lf 3350935) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 963877534721294388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804051) (lf 9372081021903331885156) (lf 14832804051) (lf 14832804051)) (node (lf 9372022478413690945710) (lf 8191345237617185357836) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094669) (lf 3195245) (lf 10403094669) (lf 10403094669)) (node (lf 1548349) (lf 1135017070347386952) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 1112496871106445348) (lf 68725718556749) (lf 68725718556749)) (node (lf 70926621024313) (lf 8560280123490093989908) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12953329817) (lf 1026927927625547800) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744801) (lf 9150395792063801491480) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821409) (lf 130851816718356) (lf 17248821409) (lf 17248821409)) (node (lf 70927023726655) (lf 8560136017098110894116) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 59926672416811) (lf 1134999474403246120) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291233317385855844362) (lf 8265006130714777223212) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 66527500738601) (lf 140750105870396) (lf 66527500738601) (lf 66527500738601)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 1026915282369413164) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315496973) (lf 9150611976940543574062) (lf 7315496973) (lf 7315496973)) (node (lf 7315742763) (lf 129757271130206) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295441557) (lf 3195211) (lf 14295441557) (lf 14295441557)) (node (lf 1564857) (lf 963877535123947578) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 16577495108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 882783596853936142) (lf 2056437) (lf 2056437))) (node (node (lf 990895282450497676) (lf 3449251) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139100906021037) (lf 1008923977362178134) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 1153049059969204328) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599003) (lf 87964151791648) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229469349) (lf 878307491057238046) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 7084333443002902364200) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 108862389141536) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023841345) (lf 1062952873400696874) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 2483134469) (lf 2483134469)) (node (lf 131404458745999) (lf 878307492130979886) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989263) (lf 9371846814931498893376) (lf 6375989263) (lf 6375989263)) (node (lf 13429788191944845393964) (lf 8560009903114404757516) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1253401) (lf 3178845) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 963875882702389312) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 806232303625043980) (lf 16711852185) (lf 16711852185)) (node (lf 8121131093) (lf 6051252713483388846100) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 3178881) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 1117015865977405536) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 140746884644876) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727329366109) (lf 8560136014899087638560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15503581351) (lf 1134993976845107230) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 9371810772940340330536) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003056068993060733092) (lf 130852890460196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304358969537) (lf 1071964470836232240) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 4362477609) (lf 1135014320159031342) (lf 4362477609) (lf 4362477609)) (node (lf 123159128408264) (lf 9150620998433449492552) (lf 123159128408264) (lf 123159128408264)) (node (lf 13503584176538449985582) (lf 882782497342357516) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10404224882845061103626) (lf 3539297) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416524441) (lf 963880280748900424) (lf 12416524441) (lf 12416524441)) (node (lf 14832853203) (lf 87964353167392) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 999880487445331988) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509830175) (lf 878304192119652376) (lf 6509830175) (lf 6509830175)) (node (lf 17114325167) (lf 1117019164512288870) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 84672327663636) (lf 15101321377) (lf 15101321377)) (node (lf 139104664527069) (lf 1062939679261016100) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127555698237606) (lf 954855489308098600) (lf 127555698237606) (lf 127555698237606)) (node (lf 15638012101) (lf 9298275998224501112872) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 14898937904) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 8707908141265799938108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 927828394254614662) (lf 3506497) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101716973625493) (lf 1026927929504596020) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 12013649934) (lf 16443482325) (lf 16443482325)) (node (lf 1958121) (lf 5903624714399380570126) (lf 1958121) (lf 1958121))) (node (node (lf 14832328845) (lf 3342701) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 1144024269602144328) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839492372788973043788) (lf 1153019921904435236) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 13872496543863466164280) (lf 8191075029336124031002) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1008911880453079192) (lf 1116999920173121560) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 869299194305118368) (lf 8486403077401597247512) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023779) (lf 10335109146) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634616894) (lf 8560172045895129923620) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33538124898317) (lf 783720902490964012) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679499) (lf 9371810775139363586092) (lf 1679499) (lf 1679499)) (node (lf 13282196222757367775272) (lf 127556503011396) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 129754989961356) (lf 1116987274916986924) (lf 129754989961356) (lf 129754989961356)) (node (lf 1679501) (lf 9297996781644673400884) (lf 1679501) (lf 1679501)) (node (lf 16846266603) (lf 130857453863016) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1035930178205564986) (lf 1564851) (lf 1564851)) (node (lf 14430150809) (lf 14765416540) (lf 14430150809) (lf 14430150809)) (node (lf 2056439) (lf 1071934784022118414) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 3187075) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472885) (lf 1035945575126450262) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862875) (lf 87970325725196) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816699) (lf 1071944679626719264) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412490009117514285188) (lf 954870333990141982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 9150368779262130241576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 125909316706469) (lf 129753110380576) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590881) (lf 1071964470836232234) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 4630814725) (lf 4630814725)) (node (lf 130854635823246) (lf 954870335063883822) (lf 130854635823246) (lf 130854635823246)) (node (lf 1958095) (lf 9298167925027583557696) (lf 1958095) (lf 1958095)) (node (lf 16980484331) (lf 738667307924226060) (lf 16980484331) (lf 16980484331))) (node (node (lf 1261038683667218452) (lf 3293533) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543129) (lf 1026926277485690944) (lf 4362543129) (lf 4362543129)) (node (lf 16711753881) (lf 98415686320140) (lf 16711753881) (lf 16711753881)) (node (lf 8389566517) (lf 8191075026037589147668) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592719) (lf 107213658325003) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 1144037459983581280) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 90169483231246) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768237) (lf 8560172043696106668064) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 57727649128485) (lf 774711504212951080) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 9298059825442386935848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273482311) (lf 13153894442) (lf 57731273482311) (lf 57731273482311)) (node (lf 17249050873) (lf 999920069864292400) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 122891) (lf 3359035) (lf 122891) (lf 122891)) (node (lf 483379) (lf 878304193998700596) (lf 483379) (lf 483379)) (node (lf 8043744303020015894674) (lf 9372081006510169096264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 1071933684510490636) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671579283) (lf 3359079) (lf 10671579283) (lf 10671579283)) (node (lf 33539064422427) (lf 1008916280780783688) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846151899) (lf 990890335050367008) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 7305757411287486660628) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293657) (lf 900827138058944536) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567473) (lf 1144040758518464614) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843421) (lf 9932505108) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131228) (lf 990882084149395492) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 90067113590792198824411146) (lf 1008898684836642856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 745549) (lf 9371729710346070769708) (lf 745549) (lf 745549)) (node (lf 1908841) (lf 17180917808) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 8707908145663846449220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2214715405) (lf 3195205) (lf 2214715405) (lf 2214715405)) (node (lf 9002857885867424759956) (lf 1116999922052169780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 12013748250) (lf 16443416725) (lf 16443416725)) (node (lf 2105577) (lf 8117234003248553295886) (lf 2105577) (lf 2105577))) (node (node (lf 14832378005) (lf 3260783) (lf 14832378005) (lf 14832378005)) (node (lf 68723839311925) (lf 1008922877850550356) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353243) (lf 127555362160682) (lf 16980353243) (lf 16980353243)) (node (lf 16712114361) (lf 891797393312710682) (lf 16712114361) (lf 16712114361))) (node (node (lf 15235063971) (lf 1144021517937393688) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231119008) (lf 8264916051025648255006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8634112179769926238370) (lf 108861986488346) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358887647) (lf 9445795905419894161444) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 26941055082509) (lf 837764098019508268) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695883) (lf 9371954890327439704108) (lf 1695883) (lf 1695883)) (node (lf 15638257865) (lf 120959567364166) (lf 15638257865) (lf 15638257865)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p40747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9400b82cf05b602741fb8029214e25c458e808f094e12441d28ae5215735ac6b190a9878a3592853c025002e0b3c16d809d05aa0a5c14a806903563a3c2dd90a7201f128c807895514921c64176500f811e403a853c29b052e0a5420383ff00d2019c54a82ed0e3e14bc29c85570281403e14b829500d2129c25189eb15b62a343ce82ed0e3e2bca747c2db05aa2adc4ac84a7011e2abc4f5c5eb1ad516ee362825d05b61bfc16a82b307ee00a400b833305e20a4c42987e5108e09c4137808f0302060c0c38965129225b425384a3074a292432585ba891b071403489eb0dca429c4ef900f139e3a3c3ce86c713e61c1c3898295052e0acc16d82cf0f161e241768945138e142c33386611396057c12e89c313ce0ccc37081ad091a276c24e852d13ae260404780a1017a401e14990071001123637080a30526216c3f088b31fee12344eb83ad0966274a807d0a713be1b940348027003a0b5438386970d3a1ac436486c70d961b344f189ef13ae271c3ca825d13e60d343c5878905da142c33386611396279c0dd870f0dc215cc158809f0926276c22c900f1fed429e37283f70052009400b84bd095e12e44a289d7074a274c85389cf05aa1c1c36486cd13c6271c04e8397011e358a853c4bd128a12e44e98017095e275c25189db01461b8c22c83f700520e9415f815b018220043f288ab091615ac6ce83c51b2942960db86630bb5428e402891710e942863638706a13f029c3c5509d864a045284dca17047d426635382b0a12f0b0c0e480c1212b20ac4838806a1273f943f188e4a123009400e8493025e02d2847cb1516620eb456d40a7880e0ffc03480670052009c00e80170a62029c0b48140a11b1b5c140508b80d201940128017063a0274088508980d2019c4ba89b3029e366c843cd3d210b04946b9508380d2019c69c8d69024a355a840c3f7002e00a41d38afd165a29c456d8397030e36aa838c1410a6141be05a82b0a0db06ec15850678fc2202282acb6320962a8a829c52d02953d9e59a840707fe2b1c81687a30dce2d8c38987870f120d642984f5984c61b9c38f86ae942f285c0c2818314e9285e50b818713f53a4e55f818514053a46130827c8503098414041c5a0a60712747c9ef139e1e8c4ef4a4992d225e43d18958838b19dc33d83db00ca009c00b81c50c0641b400b8027033e3a3c4e18a4920aa27da747c017004e067c0328e91137e419c747820103d207fc7294e91849a3a42747c0671d263a3c1158f589d27089c1148e929d23005c013819f07ee00a41d3806720ce285c83790711d2208b47b350719ba2164c6ed506f9f163d4c2c98f82a0cf019483341c5a0de19ec1ed85df00ca27ac3088a51035241c450f8245038a419e833907da0f23e2c1068e4aa0f307cc0fa8e5c838b27ac5288a1f048a06a40348027002e06040cd81c504c220943f2885f20f241f40ed8aa305ca412c7f8834720ff2d8c5b38797158d41f60328f8b1c9641ee1078f80a0f3287c528832b06220c745b18aa3158e1c3c7fc5077867641d60ed90738e1e0b8612f82e0a0e3019410f821d05de06040cc8a7d04ba0adc0e388270fb6212413786bf065a2d8a837c67b00ca009c00b85fd0bf62944834906d843e0874835c327034141a65a489eb004e005c0cf8a1f030a0914833c06520cb3d9471f81fb1ea5418e0328027002e087c10e81a106360ca456390618f462d8a82fc21d0636068282ec0671a9237041138dd2a0a719dc829505b830a070a82cc1c911be24bc4125057882e07ec30b8636a0ab061411f505380ce08f2828c92f1155413e3898788847f01946908da503f636d211ec23d054a08fa826d04d012105f60be81baa09b220c3ffc9010ffd09ee130827a8ed31da434b8764a097098c38c82eaa093098c17250478da21d9a822c33506d60a4c2dad00710e10e062da86990b750df61c0829706f9410e5db8bad0f322eca820c6d50b611ef63de834d0f1540fe16b81d6a07b010c7fe503b89220eea475c8850bea1f5e3eb88eaa073019410a842b008601ba81bc8f11103243c440503585a2075c819c2a506f140c6371848c9fdf01147f7423184620a4c420891710ad0ef61c783bca05f0194022842500dd40b65b38b350f3a2b1a0ecc1b10bb507560ea829903b1029e05480a70a62101c018502b80ce01e2814c5e70be6279a813c9d30bd22b92056c41f00ca10ec1c78055077600c422b8ffb00ee02b406f83550a4a059c0a24ffd80ca3ff20f0c06303c1409648f8830a047103c2c68634a04313d480fc7ed203b240445e501b870a103c2c9803f073920e63eb8838a033186c2055017910a2086465882090672484419501589c2102a809c61904520782808c03f037e16440c6500f8d2622b4806c9271215222648f8888a017185c31a50098526211c803c92f10a54016418891f0fcd3fd61ac87131fe91fce48f87f2a007247c4065001901e24843fa4fff91ea232c3f74ffd883e01ba40fc90f103d3fee220807891a723544694ff98666097c0ed82f305c13fde22c84889feb1b9c29387b10f153fce1a982ec9fe30d4c38f82e89fdf10941d34fed866e05641b54feb8dce19ac7f4c1b70bb93f9e15a825d03120bf41374c618dc21b8c6304c0786660cd46034367856a0bc41b34fe58ae61712378c6dd0de12dbe15a82bf16dd) (ReplayFast.packedGroup 6 0x228c7fb827108d20bbc178853d20922a62572c6e315662aec4ac84590d8a023c05180bf1002200c3f287db1156228c7fb853d08d129062da84b309720b6c37f82d50532123413482890dca07145728a40a1672c544014ae5804e005c85c8577079642ba520c487004a005c134809d05360a5c01381a1148242cc5728661215b0a6414b87890d46175a572c40707fe01a4033852f02962b943ce8afd215a2692572cb11215a26ea520c025002e09a404e8ab312b22afc4d5c08f030e356a2dac2db05aa0a6414b829504d20a2437184870dca12340e283ff0052009c00e80170776290425790b5014616d485889ab158642e40d090bd157d26ae1ff801d00520eec14d8299052e101c034806715ca14bc0a589ab21722cc43ce8b5ea17315dc2ec49ab84d2009c00b81a1135617c45a8879d165926ae03480671a9e361470a8db3024a061c4d54ae585320a5c14a82b704ba01a45468b3102be1e8c0608b5910021c4c3f282ed0f12214c54f8667066629340d48292951b19842ed45b5856e09740348aaf15b61e8c3ce815f15da2bcc38982ed0f122a34330866706660bc45728a390356092c14985b506c942d624383ff003a00a41dd8959149225a44ae879d12fa1c4c3c4866112e242c62f590a9875a380a520c289090e005c16d8269004a027452084c2a01f21cc58ac927109129062b5806900ca28f62af811093d71c7c3c5496185360a5c0348067029a05440a0899c8b7706ac0d48b05214a28f2148c7e510a60a4a144c6e5038a0ffc1fb8029004a007400b900f0e0e0b6c1678289095e128c25c809d074a2be4536896507762b5c146c08f21550a260e286e5201e1c1c2dd828d05120b3c16d82d505660a5c24682910966129c57c8a6d156e259458a86c5011e42c43d1879d02be0bc45928b2904e21c4c42487890fb6199c439896085230714372900f0e0e16ec147828d059e0b6c16a82b3052e1234148849d14da2adc4b28b1515ae42c43d1879d02be0bc45928b290e261e24333866114822c7412585eb06ca072443a8829922e20a2148c6e50e0e0b3c16d829b052e0fdc03480670052009400b809d09860e941488a7115fa25a456d808f014235ac6b189eb13490a46372870705b6130c16782d505360a5c034806721720a4453089510f3a0284542905313190a4600b83f700520e9401286e50e0e0b3c16d809d05aa0a6c14b806900ce0a445598959155e023c05090c1132927ae854814a8523005c1fb8029074a00943728707059e0b6c04e8291051e0a3414d829700d2019c3ce90b5014227ac4ce9053162142d63ce82db05660a5c14a86e500d242d44ae897d0bd61c4c17687890f1625543278667091e14b44a686af12820bc4125857102b20d942e28871218724bc46f49eb80d2019c050808f13d62bcc4dd90c1829635ac6b190a9892242a24f5c7130f121e2c296899913d619844d750b9804a005c04e840707ee01a40338a490a12028484090b7011e42e456589b70f3a052c2968b6aa16f2c343d18ab2a1032a043d18a60a01f12340e2840707ee1b2436386cb0d9a403c5348a6d14ea2a0425384a314ca29c428485f109da3832807c0270d9a005c36481a10d961b1c24681c5080e0fdc012900f094e128c2558509013a420485b90bf96022b4c85ec187217717c46d950b7a16e061c4b68b4d011e42e62768d66a16f3a3c4b6897912ba13b42f88f78a14f25f43ca8978a0db009c00e87890f16199c330849320d9403e01386cd002e1b240d086cb0d8e1a5c372848d038a101c1fb8af916322c940c3900f162a14243d1879509da2adc5948f79069a17943c486611639403e3648b19030e1b2c57c80270d9a005c0d08025097a02744b28e8f811e356a2ddc6e5091a0a5c15982d505b63a3c2dd849d095e2adc4b290b1162a0ccc17887a30f3a057c5928b2901821c4c40287890fba199c43a8961a01e29022ddc48d1d1e0b6c16a82b3052e0a5437280690b76258457c8ab309462bf43d1879d02be2c3458880c10e26201417687890fba2a44333887506660bc451e900f84960d92747c2cf05b60b541598297052a1b94034895114c229b42518a710f461e740af8a81150a0304389880105da1e243f28a5d0cce1984429825f066628b453c81a918fb1b8414945bb804a005c16782db013a16ec37090b5011e31f22ddc2d505320a5c24681c500ce429c7478ab7216216ec0d490b914813a3e0e2848d214e3a3c85a808f004a005c16782db013a1bfc16a83f70052009c25383a5201e2abc6b585f1157e15dc857c5b70b6219140cd500f802e007416d84a70946071424690a71d1e42d404786c5004a0b3c04e82b305360a6414b86e507fe01a40338029201e1a8c2ec85d72076052c85b8661215d42de84189a4a15f1e8c3ce90b70e322daa853ce8f004a005c16782db013a0a6c14b806900ce429c0a590aea01f0a5c14a806905da128c0e2848d1d1e42d404786c505660a64033900f216e2a642dd81a9148a42e63318242a16f09743ce815f155602f4178880904e21f84427500f852e1b9480750b585b60b5414b86e512b225c44b284a3216725a4524879d12fa1c4c807c6610f113a3e0128017059e0b6c04e82d5052e0a5403481ab1d1e16ec80790b1852e0a540348a9505da1c7c38c8b290f2e2c92857c971135e42b60479082a14f)) (q (ReplayFast.packedGroup 6 0x2d2436b809504fe0c741958ac716c61e8c3cb8b3516ce12940b886e716420eec06990b105562a345aa495d8bd62d5432185770b6121de00b83f700520f0c1d28b0900d202dc26384cb12ba21dc6c28dc71bee38342318d6b1fba37a439a82df20a93f760328d311b8e0c9c13c8a1f03e636ca43bc0b70786131c265895d002e0fdc01483a5161216ec5a486d70bd62d542bb85b70b6206643218a1f16c621dc7d0c2c300d201940888117029a059c0b982ef13662b1c19b80a11ef30944766c3651d93428c0604e8f922e20124aec06900ce158c4ae4877816e01a40338065011a09e443b811512bb153484480b1028521de161814d02ce05cc06189b3158e202419b825106020d943f088768627098436c831305920c7404d827e8aff0d1c172431385120714246831309322c842568ae907fe007401483bb002e12c44ba90b116aa1ba437180a30db2009c563857f16ce1e5c19c8b63214a140452881a9049625743b1875f0652190c50f8b49033e061485d495d8dd20b0c35187190bb22a8c14c825f0526214c3f28801104a02fc0e0808d03020a022bfc289038a123424c8b21095a2ba41ff801d00520eec8588b550dd215fc33087890d4617522bfc6e9054a2a32189c6d904c20a242468b3506262c84375849b093e116c57489750afe2b1c81687a302be2d8c38986af12ba0d5c1ac8a51136606a412580a1212e17ac2f88b550aee2d224aec6eb15221e244d986610cce02845aa8a51035617ac12590968aff123414483131642127c4ba82c30dd62cd436c8261038a0b244ae8b630f2a2d9c1a6906d0e3e2a8c54889b30142054c06088010fca214c63e878d0cc2199c5aa8a510dc215fa63ec71f15462a444d9833d04be1a8c375849109261e0c2ea82b116aa069c63e4a9180d2019c058905292bb0b2436c8261004e005c548431385122cd436c8261091a0714013801706260b244ae8b670f2a2d8c548c31f04fa09fc23c87691493190c324819e8aff097c16182c904c206a419d829310a621543f287db100221842bf837b04fe053404680bc92bb0d34458c31d0e570b241bc457f86760bbc18f831b16c641d450f4313890e2cd436c826107fe00a400e8ac7205a3d9c3d186610cce2d8c5aa83c114a21c4c0d583350afe1cac4ba8099096a09fc574832906260eb42f58a1f1546076c7d0472b8cce294419a866116aa06ac38982bd0dc62cd403480a302be030440087e510a63fcc149825f154515fe15e86e3166a09840348297059a0bb44ba8aa30146057c12f84098526214c3f2828d90020302144c48d038a0ffc014801d0dca0a24243828d0b6a102425986cb095e0eec532870714e20a6416a90b114c229e43ce85db0cc22a12204c1c50b6a0a3414484870dca123420383ff00d2019c3958a7108121b24383829705360b5453090810f3a2a1432187130ebe1d843c5810520e110262da8a7114d2121c0148025080e117c3728409004e29d44ae84bf12a2028c4588707052a0a5c16a8a6121021e7454287130d5e1e24330857e91631b8c37286970d8e42045408795150a0d343c4878b0c9e19842858a791fee06ac2f28fe51162290648388e292bb16d453a802907ee005c1d48a7114d21b9420384c314ca0b6c2f883970e0e1b1c540850909da3f72395c5b514d2121c1ff83f70052007400b84b907760e9453290b114f21cac2dd8a748e571b9436490b905321c1a2ddc5f1072e37da2dac6e50d9a0b3c383428d8512121c372848d038a0ffc1fb8029004e009400e801704d216d438386c90d960ea40d085bb097a12e404e83bb217e1cac4b6828d15c11cae0c38f771d1e25722ddc02704d2005c0e286e50b6a1c1c36481a10d961b1c358869d0d2e123415b825d05121b8c0348a410e5616ec5868b010f2a061c588834d05da1e24548864f0cc20be4582826f0356179484988508b77071424682890dca16d438386b10d921b1c365802704d2005c0d0872b14820fdc01483a90d3a1a5c243801d0b762d343ca8b51069a1e243c586610cce029c0dd82b121220dfa2ddc3f7080e142424386e5030e3ddc2dd84bf15da1e54579834d213d16ee0c382b704d2009400b809d0b7625e485384ed069a1e247bc85e50cc225c22ddc25d0dc6028c04782731d92211c29e87e50b751cae1fb84070a1200a400b83a9056e09a412e86e3004a2bf45968b3908b2061c7bb8adb097e02744b4808f04e63b247668ec7108e1cac2c18908948300a41fb801707520adc12e8a41216a2bf45968b39030e0bfc13788490fb6200c7bb8adb097e2924051808f017d42d6520802907ee005c1d482b70f4642dc5a68187216a292425f8aed1eef17c41cb8f76a16b0974051808f02be09cc85980bc95cb249c4014a4187ee101c2848029002e0ea4134802515662aec55f8acb030e13b47b98397155e12fc04e8a49011e3b22484c7e512121a4a2ddc8ab1fed16d614484870052009420385b50966117c25c82db0dfe0b5414d8297052a123415b86e5038a10241ff806900ce009c00e8a4107822b942dd8a4912d21e744be87130d5e1e2c2bf85310c8605043af8961820a1d822ddc297052a0adc12e86e300d2028c85a8afd0b76258485b879d01822c4440087130fca0bb44298a9106660a4a85ac0a304ba1b8c03484590d8a023c05f880110061f943ed88ab1092) (q (ReplayFast.packedGroup 6 0xd3441e80a71e2615047be4c7d864231f27b3c40707ee00a400b84750a1212ec1d24c7d851229245b18313158e1e8c2af8b3494931234144831114fa0c4c4ae82b704ba01a403385050a0e2cd458486c514920bbc1928319065a2b1c8168aa3143e0ccc0c1825104de21243ed887306ca05644d980a916ab0d640a04a4985120c4c246831114fa2574034904b15462924178837d158d29261448069091a0c4453e831312ba0194087808d0a0e2c24362850509d20adc12e8271109e1f84453846908b22c84254814692bb0adc12e806900ca05342b18105166a29240b1816f13662b1c3d1833704ae2d8c283904b16122a8c36282f106ca21cc3ed884904de06040c1895c9493158c59a8105029a13a415b806900ce25d4524808f1612141c5b187950f462d9c563834d02ca41244d98aa301420be46bd80c11a8a049440585450fc6235a524c563166a03fc082806914922d8c3ca87a316ce2b1c1a6904915460be46b04a4992ea04142b1814d056e097403480650a0e412c58484c515461b1452489b3014202f440187db109209c413982f7030225760c38a1f1692192c110414787fe0fdc22b414382860a9c0a3483d8bd617c45aa8b4908ff15dc82a431380d201941898111107a0c4c144831114fa12340e2806900ca009c00b847d08fe31f45748fa1022a3d9c19686c3143e066c5a4818312ba36ca7d0ca7d16c61afc7b34f77869a0dfa7b3c08d056e0974034806700ca045404b82ef12ea09c442487db100602fc04f80a301422c844d98499028216ec1a5902c98fb023441e8313091a0a241888a7d056e09740348065096a126c4ba8b21022a028c1778c7d064a2d8c35f82711e6b3cd44244c7d896a25d42568b3509362b1c0af8c7c907b0c4c246828906223ddc53e82b716121b14548808d04ba01940348025002e04541778271108e1f9441e8fa116c60c94563832d143e094418c8aa30666027425484bb1ece193c816905316aa06ac3338a5103b608ba829c06900ca009400b809d097612a408a83251ece19848164fa194fa2c24362825d00d20194012801702220454046809d05de12ec2548271166a2c8442784ed08b21f8445384689eef0a241888a7d16121b14189848d056e09740e283f700d201940148025002e2ba41d28f771f422d8c82985eb16aa1ba42bb90550d2e1a740888115011a027406782ef04e2213c3f088a720ba129459a87950f462d9c563834d20d941763748ae907fe00a400e8b2107761164852846b14a20f1482e5055804e005c857505380ce01946ce8d4f00fe34c27d0c1c5091a0a241888b0915d2005c1fb8029074a3ddc1898a7d00d2019401386cf12ba04541968a1f0336060c6d94a9180d20194088431386220a2424681c507ee00a400b8313166a2a447d0849f09522c2457483a51eee3fcc5b187a302de2b1a7f9c6cf0c8616c47eec6a30ebd3dde53e8027002e2d240d081871eed3e865488289091a0c441898b3502de2b1c8168f670f462d8c333871314a219d43af86cf20c641a27bcc4b508ad2a46144848d06220c4c59a814d080e0ffc033806512ea2a442628b2118fa05944d985310a2634bc6a680811bad31f659080a3166a2b1c8168f670f4619843338b6316aa294438986d10356092c3af90970c8617945a44a9185121234188831312ea2cd40a68a7d00d201940128017149226cc0508a9118fa2b1c3d1833716c61c4c7bc81170ec611fc04e4f79856e0bbc1968f79143d31f653e8027002e31f41908a1f0336060c77bc2531b4d31f61ff83f700d201940128017022e027424d8456952326cc59a840707fe01a45b3902d0a6a1e5428a8b63064a412c3b48aa30c92379c17b8a1e9493059481685bb86b22a42189ca7d029a0adc034817102ce05cc4ba89b3158e095c0508337018220143ee887506ca0bbc17882ff20a90c46144848d00d2019463e83110222045c193832b063a287c5b18ac70f462cd40b88fa112e90c4663e82890b762ba41898261091a101c1fb8027002e0c442b181050a121b4c13f8283059240b43898a490ec10c460348065021e21dc177832706560c4418e84bb0942153450f8b6315462b1c4ba8b2104a20af4199879701462d9c77b89b302a23b3277bc06900ce0d640a34c7d851216ec574831316121234046809512ea0b0c63e84e9021603fc77b84a10a0a2c845b1845901461af423488a31e6b1f6c40180be9def101c1fb8069004e005c59a85090da6412c5518ef7158e40b40af87130ec219243218a1f1692067c17981851e153bde59a840707fe01a4164837b069a0d2c5b38535136614540a98f351dee0b7c78e4c7d891a0a2404a8975058602342dd8ae906262c2413081c5080e0ffc03480671fba053407e856b166a13147f982c902ca26cc05080c310021f9442990531a8a35ec6f28073024a13b45288de716c60d2429a8c7d20e31b4c3b15053966a0984034905316c61e5439a8b671b02370c7f882df1545414e4d98b35080e0ffc03486d320961d8c551871316ce14d428a8d8305be37127f9cb35158e40b43d18b630da61c4c3b14fdd80d2019408a832b063a2d8c56387a308aa2cd243cc7e310f121de20383f700d20194088810f065614222ddc289038a123418988770b7625d2546c55f0a1116ee166801707ee00a41e183a5161209841ff801d0b76) (ReplayFast.packedGroup 6 0xbf441e41cb814e0c4c38981e700d21e944e781cb14c219ac41e82ef05ee412c544466b8dce177c2f485ef15862afc2b8c6610aee175c152878883970b1438986e70dba101c1ff82610da61d7c31386431d262afc2f786b50dee244c3ed88d90b2a15c42b986af158619843c4878706b2123c29841c5847e029c0e5866b038a1e7c18e8aab142e29541a686e712ba0b140e582ef1252097435c8183107a09bc2f4830f108e2d6455387e50cc2076c19d885f0f121c2417041c5814e19ac555895d047e072c17786ed063a24a441e85f30bde0edc56d8b2d098a1b541d081c4876f1b9c2ef85f30bd217bc56d8b31165a19842bb83b70ba92aae5248b3f0f262ce2524c79f0f322daa50bc06720c506ee013801d0cc2199c0dd466b814e08fc19281ca85131bdc34285c4839701a403282890f3e1e640e589ef13e6292408b41cb85121e7c3cc857f03962a9c555834d0cd5072e144879f0f32072a335c6e703ce019401380170ed21c4c32187630f12067c36986610ce2285c33585e90bde2d12335cf631ede080c72341cb858a1b740348065022a05940a6866b12fa26ec5b5825301421da40608643100e2d443ef85ef030a20ac0e5466b80ca01a408a814d02ca045c12f8067069a29244bc89b701420cf406088010fca214c14981a7035606a45ac8a550cd6090a524c025002e1c4c3b186d10da6027250dc6cf0ec50a262bf86dd00ce277c4b48a99058a097c1be814d02ca2694050833d018220043f288530526069c0d48a45069208e211fc0a70dda101c1fb806900ce009400b82890a12131411f810b01fe027482586d314362924164837b069a0d2c1a48e2b12d226945228ecd829e3b160398d3c9c571e644be8aab137629640a98b4d83b6363a524c1e7004e005c8348a490f4a273c4ac8acf0e2616ec3b089950c86054c0cf8e931699292683481e7004e005c4ef896915762cfc38985bb0ec226943218151033e2cb40c28b4c94370fdc20385090da60df4834896d142638ac59f423f814e1bb414484c50dd60fdc20385090dba01a4032823f10ee043c8258a4902ca3b343cc8ec5137e25244ff8a29130a0b1412f8713069a1e24050833d0c9e19843338a1b13ee06ac126807304613b160328ec49d9b0fdc203850910ee01945098ec59ece1d5c10f4a49a0d225b459f89e38b7605da4b6c065004e005c3d2831114061b4c36787570342088243bc325065a292211fc0a70dda0a2426283f7080e14240348065004e005c0f3896d021e21dc192875d033641a411f87a514c22acc4e78959159e060c04785bb1d6e054c4ca423f83ce009c00b819b13be29c40c1823e92db0fdc203850907fe04144b6876b0f3241a457e896902ca269429a9083011e29c43698f0692db01a41fb84070a120414825814d13c6277c4b48b3f15320b142dd89a501420cf44b68abb04a20bcc766496d87ee101c2848b3f0e2604141ad896c98fb419c48d49e380d2412c0f38027002e1e944b686970e2627cc5678aab1e0e066c63e9075150925b6034904b03ce009c00b90910eae25b4321819f1efa0a0e130828292db01a482581e7004e005c783819b12da3bdc4e589c713ae0bdc321808f1d8a278a77bcf0718fa3bda4b6c94512a2255417b883d0c8617bc4b6509180d2412c3b086d30d9e424c4a2895112aa42444b6509383ce009c00b819b2126272c4e389d713c60bdc0478ec583123b12849c1e7213542462f7908985ee20f27bec1e7004e005c0cd8ab3139e25645448a611d26023c17b8ec48513029c23c847508ee0a240828f7ca0d31e643cd8abaa0c7199c11e4f7d9efa418c783857f20d21e7c3cc90890a0e27ba844c507211207122bfc06904c615fa844c06915022dac17b834d20922a9a63ec1e70306285c63e8a84a1031c4c3b0507585ee36a2834c9df153229c417b850703893df67be8a131ece418e28383129ecf019401380171e0e3d9a82ec1c90dee4156415890712313df63cf83111e0e3df2829c0651f4228a2783c261059209fa188cf0706213df62838f7c9f43192410f4f7d80ca009c00b8a231ecf086410f864503410a2603480650512043a783c7990f4a2b3c5018e2b8e2619243b04c7d8e262d8e3218760969b01947858e2b03ee3c1a144c5070511292650187a514250a26177831306420a244ae831d038925764ef879f13dd071649481c5107924a6538879f150120f616286dd04ba1ae40c1848d8dee09bc23fcb1512250c4e1888b390f422aea188c79f0f4a2b2a144ca130f3e288a0e2c5df0bd217bc0e2879f165a11fc59841c5969a11fc5ac40a780d201940138017038a1234144831114fa097415b831309d22574053883d166a292423c850708ea043c5b182ef0d7e1e8c5638321061e287c0cd8aa303061c3c137884b0fba24a439e86270c5a0e045a44a49966a25d453e840707ee01a40328027004a005c584809d0a12023c0878325065a2b1c50f819b02be060c75b483d92ea29f412e806900ce019401280170a9a1414281814316c62c2404e89b30d7e023c08780a105de09c442487db1006053c05e40a7891a0a241888a7d0626257420383f700d2019452480a7021e11e454640a7862629247b38289062229f45b1848d12ba071420383f7004e005c63e8a1f0336060c2af8b350a121e543d18477093e12d45b38ac715d2)))) (q (q (ReplayFast.packedGroup 6 0x246c3f08809018205342818110929b2c444a6808f12822a124a6c9f300d2019c0328027002e05cc088810f128215341908a850286066c51489bb030608cc73c81231d952506034806502e60c740874841814e02d412d81c5108227cc5b587a1159e20144a0494598fa02fa4a0c06900ca009400b809d150a140c0b984ad022a2bcc17783210be6238e41e8a289083029c12d81c500d2019401280170f361e4c56589ef100a2a0404e850302e612b408a8aed05de0c842f9883d144520160b9831d06f91ef64bc879312f9096e0e2825b0d2314140b986908ecb098418f82c90da609fa348c06900ca427212dc1c50ad6096a144c6e90bf642e212dc0b5038a029c36e850504b6023418684ad093211f4144879b058227cc4be8af3165217cc05180bf100220243f287e11156246c37b86870d6a122c5a883ad1fe617ec5af4289959e256414489ce861b01a40328025002e0274195811485130b1c36e806900ce12b424c8aaf156e17cc05180bf100220243f287e11156246c37b86870912142c28b81431329096e2828a908377154c0a140b5838a029c05a856b0e2606ec35886b50d7214143b1875f0c860cac53a41bb8a0a06ea119c06900ce39dc75f81251d6506ee38986e70dda06ec11985530f0d08ce15387130dce0ffc00e87850cc2115433a83bd0ebe1a6c3688497098d06ee1198f670e261b9c36e8b3f0f121e2c32786610cce142c29181bb058e0c3412d876504be2a2451889910496054466b425b939e272c4e1898113ce097c1998151035a0a4c42b87dd103201cc09342339ece1c4c39386e70dba0d343de8a17167e1e24285854d0a46193c33081bb058e0c34144825b1d26272c4e1898113ce076c12f833b035a0a4c42b87dd108201cc119425b8dce1ef42918a17069a2cfc28587890cc206ec18682c70c9e1d9412d825d1dee0b2434847658dba1d945268a9f163a06a419d829310a6216c3f287e1122222cc37b8ff70be62c1425690268ecb1b742f481ab0dee24443f288531156237c14985c50d1e122454a833d13411a4636e8a2d14f229740d4833b0bd2097c14986f710a616fe497891085131ac435a86b90ec61d7c18f864314e906ee36e8945128225344b8895512ca0b140d4833b0bd2097c052829310a6216c3f287e1122222cc37b8687091102d637381c5014e1b74402834d0eca2cfc27485630a9a3d9c3de878d0d4a1a9c384864f142e19840dd82890d6602d44a28941129a25c44aa82c503520cec2f4825f0dee24443f2885311be0a4c2e4809f014a0eac24b8964816b1b742df8981131226bc4c880b503520cec2f4825f0fca238c46f809f061a17241d584968b7f1b7405085bf139628c454f80b503520d042f487e511c6237c34885c48b7f028416386dd04be0cf447189c313ce06b4149885310aa216c3f287db0fc2244448588b30dee40a44e984ad0942275c4ed84590d2616fc24548e3858e1b7405a87e510a60a4c0d581a9149902d616386dd004a007445089110dee17cc2f49027095a128458280b5163a116423482b1011e0b2453c42898dba27bc4bc8adb1ec62a9c4db8b59058a097c19e85e90526214c42c87e50fbe244447182889ec7019c0d381ab03522d6452a8ecd8cc20d5c1214929858a1b7482e4805838a029c36e8a17100a1e8435989cf146a0b140d4824d125241724c2c907105524a62f98455155d201636e89ef12f22b6c5658a55058a056c12b80c1100220143f287dd10a621d4034833503520d9414982ef04b6097c7f88aa68ecb07143b289291ec6285c4fb80670ad63d9c76689849ec707147b18929142e270c129856b1ece26240a78d909ec7029c49481c50ad60d3459f806900ca3d9c08a806500d20444046831d211612b424c830d1ede272c7b189809edf092416381a9017e201c3ef882b039207042f9818314c93d9e03480670a4e050a7b1c1db029e363a77bc6e7004a00743c4878b20da06ec293906e967f01a44a8c2630e3e0bb2494c765069a07140538979142e25342b58949128a09140d4892912a20b24524c31d06f524a63598945058a252412e8183060609bc42487db104e07023b2c321069a1cae39581ca861b028c05089a0839701940e5821e847f053406041cb80ca009c00b8645034208620e2c0a700ca009c00b823f038a072c509830d0eca0c4c1a68929043e08641bc864505920682494c32106251d96509830d0e26192443b8764861b2aac59f892920d1072e0e2823f014e1e7c3cc81cb1d260c345248a290646414a749c9ef137e24a619183b78c921da2186c1cb069a029c3cf81c5047e1b7403482c5076e288c4bc8a1714aa06a456d89291d2620043f2885305260cec5538263061a0b92749c06900ca030405f8b25829a0234088492980d2096c12e825f12522a9c18d82e495b7028c0508b250b7626da1dbc713038a08fc05386ed076e131436888770ec50ede0e5834d0dce1c4c3c481c5047e029c56d83b70da2391e33a875e95b70d343738261059241b21dbc06900ca009400b809d10ee045a0e5c0a70f4a1e640e2823f0626280c56786490e260cb43b241c5814e071483481cb07432b3c3d28b3e8397029c0e28313047e1bb438981cb13be2aec72385df0be617bc1db8adb165a13141d08ff29c8f25745388e2b8da60cac3b14b3990ea245648b891492bb) (q (ReplayFast.packedGroup 6 0x8c2455c0670f4a29c457e8969134a2914047815100e639da118c25f0dba298451a8959132a0aec039833b014208c2053c8ab0f4a2afc53080a7158522ae5388b2d1662029e35c81890bc2029a3f2c06900ce050414d82ab028f02640a381d68cd7051c04c81c500d2019c33583a10fca214c41588ab13660d640a088e38536237e15581d6915702640e28b350cd62b1c0ac87e500ce0e8413e8a51004a22ac1968a1e88df11bc35748ab80ce076c0398e888fcb00941958099038a19ac03383a104fa29440128a7d158e0ad40a6833507421c4c1778105065a0c6450f882b048e0d9443888730fca1f6c42f88491ff21a0c7f38b4910a31b3c321875e8cd70c9401245bb835e08e2053c0a7091b1b7415d848c828f0264307814684fb0d5c3338243835e090a012c099004a09f4188c60d0b6909f604c802504c20b2c369827d032609fc034904b00ce19ac38980b50b7e1d8c23c84c501fe16ec4159063062120ae5518a890f4a2a62188c82b0622287c4ba89b314a22b1c0a8824f05e63c8a188c7a50622265451a8157169920ae55d8a13148a095417981db1f0119ae012809904c20b2c369827f07420df4066809b0cd5072e3528762804b026401281c58dca0b6436381c4804f1b3c5b140258132009c00b8025054a072c14b81d703a2181c0d141cb80ca3e82012c82b0e261b9c3c58099016a072c0128851080e0ffc1fb81631321009620383ff07ee01a40338065004a005c087809d018e05044c8485193c61312415c1cb01320e841be816f0cd7132c307903487430e8481641cb813201a40328027002e1b4428387630ed2045434f8713039619ac1d082d10c8619240d187df86f20a940e841cb83960262335c0692096101c1ff8027002e2cd45518a7d16ce40b40b289b30a6a190c32485151692287c0d1818905ee3db212dc6e503970b640e2c60d0e0d02d6168834d06f1029e53887a514c1026605386dd016a26044d780990f4a072c0e289cf058a096c2df8a610d721bdc48987db10921ae43d2806920962a2412f89cf058a01940878115011a25b40c182728b7f0984369857f859a025413f425b9302029c0e280990f4a273c0e5825b0656298212dc2ef058a1b74032825d0d7220f437b8a03122619243ed884904de060410e41c58396029c04c89af130202d40e2825b0f3227cc1be8a8505de0c8c47145718dba1adc7fb86f7093f16fc45541cb814e02643d28799135e260442880b5080e0ffc03480670bbe072c0e289f30be617a42f78af316be2d4425486e90aee1b3c321852f165216c40a183cb137642942898a5902ae01cc74641cb8742273c389866a8133260442880a7004e005c4ef80990ae2127c2ef85e90bde2cc459685770d9e190c2d9819b0646072a2b8c981135e096c04c449f93be29c424f857f03962a648448a12893f0bbc191883d14250266053885113be0b144c080b50dba0e8455d86e70e26271c2b889db01321bdc48c87df1056070c24f8a7112ba061c5098b2d0c921b3c1968760893f0604166809513a5026616286dd0d0a1ac435a86b70d722cb457e8a710c86127c25a8261059a02644e9875f030211bc0e186af104a15dc3f28b31211e237c2e349af9302214405389af074226dc4ef8abb13961c4c2b889d693b7092c50b8a448ae31b9c2ef85e90bde2cc42b88b2c93af095c4e3892893a71b4c14049cb936e214405380b507fe0fdc35b8f7915f9271e03381a7035606a45988ecd148926de4c080a710a226bc1d080b507fe0fdc3d28989156e1c4c4e7866b058a26da4e1cca7056126de36e83ff07ee115c25a8ab30d6e1bdc48887e51156058c4ca8513014a3fda1d0d069074126be0b780b4932314c44c4c4a908ad2606053885106262aac1a680b505a625e60b7837e90a302d4053806900ca05c44288a3c92e31e8452a485386a62cfa428c06902e2019c2a98143094a12ec258808d012a214435b86b914d121464b8801707ee00a41d286dd00d221444eb89d313b6271c4c08459014a09c43ed88ad12263fdc24586f7078a35f40908d9484e3097403480651092228c138846905de13a408a485192e20ffc00e802907761b74428898d14d2299453680a50be6116437b891112261f943ed88ab11463fdc245846b0a2e0eb41cb8a8514f229d42bb8feb145a06a4126892890a30ffc00e802907761b7412e897910a20bbc138884710921f943ed885312261bdc2ef85f30bde409c56b899915c21ba485c80a5214a069c14983411471214612e86dd00d2019408a84e910a209cc424884f0fb61f8448988a70dee11a42f9845915ad214636e80650302060c0c3898908b211a445187db12261bdc2f98a0710a22b824c4c065141e214458c497984ba1b740328ad30be61bdc48987db109209c413982ef0302060c0c38a0b1602214632282208fc71f8c4284971858a0aec4e3496584ba09c24aac6e70e261e1a4a6c2491469250655b879b1652210637387131c8e1e1a404cb110f362aca3dec9271225096e18f837c8467249c45141c585a63dda05ac0a7038a02d412d87bd108220243cd8793159627bc034806700ca009c00b81730222043c4a0854d0a060c845408143161a288c0cd808f136e060c1198eb5023e39e2404c7bd058e1b74034806513e62dac3d086b3159e2534256849915e62ca42f980a30dee) (ReplayFast.packedGroup 6 0xe3402583a694f307bc7264a7584c63fc2538cabd15a21e6456448bd917a24044414a6d8e3a1e2a534c7390c6d29965eb8bc90f322f62516cef308c63f7a4f1c09d022d01ee033813300f6156c26a89e30a6a14e451c8357145927be4f780d294c3021469742e984c60d441744a5d9382281412589f8932b129c29743dd87ca0f8c1ee87391329296616f8c2694ab05745ba879916e529362a184f493a7019c03b807b0046274a522c26305d128f639c8e12947328e429a42e784c60b9a51cc66700f528c60428d34945b1ebc8274a1f86be0c1a422c86f108926564ca86369217242c3494a07a00621924f1c567083613544f1850893e7008c20549df8842277a4f7c2a706ed277e1c68509090211cc4ef49eb8786115a3fec90f0ff92036406891f10f922be48b88ae93cf126c29849e389aa153c09985310936275a4efc40b13b7188c31086ae9323019c03d483793220b7c41b881301b5228e57288a293af106c2b384568eff15743bf49d38cbe102a4e7c71905cd272e1c986ae938f020c6a449bb87b61a024dbc2d306ed20c61838831123e21924d9c3db08ad26be29e84f493230f9c1f28990934b09dc04e49a1a04a23b24cec8f3060e21a648088688fe321bc3f849999062247c42148b9924222e24cac8f3203a13d24c8c2df03c5263626a85348a731bac373853893131bac373852e93030a8435585d68e071b9c38190ac91d723ac1ce48139202204a3bfc77f0a691d0e3a1874f0d5d25f638184c892eb18dc4b6c537117d0dd61b783750561099e1338265006125a67ff863692b301242108483074925360968131056125060d58fe491eb105c01a806d1ffe18d229bc8cb11e914ce29b83fb0a6524be1fe84050a61147e38e86e70f72147c3c346658cca1974205492d8dce0d4c4f5478b8dce1e2a477c3170e321d82455c2d903ad15fe130857e913f01a4172c26305c91ef683f87bd15961e4c56747bd8f361e845b543138f7a0c4c8308b3490ff227c1f742e586a20b9243bc92111dd217e80789649097060c7a94849869a1eec1bf48418306076c7a9480980ca019c692807f1a850b8e12f82e28fbb0a6c14b81408fb724bc49647bd86262b1a377c6e505b21c1a348c4d3024a0362300c2a706fd0ffe0b9837c8743248443f433181b20c3680187e684fb1fc443788868377245c4254111811e2592012c92f10bd005e012856b002e009404c855308aa04443488aae822301a4033814313320714574879b02aa2bcc13e8a3900e6093c7454017804a157c420801707ee00a41e183a501320714012827103762c245a483970d222b1c2b58b090d8201a4032811502220bbc195832d06320c3453e8a1f154612941998255074106ee04c8841002e0fdc01483c3074a09c401281bb058e1bbc160856b0d22005c1fb802907860e941ff806700ca00744ac8ab3094a0eec55b8abf072e0cc43008ac3075a3cec732807f1d490cc603380651e7e39a403f8ea684e3181c7f941bb804a06ec252884100d20194138830d022109c62b5802483b318040d841bb8132009442081c50786131c0dd814d07fe007401483bb00d2019c0328691022a0444177832b065a0c6404680c703b221247fa814110120cc41aa86b70f7a2ca422c82708f7b1e6c43b8a61151228d44b2871103b6212c17087dd10c509c635b806500d204440468115065625043de8a8483b305341e183ff003a00a41dd81d902aa029403280690222023408a832b0dba2acc53086b708b209c43ed88ad12263fdc28b894083b3055455b41bb87860ffc00e80290776210404c81c5098e009403480650d2205c408a811105de0cac04681bb1092076455b8af914da1e6c35b896508fe2502424c3c307fe007401483bb109226820ddc06900ce06ea424c06500d204440468115065626544ce898d0f361adc22c89410f7b1ef413841d987860ffc00e80290776005c1fb83a5080e046c052894d1b3614e43b581d9128222ac48985710fb629a442486b912c925360348067210d250636e801707ee00a41e183a512821c4c0ec88ab0dee1ac435a86b70ebe190c58048ab8bbe3fcc45549418dba005c1fb802907860e9458886b70dee177c2f68ff316a1076637386010cc20762420c0250ad62102455c5e70bda2d12420c0250932140425886d1013222ac4208069038a01944a689410229257616581d6929b01a4033814316ce26cc4ba894d16412506420806900ce050c348832d128225743cd8959129a26524aecacf137625f4514815104aa36424a6c517029e366a455c553004921de501879b143d06c60d885d88b770d242dd482b86f60a9c06947e5814a116424547e188fe2592335c6e505b242821d0c2b5161201a40328b21098e11641d08849109e1f6c3f08873114e0d94592846a874301a40328fe7143e05c4196811484631b943048706814f1b948504025804a0c940534147852e0a940eb40a7814e0a9414b8146814f02640e283a10e261b9c33580250f121984118832b038a0e84429882b04be1c4c177810510ee21440534231880e026401281c507421c4c37387890f160ffc3f28531065602640e283a10cc2193c429882b04be019c13e87130cd6009417783ff07ee21dc05386cf0c861d7c283810b131208c4455894c8463097c1778877014e1b3c3af8507021622ac5618a35035a))) (q (ReplayFast.packedGroup 6 0x422626f840aa10700fc2c9839ea0ff185c42c5079911a225a83ac495077541be30b889483c3185c0f781e0a0db089c834c61703c1418600681e0a0bb10342318e47117a2d8a829c7310a8613e2827c2bb0de540ee155823a95671634559502d87a6249a814c0891349409e38f83530f11391e01e8e46a02b01642eb83b8a0271394271900f8b3616a4357500da03a0fba3fbc9030fed3fee21a86549ff3164c7f84ff78a9a14227f9c7f100d93fc630a86349fdf185c8114fe9886a21627f3c2cd04fd3afe75f806c9fcb0d3c1734fdf8fce22243f7883913a6002c46a413d827a04fc1584b638a7e2d8a7c0c225205516661d283a70b322d9a4d2c12109a603622b0c5610a11033e06789a49efb18640f04f79889a01da4e9c43113a53dde75a840a914b236c4524f6f88b21224234823311593db61a9871f05cd3d9e14888250391031e06780c705613d8e02c82b088bf123c22f4b298c3601a45944f23835e08ea493c445124d3bde29e84f0877f173c1df4ecd8ffa2042765c71905d10ebe21885c3075d3afe13e839c9d6b187c30e86ae9d671b5c1414ea783e62c4630c817b16213a4e26c86af0c3e102a746c61911293a2e44a88c496b310c45ac45ad884616b453e4abb957609fa542c7570e8a136454286ae90df0d3c4374e47881a391a744c447205539e623180909cef0f147264e698caa23ec47e8833111a23541d9c00b076539362c8839c9c8f118c1cd4cd7809616b41d44ca787b20e9a630c3530e3e1e3a5ebc5770bad2dd603b805105612dce40983ee96df112c29a4b6b89a62d225b3c47108f61aba5b1c4cf09e52d662c883c516b12d7e444887c96b30e742e1887d11120eca5a8c6d10ec52cfe59f8b44963b00f458e4b4d8a6e1f5254ac56d15292d261f7881301b12d1604480d88c57104c398863a8c53118c01e84130c5618a427b88bd15e52cfe4068af2966b05ec0f045cb8b960ee2598c87d09a22162596c58f0be92ca62249014964b104c3988636964312441dc40138c2e05ec009887e96332c640f04b1d8c6a40dc5794b19907621fa588c22d03c12c36267887e9613134406d4b05806a01b2580c04907512bf631b8af987da13d22d7c59f0b5e1aba3bfc4e10efd2bce231839e95db240c32a4a55a006134452a80d895d3400c26880dd14ab003c42c4a3989a2279e04480dc93a7170c1d949cf87661954447c903111d032e2698330818b031406582b09283111c02a807c927b089c0f1493b8c2a08ac32b49278b960ef2492c44700aa01da490c44d1471247e22589e691d70e14475491782c2295247ac05d11e90cc601a8330921f11344e9448d8d721232381c7050e051dfe224877e8fcb1b8c3f2469180c21a42486c6e11281242e0f49078920f110c81d41df80c6077a0f2c06303c924063708fe48b8f1b842e345c98dc217222e2c6e10b890e6e1c2839a83c7018c0f148d580c6404a1cfc385073d0e661c28398873b0e141ce44898dc6122243dc6e31fed1bd636e86f48df31b7437c46f38dba1bca37bc6dd0ded122e371848a8eef1b7c3bb47798dbe1de23b9c6df0ee51dee36f877a8eeb1b7c3ba43b5870e0ed206bc06101ad037603080dc81b7018406d43af870e0eba1d9c3870765036603080d884df0974137427384ba09ca03ac05f00e90ec61c383b086cf0ccc1b3406d80ba01b2437c263139d20be43d882e901721ec40547d9922e1f62009c86f002521b6437886c907721bc41d482390de208a40bc86f102d1fe643787f8912b248444a481d92422072459c8d51165229e46a88a691b7241c46d48f9924e242a46cc9271249232e49388d890c3249c43048c3919624f2435c8cb10d52276480893a8fa7243c3e9488d921e223242cc91f10b11f4648f87d09137247c47c4899923e230a349c90d0d250fbe44d83ee912f22641f74895912e0fba42dc89d07dd216644a83ee8527216c149485790b20a4a3ecc8570525004e3ec80128fab1f5400947d38fa6004a3e8c7d100252ace2078ab283631ba40d841d98dd20762572c6e7209d08c616c823095c31ba485240b58f7602d2072c06901c90f061c783c087730e3c1dc407d80ce01f23c3c6e70f0d2b6e1608b6e85db098c17642eb84c60baa3c7c6e70f1d1e26373878888bf0e4422f47078dca1c1a1d2c38d07491e36373878c84ff098413f45d98dd2176256bc6e91fd1177637485dc8bab1ba42ea4ad38d863f9a2ebc6e90bad176e37485da877f0e3c1df43bb871e0eea1d1c38d07450ea61c683a8874f0e341d3407780ce01da553c0671ff501be032806e892f1bac24b4981871a2a9a03cc44d00f11a86350898092b30e344ac41c58f7e071200bc791002d02663c88098959f1b746304acb871a3fba563c6570a3a231e47f8901118d0cc602e8089066201b2553c04b084212042d783a889b3136455349039196240a2d1c5990b461aba561c05d0c2e07ec47a4abf8eda195a55dc047033d2ade30a865695670e74557d0370c6921561c6842108ea012c1d248378e7213d21f3c2930d26403442a41a587ce0f8c41b419d834a00640ce407980ce014c11a807895571b3c3b34aa789ae1aba551c96d0c712a7e16982c901392a6641c881490bb0a4c43d885c952b1c04265480f9242203a548c38d08320e923f4c9210fd12a161c8840a9503081c0f68f9694fb) (q (ReplayFast.packedGroup 6 0x3b2486b51df814602f28eec1a90385476e35f8964a3b31ae413751d7859247563698e90969b185c0bd8b4d0c69458635c9160a3a71c3c17151d186ae1e32868c70b0eed428e1a782ec8eeb1f6c3ba40138076004a528d0252006078c0ef83ed001a037251ad0a3017525c635990d08f7b1ef450b8a3512e229428e7c7110eed1a1e3438488a39b1c4428a8776a3970d2c1bd51c9859e09fa8e3c2cf0d9a3a428e2c6d901363c1a1fbc06900ca043c0b883f7022d16fe0fd8407882e01b21fbc095080e0fdc166810504fe16fc36c8508a387185c4b448979102225a4f7c2d302de27ba8e0c76b090e14ba800c781026a14d2463c659118e1462348c1250d22400489851bf89a20b7c8c88a9921d146f6190837ca3770d7c39a87a8a37305ec46a475b8eb61aba8dac4d5087a46d28dbc275039e066a8dac54f0a6946ce021821100dd46c626882df232200348be51af880619ba894c38f22510fa61af83e8a1d3186487451ad823626428d5c44700aa24941dd811b090e146a8d4c56b08ad469e2ad8456a34b107c8a3427b859a09ea590c4431641468e2489158a343013c4e94ae980c20b7c30c8ae8a33f18141c0519d841201b27e8c6cd0afd39ae7ce8e6b03ee3f428cdc655233320ec48251978876275a2bbc5770ba9458e21d9162a32b121c32985bd07710fa639a8306801f0fa400783eb23220b7c40a9193907207928c8c2df01b9463e165827a924f0154493459d8b5616743574ac780ee40ac08d8225158d463615d8272a3171ce430a896883830b0c0e0518984be0cf442e51878356171e2b985c6a30b113402a85d1077929f620c8a7ca307018430b81f905be0fbc42d88131072037400690fea28f154c8a351818a7e133c8bfc413106d45f6801902501b6077c08d8480a2f7104401c839aa2f30f6423a913ea2ef10ec2af9162a2eb153c22b5173873622f4278437580ee05dc028805306e945c644285370c6145be24c8456a2db1a64242516ba012437a8b4c41907920e928b3c6a90d32459c20c8484a2cf1aa434c8577074e12128b2c3f508ad4496892806ca2c70f3c22b4bbd82662492236c38f0796241a233c46d0d0e119a143c2b91779030e052887a8177030c14380baa2c30aec37a43bf80b20efa7b1c0571ec5457e21283a4a2bb0b7c5f3515b923a1bda8acc4d5088614ba1d4c0450751454e1ea83a280570f3c8a940198056006404e51578386455682a86f6a2a7124426051518bda1bda8a7c45908d1453685c8272a29717bc49443e78ae60f9a8a4c055088e0eea2e5c4450b95451e21e845690570b4c415514588fe09ca8a1c4210751450630781d4876310cc1d8513f88420e8a847c44100ed3f5e35b86f49f4b149c1ac878c9f17012c1d44e5d9cba3e941078f949cbb07ec0fb8fd6861b022401a80dd061a01b25f2c1f704063dbc7c54be39ee239725f0cbe117ea2f941788bea97c32f845f382f917c52f8617a82ff17c141ee031908e9edf07ec83d463b8a263dba319c63307c218ea89ec663077906460df826d032144ee0df8d6aa2731bac37284c4a26f013c69540af815e00c27adc20f041a3d6a7b8cf711f5a08247b24f71840607fc7b8468d83fa39221a1c7db0dbe0d0c876868d052144d63f18692a2671f6c4665131809e10cc03a512f837e36d2720c20704020814720504f8d72413a896c04f1ba544ae1038636a2530154483512789a20362892d01f09e5448e1d08e46a243134427a506f80c641ba88fd01d09f1447645b84f4a237110422b51198eda147288bc8151072078a4b4c41712d201b21d8c04f07614456270812b0a61444e51c809305f213da888c73909ed443e2688b44a21b22f427b486d90da2302885c8171181442609a8176a20f0b7c43f883b03c544163f3806ca2070e6c45e84f2a20311040948076a1ff185c0f250fd8abe115a79acf3504e543ee0d585e5038d43e60cd819f0c0616d287bc66321eb06dc2eb50f38be624a246bc0c10a92202c46b50f181460ae405e88011006414458a84890d0e2592877c0a102a6030238bc7150e2e102a876c3430ee943ae2f08900846f08dc0988990a1d308a40f150e7871a108420547b18e261ec43af50e58d721bda871c71105c529161a38a44949305cc5244e8980aa3a22870c70b0ee9437e35e82bf05fe044286ec7af06ae199c5724c7d8d6e02f463e86f4a1b70ce41b450d98cc21e3286bc33706d14356332878898a70cac2bf4c5181422ef604780bc85d303841744bbb98a22ef45dd85e11771314662985ef0bd23142629cc570bca314a869c33721a31e8416086f516720da2867c7130f1526be26789aea19b1354224840aa19713643a28508a15b0e1c85650c986b21e3a863c7270a11431642c90c191da18da85fc3fd217724bc29783590f1142e64c2884c8193034406482b0a16f0fbc85ad01d09e142be225813300ed1206112899088e7187c30e848108e61aba009c08909a2004a411c82311ed42b64e9861520f1429e0bd818c96d702245b54b6f82662dba852c03f0b22404480b839c95670e1455950a195da216a830c22920c1427e38c8a44a137080484d509d88fa0f641d2509b8c2a422c7fc506180c2185c43f881710764182849d01703193fbe0f78fee9d1b10c47465061a0c20362848c4df09ba403a847c61703de18d4845c53710b5) (ReplayFast.packedGroup 6 0x4a02984c5b503414c1e2c98db287df0fbc982d01d09ed4c0e3988615082201741c2853d099e47b485b88ed26030e5c97c52ff8d4a1d7a598cb311c8d270e65489c2a5fb18543988630a5f7164c2c68db2a5f3185431852f78236035a97ac4cf1bcd4bce30a92f0a4f3164c93c901aa5e31ccc4b452ef8e4e25a2976cf63120d4bae24884430a614ba62c98638a5cf0b7c5289104a5cb1424237c47708dd29363988a4ca5c700e4284846124754b866b784631c214b7e20d8ff6a5bb4b1488252dba00a43fa96cc2df14a14b5e30a9022a317104401c858d2315444623184cf22214b563988968819f011c06752d3885e48d20bfc39302fe00c20dbc1b70bb54b4636785b8a59f07ec6dd52cd8e0a13227abc1ff03da3d5a59fc4d1167d480603084d324014b2e02a8447077a4b2674481b724194b1e81b8b24a58b10d491a52c38636086a960c43521894afe16f90e8912f133c44b8e46a56f1854850510ba56e442c88752bd8c2a195295dc96d0c654ae672388bd256d146e243811b0a354ade26892b588c613ca7dccfc11f72170c7e152b38dd61b9c29952b180f208dc226826105922dd2957c2050e7218ca956c2290c3205ec58c50938b2207a484952ab912a23ea83fc06320fd4aa6051887aa54f134468e47b38f662b92952c8850a6e3fbc69152a386920de2950c177253f0d2411d529d881e0e7481b8638a53718548f652998c2a10c442c52978c2a10c444a52958f9a0df2949c2050e724312948c34d0f19006600c819aa23f391c231911f11054a3e39082eaa51b0484269851ca4670b7c919528b840a3c62944d18911694a1e30b81ef0c6d3fa60318fe8933b0d7c4ce528586c61db43d45283807a2aca940c6150c6d2bf6102873915f949fe026902aa4fb290448c48e191f2238448648eb886223aa576c59324b523ae2e1858d0c2a103c1ce8aaf11d622141228aeca4f71854939503b854e40ea93cc8850a6e18ca5b5c06116d549de1a5832106ed3c4e2c9858d1e2549d62c98aaea22f445c06b5273807e164c1008aaea4e31bcc82a81c6a4df098413281a0a4db12ec25a8508a4d7185c30a8f8ca4d3043410d52478b86491a726c03f1c99499e05482b0a4cb22244e952638c2e07d459a52618b1a185c0f79261000e2aba8c1c4d1230549867f789a103c1497e1a7823aa48f1864923525d8a5a1f3a91ec4472479496e29b900aa4b30814534522f889604e491780e4a01707bc80552578452195a92ac8bf0a6e18aa862c615218926761028733133a18da2e6c2010c2e173284dc385213546068fd88b72301173692a924a82fb17340be524d845207bc926525593422cd2929c1eb05be43a454c9232a4a314dc31c4b7380c2134c5b9902892eb460439c8974a49f118c5b1523580c248d2926cf7d13423fe2045c4e10115492e2c982010c694836492920d1d1149261128e88a48f08a432a524584c209940d1524384ee0672920c1190116045291fd01f00d948f637486eb00aa0f0291dc06d04fa0e6a91cc4d1099e360a406ce47101a443a91bce4704fa487a849c17b21253df60bd8f7c9d27109c749523589a621627f4c4cf0c323fa2919c4d30242036a918c44b027201da917c01f00ed48b61e19202a4570fd4202864ca453112c0998990a44f006c017819a8117022c072522587e20ff432652238d2e1a8c2db4b75929a2dd27c0c04d1f01488637580b105612afe21a8abea3170f141ce5093807e424a79ac20f2315064601d81908b330ae479a43d987b2166259fc03d167d2c762098b1c9243019c4904a5580c22952764c1511d9146fe0f591bea257105c8954c7d858e31f2628c2b918a1434e35990d29d1b018c7464b59807e2d62314c3ed0c5111fe15d847ea3c71aec8f1519189a24642800c55d2001003e008800ea2a31ad48a8402b8aa600aa5f2c2ef17c93d6e1038f5a9edf081c7b74a498592292273bc03f1ced3fe62078ff895e700f4579448d84ba1232908c42b2421476615d91d8a39f0cfc8e751878bca461a8c6c6b923194276024909ca107103c84150e585764392871c33f21c508de226823688bf137422f521f882a2c123bfc12b0efd24362f2890c955f103c557839c827f112c09f835700f9471618e91c4a3af0c7c8eb515f808a457a1d4c4250751314e3698c5284631b24118521d91f6195a55dcabb0339486e1e289d2a4330d24120521791da18e228dc4cf0a35446629e9118a42b1b5c2d84907871e241a909c41b0abe446a7fcc2011ff13fde26a8ff6a423085c0375177883645da907c5c30ca948361aa823aa417170c4755209922a218a903d011240b207c41a52038ad6446a900c4352141172e24883d30b9540b602a902c92472424491873a9397102c0d9c391139502b622083cf00aa3a240568925077a06cc1aa8663047547fe2c08ff0a3fb0f5c2d38a7ca3f70e1c267842f10b147e6293878aa3ef16048fac3d5159545e62c083a28b4316848bc51f3899e13da66bc42319ad424e849839ca3e3011423a915ea3df124426151ed899e3fa28d3c43d234d21be0448690862f0c5c437447fa3b211fc827466d8b6e108c2d946698cd219b420551eb8e1e1cea8f4c51301850fde04a83f6a3cf1ad42f791e5858a1bca8f1c303031209ba8f0c2c71fad473623c827ea1af0cfc8e640c181460302764c0a1057e))))) (q (q (q (ReplayFast.packedGroup 6 0x75a182c17b05be4dc4182824d262a219a8acc71b0f0d40661c2840d1fd13afe01c8ebe9fe700e420b8ff325ad2d56033844d2031015e2a684d50922241c975915900ae2d529e8c505064a1da29e7ce0d037e37529e6c56922c54f2e116888ea793163c6d453c79ed23bec16f8f54a78b37e46fb858f1b553d3e35486a309cd3d0698288f29e270e547898f411e9d477e16391dea7871a5c35185b8a78302a4293814493e711044f98aa69e834f0478a85911e814f062c6858f1e193ea66f78f0505be3ea29dfc1871b654246152829703a13dde99788f690474d14411900a93970e348488f768e8b1d1431f875713954ef621d83d113ad4eee02080ac8af715ec31253b9a65e21fa9dbc4e125d54c3e2ab84e1261d4ed61ea9146a70f02240485221811200f4826917aa3ab15ac8b15089883e469a7fbc4771fed0f661fa838d21120f622d1c4e509c6168a8e6d02f0202086a83ec5310a66137c7df505b8352091482d50738352419612681c89e430b2c8ea4ef9835e488272ac2cf2399307679082df1df12ff613082cb05612fee19e907297031ed47df485f856a217c86d430386060bec60e47e18d721f848274b7fa0fa41925becb7d17f62dfc28b8bfe96fb2ff45be851117012ff6289851517f9307e179830105fa307a720cdeb1c823ab472a53079bd206fc6d4510ba60e3f3a7cbc40d22152f965f28f96a5fb1e6c9c350c78822431a8f5c2f923d5073620992fc80030f14000417d839a05f2969c38725a54ae620692b8a4ef059493b53b3882a2d8a746c3871d192cfe2068b3e927710e449d51b983d246e29b6c2d526d94da63629368a2eb106c8ba4af3881a2bca5a6c06316992b1e21a8ac69633018c58c48c7886a231a856c43121594ec638d840aa75f0f5442a53ad8cc214ba9d5c5131bcd4ea62268079046e2dd27fdc6151ff54a661c392989f5b0f3c8944f979ede3e5c0f68faca74f185c45f88b7107229540399262a74b086c81751a9888246a29d1c413211718548458ff0a74308040c65093837e1034849539f8c8a2b2a9cec3631bdd44ae30a912a8b3f167c5b3538180924e029cdc41923514e6621d83c913ad4e5e0249168a72b0f5c4ac539387b6484a8f8c3d523e1439e20d855f09b611d428483d507461b3c42a838d00d2439c38b86430af21d8433f85b289d7163430a840f070a21dc1d0889509d64be29c8c7310e7237ba7abc2071ead4e3e13082cb12994086810921e911f4684447906b8b86185421886549fbb41ac0cf4fbf8cce0d5c3c44f71856e4daa7adc6cf1fba16e2756cf5b1ee139be7568fbf010239ba9a5d34b1bf14e362c6827ca7170d241aa8176a7130d54120522186aa48829c3c7930f3230fa9c2c2d12545431e01c90c700d94d2e106934aa70737e472b82011c854e061ea847d1521493e206924ea3530f548d4537f80b249929bec49709894dee2bc85b288e711cc8735379802a01645eb83a6a46348c409c922f00a6497c4c853778c2a49662099258a2eb10f48ba5375827214d29b9c41522414dc616f8a510afb219418241b5836a15f42ec52ad83d24ab29b7c0a12312456a9b6c7cb0c061c1a9b5c26f2172071a9b4c2b9011e09ca470c6e10ae623829b3d367040607fc7b453679f5608247ae5365808e09e40d14bdd97ba2e441248b9a97bb09341298bdca6c740ac1aa8076a65f205c41d932ea6c30fe4815535f80aa111c1de535d837e424a9adc26504c2010c10a819aa6b308b467c53579a1207b467f4d138c36109c8664d0383d232f2666cccd19d607cc67c4ccd83fe07b46744cc9999a08a41158cc899fb344c1148cfc999b33341138d0299f707f40f48cfaa67b0fb427b5315903e062a133c065071a0114133418f82f600ec0c7522f89c248ba8f5c6bf23d54bd60fb931495d34bd46f243e5a006104c0fc83e515d14a0620b820f250149962bd85d6a28742e41374001a62e4b5c000926511d94276212909ca1771c643b1448f87fa153424790baa18f4cf43f54981907241a226cc4211302012c8a185810b3e18c426c90c6901f048481484d3101d117e7fb845f0e914d562c088f4811704e40454ff39fe623da985c4132615004e209806300254d4e16281c289f31ce427c43b38c2a10c432a88fb11fa20cc44683b320d14d464118634a33b00dc8ce4a999532279a9a7c5110ca5466e30c919b1ef94d3600589d2a68f4d1c721934b83f63d529a3c20d268d4d264fe818714314d1e0fa8e4e831f09b40c7534583ea429a275c4eb07314d0e47d88fd074222341ce800113a54d0654c80d6a67f044c2a78144997b32f465d82b0901f203c462851ca4171644905533d91020e7a99dc4d7092d072e34d81ca8eb7039407582e68e931d243ad50998d3e426299cc0e5022d4cde03692e705be1fbc3f380731072400c06dc0d701b600341f681e4a66b0c9c04e53338c323722998c4d525d50f9616f83e387c60f94997c0dd001a0792996c41100724cae91f9326a653202c05e53278e6a26ba8f7c55723dd4c962a992eaa6471cd427c532184c209940cd531f88c24b7a98ec3590a5d4c6e30b8dca82fb014c0be531991da18d298bc61515654c567f49104a627371c1e28dc0a6230f3c1de52818e664a028abc2c522ad09f6208921f04fa2bca987c12b25d54c3621b8858a60710d4981530b8e62) (ReplayFast.packedGroup 6 0x16c0f3823b083a2a9c00a806f171e32fa4c6c05b131a342c0f48d00931b016c0fa820119f11aae355869d04ca09840cd819d009616c2421c44b0aa204cc4c646ad8bca4efa133c2950d3a1c1c5ce8c0b182e306460a879b0bd2345a02dc26700b632247444267853e2f3c02d84410542270c14a829f108619f4356837f0cf61a9c5e787890d42107464782a103ae099ca108c0d00de484411d8cb30c92336c5cb4b8f810a31ca356c843083a016c90186ad05462f3c02d884317be125c22a867b052a19f414f86a70f12323c15081d719122a9c00a82672842324c5c48bdd17262e3c2888cfc99271a7433d8441052a0a840eb8aa7002a099ca10867d0e0e32cc4c8864924ee31ea133c26724dd3226150829f179e08ea63dd04314ca1e5c3d087a318d12f7e150829f174f08ec9144843908632aa4f9c039262d210e02d829f179e0a8411d8843088248344c8811b13e631ec5ef8c9f191613445e78c8f195e2e9c64d4c7b882e104c6614bdf979e016c6478843053e0a8411d844113222f7c606cc73010a320a5efc12918fd27ce421805b053e2f3c150823b0882264435386ab0c4a019c20d8bdf13e5208e2c7882297bf0a7c26d82a309aa051408d826304c2041427f80ff02ca087c5f08cc11bce334c66884170195210e02d844100ce2f3c35586a705420a7c151841f047618944c889f301c632ac5ef810310852f7e02d8441053e2f3c150823b1322038c266811b241a323c6578c7f193e322c64d8413174f0e1c2189060972f098c1308b97174e2ec45d28bb7176a194417c8d1097470f3c9af49c3802a08ec815484389aa051202dc05b191d099e322932080b7016c4e185df19960a7c5e786a7195e32ac33e87891966322ca12935b2842210c644405ba84a270c2ef8bcf0c4e1a0466582a1053e0904355869d0546107c5d1941b0b62099c02d843b079231dc04184570ade320a5d1c5df18f62f3c63b86270bbe1a7435585b3284230345ce49c385420a7c14a82a3174619fc4e14ba385420a7c5e78241181e2e8c63b8caf04562f7a607c2a1053e0a54151867b13852e8e5d1845107862f3c34083d718ee32ac6578c950c2a02049398c73236632225d1cba318ed30361158cae97bf32ac65986a70d3a0a7c14a8c9306f21d846064ba3853e1a9c5e7878919960a841208295199232bc65994250106107c64191a719461db45d18bdf04ae303c19083789a1b06ac9b54ccb85420a54a0f81d69993332468693591995507e5e7941f195d491602182112489507e5e7867f0cf6507c6479423284a509e20f91b2a84b31dc0408c72a84732ac150829f04821a9c34e829506f21d8463b8cb3192608ac606c35f0e663032a0fc2a1052a07429fdc6490f262b324ccc99904b12e860c0821a90872f3c150829f045246e411d8b8917464094324884317421e5c12c4cdb86be0d8c66d4c7b8b020a8414f82950546270c2c7858d19123254025926e97a3179c5a54bcf8cf219dc34e82a1052a1c1c64781d717a210fc33a8c730102021463b8c83273632ac6458617052a0a841518677053e270c355869d192a16c42c68039155e0f0c5e793fb0cc63a225e8cbd10cea32aa5e8c677191e0a5415081d7283e506ca10829f0546270c644858f17a2041c63d8c8b0076208c209840f193e47c464a4bd19966189c353869d0ec2324c3998bd0a8430a8414f82950546270c0df8c88a83f0a5415081d70d3a1c1c35586a7053e0a8ca0f85b10b66107c8d9876106f232ac6498cb313861ccc1af8c49176a17cc1ea8c34a83f1aac34e935b0c8a40bc2db541d887e4e6aa0dc04324dd4f961e493e4a41314b41ac80b10f161a9424b4e738682028414849cb8b52272a72cd2090ded393e7278f8303f6395a727c1ef040e393a728ce731ca207bc72c5419a8262124340843f0cdd4dee31e937aa82f1c940d954158c0e0dfc15281d2845f1c2c117541386920dfaa08c2c50be61bda170c1db06760b82336c5b70cda0e92738c34d0f15399e1a687b706fd391622594069c7b39c473385931c892dfe5bf82011c79503ea078dd48d1f10641d142339232244c46d82330b2e1a3c232540f9b320214696540d8b1e3ed271ec1ef1c792ea65d481db17453d5e7ab8b7ea81708ec4c8540987e6100c326540780a601da714c085010638a2a02c0d521c50d1628a834521a1500e48d88d30a9550060c09156a35f0fe48d75055a0aa4ffe16281a9038d4ff612293529ceb183c0e94e63926a234c2a44e5d9cba39d472d82051cc54fee2ef85d917754fe626d8508a52b05d494a4a79840e29e21f8c3f107ea14d27bcc2391ef208ea973c1f725cd4fde1a58144a6a706a48ab515583524d4c16286b722a9030e28b80c29f3b07dc1078f9ca7eb1c9435753f3871a4fc632185b098df1e643cf8c6ea7df0b340b793ed812a034a636ce6103f2393a5e9c79317952eee5e78bba845f19441174bcf979e178c2f885ed17a52f3e63685e70bd62f3a636cbcd0be631b2847c053211d4fae6e893e98102351a9f3d0ad1be120fe25483bd092d08be19d824903b608bc1708861107d414e2099052a7cb44f496553e38cce08ea9f0c62308154f7e1e19146a7bb156434053db8e6226ba9ecc3cf228d44f602a843b227a3a229ebc67d1bd54f56208839ca7a70324966531583263c82433c2d70c1e)) (q (ReplayFast.packedGroup 6 0x47a44568861162a144c29986c918aa06740b78c1104d6478c8de8bf884d709ac6f391bd09dd147637d86ff0a3a30dc1a5816906fd14763658c4b0a3a12ac62684590dc61b1c62f86fb0dfa12f462784ed0d9a308c12e86c918aa1ac415a82ff05b62ea45698def17f20c540b18c2f0e1e058449185851ea1147605484ab189a1b1c62f84bd189e13b437f86b1109e229c8a7808d02c6034a277c30f1eca2fe2234c6fd033a30443668c2304ba1b2462a8c5f0d7a0b545bc808f05722594423884f0fc6414483388a712561a1c5c3848b0946313c27684690e7a18b493b8bf889172de435e846115e22bd462684c30dc61164051887b0916453c29d8575085e133c28e84ef1d151a1e82886cd18460ae437e825d0d32340c4c68c5b189e128c62686e30fca39cc1d581a70bb1192e2da8c2321aa046c19b81510c96312c36584af093a1bbc6278c4d0a662f04289868718be0bfc3d18ec88d0f0ae44018de7065a2fe40c1825106ca21d40dd88af0d0e09ba401c2ef05e230bc28390ba8c9716d461182b90d8a2e6c1438803162a044486f82fd05e2317c5fc8c2f0d8e19ac4778bc10c96061c62a50d5814202945bc84ab189906762da8c230dca0d2416a8bdd0d3a1a6436586c9189606745e081af06fe0ac40e980c9029a027c0c08b9b16f1067662a8c23037a061c86a8db3033a0c8495150d58bca43dc62d42db85b612f40538c4f0f46317a85ac32d21671414853c7c3076d2aae3258aaaa13f056c05d428b8516071a823c507208d41860518b9aa08703841a882a286530ca498a4fe7862a0b927b3c24f066a0daa7b2d077185d3d5e0c9918e9def0b441bc4e5382ca43bc5c349b782de26da142c28505160dac59c91e69c9309148ee4d17835617ac0e34d159ec60f02688c6e3052622cc8184d0da7624352685c1871a19342615c91da9a0b1b0c0c3936a9a071b840d68e729a0349f42e24cff9016456a67ec0a1231133ee164831b06f106d60da85d9072600c267cc33503520af47b34cf78a864c8a67ac3d50832446a2d9c6770cea16ca679c03f214d33c60418f6496ff089c1158f9e92172dfc7ab8e5312163922675c03d196d2dfe7ab8b7e8ac3106c2b04bf789da3ee25f9cbf317ed33a61fd916499b7134410592bb09e90d560d7835499a702146bc4cd191f62afa2edc1bf241506e62ed8ae103722a9a634c6eb0dd20ee2602cc6918d61e846204c0385360a5c0a44c01859a4fb25f9cc0117ea1e4c5f94c018f361e5c6004bf7980a2fdc3d08c02999b0b2416881a099970844664c3f3003601ba663ccc104265022662c3c5196d330e41781c68e7f1cfc3a581b299831d1c3ac81b28c63220c80e88850a6e1ce427b83ed0c6132fe26787311ded32f6369827e982b07a460a4cbb811213442318e4710fa220c80187ff203a444a65bc61703de2aca659c1ad0ca2240241fc6b5229509ee04a827a815702ac41f49718352092c0e1470d866a25c22bac6bb0e1a15d4349405781ee015a605c4cf18152dce2078b72995f104c39892bb27b5328e2309178993708046e747b78f6e1e2226ec43d09ba102a649c1ed1b1d32269b1823a98a30f542d6459f87aa2b2c2cf915e98334d8c0a245d3844e49821dec0590ba60ef260bc5c3182b08a48cd43b38b8608a41d94c0f889a13f2606d19911a929a626784130c561cc429e90b511e5277e30b81f914d113f628184fd0a0e277a605c05f2619030e35b80c3093e1bd25efc2c10d6e054462890b302212f7616a8706979f1adc22c88f886ab0d549334ba98d7e0bfc1374b9f88b2023c2354b9ba6d242cc143468389be14ba234c6830d1611a249ac8b312692e5e36691c885cb03841724b8f8d9a0b3c14040b38d6a1bda057c0b3015d270e04a831d0d9a3f9a4c6c0a102a60a1a05fc0a3017d1aae3618187229a071a151c319213d0a8635e8965109e1f8c453892b08d21a2c39d429583d643a2133c0630c3210c443f42658c2a10e443f426382da01da02dc26304ca342c1338d0900b6079c14a8ceb19f207ec0fc8cbf1b9e010c922860726410a5613182651a16016c0fa8cf884cb099c607426384ce016c131826503d219ec67f426584c60994133867b1b65098e132805b04c608040f78ce884c70a84132826700b6079c353869d053e0a5413182611a2a33cc663867f03fa37ac08681010ebe0dfc19742a184ca333402d426584ca40e433d826700b64d5c662426580b609941038caa84cb1aac02d81e705420a7c14a8265054609844e18607131a068a4e1c05b03ce0a8414f829504ca0a8c130819b131b010c66381ef19791aae02d81e705420a54355426780b6099c64781ed1915099e2ef8267131a270c02d81e705420a543558ce89387270c02d81e705420a540f786ab19d5270e02d81e705420a5467986ab83ae1aaa4c6c2671386263467490391975270e65f903919d526361338c730bbe0a5434e867d0e0e0a7c35386750f12016c150823b04c6075c81c8cf519ee50841148ba9173e1db43cc8cf10aa62e6a133c26700b633ec68281f119f1099e4c6810104cd263602d82a1053e0a541518d03197d099e2ef8295131a19f414f86a70cea1e2402d81e7054208ec350841d0302074c131826106fe0cbc321826719922a9c4e1801500de32da133c26104ce06140c48b949387263433a82a1053e) (q (ReplayFast.packedGroup 6 0xe342f285e9169616d40538a7705aa060c56082511eb942e650c85e513810b962de85df025a191432182e5209e3d4485c89f113da1e7c2f389e108aa275285cc2530cea3d927cdc08f1d8d3b2604784689cc317a42f58aea85cb19d41724e5780de4d9c7308e5703fa390a732caeb15de1e4c57b42e58462190c32285bd025a3b247b28fd31f3e0b9473281ed1f35416e3258a369fa73d9400d82031ffa39927b2c38d071e3edc2e18fae9d933d945138a2114121e7c22a8a149cdb3b244f84e65871a0e3c73285c31cd93e7e1c6838f1f9a170c7e94f9b871a0e3c7cd85c31f3d413e1c9838d005e006c87c86c90b6d3f6e2f08aea9f5300bc00d85b51eff08c40cd4e8b9d162d6a7b2ca210bce28727a8ca21143a17a44e04f078b861eb2764c9d10f4227b2745cb570f422b12729c3ad1fb539265588aeb0f422bba665c38d1a5132ee1c68de098bf36fc16f8d7c98ab100401681632671313e066809c842329cc3ce8a86825b084469b812d183b28f46ef40db85be036a5fcc0851bbd28f60428da2860b1b4c0d04211825a084418287e187e6006c8de806e842308440968cc9042e32ea182c2110cf60fcc00d806f042208546ef81d513a2313c71042e580364842108cc55025a0c1410882e51bbe38945fc83f30036008c1fc806f236637bc3f08aa700ee4d8c7f38a8b18be0664560858d19962b3451e80f702123ea460e8677157a40ec99f4c1d9bde04b47d48c1d0cee057481d8c0112b5332e6f7812d0ed2314c85980f712b62af40ae8c1c98bf0fcc1c9838d005e006c1fc81a114c60be456686cf216616c418ac60508ad0b9609683050422377c7128c5517f20fcc1fc83151bde08145028193032a298c560858d05ca2a2c17c8acd0ed203dc2828fa90c1e115a172c12d00460fe417280770fc335540418da2862b332c182421188061004017801b06fa084418e830f064a489c0d182d106fe0aa414f834d028e1c942d281b2860b2fe418285df1c4a315409683f307260e3400d806f237a36e42c98ac10b721b3c36b86d50d922b345318ab51592413c48988d918be0aec17783150fc22a2c23191ea98bf0fcc00d821b00dd315662a83f318be46cc6f74c5f9bbe04b462f4cbb9bde377c62fc35d1b45315662a8ddf17f238946dc8dcd249a19dc7134c5597f20c161c683811bbe07547108c4f060a2792627c1bf1b710c1697d8304989b313417982f5144d313650282fb1599312e6178a0505ee298a617c2f305e227f2611c95b05e6252a528c3f300360c8403743058b223dfa0c5c2df02f60c1412b824f0316294440d4c118a16125a096c3f307260e4401183f9071e15ac5fc845707b630446ef8e091c42308c2ea8e270b862ccc4778aa700ee42bc0968e1b23a2125c5b08511163d308e710803907e60fe422b83c30cea389465b8dcc982334dc1f983f90ad6115c1e18c1117f126ce1f983f91365304607d80e9020604046f78d711b162e1c7094bf9871a37f25c3c40d007a32ea5bcc6cf0b612bd620892e295a7112c03384df27c1272e21189ca8c030a6c3004a35809e486a4e7c40d099e14f48b949c3881a447a4c6c40d221a2bca3e0c7c117b924ae7db8b7f1d51130637284c0924737bc1018dde91df02046aa48a381023742415c2bf146a0daa413c09d266a471a403c41322be2b2c2308581257613da401c6490f7e1da23d6c431139d0d5616b83548e7b1c4c36387ad0ec1070616186bf0306450c0e04701869605941bb46ff811e3422362c2d110911aae18f87c505924a8a343c7190ecd192e52b87a114a50a3e3d78ae484e71384225937481730ae436181870be209cc355884f051e419c05c4585849a36422bac34b0692264228ec6b70ded11ae16186b50bde1bda234c459017e228c235426b8d661e7c37a415982b21f2c23491bc82b3056416d82d508d21f2c1be8bf902b22f742ef826b16f22f04161936d282617f462a8c1118b6061482d83250ae6209c62f88cb0d7618b42ca44ef8d7e060c13790b91c91122e6e781f71b7511a60a6826b16f205643e58bdd0bbe096c2fe936d1782316c62a82c3035611a405d86ab100e308c4c290fb030206148e3831b17f111a61358b7902b20234161817308d2313c6118e53030e201c4c290fa88d30c74783426b82de09ac4e18c2284d71f2c245846917820adc13584bd189e0b5425b837b0956312c1778c4d0d8a259442788a7229e13b41928c5e891711a45e082b7097a313c1a4834b068e30445c38c2f035212dc25590d5189631348f486e3251109ae25b826b056e2f04234c15905b71f2c12d426b82b209ac9b68c5484d7312c0ac826b0f962f72135c26b0c1a2f02135c08d030e1b1416a84ab01a612f43808c4d0152313c4158b8705de47a413787e311690676051828682b31b2462a86cd18461b2c62586c718be1a5c37d86ff02b22de40ce8c3708d20bbc17c8c2f068e0ba41bd8ef7170e05345e090d5030e2e6a0cec6cd184605645bc82b90d96312c04786fb0dfa09743648c550d8e317c32582ff21be211c42787e320a2229c24584a3189e13b43d182a082b31bec37e86cd18461b2c62586c718be12f42558c4f189a14745c391e9116a21e40ce8c37056a0cdc17f82db02b20da20cec6cb18961b34611851d170e1b1c62f86fb0dfa12f462784ed0956313435890d50c76) (ReplayFast.packedGroup 6 0x1b1c053875f005e1da41968713025a0fcc1c6801b0f3a28ac6fc81c521f201bc9a34ec582aa3b12735c05b0e921cf2182c02f00361b3c1824e6783121232727c38d1bf1332e07780f101e60dec8e58347248131b663687e118da46f46368e6728260b4433180a71996393c1be812d071a00bc00d9315236e28841928a270f3e1e4c50a8a2b1f7e11549e186109ccf008c1fc902b18da029c66591bd071a4c549864e4f98da1f8401182d528260fe48158ccb0c1a17f430180a7071a37e4017801b06fa399c8d78e4f1256417c4fc4c6d99960fcc1fc8c6d0c1639ac52883ff08ad39ae73580a718da087c0178ccb0c06006c306905e9cd7332c636860b19920fcc1c683f91ba234a40408d4704c6115a636c0a7071a37e40968e6b1992476c6365315871a3b267278df898db39ac66480a7025a0e346368ec904c60d249c292a30592489c9378a21142a1e6498a866714554c563cc879f14560a3c5134c6d999640cc6368677243131b67358cc91996029c1c68c6d261b27e433b892a9cd7029c1908e6b0ed24b8e081821ea28702845cd4e6b8642332c0538173025a0fcc017801b07f2482c1a6837908ae1814666821a9997029c096838d1cd629448a18df91996476e1c68321064a05cc7278a21144e1e7c50a4ccb9996476c1c692bb810a3652665ce6b14a2332a944c5271259450e7358321228549ce053812d1bf21cc46f9514397ba1b242da8e6b14a2029c1c6802f0036068c8a1926fa6964e0a8a1c5b517ba1b24017801b03462864053838d27893e761c9838f228539ae1c68df7014e1a047ce866725460b549338e6b07260e3c81985d9071a087c6368f50a4cf0df4096810307fe1da49054f9d814e0e346fc802307f240ac1be80a7025a0e346e88de11a8e1ccc0408d29020605943b489b900e6295a735c393071e06c4889868098db39ac63681fb1f3a3e3a922c9f115de2d3c85e8a82a41b291c1228a14a417482c9068b430f262cf2906c7990f3e2db2905cb6516d21e5459b426380460fe413151eb8da212128f4c2531409198e1c9838f0cc62b5a8f1d3490306061453b51dd875a128c55c51db871a37428e4c6050c0639228c7d17916da1e7459e51798f461e5c5a1495186a625428b9c7a30f4a2d927cfcf9f16ca1e9459e516593c21e7486e89f49dbb023c76e515b875a2c8a093c071024d02ce16380b2a29b2da43cb8b649d372b249fd8ad095cb0d645724e97825a3e7c3d087971f4a2da25bfc12d159a2b243c9879f15a23e9455e492b92563a5c5bf822d1f053a5e74b82291d35452e324806ea17741c47d583631e6141c61af83611e49029e33d80a69f3f1e843d18b369ecb25dc3d0895a814f029c1c68df69d93008c9b0459d8e4a16746634e5786ae3c8a053c393071e177c0538ec91eca192432190711f3e395c2f785ed15ce06c44ea507187260e34017801b071e2d5c5a58a210baa06c433189ed033e294c0c282451eb9395e7b286430c92016c05385df08060fcc1c9802f003600a41fc838f1f3e17bc85d86e70e262a1466090710346395c8a1c6610ba9395e1f9838d0036395c50e50bb80b604b4874879b0f32435485d90fb87260e3c37485d9198240ce14c9032a1d30e4c1c78b61036227d286ac393071e2b140d889d09f3f190c02d812d07260e3c5a386e90baa17643308cc105320a945a983790f362b027b2cec9014e177c1c9838f1f3e3d940968b5716b617cc3cf8ae7217711545994f9f9d92029c2ef812d1f3e2d5c7458b5b13d21e4c3cf82d116c22ccc2b588489f3f0e4c1c78f9f0ba93f6e1c9838f168e06c44f24f9f87260e3c0d8866113da27c43c989f49d93177c1c9838f1d923d9633a85d49d93177c2da86e500b6029c1c6802f003629ec76486490c8619ac3638cc1033e28744f487c1030643545624ec98bbe16d40538a7b025a2d6c35f8f6516c21e5459984bd095e128c4b98b071d922c7a7b2c0a716b6177c7b28ac517ba0d3434b86750f6d3d962da8a7b0d7e04b41c6801b005a0ad43d182ff166612f42578973013a2c1c088808f109e3b448338363033a128c58f42e58dce1c4c0d940a785ca029c2ef90bb281219ac7cf8fd31fb619d412a8f649fa72b242f08ac09f3f0b9485d80a70bbe50243358fdb21d200bc00d81a30b7a0c7c8898fd31f3d42ee172812d0c9242ec37690fb08aa2f425d4c2b51751444e9c280b5235d42ee87482130c92029c17285df025a19d47b28f9f06be444c81a90baa23f2d3c2f18aeea227444c81a8acca22711540968735223e444c59b511f88aa10041f9838d096614246f9511395921e5405a8b68a1f71784597879f169d3f6e51085e1143119be20183f90d8a0b44a09866e97a33f6c5e88ae29fb7178c7ed50e98bbe075405350bb9582178c5584f43871a0e3c79d85c31e8542e656a85e316053b9653b8b0312de2c6c764c2b91d91029e17285df005e006c05386491dca17942f485eb16962b8c2da84b30342179458185eb15c62d3c20083f3071a19d422a8f65165e14240df84ed1ee53b962ef802f003627942f185e113aa27b425985b5034227244ec89f108020fcc1c6801b005a12e425f850913c2209c4a384ed011e3b92053c2e500b6177c1c6802f003650240cf90b9217627942f089ed0dca16d40538cc113920b540c489d121ab0bf47b450bb8bbe)))) (q (q (ReplayFast.packedGroup 6 0x88456485ef0b4908861c6823318da091c56682410a0a2af44148a63030e3da405386c70ec21c645458c4b071a088407b93c6905331b4053812d0da6471c3b08ac90e261e645684247814e0e346fc8c6d025a1ccc3168a05048e2b243c9879f15a22af41198241014e20a4452c10d043920a61198241014e0e347d582231c9e040c75080831e61091e63680a7071a37e409687330466090412384ab13a1091e123838d1ed2471c0c38a62848f0e346fc8105021a3b447868e43010a3d72119c02f048e006c1198fdd05de31b45608241014e10041f9838d1bf2119c53181a30d860cb44148ac90cd7096c3658a8c88cf0cac1938acd0c5a2812119cc6d048e2b040c0824109d2029c096838d08ce2b3435d8df90e6618b4502866b15921e7c55e8503156a20a40c989d10bde3f3c4528ac50bfe2ac41199410914b16f422a861090532b040c08393005e006c1c78a63034247640ec884d158a236c2f0872f8ae6165a335c467048e090420083f3005e006c33585090d96395412d81a08cd70e341c7812d18da119c56680a71bf21ccc7e68241003600b42818ab50cd616d425e8a6312b6027476e466b8bfa182c56291dd1561119e123824109d231b42828507157a2ad46368ac1030200bc00d84670e5e2b2433593088e5f1b0463680a7025a1e6456887131f3a1d8456286d30bc2298c2d2c23321c9119e6368ac10d820604053812d0bbe119c564879915a208cc38990e50ec21b4c53144678bbe2b043608181005e006c0e285fd03422b145cb8573011a165c4528466848f090463680a7025a0e4c1c682470b4a14143678761157a16c43898ad10f32180c56445a598da2b34053812d07260e341c8838f1bf21ccc3978fcd1a1e20a42ef85a52392181c30185fb13a22b2456287930f3e0b140d583ad15a22af455c8f59241212945ef8a8a90530e3420083f30726410454642478302090463680a7025a10041f98393071a0bbc123832d064e06545668a6313a21afc15b826f162a244c41485b120821b242848455159250445584829a3922544a088ac8848f09040868c6d014e0e347648a04848331b4053838d005e006c1208247159a1da4195832d1dc620a40cd4ee398da091c56680a70ed20cb477d8a049da318b40c38a05064e298a5efc99726de256a4a8c02f0036180c3068fdc8483091c12047b1875a128c58d44ab8c1a0752123c38d24e50906053838d005e006c25582410ed20cac19682470f6220a613881a28f63029c3b4832d06560bbc096838d00460fe4414926f144227f43d2879b142a28ac7fa87b121ba261c03e86d113f228345ef894b02e23b12414c0a70ed20cb466442478482029c3b4832d005e0cac17784ab025a0e3400d819b1eb6091c017801b03363bea123ca2113fa270450c82c10f361ae48f185ef145609bc86e884d13f226144b842418956090208ec12d16ca1e6c5b680a7071a37e4513811d04a2192c1238f831d9207e40ed8fab155203d44a8425186ae199c791411d944e06040968b650f362db437382c10dba31b402d9173167a029c1c9838d005e006c1c889f1033e066c12886d70b6206cc7ac85df0bf61c245548e8b04be0ccc62681ab038620944148025052221d417182e106ca416c08e86671d8f3e944dc47a78f4e289a0c2c393071a060c0c28a83169e394e36b85b8848304b45b2879b16da45cc59e802307f218bc72983570cce06bc7d280770481394e096864b071a093c6e84e4f80460fe403b902b0cce3e92317c9f1071a18222ccc38d0b3227c4304c2571ba11666193827b12f60e347ab822301f6056c8388f3089571824317846909560c9c8e344ab88d22a0c2cc84ab04b5209e04783ad1dc512ae053875f169e0e3400d802d0d962c3c255897b1c9e209c0478ee90b1e1bf477344ab87260e341c786fd097e12ac0d88aef164e2d6c2f18e528b332a0c053875f169e1b0c1c689f1030e3dcc2cc812d08020e341fc84bd167a12ac29e85431eea3c340b185308b330e341c8897b1c9e12743658485164e023405185989c9f25ec1c6801b005a2c3c4138f9a8ebf0e4c1c6875e88d3029c1c9838d08d22e7e36488a78c0616c2234c181005e006c5a78469150606843618e4f167a12bc58784bd12f64da442788a709462e7c5934e4f825a0e4c1c6838f0f3a2db4306825b03b21a5c3658b5b1702295c72784bf09562bbc88f8e53164d393e5878a83071a006c016897b013a023c1278ed088d306042da832703262e5c7e889f1011a026c4bd82bd161e1b042348b3d02be182c2fe8aef16b602ec84a8d1688d325ec2518469164d18be017801b0c5e393c0d18311033d393e3018fa88ebf1b242dc462f8c12289c0538efa8c13029c1c6802f00360e443b486c70ebe1c64195832d20be18240d1862f1c9e29dc5978a19038a12f493789e512de041c0c184851d8e023c5814e4f86560cb4017801b0d8e18240d183f3071a393c3d389fc9c9f0cac196802f00361b1c30481a305de0e3415a86c31c9e3bec50081c51382478c7b98f5504de104c30b88470c6e009447990e3203a448277dc3f3071a006c3d3c06f24dd18261c9838d0b6216e430492268c5f1b1c053875f0e261da41958a87065a28ac01786ed025a0e4c1c6801b0f4e24e46fc81c5117243e44fa93470b72060c07a8b531df63dcc3179120a0bf) (q (ReplayFast.packedGroup 6 0x4b43d08f9f03620d9405489b5066e0afc05081270fb211a433086671d1606b482d4469834e04b41c9838f0bba3a2c0d681ab20b6395c7364365825a0e4c1c786e10dc63a2c59186610bba148c152878c824f04b43d080a9136a02840a882bf05ea0cdc0d8881910ea0d94234866723a208f4285812688d30d6c127905a815304b40d88f9f06b61e841c7835902ce3a5c9448527241243643338aa516463a2c567905b180e097c17a81ad015225dc15f80a30fb2218c8e980d51c9e050a054c12d1f3e06c429383590152393c0a4446786b205ac9e0446586b247e2170c4551c910a3e0538aff0c060e5c59742478db21212120d18f15a22b343ca8abc8443119453841b1a29a1e843cd8b6c827f1b9c389811d80b606ca053cc6d014e04b41c9838d005e006c1c88241044204fc1238469023a06c428284650dce1c4c02d8749004e16640d141b18bbe06041c6802f00363e7c6fc8503036239b40d082bd0bf63a2c0d5828f0f422c3c54186b722ae0d7c246428f94fe2c2c5b286bd0e664daa0d8c5df07260e3c30381d91d1606c446e88cb0fc6244c1478a7f17522d92147c7a121ca2a0a0d8c1b10f422c3c5a785730d6e165a0d8cb4b16ca1aec397411d88d2091c09f81810442090463680a7025a0e4c1c681b10b621a5c3678f9f1bf2047453f8b65229a0ad4399872917523e747df8847109a3a2c3258025130a0a3c736819514420b845528f6d06a603e4176428f92e21154730411d814e0e34096824718da06c41c985b10d9e088434b86b1027e06043d0879b023a2db40ca8f9d1f7e39b4745864b04ae17a49a941b188d2091c09f8221048231b40968393071a00bc00d838f0342068c0d885890f420a3c7cf8e8b169e17847da856706c63cfa147c7a507260e3c0d8838d0a0a0cb42338b330bc20a3c7e7458988d204fc017801b0346088412080a7025a0e342c4832d0b334b8c85d458987260e3c09f801b08d200bc0d081b1048e2d5c5a5857314fe1b0c0c08221025a3e7c5b28ba9109a115446d8bd10b2d158e1c9838d242911a6053812d048e090411082330abe3e7a123c13f0442029c096838d005e006c12385631bf243e42c4873d0b3211a2304c393071a2e7a2c4c589044204b4017813f0ac6006c87c8247216611a4053838d1bf216663998de08b1300bc09f8563003643e412382210482029c096838d22f211a4363858903422e5c07f90ba8b130e4c1c688a68ac7091c1108241025a10041f9838d038a096c36585090ac642ea123c247027e029c1c9838d005e006c7ee86c912a216c2123c589048d070e017801b1efe068a09fc241027e070c8e3810b171d070e09f82210482029c09683f3071a006c0e187a1046616643d34233825a14141958608838704fc1108241014e04b411981c30a0a1826369908108c908ce1c6810d064e49bc51041c3825a029c1c68df916ca1ccc65d413f84420904053812d071a08cc0e1813f1bf218245b2862d144222943174609838608cc2c0813f048204b41108f9f0a061b6c63680a707260e443d0879b15062db47ac8aa905e21824086821d065d18261c68f69031218bc513413f825a08840e182410a0a11943738233014e0e4c1c6839100b61d2409f87a514fe18240c48a210c5f088c08190ba8c1311941c68f6906c20bc47868aa501da29d209fc05b025a1194373871303661ac486e8a73166e291c09f89e1030e17bc1259352827f029c1c68df9025a0e4c1c781d91666178409f867722160a3e1af8fb4827f4374523838d00460a3c4aa813f125511962328b430f362cda232c7a50f3a2da20e1c2210482029c09681c30a0a1b1c23285890e7a096c2f8c9e10f3a27d22c4c6e504820e4c1c8805b0e9111960e186c70482141411985810442029c096838d08ca1a9c6768761065a478a232c6c70dca0e4c1c683910e9206cc39e87190422061c7b482f115361e7455641c384661604110812d08ca2a0c15a86c30b122bbc12389f1248a061c2f885fd16b606ac2b9859711ba1f8c417826f06be070a123c2470481169625985088b13090420083f3096612e4284446588ca0e34304822088cb08cc35d8221025a1e8c12084e9014e0e346fc8729048e27244f0825d0a06128c4ec89dd0dc6116423288a1115224243f185891751091e20083f30cd508ce110824118da029c0968393071a006c016838f048e08cc2d2875f169e29dc4f287a3165e076428184b909462d1c25e8b0315c62c6c4b7809d104d16961c68e6d0b4a2d3c3d08b4a8b4b181c1c0424787260e34282824725a2119e59787a51695091e1c983910dca1d7c597879d1cd62d4a119c221048204b41198b4f14ee1e843d186bf16962cbc28184a3097a3b92119c221014e04b41c693c30ebe08cc8a68fbf0c96092c6e84233825a08840de87a10c5d088663680a7025a0e4c1c68233044216e49e183810ebe1b3c36b85df15922b3453187930c0e0aec8728ad113a224647df898520e628da110c233048231b4096839307220e3c560805b048e2b342828abd044227440ec81c5158a2b247e9879915a21b9c86e8749146e20a40d68a6321ca244486189010c9e4244147422198da2b041238acd014e0e346fc805b046609041c9839104420cb4233874923c633ba110cc6d0482091c5668507156a1b042828abd046613a44148a63030e) (ReplayFast.packedGroup 6 0x12bc581896f011e2b8c1c6838f21550676385812d0f2a165c0d882d50ed61b7c053840308020fcc1c6801b07f200b435d819d097e12e430584b312d6129c2da8aff0a122c5c2978a73013a116404781c91de23bbc28b8731145a26a493b864c833b04b43ca81b10ed61b7c20083f9071e0674120824b15fe12dc365849d12d62f7416d8b170a5e17f44f080a316660b0c1d681ab230e326470088e50ee22172125c05b03621dac14384af14d6092c0c0818709562762125c4af09462bec00d8597072600bc1c7824b13b218340ec8b070bc636cc0d181732379092e535802f00360e3c0de81a11b5a42f41d685fd160d090656f84af15a90676385812d0f2a016c0d882d50ed61b7c053839715be09042ef85fd0c1a2b9c4ea828714ce06742518ad8833b061c15b812d0f2a029c1cb8adf0d761c2c22c824b0fc60674137895f05de4a52143c6e50806100436681b30e4a0d1c524424b8ae61b7c47286931966097412f8a3b14ce2a3c18592a28483029c1cb84610d76165c02d86e5025a0e3400d802d097a16d4251895f14ce027456c825d011e11640e4819d11521a4c8a7858b0b0e1cd45168db3198e3b820cec7e310161bfc0ce82ef029a0df20e4c25d0b22160c89a936883631dac03e80a7025a09042578ab502bf165c25c8ac101530e5c558407d814e04b41ad807d0ed61e5c12081b1097212bc2cb8aef161e0e5c5a7407d81522db4096815f1f3e0d6c5b282c100fa2d3c1708b65014e04b42f68397161e4544488891d218641440e48fa51372409c554824b09322c9a125c6dd014a4624118c12d07260e3c0d385dd1d1606b41d6905b2062142c8e841c98c9e199c330905b1d1606b4480407d80fa04b41ad815f01522db428e8e8b1f3e2d941608231050e39b42638e4906ae199c7df878d1f4a1c7c285852313722aa4593833704be0eb40528d1080fb04b41ad815f01522db428e8e8b1f3e2d941608231050e39b42638e490be6008c1fc905b049607242e2864f1f4a26e403e85988b8b20bc48e88252186171434286f68b3301cc6a1451d8bf63e72263c1ab03523a2c331905a850f04b41c9838f03b23a2c14381ad04a2416a143cb65025a39241c9838f03b23a2c2f384c70a3a0a1c587451d8bce1adc37b8911218641442528b27075a17243f2864f1d8d131e5b2812d1c920e4c1c781d91d16179c36e897b050e2c3c28e891d098e0e3c2919209125a26e467e8aa8850f181c1c9838d07221b548208f590b6e19145548181032e31342468a828463057c09684551f3d057e2cb80a9169e029c0af8b3d09722bbc1cb84af161d057e0548b6d051e2d6c5a780a707260e44143860d0c1627c45778397161e12dc365897b1eb2057c1188aa8850f02a45b6828f16b61b842da8a8304ba0ad41678aef09662c3c1f3825b094e12fc34b8b2712f62e04051815f14ae0a1c19a81ad200d0f9e5418b4f005e006c4f881a10d590b3e2da8b4f014e00bc00d83c3072e2c3c365825b03424912147c5fd1f3908c60d586e10666097c25b897b057e127459380a3200e0302093c6cb059e16d2054c12d07260e3c3d180a9024e08c48c78feb1f7e165c59986970e3e2cbc12d8a9b13c2166417a82bd035617943058adf051e341453982cf859e026c13f8951050108c609380a9014e12bc2cb84b90cc6180c25183570cce3efc7d2878d0d2e1c2438f850b097a096c1188589066e171c4ec8b0712c62bec1f38a928b8f0e5c4f28b4712de2c6c54e83e7857a06ac05183ad04be3442118c9d515aa2b8c4af8ad9151e2b9c15e81ab0d7a028c371845904be0ccc1f341278152029c09385c7095e08c431784b90b2e180a317c0a709464a247d284650e1212f425c85970c9e18bc4ea8ad515c62b6454786610d7a116412f88e115cd18be330864b072e292c4f28b4712de2c6c54e824b0dc217ac317464b947e2764583896321722bec549824b0dc218be051866a8463029c11884b90c06119434b825a8c072bdc5a983971625171e09687a3014e0e4c1c7918f148e482419a8b170dc6171c11883110c1a1bbc0ec8b2f14e61b2c599825d056a2bfc0d6839715be12fc4b580a322d5171e096918f13c2166415e81a90496177c2fe86030c162ccc5978adf075a41642e34127815204b43d18127231e291c4d4862f13c21b042ccc64b165e165e2cb85988d83092c096918f07260e442ef85fd0c162ccc56f86e1051e12dc365896b1eb2028454d866b84be33e2325c58113c200bc00d85b51f3a068453986ad166518be19a812d0f46029c1c9838f04620c4430686ef03b22cbc53986cb1666097415a8aff0dc206b41cb8adf097e25ac86f80a1201116661188603209d049e05484b90ad6049a2cbc6450c11049e05381510b2e12f4093459780460fe403e80a7046212bc2c48ec514960e5c51f4589935a0e5c4cf415180460fe403e8a3b1d8a266a093c02307f201f4093894f131627140a8836584ae3642093c38f1d8a093c4a189830946056c4d18c851902365c05183c519f102a609687a100460fe40d880a9136a049c552871f1f7e01f41ad905b03620d4c38f8f6d05da03ac7624127815204b41ad87a1024e3d94096858906ca008c1fc807704790d967cf8171136a0d6c01183f906c916267cf8171136a06c41ad802307f2199c1b2d05b00fa3b12093c25f06b6))) (q (ReplayFast.packedGroup 6 0x2545608f9d0dae19b474581810332065c2f38a051cda4ff451b83570cce154c3c64171871a0e4404d8503048d02562ef807d159204b4130816d15a21b9c053839307220e5c56086d70c0e06cc7ac8e6d1516504448c898502e2256c04a857f059a0c9c1408a0503024ff451b86672076034a0b8c12d0c0e39b4263807d15920b142ef86dd071a4dbc0e3899703022dfc33893c2824f01f4054c5b5014e165c305812701522b020b5c07d02e205ac2cb8ac1014e060c2da81270c1602a60548ab4830701f40b581710ad62af40e4814d14c6060c05c41c98b2e2b0405384b7156a0e5c25f8ab08173298c2cb8ac1014e006c016895b01722ad404e84ed072e023c558860b094e3bbc55c859120c102e62cb8ac1071a0e4436584b3090a096c558808d017227420c1c07d02e205ac2b5859715821aec0b68ad1051e2b1420083f30a12041407684b70d9612cc53a895b04b62ac454582b913a217ac17c8d0a82e315ac0b5816d08020e441fc838f02e20a9c14f834d06960d1c0ba836d16862ab44de85350d9a125c5438b2b05f24eaa0b8c16b05aa0de4082832102d633242cb9409014e008c1fc816f02ca0c7407e80770386242c50a89fd1432252c4c386bf014205c4506808f09da0e5c1c6838f1c7a104401c806d0fce222431d8e7f07623baa0b8c38d07221b2c242416b825a060c3cf816d00fa07245688abd02d6155c496416b825a060c3cf807d03922af40b68ad10dba05341c78a8b04be05c45bf920902d6199c3308ab912b6416c74580a3058e0cec0d6840882e301f40e48a8b025a060c3cf8abd029a265c0b8895b01420b1c36e828d01420cf412f816d00fa2b44096829108d2199c330905b1a063a2a0e4c12d03061e7c200802307f200b40e48173241605944d4807701ca418c54d8a4700e6092c7418e9503b60b7c50a83211b9d092e124824d142a278419080b4847f06541c041c982e604b4905830f1ed9060e0b6807d15922da41a688b10305070612481db1c9506760d481c0830729fc03e8ac902da2da4096818305de1cd417c80b5154a27b438f8a751f7e03b4529824d1ba9060e03e8ac902da2da453f81730d7e0fcc1fc8183033a25dc15c8d09022209bc0468b0b0302072405a8dcf13da06fc0c38de9062a2d2a0e4c40307e60e341c88a5106420414510848512161b54326419d80fa05bc564418380fa2b240c1816f12ed060e0b68b69071e060c05080a3136a48245914183909e419c53f82b9047d05b603e812d0ed60674905816d0f262b240e4817303060c3c1be418386fa0c840c142418a4a05120c1c12d0f262a943008a7f05f20cfc35f825d0e161b7c1c8838f1442090452983490cc6504c5ab829905660b441698183047627b44bb88470c9e06ac3ed877b0522142c051849716450906096879314422a9453f82f9067e1afc3858401072600b41c7907703b6218c43081bb1262060c1bf834b136a03940e981d90cde2d5c3288f1f0ef6048477e41d3944229fc017801b13da066c122884a83070acc168826f030627b20e4c19d00fa04b40b6879315921dac402920a83630b241a3830b06f505b6096819d0ed6482c22a81b1161e01f4566816d025a06743b5805b2416029c7328397169e1b5c0ba8a48836301f456691c502d905d6201840105520d1ca0b416d833a2d9403e8acd025a1dac9058393071e2a0c15d81b105a207645ad816d0bbe181c3078b4f1cca454448890c31966295c0b9941282db06745b2812d0ed60e4c1c781b103b22d6c905816d161e12b473285e700fa2b341688a830d720aec12e8175034e075a0d8c16d161e06745b28a830d720aec096876b24160e3c4f881b1095a39942f984990dee2c9c48c90b1130a2d6c331907314ad06c64f8816d161e0674541812d0ed6482c0d884ad13e22d3c2ef8b650576399430891510cc6246452b898520e506c62ef816d161e06745b28a830d720aec12e812d0ed6482c2fd860516b639940d581758dbe12c424c86f712f62c9c48880a3075a430c148876f0b9105b60ce8a83025a1dac905824116b605b40ba89f1036218140e441b193e22d9415d86b90bbe1bdc4898b15169e18440c384bb26d225ea0bac12d033a1dac05386070c1e2d3c1cb8e6482db0904541807d159a04b40ce876b241605d4125816c82eb09045ad8a83033a2d94096876b24160e344f883e70bd205d40c0818307021914513417595060aec35c86f712262c546d9918d0362489a0b6c07d159a04b40ce876b00b6482c201840107220b440e9818102da50641bf837d05520d1c2ce416d829a05b40ba89b9228625ea125c299054a15ac1bf4241833a2d9454186b9025a1dac9058393071e076433189f114ae06a412690f308aa2bba0e4ce65033a2d9435c941112262c5448c8985057601f4566812d0ed6482c68b8183144e06c44b282ef07fd06c603e8acd011e25ec0b891bc833b1dac096840107e6006c1fc802d033a06c425f84b90c1612cc4bd84a7167a16d45878509164e14bc541809d0a22028c04782b910f63bb445a8543265106c62cb819d169e1dac053840107f20e3c5778397059e2c3c12585fd093a2cf45ad8b270a5e14441d68e00833b165c02d81b10ed604b43ca819d165e0a1c25e859714ee12e457184af1606006c016838f12de027404781c90bfa2d1c3d88d648393) (q (ReplayFast.packedGroup 6 0x10041c983910ada05dc3e78fe70dca149e37d93f48a4b14940ad815d157914964ad816112d5148e0d7925e8a3b183c28e82d107e619fc33b809502da2db4424834d234e1e3228ec67f00f9145e644823c89f306bc9c444ef96720daa26ec07d07220e3c05884970aaa4972263cc89205501f603e8095159912de04a816d16d912ae2558929014226d2255c929166e25dc4da8157212d12964c982f9131d128e4e482ff13a106160c08184893f198c5ad428d89ae0a32247c405217d0976107825c88d30d5c9f144658f72393a22cc1eb257d10262098cbe87cf0e4426e43e58826277a133c38704cd0ef61028a7886f7104c9ed430386020c0a0cec035033902ce2f680b2868f00e49ea43458f2a0d121a0c43b26210cf61a687b6866f1adca084327835e219a18ac54d26610c2e3e393d0846b10649da417d846a05f2171c6c70f810b8622283bc85b70d343d940958e4e0252169c413274d0b3e0fa8b4c854b1034598429f806a4b72149c41315f90a4680191b0851f018c956428d8d4a123a143d02507c90a06206910284bb00d4978425b882a4bd2125c03525a9091620991108463104c4ba421d881e426a0edd39f205d074e20a90208363104c27c419d841e4bca0c8c413149905d6207924a82d7103c2e64127870e4a5a088c1fd03210256096816b012a049c088920b043a02540b5837d05de04b4093811124162124164829902ea1b141a693e3033a1e7c4bb89ed14a605742c2419d93c229cc4b58a15148e48340ce4183921628520bac09502d646f2088c455022105c65528a2114a6076c0e9415f805e006c0cd8983130e262c4c78993048a2102088c127012a05ac0b680a7025a100c1c9838f00b6044416886c503b2504c1bf8b691cca2d8452d834b068e05d436e86b30bce06b44de8aad02be180c36c8a8705764dbc0d8415f85a2505430385ab28310446093809502d6057c0b8851d030627b44ea89e90bce1acc36e834d071a0e44424860106fa06cc15982d305920bbc4e28947139206b412e86f71222244c7398b1513063424088852708ca02344ec81450d2e03e424241838a3a060c5758ae70d66398428e8ae703560b1437b8919130a06cc8328a3a8307060c10ec2d31091060e28e818316ae25dc2f582c30a3a2d5c0d5884906fa06cc16482ef14a629fc35f84ef26d628840c086450fc208720c1c6b3030608c2123c1ab21e508c62f9884906fa0b2417781b3145e20f419089f88367212414c86671c9e48620b8c15f024e02540b5816d025a2da473289f50be605c4543837d05de20f41908a2a830706a412690f282e3016c04a816b05921b5c0d9415f80b6049c04a816b02da029c096815f16d2180c5a98e6513ea05c4a098a5b03062a1c36c81b382ea0dfa0c1c187030606c6258897e830717b482a80b282e32d4c5b485ed13ea00bc00d82d3059233344bf8a87016642f40c389190c22261433193ff14b5057e04a816b06fa006c424802f199a0b243f0817113ca27240af8189064227020b8c37d02be0c848f1415f9a42369c0428d8c824f02540b5816d014e0b5409384af0b2e12e4424860282b3478c4f289c903122702093c09502d605b4096840107e6006c1fc802d02be049c13481711686056425f84b312fe129c2848b13013a023c29784ed1d7a1504776417185aa2122093c09505aa05ac424816d150e049c30585b482bf0fcc1fc89ea824f165c02d86e5012a05ac0b680a7080610043018a870d9606c4a0b40b987e60fe422b409582da01f4053839307222b4404a8a63024e165c14781c915822b144ad82b901720e5c2f18ab50d963d6412d8a8b13a20be40d58d04817301f4093815f157a07244ad809508020fcc55884b30a12057405c415f824e01f40a4c4af156a057c053412780fa025453186bf04ba05b4568812d07220e3c564879f05762af4093892d15160be40a48ab92412125c252899709320a9c4ad8ab50f1a436408886671d16211c681905a829304b403e816d15a2025453186bf15920aec3cf8abd024e24b454582f908aa3924387814902e22dfc23386670cc2035482d8e8b0676179c72c82e282e3052403e8ac9025a05b4568809514c61afc15d879f157a115472480a7132e12c455a83971582147474583ad0bce1f9424f86f6829304b403e816b02da2b4404a8a630d7e2b243cf8abd024e24b422a8e49080200b44ad8e4f0292265c0728183029e421a0a4c12d02da01f4568838f16fe0d6460181490cc219dc1558e8b03ae42c4736412780fa04b4564879f157a025453182bb0d7e09740b68ad10a16148c2938ab9132e02940b88a8b0e1e0be4093895b03063924118887b036508c603e8ac9057622b458a8111036712b455a418380fa2b2412e82bb02e22a2c05286dd025a060c45a88b32312246c26390e50bbe179c86a418380fa2b2405286dd02da2b440539031075a0f14562936f0cc208c20b8c0a500fa2b2436e812d02da2b441c983910e3e3d648138fbf0c9e198482d8e8b068206b442b8293148222cc875887b15821b5455a412780fa05b4568812d15921e7c55e85231572149c4cb80a50a16025453182bb0dba09742588ab510f615c445688b50bbe2f3c8c48f9d0b823a2a04ac07d02d604b40938ac90d661e7c55e812d05c201f40b88ab5159204b40b68ad1014e0e4c00d83c3072e) (ReplayFast.packedGroup 6 0x147420083f905a21f343e58b3d0a5e2d9428880d312f60c9c33c8a570ca23862069c51102da1e440ae80a3058e075c0d381af0a92295c46686510685028605280bd094e2d9424d8b0f0d6e128459e84a912f6057428e838f03aa06040698a83011e2e6c11f80a10f22482c90489b881a7147447181d5028e029405e84a716ca1bac1c9838f03b22d6c20183f30036065c0c98bfd0c9a2d3c0378a27035e178452b82491f12396c0fd8fc8817b0fcc1fc8457014a0e4c1c781d90ad215ac2a9816d00fa19bc9488b6c814b02542b480bd014a025428e8393071e076402d802307f2034c29282d10f961eec0a381d706ee069c0d782ef20560c040ae830f06422ccc5a18a47142a08bc54d40d381a6029404a86790a3a051c6c880e11e46008c1fc902b146e34f41158da081c3051c01183f905a20ddc0eb8a51035e40ac69e80811a3d034e05e80a507e60fe422b80950a3a0e4c1c781d900b6100c200839106b614946c880d30dca1ed437d84a711561abc0d7872508020fe4297835b049e296c52185851b35034e04a835b0f9e147433e8599017a1494052867903aa06040698d9103aa166404a879101c20b0437a891d10f23d9c12a81bb0326094451741bb93f227f40d7895c81c329fc0cb81931696288412a862d1e59034e04a8791056a2ea417f8b1510e6244c1b486f506660cd4552852314a502f605283f307f2115c04a867d0f22147420082d7097e0c9c2cc814703aa40fc0c0926d096a0aac069808d017a03840b081bb047e2cda0ddc161180229ca070c0950f22038411f8c01037502f616b903f0556034c04681d50302051c04a8791017a090c0dd823f01c32b2459b80e11615090e81f82ab180108fe15d914522c106ee5318a7314d603862bf84ed281d02f60468181012a1e4460080bd05821bd4489891d162a21e45d48f67145d02f604a8791166e2c2c53f84ed056a0bfc15040a587e60fe422b80950cf219f428e8393071e0764200814d017a0b5c25f83270b32051c0ea818124da12a425a80cd02de1f3c05282ef01c206ec5ab8b3714a62c2c1278bf683770534869870d02c6262a070c181012a1e440de838f21aa2b2455e8a37156a13b42a58fb911a209240dd8a0523b2064c53140a5829a058c20083f90a6231843c7869704fe03840528ab9164608fc53740e1932e262c4da84a50e19029604a8791014a090c289854901c223445858ab5122a0b0437a4243957a2cdc539823f85fe434a070c0950f2221ec45688af162a23442a48abd175229ca05ec3f9012a19e433e851d07260e3c0ec8401004602f416887cb0f760dbc1b985990b8e01dc29a82430b5603846f3858716562c5c28a89a281c314741fc80bd05a2100404a87bb0b8e14d42d5867906de008c03b8243091219f43e5859906e60e4c1c781d900b60e3417d80e10b3a08fc50840e18b3202541b982d1029a1e442c383010ada03843858b6885f70fcc00d81e717ca0bec0378e5112ae13e454b45ab87220e3c2d545c7817a0b4404a83730e0117061c8838f0162125a244c095017a0dcc1b782e7012a02f4168837309121eec3e5867d0a3a0e4c1c781d9071a0e4434b85b10b8203a42e285ab043e2c7c5918a111636178472e45c588020fe409585348b83025405e836f06e641222d5c8df092d167658f8b2b162e2c8c5218b1b134619442f085151fc5122628e80950cfa02f43e5859906de19e479184888b330e4c1c686b10d661aec2d88b4a89130fe4011902b012a02f43dd83730f960b440a6851d07260e3c0ec805b0b0e122452287090adb02543c8830101c22d5c5b48b3714a61524899856c8913025405e87bb07260e3c0ec82d10f960dcc244858789f225fc288896a89f3137404a879105b224443ed84f916662d0c523870b0ad913e628885130e0226f226ecb690a222cda244c0e907f2008c8158401012a02f43dd84870a5e0dcc33e8de701da385c39c8e6e860325cc4bf896b09f225da070c0a301c20b6616386f481c3244448d87db20a2234c24485490d162ccc5a1856d148d02f60a680950cf20e4c1c781d900b60e44011817701c21f3c26e86e706b22b3c16c80bd0a1642bc3be812b04861abc35882ed012a1e442c380a30b160c0437a891b123a234c43c8549157a3d9c52340bd812a19e40a680e10f9e05dc26e82d90cfa14741c9838f03b20e3463090c90d2e1c242d882510b0e162c05e86b30d762d2a2c5c2c7057e2b2205ec14d0b0e028c0bb84dd159e02543c880bd0dea0c065ab8ac9154a294c12f824f035a411205ec0a302ee13740a680950f220e341c889131236236483388d3017a0234262848509d2040c082854b0e76087c55e83011429161e4ad897712ae253c17a870c8a4f1afc3598a7e85b302543c8896716462ae415f86b30dea247443c8f6704a2290a070c0950a3a016c201840107260e4437287b501c2149a0a5c51111ad03860bb835101c20bb416c83f307f2115c20084a703ae14bc155802307f242640a581af20551616292870b012a1e442888abd166625ac19c82bf018220043ed856d21c2291c32785228b072f447ed8ae70bda2d5a2bfca51136d13e635980950f220e4c1c684f91266245437891610bc2254c4b781970dae16da27cc70b012a1e441a289430ada253c27c8ef90c9e259c28887728adb194487645558806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc1c9838d071e17942f481ab16ca2cdc5a590410a122c2c2768dff0b8638420d5c7cb0c122b020b6c38f072603842ef86790baa1e440c2814b00b602841f983f913e227a40b689d104aa270413f89e108ae090c0b081ab0f6a12fc25982b70aaa27642768f4884ff0e3c1c985df0cf217544f487c908aa27b42f389d4848702840a580e102da274412a89c1071e0e4c2ef86790baa27a43c8818500b60fcc1fc89e108ae05840d587b50c1212fc4f285550b1a3d0a0d5c9d113e2177c1c689ed0b320b042f086f513ca244c8cf8563162a06044e4824304dd05b6050838f0726177c33c85d513d227c43c8818507e60e34017801b07f21f343e5845713da16642f089e52082467c2b189d9030227240cd823f011a023c19089ef128d03860b680a10296038433c867f1c3e353c115823d138905b6050818501c206ac49f802307f240ac03b82250cf219fc0b685c113ba0e341c18e1d1c2a387c6fb840f0a221434287861525562ada0b6c3f9004640ac0a580a1215e3674042816102ba34c44e8816d128d071e28585110b8227720d5c56913c103860a58257049a06ac07081c70cc62b143e68b32838f291c3e68a3681c3052c12681ab038e094c12b879104fe28dc3dd87cb01c2296c52982c50d66479448889190fb626141a2898b0516142c28885c114850a2e3c8828b21a109fe3c88663158a28743dd87cb16c22d5c35991e512221f6c1a289b104fe473c7f38aa084ff142c28885c1163d071e24f8a56835709fc0a58257159a1f2c5b282c50f221be448c89850f9a0b640d583f3071a0fe433c867f08ae0f0c70f8df724f6071a13fc14b04ae1e441f983f904fe1ee43dd87b5157a2b2416286b323ca246c83388d30cfe115c18084ed156a126c25a8ab905f6256a180c40107e6152c292926d1c1909fe13f85690cfe052c12b8253140a016c1f983f90f9e115c25f85550a4a367215bc40107e60fe42b285090f9e12cc22b427f83560614050840107260e34017801b0f96038413f8527056e0bbc33f8db305fe0684820856085b3061433f8e1c856f1f2c3c88f7114fe0b14938427f81c21f2c3e681ab0296094c3c88185014200bc00d82d9056e09fc0cf831b0f9a061420083f3238a142433f82ff9c3a37a439c8e0c85b3061433f8562856f1e445a582c50d6649c2070c7cb0f9a052c1298791030a060415b82d901c24b0c50c42d98f9a06040c283f3071a0fe416c91e3233e115a16cc3210302061410d42b7829606041268253030a02841c68581030e09fc0ac8a2f150e29cc53f91e712221f6c1a2898f0642088c0b6816512a605746ca85931b3d09fe9618a15144228ac8f389110fb60d144c3831d04fd06160a5867d0c4e028404a807d096e27c41a68253049a289c52b8cfb0c8a198c5418b4f16b60adc0c386c30bca15cc0d58595198623720a5c0a107260e3c0a5867d0cea19ec04a807d096e17544f8834d16b61e2434b8bdd16ca17a46ec414b830a052c0c08393071a0e3c33f86790702175416c8b471bb2374c2e18ddc85b30b64a068df885b316442c98fc8830b052c0c080a107e60e3404a807d096e27c40c2834d144e33ec5418187169e467c9e191471ce1052e050814b012a12dc4f882d90bbe3e745ad85e50bd22d3c2cb8b6485b3052c25b807d07e6376433b83db228e4a420a5c14b05b20a8217dc15d01810b6605083f307f219e416c856908ad0b661c783930bbe17544f4838d08aa0b64259904113da17844f242d993c20e3c1c985d513d227c420083f30a122fdc4ec414b8f220e4c1c782a10bbe19e42ea82d708aa0b643da87cb0c1212fc25984a70a4a0bec5998b61158a25cc58f82bd0146052a17dc3f3080214242ef838f0bca3ee45818b4f09da2cba16cc38f0726177c2ea840107e60e3413585e50bd22d945a58b3720822c2c2848bf684d7177c1c9838d16ae2d6c59982c50d6617bc1358b471226158c8208b1514f62c1c8c6936904de2ea4046897305de27bc56242d7871e0e4c2ef86790baa0fcc1fc84570f92398457385f316ad0b1e2e084c4854319fc6ec427f85921c020ccc19901c1097e4b1815b1569094635c823e8487128c4f8422f94a62b2476289b483af0e4c1c685b7207216c20ddc9fd08fe28820c9c02307f2145a0b6c3490afd03861c9838d1ca5034e6f58ead0d1a2f8a05ecb750471029603f8e5e8143147405280bd01422c9c06980e116ca05b44bd82d7064e12ec25a8a57028e2cf4587819312f201f20c9c7910f762b34160824f066a05842778fd682db029428e80bd01422c9c06980e116ca0e4c1c781d916b6028c0b6807d159a1e440c98a570cce028c0c98e5714ad064e0ad82c70dc206b41278f67208a21d4344891505b105b606986c502e6034c05a86c5029a029428e80bd01422c9c0708b65016e0e4c1c781d916b610041fc84c5020a05b40b2853082db1eec16380a30dc20e341c88e71252224b434b86671552121452b825f067602340d6900723bd038625c84b3097e1ed459e8b0f12f601f41888bdd02ba02d4541869705de023c738850b21e1034e05280a1164e02f402d839307222db40b6879101a62b3419c80e116ca1b9425c84b3097e1bec59e8b0f12f61abc28880a30e1221ec49a877681c32db40b686ed08aa1f3a069c0a516da05b40508b27017a0e4c1c781d916b6) (ReplayFast.packedGroup 6 0x252c5068c7d1fae028c4888a110fb61704285877685933e8403e4173858224c44898fd702e62ab419c87770a16144415bc5c1152d05ce439893100fa0ccc1b4836b05e20adc16491cf0a2205cc53742c9950e026c58942b7919e17042858548847f01f40968095047e09fc7d08a04855b142c2e0818484ff09fc66c8e2d1b9e1cfc1078f2c84ff324c65c8e2f0e7e08146cf423f812a01f41c98391065a1d0c5028cd9192632e209fc6ed027d060e03e80950a4a025c62987910306058455a8a6302ae1adc15d9161132e244c8218b15151609fc08c808d047e25940c08219189509fe04a807d05de0cb43a991d9140a0604485418380fa02542928c53157a29cc0aa91611352244c48e9043162a21e454d836705e209548ec8a1503020cb4324822282db025403e86b10d9e1b1c369827f054e060c3c8874f0e96046404682ad02c22cbc539816d030206241118a14855b2b04531823f030206241118a04854f02545648161166d060e03e86c7012a04b4110827f0da61b3c017801b054e2af41b083631b9e0cb43ac81a303050a9e03e802307f2150c86e902b1c52375213fc07d0d8e09fc1568095025a088415b8abd21ba0a9c52342b7825a01f436986cf012a008c1fc87a51582298c86e902b146e34f4039899715ca193c3308ac50bc206b4872927d21d50ab604a812d044201f456490dd14a60a9e1278d9084ff09fc03e874b0e9e1b4c3678095005e006c53182ad034627f412a8ead1c5909fe1c68d9500fa1d3c08c874b0da61b1c3678095005e006c1538ac9169609fc15681a31442095478442ad8e9e1d2c10f42a7811a01f43a5874f0f221b3c358809522c208fc15d891303022c54111896504fe286417e8ac084ff060433f8f1284d7398c8e742438d6a178437941c3897e115a09fc09500fa04fc11041b58dca1b9c11041ab8cfe19ec3b4418595721444568417384ae09540b88329142214445154171830a27d20b7c07d0ec61d9c339873f055a08ea04ac09500fa0c940d54097812e057a04ac07d064a0fcc00d809500de040c3e283b682bf1b4407040bd85ca2c4a05ccb0b16d21b44172409580fa1f14096816502de05cc19280bd012a1ac436886cf0d8e2bfc4b18b0316161e6458990dd016a28fc4ec824d035217bc255409580fa1f14096805b02ca05cc19280bd05ca02543b280e115fe2c4c3cc8b0b038a165c7d08aff025a2c4c3cc8b0b02b2070c05c40e1871a0e442838484817310041fc853515fe267c58985151b61025602d807d05ca1f141fc802302ca01dc0b78173064a02f407f83b70ec61da438c809500fa190c1fc802300ee00bc00d81a301c20564016809d080214d43e2805b017240cc259849b0cf619d487d8db32432057c0b8859d036a27842f78b2e836b144c6d840e180fa1f1416880b9206639d204ac40107f214d404d86ab15fe267c5898a0d147e14541248094817b01f401780bd037a0384369831f0eca475c16481b501fe1f141db87690c862aea0dac0e100fa0c7c0d5c7c506f9038603e87c500fa0c941be807d064a0fcc00d816501c201bc08183b681c3029c121826b08c60fe40118077017a016c03e81ab07e6115c053832508060fcc1c9838d003600a401183f9005a0e3c819827f1a5a31d454283db1a660b8c69881b50b1a2de4070427f8786100c1f9839300520fe4208827f0102373c6ea8c91150a0f6c6ed8dd9041e163475f427f88220f0c20183f3072600a41fc8c791a86352c12983db150a3afc6a7858d1aa109ae1fc802300ee34e468d82638102357a121c07d0f8a006c0168461013a05bc03e832506f906ae230807d0802006c01687c7064a05cc28281ab0fc2045454f8cca83a3056436781c78c8616e20d5c07d0f8e0c940b985050fc204620b4c1f71b9d02f603e81c7038a0e4c1c781d900b606ac3c88461004602f417281d1222619bc8d7836d035e16ec7bc90af04c617040b484c483a301f40d581c7017a0b443c88461005e006c13f824304d60c7c19182ad0346074213fc6070c861a02135c1ab038e02f43c8846100fa090c18f826a8487016c03e82e5038a0b443c88401005e006c1c883f9071e0de413f82a70696090c0d193ef07fe14d49be428b948e092450a4243851601f205ec07d038a1e44017801b0d2a1b3c3698243017a09ac13f81a305171924933821e84ff1e4416887de84d7016c053807d005e006c52883231982068c340890b0c1e28641cb8a08817b0e4c1c781d900b60b441fc91130cde46bc1b681af0179090e03e83250169071e03e83930722071c4fa86e70e260b6c02d866104861abc4f490c30d9e1b1c369891113ca27b44e485e121c9090e32787130dce0e4c1c8805b21ba198435789c513d21b3c36381ad13ca43ac4f641c7835601f40e389e108aa06ac3c880a700fa27541cb89e50c860c2a0d9c0a70b2e12e40d989e4838f1e44053879913da165c17189e50c1606ce1cb89d4835701f43e2812c830b071c28a898282db2cbc59b8a730d6a08fa0a5c25702c23c9a070cb4b0bd22d1a050d1b31b9d02560398e9c80fb02840a580e1012a01f425b89f1049a295c333929102da156c0d9416d81c2061425b8095029602844f8824d14ae199c4d9868081c303842ef818502960e4c1c786790baa05b412b81bf05ae11540d58ac50f9609aa0d5c5df0802)) (q (ReplayFast.packedGroup 6 0x1f400d83f3013e01bc1968393071a00b41c7904715561d9c04e86b10d8e0384127867f0cf2175408b8a53145e292c51f894f149e023c2f082511de6164c7734117825a035403e801b07e6027c037832d012e411c3b386b10d8e038433c825715b6058418b80d30dea246c469854902e206bc0c940e195b60584070831702b20dac43a89150dea034a070cadb022e038443a411786d63d9c19c8a5a81c32b6c48a8e8f0dea2c2c53f8977011e427a069ca7f01a62a92055cb0b160e1784581409781aa02ac04b40d580fa006c1f9914b013d02ae0b0807d00360fcc04f806f065a200c05580d501a629fa06ac71902b21a9c34f81610582066c488891d0fb621e47b3836b06d2095c06a40ab80fa006c1f9809f00de0cb4401871902b21c240b083930722008c1fc838f154a297c55682c122c224440e087db03b21ddc285851101562a5a04bc16100fa006c1f9809f00de0cb404a802307f21d9c363809714fe034c5529043062e01dc11780e92095034e15a8b6905e2436c43887db239e435c28584dd027e26d204bc6b102c20b0437a8911123a1f6c43c8f67012e05641b5836904ae034c34e869501ab0bc44e48a87145e435c1aa898e81a70fcc1fc8a33139a0c9c22b40978582058403e83f30036027c04b86f5123a21e47b3806f07260e3c82183170312262c0ec8fed04ae271204fc14b025a035403e8393071a0e441c7805b0f7e1ebc0698169022e076404f816f02e605640708a7f14420bf46e780fd0ea61d0c0af8ec91a0e333c2318b0a81c30534160836b10ea24540cb86d101c203f48b081c28337025c0cbd1610dea1adc5354173812a01f4200839100460fe4821831902ee14d46e7809701560b1c17e8a7f150e29ac4c782a714dd05be0a6809500fa10041c8802307f205bc82181770a6a025c0558255058d05be0ac8255049e28845158a0113f230bc38881af05820da40c988710c9e1dd204fc14d012a01f4369832b18a60b2c790809b02ee32f40cb9043011a05640b9809f04aa093c154869f02de27e20b9cdcf02e62a9454e8aa1058213bc121417385e6308c5108a0d057e13bc8f0415986720ccc556409f829a09541278a21141a252c4fc8c7d035e4e2c04f82b0822f05a4069814b025a01f406a814d07260e34017801b022e1b4c1958c53013605640cf86430b62181454a415980fa1b4c09687af0f7e016c1c983911d22071c14e82b30e7e1abc4858709144227045158a15143207048f3411782d201f41c9838d005e006c0cd81d101aa052c069816902b208e4017801b033604b403e87af0f7e016c04a81bb022e05cc2e286970d9e1d2c145827e858f28845158a0d130e2844153c2c101850a2e173890b069e28844e08a19141a29744fc85ef22a906ee017801b033604b41c9839105de1d4c3a1890b0dd23d440dd417381aa052c069816902b208e4096807d0f5e1efc08b85c502e609fe08b80d5080200b462a82c701c908e606a801b005a313a0acc02f0036066c096807d0f5e1efc0a680950da2038404b808d01fa039c0bb8ecb0386071c0ac8251169628845b486c305fa217a0e3c393071a071a0e1c9fd14be09546178dce82d305a403e409b813603820e0c339122224743ed88790eee0dac12b81708313008c1fc8391080214d405582c10dea244448e87db10f207040c48f6714b5062616083390a2206243bc8b070ca228fa0e0cf671485062628880c30ef226c4328898a81a701f40698169865a3e82069c14b025a01f41c9838d01a605a4321867f0b6105a604a8a05029604b403e802f003605a419587530346242a0b4c14b025a19f40a5812d01a6025450280d500fa00bc00d86870ece2a2c34f890b17ca067c0d181c118a628dc0bb938b035e4e3c11c40d3812a281403e802f00361b3c369874f0e962b0453181a301a639047568189040a38fa0a5c09500fa00bc00d8791029608843898e2b00b605b486e885105ca068c0c18ac1140a298c51b890b031209243ac8e3f02d23d4a0c1c07d012a088486e805b05ca070c3d28a7f144209540c141c380fa28541458a730307242c17e87591b9d052e03e81c500fa1e440a5823f02da060a0a5c07d0d8e1e4402d82e50b2e052a0c1c09523d227420b6c32d076d052e03e8095036a1e4406a814b13a22b0416480a914c6061c6d3414b8d8e0e4c1c8805b0d5e1c643c880a70592052c1db91c71b9e084417e8c2f1401052e02d80fd065a0cac660815f02b2242c7af8ec308c6283206ac09500fa0fcc1fc816d01aa016c17282210296070c292414b80fa1e4404a805b05ca088416481c5030617c42cb82a7047e09fc0a542a780fa2cbc11f82a68593165c0e2802f003643e47ee83b6854f3c240c38a730656471a13fc095044210041f983f90a7a3ca44ca8456847f093c12b91651389060e2cb807d038a0254017801b0152298c0e489d11582068429281871b19035606a812d030601f402d87bf054e08fa0c1c12d01aa01f402d87bf054e09fc7d08a20827f170459140d582da01f409f812d0306016c11f827f01aa3e8450a423f8e4e0e4c1c683910ea61d0c66c8cdd1972339c66a8c930072470a06ac16d027e04b40c1805b00fa0b9411f827f0592035450081738cfa1a1a06aca2b06720464046811501aa0b0403e840105ba1c44920817310c2438c6178c530136) (q (ReplayFast.packedGroup 6 0x9c5b489f516c21adc047c257048d00be4af839712dd00a6011812d004e1e6c595897f02b6477a013c023014e006c04a807d004e1b443678ab515820e5c22a8ab0804f0254011801b02922b24014802f0c0a2b0435a860f13a20b142ff8ac500b601f41728ad1004e04b425684a109761bdc55a8ab912b6244405190c30ae21db4486402f80520254011801b02922b24053807d071a0e44558802f13a2181c5608397156a140424284990962023455c895b0146162c4a280b2805f02540148ab1005e2b14011801b02922b2403e838d072206f41628611038e060468b882d105e419c48e8337156a140424284990962023455c80bf12b500be04a8023003605245648393071e198c0ec85fb146e2744560824d035200b635a90f28053025402d807d05ca009c011801b029204b40148e9b140a00bc01690d504a63762017c455003500a600d802908aa00b604a80251582009c01180a700360e3c5588397156a12648548ab8805302540128ac1004e008c0538393071e2b1486a86630bb228dc0d3824d00524bec7e44029812a008c00d814915922b0435a9401004f0254011801b029201f41c9838d0bbe009c36793f0804f177c5648fd3158217bc86a402580fa0e4c9f9402380fa1f0c00dc09500fa009400d812d0f7e2b2404a8025003604b40478a630d720aec03e80230e821d3455e84e907260e4402d87af0d5e2b4437581850dea244448d87db11a603842a38a8b02ae410c4cb401b80520254012802300fa0e4c1c88791036a029c02d874900360884564871305ca437401386d10da628dc5608ab514c60e5c558802d005e27442f7818722a900be01280950f2201f402d801b04420b941c98023036a0e443a48713004e2b043698a631592437451b8abd09d20e3c0ec8ac51fa606b487289111236430c46990eb0c9e2b944aa89970a16055c2a2402d95822b241c9838f049a27440ec860f158a1a047e98573035a193c68090e480371e4404a802500fa07144e881c912b6006c01486091582008c017802d0a0e02a455a8a63034202744d540298046025403e840307e60e4c01483f90ea204b40da805b1509009601483930806008c04a8025036a0fe41f9807d012e016c542809b020603dc1b08d7306be0bbc78b904b05be2a6c3ce87a5155a1cf4552409b80520e4c2018023012a00940da83f907e601f404b805b150a0bbc3c8802f0036026c04f823304421c4c013821f0345027e03e83f3005e006c1fc81c50c1206842da860b08ad026e01483930806008c04a8025036a0fe41f9807d012e016c54282ef0f220e44111809b0306312c363873d0d5e084438c82fd1401026e8e38232812f009404a81b5004601f41c9839100b61d246e78025012a01f411f824f038a088486e8a470f4a294a012c02300fa0e4c1c8812d0e9a1d0402d86af0a0e04b404b808f00fa10041fc86eb055e0aa437286e71312026c5398aff16862c5c59b82b522c2030c48889a9004a410c0b18a9b028a0bc4a02409b825a025c047802309d201f40b0809b0582500c0cd409b88020fe44c486e70dca0aa43758b691646034c28882a301da339204bc09b012e44e204dc07d00461d043a6811c812f008c283807c811f01f401187410e9a1d541c9839104c21abc14e8cbd18a611e489c4023812a01f41f9801b013e01bc196808f04c21b4c629809b06520b942928097004603543438159017625fc58989f5057e095c1b5882b10ea023448a8b971fae2da205dc023011e098403e86d305ca006c1f9809f00de0cb404b80d50d0e05640cc8c53012a149419480c112d6278454d8b2f04ae02ec142883e818301f400d83f3013e01bc196808f0da6025c01180d50ece1c2413082e50d0e05640cc8c53012a1494194809b022e0afc06081c115262c0c4ec846b0175045e4ab894704ae0af41b588710fb6435c8e789430a1614442e08966818301f400d83f3013e01bc196808f0da6025c01180d50ece1c2413082e50d0e056462980950a4a0ca415f81c11fae030412b80bb1056045c55240c180fa023c1f9801b013e01bc194832d100627b205dc2bf07220e3c12b836b105621d4438808d1d1e1f6c65e8b970182473c14d8c111645008e04b807d011e098436982e507e6006c04f8c53012a1494037832901360cb455e802312b62ad44e88ad115160b0c0708933122a3a3c7eb80bb1592045e0468b96811f0254047801b07e6027c037807d065a045c56880d50f5e1da208bc01b07e6027c037807d0c92025404780231516298c55e807d00360fcc04f806f065a1da43c880e11266245408b916115910386388833f0ed6435c3bb82ad132d008e04a8abd00fa006c1f9809f00de0cb401183f90e32410c18b8077132e28dc0ab80731a7a03a4175408f80fa006c1f9809f00de0cb40478a73056a025c06a8803166e1ae437a8913123a2c5443c80e11536410c18b89a9148e05547b340e1856a0bc45d0826e812f01f400d83f3013e025c037408f80fa006c1f9809f00de023c04bc79102d9023e03e812d0f5e058404f807d012e023c34b87090e32056408b8adb01a60384488891d0fb621e41b4813f05e22a1c3bb90d70a1614444c785c114dd04fe55687770a16145428882b71325045e03e801b07e6027c037832d1005038637a91610df21ad42ef81d714ed023e04b812d01aa) (ReplayFast.packedGroup 6 0xdc0ff806c86770f147238b5f23410ce610281ef1f1d02be26580af09910cde8bf896d255d02be22d80ae866b353c2c78d3e866706fc2c793a0865b23ec329432ba292146c4a041a5834a02fa17ec46305fa391a194c0351ad1082620a8208864f12bc25c915e81b707dc06d4323a2b21e1c38e814a86370184269831a863308a418c432180c60c6e21a861904520c6a18fc8b912710c7630c82291d1a334218dd2ab157d0c3e90f901f061d0c6630c91b92332195a104c03704124caa18bc6191a450b2e165904900d2052a188c78d0f0e0a5c34b870684ab081412a430f881a4ad205fc413017d0c2e0f783b2860b07a460b405787a6015a152c06105490b9620882e486071054993423f882608fa164c4470591064e2138192812f214c04b414980ca107c0a88679089a199c0a48990831707ac0c5430180b61d1204ec41301390bf6209863080af44a402b42a5870a0a92132c05f04c90bee20a8ebe85ef1a64351876284eb09d419740af815e125a17ac03d0072346a179cf6320ea0ac2175ca6517a62f1a172c03924750b8e60292fd18ce1e5c61e42db85b62f841818c2105ee30aa16dc35b183e2f8216cc1e919e504462c8811085af164415f42cb8e460b9a164c05526be12841e042c7826a1e1429942c58f460bd46f742c3975a2f243cb8bca8583306403b411182222bca15fc40d15e622f495a42bd84064cb215dc46313190abe16f82ae856f14f426782b2856b07dc99b42b388c600f414042af83d60fa496c886484ff09fc69842ad8b220aa62088ebe838b105426891248383018c0e040bd83d202f20b9c42709b605ca0e0c03b02f60b7c0f881c1011207120c1c35f0e6a26bc4368182854f10548f942a3a64e21b41f44111a02e044214ec12321090a2e109837c850b1a9434b848484ff06fc690427b9e9e052a13cc0692026052a138d3071b9d09be23183c5081a443472342619a7e07f46a2425f8916080c0f68dbc84ab1ccc50f4251840607b47cc42478b5a12b466b424396ce1e0c341423f89a220da11cc4d508e508ce891888a836b187c0da422f8c32495a111d19908b106462688190844302240494211823629520ecc87711721ce499e925883af4c9c6f541d1804e08146d441c985de0d741be8baa838f04146f041c58faa0fb48c941c39b56163c6fc41c1811201840bd82df0fa620444f341bb85be45f20d9c449036506d626f814a8367137c311814a835f0abc15481410a7106b61da91c10ca506a66b190291af9069e1149370834718740b4419f830a377c1b08dce833710a4032819989aa112c0a54197855e0aa40a092b283271d5c7fb418f87da06420c6c739008a10948af83a708c2160455181b0831308a40f041878ed60fc20c2c35d2739060e0fe826d0e6a0c220a3c04f028d006e00d8ad282eb006c68640af803602ba0b9c01b16a905c600d8b2882df006c689416980363a4a0b0c01b0cd1057e00d871682b3006c8664151803619920a5c01b081500c600d803082930d642958094828f08b430c87ac827f07ac11486191cd104b60f88b10823b082c93c41178506471c13d84770995038600883eb26a2063206ac739100d034e16f8089222d030e39182ea818306fc59640bf801e460a05ec03b04da062a05dc03f0bb502e62108067181e0e92059c61909a20b7c9978266815707c40c740a983de4a2a053c1ef1b3d028e2de809f8eda121c463409d8e72336a04dd269205d025e00d90271a2624b204ac01b14da4ec43c5408f9c3e06fc6db407da702357a017c4171fe100b621d841907920eec9bc83b880530f3c8a440278416326a012c6eb0981008e841903702e9006e013805b004604b400d807d005e009425c84ad16161e6c5898ff521ba1194172899f147e1b3c3698ec5160629ac2ab892d12aa42d45498661141a30bc0558e66804b00bc0138023014e04b400d838f0aa615ac012879b00522bac58584b112ee056c6cb8d9b078a1db46ce86771b4100a6013801b012a01f425784bd038a276412f8364804b00bc02d801b00fa009425786c701790096017805b00fa02e4012801b0aa600b404780270582009400d855f0aa6008c053807d071a0e442ef867712aa180c5a986d1090a126425886b5011a33fc014408f87260e3c0ec81bd004601f41c888e3028e160c24b90cf16562bdc8548b60805b009400d8553005e016c03e8097005a023c17286d10da60c144ec8b0314d642f456a408f804e2d4c57b89f516c21ad4047402d804e0e4c1c785bd1f3a17648748b5315ee069c12b802c812f009c011807d07260e3c2ef86770c2225542ee8b5313ea069c35a82571251009600d855f005e009c02d8023025a01f41c683910d9e190c0e38597004a09c417287690302177c2fd82ef012e1e6c2468b13150e09e42424097805e009c00d838f15d627b45ab8b0b04ae12648ad8dd2805f009c01180a7025a006c03e83f3071a11542a9856b0abe00bc3678643038e165c01282710ed219dc8d980970f362bac4f6940f04ae376c6eb8ddd2606349204bc05b00fa1b3c17280230b2e025a017c01b08aa11840138023014e01f401786031fea43742328151072e16247628a4a805f008c053801b08aa009c096807d0f36026c25e81c5005e06cc0ad836481372bac1cb8b4a812f2bdc03e86cf004a17ec303805b05ca)))) (q (q (ReplayFast.packedGroup 6 0x16e601e843f1bae375423186311b2215ac33c860f0b7118c682e83c50c5f19dc6ec460d8c1600f433b860d0106184630881031b1d184666281031b39183e20f89ea8c1b19dc01e840f1bae37641e2858d073a21f4801860d02063642306d02901ee35e2305c3f905ea34ac69286771a6233146914609970e37aa183c35d0e720c1a303c58106d1181629f89c28c0707e494e45ff9ba236ac6fc8df706d617ee33c8dfc8be319dc97d45d9830a2fc22e8cd8d1b5e36e423185d087f31764451850101020fe22f7cdc31fde38322e5cd8b0e6635ea1fccd5f0bde172c6ec858d07f23754967827c87f30f3c483801d08360fe426a81508bdf357c6dd86770bde45dc6ea45ef882200e41c2861703f616fc13e87e70b1a302c7e245d98bb217bc6e88d290bba020c6ca45ef8bde17742f2841f0bba17c46dd80831b1d17c633c86170be219dc2fd85fd810635622fdc463079e19e48a381ef010636746cd8da30b1a29a22f8c40d070a36446af8ddf08c6414c45b88bb181622046eb8af30b9616346ec45ef9a3634cc6918d250c2e07bc33b85d71a6117ae69285e98106347a2edcb2119d24eb22ecc5db0bb117966cf80831bb5176e2ed85dd883e47522edd1770b1236622ecd1771a59175e2c68b1c8ba32bcc45e90528b9b02046ee45c9882e2c122e3cddf0b8b020469b45878b0e3752061d28f0186052a0acc065085205622e0c22725b116ee4d092868b73377c2dac731139d16c60408d328b5f1184534436b84020daa2d6d01f22fd16ae20d81588b5319e469b459d840205ec9a2920520d9166e62e8c590bd22efa17dcf6f05f5166645f85371649165e33b8d9c89b701a426d814a814b020c0524571810615c22cac0831abd162e0418ddc8b13020c6ea4587810234b22c2c461272d0ece0f783b28b07174c6ae44979aae125c6c5457f92da414a2b9c8f3203a06422a6c8590a9915c603f8d24805b45a48b7802c88ef10f423b4515887a14521d4cfff005d0a0e75982830db20ea22b6c5af14f9158e0d881f9130222fa2b0c8bd073d155620c843d07ce272a2a6c87d22f5152e8df82af011235c22a4cd6d170e361a2a3d30b1bbd14e620993770e723d02298c4d1009e42b2295c3c511d5003e20a800e8a4f150494244a5878a1292292c431248d05c620e81708a47104c9494279884609e20ecc41303b107260a681c8827f10c409f40b9809602e228ec41323010c0632383008a3737fc7078e0d2796370a28bc04f1ac9099620982648a2b4f7422b4511837e10e402f84130402163c070d08b00120382287c0811ba914362068b5886ef10548ce41f383e60ddc75345038102374a280c0811bb513e60408d9089ef02046ec44ef8102369a0d7c417035d13763fe8220841f083c203430588620c12262c58d081e21dc1d092f907321306393931e897719fc69b44b98a06457a25bc22b045a392a258c4b10a61110e22184d5029512d641c845889632b9429744af894a0004124906a895b08ac44744ab8cfa194c3b68dde894b1634207934289470b7c61244a18b2202aa24fc55722110ede1058463076d12661bd8dee82a7118c0a943f186ae0fc224bc731138504b646187aa815704b490280aa892b070c0df8bc2891b0d6c691448ba79237a2244c617164911fe26892b688ef13840a54473a0760b02236c4cf06410e3e1c7822b044e3e9a235c1eb0c321002232c06100c635da22dc7f7156d111e6e48445a03222dc92744278c2e41fc90b44218856019422581b5027203d49178fe51321102e26a819b089615340c9828d13123ad2201c61916d50f8e16f81f907c5100603184d3220d058603384d52452058442143ff9f9608b47c4405781ee015a18acdc703823612163c10b1a4d06be1078b0482831864163405788520194221849109aa06bc18a83f900ae052c3ee83591a2a0504155926487f315348d143f3a5a623b2012c59b0b5211d421180252196403a1f5c139245e03d44c8834f05950f660038406879b369c2308cd6879704046e7423f847e373a194c3291e69003e268805d001d0ee66e38d85017e37a2179c8ed20ad051e0a38d22858f08b455f400f8c3207dc16f800f2771090e12182c685cf1c841dc42e1884616a417042cb85ce1c8416542c7858e0f2c221846d0922155c5908c69002a01645eb85d7074e1a8c1fa92eb0a5e04d43c492ed019225f2163c3cd088611b4248855718d20164163813527a60bca170ceb504f10b1e221855708da12449758015003a24bc1ec40d181a24b32121c44904860f2c634424387960b84222855709222c8416385d10192090c8f743d3a292111c02a849509220b0205fc1f9017d0ee6391814a82a7022401e84d1057e2bcc59f815320990ede39c840d0b26420c1db888507da49421dbc40d221a420a1d9c1bf0b1e00ec59a920526890e4e83f87e70b7d0e4681781e7100d0e3e74c82291d5d0e361018a80870708ac05d804f0b860f843d640af8e0a02ba1bcc3df15310dde802921e86df1db418c436d837e208a05dc3c501750dae2c7862a86d3103c8b88af286cf1cc490f824b0fda0fb49824365878a33aa1add07f11da4a1a1aac58d05750d2e8f586d125fd0ae6113822b1f45024e2688089221e28e427b809101262fec15c88631d1e43ba1a4c58d05510d16268929886870e14206828e867f) (q (ReplayFast.packedGroup 6 0x45e24c8de6811b0cf40ce8493041a15ac62883d509de01ac10c825f00e2193c11e808d0102373c6dd826d045a07cc5ed81171ba913260538dec833b06744514493833a228c1068105014e314428785cd0102369c0f98dba8753196432a87990f262be2106c0a70b9a14040ce88a307aa08341d4850e85a7105c0fd82d2841b067428086151146215423a84ef0d1e08349aa43a9833a228c01a84930752130e10392ce8753185420a803511ea160453e84ef075213da249c41523fa13bc106806d0fde14dc9858081090b19fc6ef433d814e1732158c7310cfe389a150c0a71c4504be2ab82b1019204bc24984c9098605dc29986fd090a1a9419e419d81020674150841d0ad6458c33d8dd3078a3762150c081054237540ce841d0ad61674723887d22c619ec4448dd323423762119d21b078a08ca150c081082204146e782a101da35e2150c035056a36ea0cec0810b3a376c2a38f6f1b9e06747f982a11bbd151e2ce80811bb600d40828dd51b7607ec2df8ff30fde376429b867f0a8d1676040839502b237721d4c20d0b1e0ea4036456da6ee25b48bf44878b5a083a238c5bd1ff511262e18bc4867f46e4802833e884f08a420a91bf000a4b9a170c3870a45029e0ac941d014d0b4e30b907f26310a7630b907f218109e610085c0814f029c11a8158814f121c05340a987aa106487e40a785a6056433c83d5084e47c40548d731b32134413c8f291e9a029c33a8f4a814f189c3988807014e3c7213cc6791b4605649c080a91ae60f548f88d99053a09e445b915f08c210243014279a006443c6ac40a982b20f548af847b08e22b2c8f880650cf24e0420c843f089202a46728ce31e523d344ed82e102963d2c26684e50e6215b440382011e2102a633c8da302b20f54565843f0152367c6438c8304f102a60ac83d5270247c48af847108f611242678acb0b020dec45f853701ea1674054862a8b3b1cc40328419087e016c66c89db029613942b68f09004e201a224c159159616040328419087e338466f8ebd1e4e276c170814b1e9213942d1856d1e8e3c3c0df803b0b3a3c6a213cd1f05a7109c224857105a616e22e0d25520a50b4e0ac83d5270213a433c8419022619d421b915f08c2020c8d98d791bbe376c6dd8da705a61022224c159087e11248f8858888930f5420c90fd1a5909e630d8278884f056433c83d5084e16e40ac8571008a2b2c2c0867501063ff46ef8ddb03ce32ba213c1590b1210fc17dc0f921cd0bce20a907f0e620bca0acc1591146109a0acc2fb089219d4213850102b2109c2e080ff00d602042c386770cf2375c6ec8ddf0b1a32bc07e8f6e8c0719d46cf45038cea37e217dc4271146109c2818675084e01ac0ac86770b8203fc04085871bb637641e2858d01fa0bea2f2c3c51c39176e0428dd88b83109c243c07f09f1109e21384490cea19dc0ac848701f634a407d85c11a65174e6968d211a62424c691442782b2109c243867501f634ca213c159090e03ec69485d3090e056433b80fb01fe34b420783851a5e349469883bd1a4e10dc267858d0e72109c691427f84fe34922e9c48701fa05622e0cd251a62348c2e98d2a890f121c6ca80831ba2121e33a85eb02b2042407781070bca19dc20785830b82020c6b98d8f1b260b7c24345c19b02370c2f78de503de17044764583881e37546dd8dd91af2373c30b81f905be163426887390bb5121e39c84868893154c22485828ba70f142e943e387c602fa2edd32f11ee18e22ddc385081a2c322dcc0831bad16d66bf83c51b09056633a81588b6311848f74583879e12442ed44878c2e07bc2dd893c87f3081c1b3415987f205646fc8df1090e37cc1d88433070e37442c18d950cf237f43988dbf08260d6c26880e91af9160e0418dd0890f0adc1d8c8a31a510ade6e88083020636520acc3f902b2381415b8ddb0b62376c2a9804f086635b401e843f070a017c33b8e1d078a0dac7078463081a391c43e8883200622243ff901d0762121c0418d9f222a361c2a4808914720a9495c81dd8fa2077404942b782b2376c2d881591c2e376c21f8d6d092e383c0418d9f0ad619e4712860f056d125e6ed836b8106040c6cf41b38c4211ba0acc15901020fe46e981b302b10bf633b8d6a836736ec30b81fb0c5e462c81b902282b3103c1fc860b02b235946e986771c0616340d98dff15e6221429b900b1b8106ce08180831b2d05660ac8d5f0cee18320acc5830c1600f40ac81b3087e154c33b860f0cf2125c6e18dc71b9a391c2c6888505fa14dc6de836b284e369224bc03d0c2e07bc6628e0d1c424b1c72343699b16150c24b41b39baa19dc6ec83c50b1a19e47238ddf110a1cc429b83690c5218ca0acc5830c1605640d986770c2106ce30585830106056621f854f09aa26240ac86210c26019420f81b3191e36ec2378677021a4b7c6ec8dcf0e4e0f142c686028b07182c20f843f07f2160c6b28dd31c0200f42dc8dff08c6020c6cb856b0cf2115c70483c30b6916e621f86771c06020c6cb89d70786174c6e045838c1610fc2dc8d5f0b2a35642b586770c1e160c6b5460d9ad60f142c145b98c160fe43068433087e017c2dc80830cee18ec32386311b89191e01e840f070a185c6628e15112e383231dc3c50c1e15ac6ce4631a626370c72384630cf2220c6e6901d0811) (ReplayFast.packedGroup 6 0x177407d856b0256029c02f83db0cfe08741708e0705620e1c1ad42e18826133c21b805f045618541708e090e621db429e8abf0a964aaa170c413099e0c4402f812711f60efc0808dee843b133c10e8d6f05c2359210ec2050e72104c2678807043a37ec1c2835b86b6372a10ec4cf0a46082c0a0c3871be1028618885dd0256375c8968dd9043a376c053926b062219fc6ef87310ad6107c1ed8457085a104c2ee80fb0256017c26781411f7a3e341c391fb053a22dc0f381f903ea02820a0cddf0a7a133c935873108260c4420f805f0eda152c60590b70282158476784631f05087618885dd01f640e4080867b1b663eec6e78ed9070e3e240e080e91e05028681e8db3020219fc08b402d814e0c4420f80a1095a145c21d821d008a00b210ec4ad043a0ec4188841f09d636446ca858d0af236541c286150826189c21c831100be133c60585b910fa041c24245179b2213ac6cb83b10456087425684130c4e028421c80a70622107c02f83870b864adc28a84cf1b3513ae0508d9c895b087405083b107860f541e784eb1e4a3cec2568f3e89d7367421c805f09d6222c51a8d96843b3644188821d2072367a10ecd8d01420ec428b821d1b39145e05081d5076208ac0508439014e01c46cf8d9d037e363c11e8c1503d22e645c485e30c8a2e7210ec3c307aa0f3c6ca83831b2d02862d180a107b60ec418884cf0a2e160456585c1043a3c242c98f24843b10e402f8d95043a36322e0c67b1b3d145e33d8d9f076219fc6d187310872104c97c88ed1132226c28b448595e63562050c31123fa121481c8d7306220ec421c841f0b823cb478b80bf014117066b984d11b2a0ec4188841f23661702242d1fd06220ec407a85a3099e19ec2428d950b8310e402f83850b73367c2918d92890b19ec2d184cf23fa0ec421c8f251e5a3c5c1c2840d045a41bc47d84848b470c4420f83db0af3451c6cd43b1814e368209dc31f2375031e2708553087a0f3c24893b7077614bc09d80c686230c442098579014e01fc2d183b11a6a34946988d291a5e10e42c68385099e41ec22d405980b2173c1a04485877e1212252c0a700fe34d46958d251a6234a421c8615094a08ac90745a38b4601fc2bc8d288b4719fc1c2807f1a6e168c47683110e6201fc69284130b5b4a1c69145a3862201fc0538d350c2a104c02f84f923da04ac69743118622167603f8d328af301fc1888d33014e01fc69a82350c2a10e41ea841900fe15c427b84cf0af210ec2a3939b1c761db429e85611132226c8ca85188af301fc69584f7099e185420983d50832017c8fd81270ac223ec2e3807f1a4a08ac835867f1a61158645b88ed039a328c204454b9682255459d454788324f32298c41309a240340c84517833a01cc1df4311814e0c441d884f780fe34ba1d8c07f025617aa188c67d0622314427b845b099e01fc1d88385081a050469b43118cfa140427c856b0a1613dc03f867b0b8a1db429e81d504fe2f2c188895525222f1c5e487a11759143e6908d2b017634c227cc4f90a0301fc69244f980fe17a2052c0a51c7113de03f8d34893301fc0538d3488ff0e1c21c805f081a41e451a445b80fe348a1dfc615157d050621c805f0c324aac0a0420b899e10341c2861504150c5e2c692f88417403412241e39062078a0eec56119ed076610592e882570efc053812b211217741e183db01d20764206838500be0c5c231803d1c8e21f444190030ffe407422d8d891c0e13445c38089257228e4219804f03ba216222dce4710fa222421c82a51afe28d46c242a59c8e220c80e87ff10fa400c01e8463081a2e1c95c82a50c32024a18bc0fb0a2e35bc6b58d6504562d644478d5b207235b20ecc0fb1abe37740c3cdd9225a08cc6e9414789d6222a095c07f014e34d421c83bf081a0e142ab805f1a4a08ac0a3867b07b634cc095930f164234742de847e825701fc69a822b087210341c2805f226e34ac0958265024e1fe447d80751276469c08d8186825701fc69a843d099a134468e80e70256346c29a84630ed624ec47d81d901d6349a0a3c07f014e0efc20683851a62051c98792a7062d051e03f8d351a560f142e18146862f01fc0538d351a4a08ac21c805f079e2c842de831721410efe11a83be87ff10e422d8074818f1a8c0638498877f01fc69483bf014e01c484485dd07860f6c07483ff09ee40e40808f5d1f6e3ebc7da8f831b9e24ac21c85c303e2466a1ffd08907860ffc27bcdf90826017c6fd8d7d1be214c46fb43ff80e219f4080892b1bf635f46df854b1bc10efe03f80fb1a510e3e1ed917486b30f6c2a9843d18d233a41c740c7879e241c02c843d18d212442a993250a5e0d643c492ed018e25f21c7c3db0aa610f42489325263a12441df92ed018e4b3215ac04f0c3208b41e28f0684c701c41c783fe833b133c88c408d81fe45dc6cb40819b32368c1818d9280ff06740408dd1010201fc6c88081011a104401c80fd01ce373c6dd82b51af102360468262833b02349c08262803b241c00e819c89df10748a34499879e241c00a8b21092210ec63486a107764bb48b3870300550eee80a83ba8927150c1714443806a39e2046c07f011a13e21fdc41b0a110cf61ea9174841b15e45b340a98abe106c054847507aa0fec34786430a1107ce0c98eb4833b2c84483937f0885))) (q (ReplayFast.packedGroup 6 0x1fe48fa83b500ea15dc2898c12830f17746cc414396d635ca06ac0d5024602f4039807f09f244dc24c8615096e140469181430cfe34dc3b683ff024a03b468e414380e601fc2528d31275e0ecc69040d5a2ee048a05ec07f1a36357c05e81030bf902f60158d668157157c9d7847507aa2e3c89f84cb059a4232054c0011b650296202861d0c3e18fc9724073830e157c05280a9030e19f408680bd029a0df4052818701ee0864054810d017a053420f806500e219f40cf8073028610f426a8197035a052c02d81f280e702a433d80d5030207540388219014a061c8f8823d0212043405e821d041601cc5bd80830b2a162c13880ab1b7508765c181571811082e03882630b2224aa05ec187014a040c113820b043a061c06a80bd0152029408681090cf63cac6e784a11d75089e10580bd043a03540bd80a9237207a441a881f202219ec6ce420b814a061c8f88d95044e02f406a8187030202948f885dd0415089e052818723e202a433d8df6843b363c0528103030d02f605e80a71b95086633a80a8817b061c05280a701aa043408480f71b1213246b780bd1bb9061e10680a70152029406a802b1c22366433d85dd030e370c70683051bfd08360158588830f02a405280d5005603ec0808ed503b619ec7c28dcf1f6212847e040a98056383c6ed836b014b167405280a9020a048e0158586815319ec053807f1a6a140411580d50302075403f827f00e214040538d2703fa08f410c8b88814b0294015807f0ae238d471680a91c6200ac03f8e3501aa19ec8bb8e371c660f141c140a580fe029c05240d581aa048c81c8186835b0a341f34187824600ac24b8e0e824701fc699802b00fe34b424c8c5100fe19ec0918159a2ee34aa091c07f1a6234a415a845a823f11bc1fd40d580fe348401580d51ef6047c0818f14823f33c406ac1db005636bc0ac8db71b4e45dc086867b1b6636ac6d48dad078a031e2e1813f1b4900b670a85c31c0100ae0168083005502860df8b8c808b107c022402b814e0c4420f80a1018e00ac022c9bb228d00ae18880c70aa610f401680a11bbe150c053814d083e0194274867b036a01140838dcf033e0df439a8c3f16a21d8c50d82f70d8e30e40158c3d0baa30ec2f08dd8808b031c188841f00ca154c01680a11bbe150c0a684e9008a373c0cf837d02261cd423b863f187d0116063843d0622107c03281b50aa6323c016814d00e203d40cb80d507aa2b2c022855481ab031c33d83110aa60354016841f0b2a458c0c38dd0818f048c6eb40a1843a06b409180c71f66047c027812301aa10e4188805f014214347e390391ec1031e0d680c702460354016831107aa2b2c2c0815703b640bc7e381e708263fc447687f3226208b47c341ad841a06b410ec311083e08720d6c67f01aa10e402f804f0cfa376c0508dd8818f031c33e8dda823f19fc7e240c78246375c0d6881701aa18542098439005a0c4433f80c709a2047c52a8b45116e1654083823e818f323c06a8439014e13a402f8dd91af2031c8968dd30142083611a8dd0835b035430a8569191e10e405384e9120a2244106843d0cfe089c6bc84e1018e44b46e98dd90b8606b2113c0d50622107c2688265070e08769e68dd2841b048c06a802d029a01c410681431e02134408f89a704c9083646081230622083476b82271f660f548af84610439089e4608463043b06c407a8de6841b03bc1884123805a020c03880a7047a00b4091853f01aa10e4188841f041a37441ea8acb1b761864116821d1bbe15a433f93cd1bb215dc6e985c3182508763b6819d1192240c32b420d81aa10e41888385081a08346af8041020e03bc7fe8dcf03ce35e46dd8619045a1002106c0d5005a11146dd40d581aa06ae0538ddc808b107c1ea8045074e08348af412b891e04ac297414786fa1da461f412b89be1c6c0a540d5810600b2050c3c5028e486a016c02d01420c442ee80fb014e035421b84cf025640e408081ab03b6082c1138619043a11fc6e942279b820cec6ae421d881a0e1430c828f08fe36b2105cdd11be236fc1828daa83b70f540ed41ab80e208f42ef81d5062235bc6db8ded1bba372c0df826d0222089c5ca82831bf504ae06a84cf0622177407d80a7025635bc7038e23020237b439c826f035637ea095c0d5099e0c442ee812b04160874150c1011bd508762e18387099e10dc188805f08264adc11583ca84170c447028de3284e374c2888dac8257035426784370622177407d805f025638146b28739041637c40d5c3d5072104ae21b831101f6017c02781ab025635b20d5c04f086e0c4402f812b01d2361c0448691045a3722095c5c3099e104c30a87392532049c45b888b11f613d49a783b481ab0c442ee80fb0256029c7008d691c32013c1198df502020f5481780e91bce076c0f3923901aa385a050c311005a177409580a700be02840d58e011c2a38641c384330cf6385c10e81011bcd087629180e9247106ae18885dd01f60b840d590390cf636cc7018d6b070e013c074831483570b84177821d014215ac09580a709d20a8470e867f035638943b6853d06be1cd46359291187d0b8610e843701420c44170867b0cfe37ac71294271b6a37241b782a0843b133c21b80a106221774053805f043a387c70183870a460b860808de8843b104c26784370622) (q (ReplayFast.packedGroup 6 0xf40388283014208fc81c8263030e03a4136818b0569028617b818900e20a0c1ae814d0cf619f41be9039028607541318261014101c633d81972072050c10a82f704c606fc2c88259021a01c212cc263042a0bdc579888510420b640c34215831240bc10641bd80823ff20d5c37d1865062617b8189042a079c33d85dd03b6098c0c3817b237220d440f8143060a40440d54189842a098c10b828305ee06240df81a18cf6050a0c4c1890452061a0c4c1e7047e061c1ae8999237100761da818903020bdc1c7801d0b02164c565820c803b062417b8201003a104c7f888ed204a46e40c3418985ee0a1c1df83b3076a007430a828304c6083439c835d040a4ddc02188ed11e623dc0c3902510d22114114818906120964077817904d206f40cb860703410a1e1df801d05060ad49bb88ed050e061a1d9c3b3077f509c13143b385ee0ed400e841f0c2a189c327828304c608149bb823123fa23b40f981431136061c29283b305250ed611f80e905ee0ad41da823f011200740808283237e061a1dac19701f608fa1d9c3c90a290ec61eb8806803b013c8f8820d083e0bdc0848197007a04341418205081e0e1430a864f01ee0ad41d88143262e4b5c00083c311da0a4c962801d03e50ec608680f7056a47c4106840f0c2a0ec20a7c22905be053c88b43b185ee0a0c33f8135133a0b7c0c3438f87860e3a1d3c38117710e3e1d3838f07620f244e343b184c649ec10643a784c6050c93d83d704190e3e1858186870710d426784130e621db428c88c5117221dc980840886df1aa48b6436b881a0e1423642d7899e14fc16b435b8afe4c2a19dc5c3027d06660338198854b10c41e282a4866b185c1f284d11eed00ae015833484c300ac130431580563a1a188c02b1aa10c1e0158d5285ef00ac6a142e180563a02166c02b1cf50ae60158ea2856f00ac74242b5805634ea149c02b1a910a360158d4a850700ac6a24265805631e2131c02b1a7d08fe0158d3c847b00ac68c422d805639f2115c02b1d3d089e0158eb0843b00ac755421980563aa2106c02b1a8d082e0158e9483e700ac6a641ab80563a920cbc02b1a71061e0158d40828700ac6a7413580563552098c02b18ed04be01c841100da02146494125886a0dba091c205060e21ac43488bf11e60a4a06ac76906fa2ed2068c76d086a150440740bd869e2642057c815102620e43f683d921fd02360158615253221641c28ea480ff03e41be819f1881013e6ea807f009e15aca07841f0ad2384c2a98e0b1b3201c470788fb11fe20cc44e85270e6637948d98dc31b5e08a4931407f809e154c2b48e131c161db421a822f1b85013e01580711c1e013c6a5844100ce327c6508cf51be601fc70683db0cfe446c6748e13083e34b4a078039011a37fc21880bd1c16034447d83bf044a2a9c4c880150042014c098894d019202ba068c02b1a9601c4707804f19ea37cc03f8e0d07b6446c20f8d2d0072029a05ed22916de08943b58ab711f6029e3f48406811b00ac6a58cf51be601fc70683db2236107ca0780711c1e103c1c2861500aa3a241a08fad220208942de8e0b2402360203fc02b00e2383c02786151a9600048118dff11da015474483411f5a226c11285bd1ff6382a038c02b1b8618646a580710cfa384c114864f083a020c7058abf11f620cc03f8dff08620dbc6d790391a5a07b446a800b11fa2234220867b2736383490d8df281071104099855b234e48a4a03907d04764a7c254849e80ff00ac6a58071083a01ce1e7920280e300ac6a5940f207236bc0388dff0cf638346e193e503d205ec8dc92071be501c6a0790391b5e19ec70683051b85017e0f68c0d0a49015e1e284ae809f079c10382011a5a40f46d7402b8056015c038804f07b6017c8d28e0a809f01fc027802b014e015c0388e111c1a01cc6ff8083030d01ce027822b00e60f14447407f80ae017c0158df3046a382a038c12300af45dc03f807100ae01cc8ba83db094901fe02b80d080e3015c02f807f067a34ba02bc0bd03e603540278073011a029c081810900e2320c6ac8057007a365c295838f1b390236081808d01ab020c027c05f009e375a046c05f1b35013e06a807303560494027812f011a0e3c6ec412f81aa065c280412b8256052a092cc8f00e2029c06a85010206015c6e940d180be13da046c3c513a61314445407581a204d4097405f811a01d4084805f01ab00ac6ea408d8a02017e03a938100ea10dc03980a700fe017c06a812301e634a469a8d1d070a103c30a822b024a134c44a80830fea44c404640d581aa01d407d802b0106366206ac10900e902f68f882b680eb01d406a80f701aa01d408180bd1ae6020c6bc80bd81aa01d48f880bd086e01cc0538103028637746e88d910c2a0e145b94143886e02f406a8075020604948f88073041618540418d95070a103c0a1420b81aa01d40f9c103014e162c6d04197a3e2374203ac0d5032e177403a8073014e00ac7088e131baa37fc3b6822b009e0ffc09280e91b01065e106802b1b3101d603a802b0cfe383203ac0a70056384410680d500ea177c015818700e6189c015851a80eb03541068569017a029c015818700ea03a46ea8dff1b020ae443740758056035410681870bbe10dc03980a700e23c9c7a2822b009e170c83583c5047a23f44828f3d111a) (ReplayFast.packedGroup 6 0x91c6d18d911926105c02e82ab25361f9c90f82c3a7023562155c395190232141c3838b0712365c47c83c911260f1c2b48adc84d3364464984cf086a105c02e912b218a074c4798385070e356480e8d951b2e161427842479b36364464984cf086a105c30a805d0e62092c8628d59070a4e046ca42439b22324c2ac823f1f5a33d433f8d971b2a00046ce420b87aa3652045c4170c2a08fc649824b1ab2082c04580f105ba26746c9420b9926185459288f70fe223cc80e8731047e35cc09793731b2a14ec67a41cd870e36842e18d9d0cf6367c6c881cd1b2a103c1908d8e839b36443b6843523fa363418c8d8e813f114c22a856b0abe36642b48da30aa6366c014844f047e019c191808d1b421db46cb842f099e2d7462d809f1b2a07346cf867b048e36740ea8d8d037e2f520e6c4cf08264a642b0409f881a0f146ce867b1b3e1854093832c811b36843b68d97085e0e1c267823f0b7a06e433d8d9f0826185432988fb113622e443b88950ac210240e68af1072e3652014c55f0ad636642a98d9b099e15a46d1823f08aa14ec164913d1d1200a42de8da1044a027a02cc20b03e614ec04683db18d213a41218058841714f433f88ee80eb07ec105405987b633a433b835900b2124403a932484434e6c9f5408d844209a40468287888210ec1498441087e0c1c1c3844100e208f433d8287032e4e04106803901fa061c12d8282850f050c17b8071047a10541438c51041a061c1e2846303da0b92143c2f700e208f413181cb867e061a046c441039604d4220843f087609a42678287047a017420a8311011a0c1c14992990fce0a6610682f72702081c14bd21f032d023620a805d087e110401c867f052e0c1c2c6839504d2133c21d8441085a0234476887d062e13b41cf42978882050a143c43f08820c44140c01d060d09a6220843d03e50886220843d03e6110429f823e842b169c0258ca6839710f429e844103e506f616f833480f7110403d419b885e10d47de418b811200f49c387fb0ffe400c44180dd07be0e6a0bac089007a118c8c88ecd044105a671082151c4d05160ed808f80e210ac3138065011e05140b481751bce4f5c33a8dcf1bde37946f68de106d636f20bac61f0856085c3a3864d207219ec9114169889606d20a2c08f0d461a5c35386a50d3e01c4032844102d1023e0478103011e01c49c9867500e240e4047810d04e20754220867d06fa05146f38dcf1bde03dc215806502ea066c0a581bd00aa13fc27d82c30a82062c6f141bd888211cc553419b84e207546f7837d0abe101488d863f0b4a31ea0a2c071021a40e4220842b00ca05bc0cd81030a9e13548ba867d0cf618fc8a08509025637bc1be8271093a247c2968c7a811f051430d808f0cf6072c0de8de91b9e40e42158de11b5236f49ef909284c30df414041cb811e05146f381cb1b9e186c26790391bda10d46d48de1068636f20e5c61b037b013c7ea418b9e723c2c79b83051e3105d6864878f06ae2642047c071028a186c1fe8101242203d400a8aa708e601c47d6814507fa01c4908801500ee046c07a8aa721464d8c0838101042e40e430e861b080a10ac0328ad7037a131c791863d053219f433d863f02ea504c1978b8f27be072c0c5808f1c4e0d8c1348c7a83973f0c0e58f2e837b01c49088015154e051407a90a300e2484400a8aa70c3a186c56b83fd00ee046c9b180f5020e040410b9039080a10ac03284c71e460a6431e867d0cf618fc0ba9413065e2e3c02793df037a072c130836317e6124c129826988aa2eaa130c2151fc23bd44068f04842b38246dc83051b99072e6ef82610a862eec22a82e2837b046c0c582d8828b01c421580650882052c0de83e709c609a410a8dcf1bce117427186a90d3601c481c84410cfa19d433d81cb1bde1e1c0ea82710b6e14f414382ab08aa0eec0dc8bbb0e0e0a6414b856b02890aae1758bdd05850a1e6d98f95024a3f620a2c4c700a20514a05426980e211040809211002a0b0415584410cea131a10ac42b00ca06f41f390391bce3dac7c98dcf0cfa19d46f781251fa906f6215806500e211040a58675042a06f46f242158cf610ac03280710882052c33a8215050e19f4134428780e206f41438fad1bc50a1e0de80711bce139c0778ded01c624947998fcd1f22111476f4215885601940388441029619d40de903903aa09c410a867d1bde09a41be8d930503067c2a18bac84d301c421580e90106139a10ac071207210ac0328441029619d40de83ab0cfa06e46f781d504e2147c6e7856b0aa60df46f38ded0eda2f545db85c306c63cda0dec4cd00e211042158101020e484407a80150066139c553807702361484294911b078619f433d81bd15c208546ef8dd504c20a1c16c8543050209a216ccd731e4a203475d42879da63bfc4068fae8503357c6e882a51af109a67db82b31db5098676c8fb5101a3c0a10ac0710856446c33d83c30236062c10a8259809e384210ac0710cf610ac88d9039228219f41e182151be235944068d7e842b085412c85431ae220346c54259881a0a0415992e11ab602ec6b542159bf637f46fb8dab0a8606fc224418b823635cc6cc818b1b2906f6038844125920f020c5d039081a20347608eb726ba3ae2038c071031319d418340a180ca019c11e4071831206f410a82f7032e))))) (q (q (q (ReplayFast.packedGroup 6 0x41c6d58d6300762dac52a8011070e206c6f8833307a237da009c3c31ba237e40ce804f0c9e083422081391afa13440e38d29284e041c6d58d630112004c08d80d9102a01147d6867f0fae37c46fb85c30181004e0838d63041a509c6d5819d009e110449280771be201341c38431002636fa09cd22f027209cc1a989911c8a08ea0e3cdd1040e0174106819d009e104c268816d00522ef46f89299034f1f9c07e921f1ac506760ce8d290416071c106819d1a5204246b182171bea01ec014841b0332184c8ba84d50a9e02246e882ef06ba069c6d590391bf236fc19c822905be445c0f1811b0e4e247c96f41a7841a085c6fa807b005237441ae81c7033a34a40848d6303fa09b40d38dbe842f36fc10b81c7033a34a46e89253020600a210bc19d1a52082e0868de0838f067469480f71af906760e38d7d01da06720e3cdd1041a071c6fa807b0149071e6e880a5038e37e420d820d0882159c4eb82170cfe458c1054217842e37840e38df9082e18543278dfd0d024a049de88ed25a637c210bc1050339071e6df8dd1042e071c05242179ba208a430c820d033a01ec33e80ed1bea37f46be8223157d029e10380a684170f0c6e88df71be20c2c6df41f5a45e409c13941cd8b8631920d9c20d009a01549f340d781ae34a40cec02902db02146e840d78aa637d46e88d7d0052035c027853b02da15a46fe416d824210d43b680d1033a358c4648107118646ec6f040d78a9e15940848df51bfa03446b140a5810a00a2046c0851a510206042805180e208f2014c05f1b3602046d0808b083a08fc220808d0cfa368c3b6867b1b3a019c1918d91005210d46438c8322c60f546cb81b91b2a170c632853d1b32029426d8051044a196447e888d2436013416088e30c022f5412b8c4680a326448158c1b00a2093c9fb8c46811b1154014c08b083a02046d0823f0052365c33d911b1b3a36442e1809e804b11d401283a2805308fc045841d0052446a045cd9f0102368404583c307aa0f3c1ed8d951b2e36742578d90811702046d0805f1b3e18546cd823f0882019c9098d99099e022c68f841f223614ec2b48da306461db43988ac7002a01547fe8d97011a05b40e68c7080bf02046d080d71a3e017c6cc9175078608fc20d81990c26153c26a8d8f0366365401c81f51b3e07ec9778af483eb02046d080d71a3e017c6cc91750786153c26a823f0836066431f8d9119262bd20d9c0811b42035c68f805f067a366206bc23f017235cc0408da11b1e06cc08d81f51b260b7c10581091ab2022406b881510720a546c8420b9ae6364c16f80811b4236645848815096a36420fac0811b4208fc1779427020e04340a28d8d1ab236646cf81f5221e13442098815102e20e413382c91ef906ce6c7823f017235cc0408da10882264403b89251c8a00540268d971ffa0e1c21881e71b2208ec1ab91b51b3206cca138217020e36346cf80131ab106ce26880811b4210c41c380611b2616e405981db081a365205cc41f08820faa040c23f088202e4040841f07d619e46cd8081017208fc0778d591b2219d46cf8d8f1b4619dc6ce81b3227a365c10583651b29082e11f8081083e446c33a8d9f1b1e36440f78acb097216046578d98836719dc6ce8081017203bc6ac86751b3e363c6c881ef0c2e0f0c941820a8103347c2cb81b3017208fc22080810836136c33a8d9f1b1e36440f786171b2a00e45598cc50786365c32d935e836702e404086751b3e105c6c78d9101e6356401a836d275e3632040cd990cea367c05c8d8f047e11040408d9b027209a409740819b3219d46cf8d8f047e133c04093e51b2e0e1c21781b2810336646c886751b3e363c0f780b90c2e3654811858d11e609f480e8d590cf203c404041b385e6090a05ccd910cea367c0d98d1f082e363c05c8d8d006e091a0d9c0b91b1a35cc33a8d9f1b1e08fc22081b31ab2022401d82c31b22026c6ca8385081e164c0b58f81059d0b0e6cc8d910cea367c20980b91b1a06cc6ac803b1b1e091e1b685968367041c020821b1ff902e66b98d8f0cea367c11f84410172364c0d98d95048e347c12182ab85be07e405786170e6625a4097800525ed091e6c78d9305be19d46cf81f9066a47c46cc41b39ae6363c05c8d9305be19d46cf8617081e36444ce824281b746b406d40b98cea367ca138d1f017236640d98d950072091a0d9cd990cea367ca138d1f0366091e12382698e62090e33c8da2836700d416140b9a84e347c15585970836090c11f8067190e320c05c85ab003606cc96f40b99ae609a46c786751b3e08fca138d1f03f6105c30b8c871906366c9698d9705b21fbc29b90231b2a0f2405c42d99b1e19d46cf94270b7e347a134cd8f0cea367ca138d1f03f61f9c2e482688487509c1218d1e855700d4134c10b1ab1090e3938243048f363c33a8d9f03f6470a121c039006a0b0c6ca412f83f6185c82b896911da001c812848120d1017e09782688017017c00587ac825f3644649823f0116107409782431b3a3eb48a38d9707863f7c6c742438cf6022e6cf82431b46091c0458d9084d308d46ca4243847e090c134853b1b220aac67a8d94859349246cb42ab80ba366c21a86150b761fc40974269848e368c6cd8d911926133c21a841700ba09a46ca83852116163433f8d9c84d3366c13487370e5a) (ReplayFast.packedGroup 6 0x484c6c18d8107061db439883ad0f52194c44d8936828335e493d8d75236640f42e5837d216a30d209dc627024e001409c8cd31a3a053415a8441083e446c0588d791b0a16d409d8d81028219e46c583690e620d8c083876906fa30d20a0c5b51b0a35fc2578d8881630154492914926c602c4120413988aa0f6c6c283cf1afe049c00281391b0210346bc80851a3a05046c386752072362405d8d7482830f6c6c28d79010a34741e78d7f0786050433c8d89061635da0a0c6271af204e46c083c3024e00140a68d8b06d20d8c2a18731020e051a09ccd79078604e46c3813b07b6361209dc127000a021468e81091aae00f465b8d768273049c002814d010a347481c8109011e19f40868d751aae0d741be826d07b636140ea8591037e2e947598bae824f049c6bc412f831a0fb44034127825e361c0938d8b056a0f5411a92131b06360426780850e620e4468e412f83b6334c68e41278ad233d415a410f81ae34ba06cc00f03b6043a06bc0851bad003e060800f046a07ca055c2df006a08a422c837925cd003e00780c1015603b414640ab850e4e6a012c125030d003e060800e80271104033830107f5003e007828d0b42003c146856700a2004c14182f7040604c4211814307aa4e046288475015600940cb826303aa135c0df826d07f619245c5400f831201440098283056a10d400781868027004c06082f68027004c060c441273502366dc8dad063a3692009d41d03b608f41838c51020a098c1468415039500160028dfb0a06049c6f9801301ae3782009c0111bea00146fd86791bfa049c6f9853d011a140c39884cf0026114433a80c1236600a46948ec903a60362093c127005204141068127005203b46be80051bf619e46fe8503088237846df8103055634a2093c0051bf60834009845508a2374433c8dfd002237d42208067029a15041b180851a5202348d98de106fa03dc6df8d7d01862962046c01308aa00146fd8dd10cee37dc33a8dab2282467c24a40139ba20834093801b0052004c40a808d002237d408480f70351004e0028dfb0cf237f40088df5041a049c00d80290a82004c1be8dd11bc20d7c28182050e6619dc6fb8537118618cc3d585ed0abe30c2093c0051bf6004c6f085031be6035e06b88bf0a6e0f946df40d7802237d40028dfb0cf237f42818413264d004e0028dfb0cf237f428180111bea004c6f984130e62035c091c8f3203a26ba06bc0051bf6140c33c8dfd0e62104c6e892871b7d03060028dfb1ba219dc6fb86791bfa140c33a80111bea021469494271b56070c1008cae8027083400d80130051006e22089d680273744042810d1a5100460028dfb0bf6325464b820d000a37ec0098de1018237cc0088df91ba2006c01480851a52509c05c8d7d0cee06444b685fe81831104033841b0b56153c26a91750c421974297865f2056126c00f845e814707bc30b85731649006e10680131bc200446fc844100f604cc6f987311b7e04040978d28802700446fc80051bf608346e88205002637cc00d81330ab624842708dbf037a35f200dc0051bf619e400880131be637f46e88df9041a00a404285431a52048c05c8c5e802700146fd86791bfa37441af82ef041a1104033841b0b5605842a784d522ea006c32e802906fa14d429782e91b7e09cc6be82df0952129c48b8c268023001433a8dfa800b08346e8819d009e00140098d29002202e46be80a31bf236fc11482af0cfa37f2051c19d009e001410680131a52004405c8d7d09a201846e8841326ee23b494c8fad1be100460098d29083e0834002819d009e37446fa8435014637e430a820508264ddc11888ed005215ac074911b1afa084400840a39ba2001410680131a5240e46d581fd1bea107c177819d009e193c22080670cf619f46fb81d51bfa0c8c0df87350a7a1db45c98bd9214e2f2a04fc76d176d004e6e880a5002637e4002819d009e3744327820d0cfa37f404f8df5060614f43b6813a813f19f420e808280270674027841500ba00146e8820d26ee3cd44768009006a021494d8d63005237d40738bbd1afa0d146f84005833a013c6e8864f041a11040338005083a051469484150026027c6fa84cf08aa19f46fe83230a7a1db45a083211b7d027e20e867d041a193c6948dd1010a020c0144013883a374433d867d002637d48d380a4802737f4106844108ae14ec0ce804f099e004c744935f2292089405140139bee37443278df10b86021404f40059bc206740278dd11bf200140098df5018234a402e8207010a00a406b81a681b303f46b140d7833a013c2098615041a226c8fd8df11d124d7c1128470818306740278de1000a004c6fa84cf086a37e42098dd10c9e0834a138dab1b7e4b2c0a0828e8027083422080131a52107c05c908901ae115a009c19d009e37e420986150c9e0834220805d002633a409c8d7d09a205b40149229177a2dbc1128df10ed610c4093921c802737442ad92ba800b11546fc8de11ba208340098df5000a35f40088129005202346be80f51bc100461e18615041a11044c8892500ee08946f8804d0f5a170c0084005833a013c26783c3082608342208061000a046c03b81b300230f6c6fb400580c2067402784cf086a104c30a8dd1002234a41038a550fce101c00280091691004621a819d009e104c30a8dd1284e)) (q (ReplayFast.packedGroup 6 0xd248c590c7078616c414940b58022018400b84d10126054407d823d040e08d41068039080e1f9c098841506b202d20a8c0110621024e0088093062104ae008823d040e08d400b867f043a4c2c33b8218812700440cb80170826134411a8011000a118c01e812b02860d542c68739012504ae02d801708261344030801107b6422411e8207038a101c02c87e7016b19dc1499299060d024e1cf82bf110a21f4441853720061ffc80e8fef012501ee0758dee80a70ea42fb401780a6004403d80170133004417b4017802e004404c8311016a19fc0a140b58132014c00b8105071a004419e80051fe602ae33c8306813319f400bc0530022005c03dc103047901d620d843d09aa12cc25384b10a11005e03d80ab002e01ac2a8801100ea041404c821f142627fc05a8a03058a288c2838a0b0256058c1fb91b513f6285c17889f7049e373a095ca031426053428581771292151446888af2552283c296812b145102d6082801102ca40cc8da8469016a27dc4df824d05ed01d6103807482571e74135407b8836469c095843d083613540a585510c2602ac008810509360884284872700f504ae21e841b09aa04ac2a881510a5d04ae2a8841b002e469c21e84d50256052c0af86250d3225840b6415f883610f40af816d89364b7a099c039000902ae0088311002f005c0088186802f041404b80ed087a106c0088017026605b40b781b5044e08ac15c8251056e1e2416f834d015505b600b8105002205b433a82b882db0044082809701da005c099867503ee089c11582b706be0b7c54489ff069a3bdc3954133802e041404b80ed002246d409986750572089c11582b706be0b7c0b28a88826710f42a884d5131205bc0414097883610f404b82cb06a246d2055c4d50aa210f44c480ab17d22f9c3d1830117d502ae20d843d09aa19040a54099913e214c8da40178c9e041421e855109aa262400880ff032619ec0768083002e0c541708def0156377a00bc099002e1bbc81a83128107064c02d841b087a13540a581ad034501ee01c8f6f12d1014e1468011a452156c0298011026601ec1f8808280f70044099844b280e2e9a029c1330aba4acc225805300b60dd40b6900100f505b62548ce880f704cc84780c880a742bc2ae81330a661e04008922900a608ea008c0c1002100861688bfd05b500460b684e1099a0fd403d90af00aa008400a801f0266112c33c855b223648a433a92b300b641f433b84a90786126c11293a902ee06241b880fb1ffa079c10d8ccd0b0200440c6819d05fe069c93093911b85069e6c38e0f0c1235b20cec19d1c3a383c702826f1ad90676207863311da23c48128881073a001c01e81e11ab906362c18dda831305dc958837113c505b62ab81331241055609a81f30eda0c1a072c40507fa4404094801f132203941a7875a828f0a040a0401d85ee051c002815503e6134c0908085047a107c00e8307087e19dc22b81430a7616342af828d1f2e0cdc0cb8107050505568d2816c828f10640a381f3087a45d422b828d0ab2134409a80850e620e4411e414784ca016c04280a1047a40bc8af8acb003a079c2c08307087e19e427e8135195e0a32087c627016200140ed86750cfa04e40a69381046a043c60e8d36821f043c0a38d5f010a346a0a3c0d11a6a02146ee408181020bda09dc0b1000a1064188911b0882019c6ed813b029a4e0411a92130ad21a040428d3322be2b2c089847b284e16cc9bd827a827702c400281390cf619dc33f8ddb1c4638940428d33008a42740a340b1827619ec33b867f1bb602c471241479c2e03446b640b19c4602c47028431062204e49098259081a150c0a385531c2e1db4068928d010a35b44628d33020e22e40eb4147828e0c42058c311088205340588147a236107c0b0413b829a04ec0a382f71bb2376c22083c5083a115c0588dd2828f051c0408310828f05342208147083a19f433a911b0162451c909825902aa0f147108e1f1c2a0dac6e341559c0e3824700836b1b81051e2f283d31c0904ee09d814702aa19f40b041558276051c0aa816d810a08f20aac13b028e05540b0c0851a650556220814d083a446c058815502b728f469b41558cea06e4220814d06c605542ba837f05aa0b440ad80851a61056e20e911b0cea11040338bbb0c7a190c0a5859b0a3e021469a8d2b0b86315c3c98c5a82ab30cc0428d311a6a170c6954147829a0bdc4048dd91bb6110420e867d0cea115c6ef8ddd0162374c0dc85c3028e373c0b08c3302b605545bb8b8508ce12f462d879b18ad058633a857506fe0b5416883251776315c2cd863d0f26052c28f8c5a828f05341778361035504ee1ca814d083e0504220911b016215a409d8dd31bb2376c6ef808f0cea0bbc1b081b91bba0df42e18c32828301c4188413b883e01941ca8139029a110488d80b1027638941b18141236637ac1be8dc90186128a0a0ce1d072a07541c0912f1b6a16445dc413b883e446c2208065029a40e4047867503aa0bbc1ae81c906fa094c5f686490c8230d40a581690e6a13ec12c4139829a0ad42208127000a04e46698d1d083e446c0588d790276361c33d867d2072023c6c285b51aea07540df81c88277049c002813919a634740a682b50882107c88d80b11af235fc29d813b0cee19fc6c48d8b0c2a10c41b18141228e) (q (ReplayFast.packedGroup 6 0x1da41be9391026a185c2a18231187e154c0f94071883e008c00885dd00f601c4188828d04c607cc14991b3085e03a40c38283017e0ad2038c07b0bba107c07d80232352480c074800507860f6c04691b3207a069c0f380711ace37fc70683651b8501c6008923900e216340498679011e185c9309283045235ba049d391057600ec6ab408d9b6a356c6d68db3007a33146d2407b8bba0044011903903b619f433a80e91b5e36c40028db72472103404640719c06385421783b8808b065c6b68d671aba35846b280b900c6185c28e8d68807735b46ae8d61012635c2011c02323e201c4011803b0206022a01dc04500e200ec7118005004600fc0a0818122ee4e4c8a0919f1c0a06e470e85c3037e16445e64045829a0014011803b00e206046e481e90cee38742c8810d023900fe90981408077008c214803b007e051c21f90fc807f00ec909802280770f0c01d8045000a103c1e1901b110a2bb43eb8593007e01c41ed81810702080433c8dcd1b8e06fc93c85f908aa05243938c6f0f26318a022d1f1004500fe1ed83c3004601c40c08143007e026c002403f881e4d740c3403b804601c40c0809b000a103c80d927b110a2bb46e540238046096414680711c1e01ec01481810cf2384c1b1803b0cee38349e7858f227a107c12c86771c1a0754146844108ae19e403c8dff007e001481791f5064e46f41448bb31762179c5d5403f872a0f141d3403b804601c470783d507b60014706803f081e0db46e1402380f600a4038802300760014206804502760f0c1ed8e1d26ba3722022c07100f6008c01d8005028200a407780b91ada385c16b8e1d0cee111c711403b804640bc03d802900e2060410d80f507aa04ea011c07b005200ec022802327ca03d409c846501c247dc10081111b9a08d46578dc4822313442098617014638241c3925b10b608d42178e1a81c3008c05a803a8047104c10080050b26008c1e1901b24f6221429b925b0c56373404ec6791b95008e0028593083e0114083803b088201ec01480710302115c29d8569013a19dc89e81d50702008c2318d6b227635941e28bb88047164c1009083004622141f68537057e18ac6b8409d8b26027497082791c4d02762c982010c2a493458e8d5c808b00ec100807b005201c40c0809d01c200142c98111023a37b47fc88f3203a15a40228116823b19dc33c821b07020df42ec4111807e080420f911b078649d430b8dbc81c301c40c093a4813b01c40c0809d274a001206ac739082604ba05ac56919e9027639c803b083e02742b4911b0786047204ec18100e2107c03d8201007600a41ae8739072a02641db8593088201143b4837d18860e041ed84570a76027419b8139099e03bc6b440998cf2086c3b4837d17e900ee01d82830e7201ec014828306ba051c03881810cee050c0ea81bf0cf2035201dc1470826041c0cb803b0cee061c1b6814280f701ec04c80710542004407492390302080420981011af6379c03080b51bde1cc4657859309160ec400240b58022379c10081810cf219fc6f6848b04e210d4070409980f604046f2407b80e2060403d8e0f04b203a48e686791b02370c0028e1301270b7c30b840f133901ee038807b1b92024c03d80fb1aba107c1db91a90009024e07d801100e20c440a381f3032e104c33c8183026901ee07d807103024734002807b06220edc0cb407b883e0bbc0388181043603a47fe8015239a001407d8441154e01dc112816722360f0c0b5854880e301ac02881db00e201ec08180290cea01ac02881090cfa03dc6e68d5d1aee322c6e580d10816371203dc1db000a19d412c8145012601ec6ae4093822219ec6e3408f9b9635dc6e38d5d054a370203dc06b00a219ec0ed80050cea096420693bb1b82372c05d8dc680e3023c00280930cea01c433d842b04b2026409c807b00e600a204cc0e901de108401480991c3e38542228d6a813310340bd81fd214a0f1408883c325963592049c005011e01c433a82df088219ec0bd81fd04b20a4440d886520220fa433e8e2080e3110433d805b02f607f40c083850cfa484c08480f722ee19d40b483c308160d7c03d8071214a385418d8e1e80e30b7c0bd81fd07be0f840f28835103e40440388d6a80f735fc6c283051b1101c613682df037615f2029c011010a017a00bc0170aa63eb42ef80111b2e374c0298d2b03b640e4047867d1b5a07541778e09037e0982029c0171f5a374c00880851b2d005e14983cf09dd0046008823500f601c411e809927d201ec33a801700220c1a00bc43d0ab601ec20e8457078619ec00b80990022458c0a181970526170c07e8187027e0a0a00bc01100f60684008807b083a156c00b91630525005e00b843d0ab601ec20e84570786391c441901d110a1f5c481801100e208f404c923704a6092433a867d082a0c1c47784310b86014a03dc01105ee01ec008809301d208f40738235002e0c4410393e9016a221c3f88296816b050c2c68af3032d01ee008809301d208f418880170126039c11a801100d6081c03d822d243e1fbc29b812a80f7039c008807b016a065c00b84130022118c1fc88ee816b00443bf830680f700e410380170c2a3cd433f80e7002e004403d80eb04960b32049c011056a004404980fb047a05441038235041a00e420387eb1102033405a81430b1a) (ReplayFast.packedGroup 6 0x8e6bc8dbb05ee110400a8d251b9e097c00e8dd12702036200ec039082201b497387ef0fce089441c900301b5005600e8023002a11046ed81452072076c6d38005004e37542068dbb03e200ec6af80ef1af20a4443e93bb0cf6374c73b8dd88077007401180151bb640e46d3814504da009c6ea81db000a05d46bc80e9084200a46eb84450cea3772013c01d002a376c0ed8005070a008c81c8da7028a110408480f71abe35e46dd808905be07040bd81f1009a40ac03b822502364d040ef4015804600542128627004e00c68d4808a804f007401d8dd70062377430a802704b2005481781e7007a35e407a82311b9d00f6013803104b2007401d8dd71bba10d430a8413002a008c81781e702422954476930b016a377a01dc235002900c600a8023004e40bc0f3801d0cf24f946e98dd51b76377c20980630c2e1cc431b88ed11e647ec80e8dd70022017c05c8191024d009e8f88015803a00c401383c3002a04346e74027a426008a00ac01d00620bbc00281091abe00f400a8ddd0c2a00ec6d38593004e2aba01dc005003a008c01881091abe00f400a8ddd207a079c98b93931bb100c600e841f1baa00c46af810701de01046e78d7900de079c0de8dba806300c400e8dd5004600147238883203a00ec6e78245170e375c05c8d788077007420f803b000900c600e8dd5003a107c0118005078600546ee8615070a4b2c6dd8dd300c610c41e28dd90cfe451c9018ddf1bae00a429884451af203bc6af401580461134002801d007e373c00a902b00ee36ec112811b03f200c46af80ef021235e40d28dd4806300746dd86170046373c0fc811b00ca01146ea83b708c6369c02180d31af203a405c80df0052375c018853f02f2158a022c01d1b76373c07b80d31af1005600e8023000a00fc20f801500aa01bc0f380450c2e374c33b8dd90b1a0f140388d5f007a2aba038c01d01de04242c14045803a36ea01fc41f003a00ee8d98da70b26041c00e8101021a03d40148dd51abe054c6bc402385ee0076022810301ee00a409c80230786484c00e803e8047011401d807b2726371c02284290046040c01491b3007601ec9c98de906ba03dc09c81091ad602248bb8e0323e20014021806f03ce01c4207861705be267471086791c3e08a409f9253029e078c01684c1031501ee0a3806b8cee050a01dc0450852008c081802923e2001407b8139008601bc0f39039021201ac01d831119d6065a01dc045021210a40119039020600a4021806f03ce03dc09c91f1000a01ac2ef91b300e232dc930803d045200ec33c8d6e80e3008c0228429008601bc07b80652366040c01484410186484c8bb855f027240e47028deb06ba028c16f8e250d0246f40a48c27185a1e640ae8c29097e2dc2035cdc9030e3574207858d250600f41ce861310fa066480190291b89008e02281090046098c6ad91f124264e4c00283c31b6600f40358db5196e3692035c023008a098c9c98db324260f0c8bb8dad028a19d40638db6808b008c022903900d619f46dc406b808a40e4011867b1b6636bc0ed8005081a01c4014814506ba1cd42a1806b1ab6118c01e89c319ee077445f85ed025901ae2a181450e6a076c002840d00d60144220903901de010409c8ffd1b4a13440f3829122390116011807b008a36d46d7808d000a40bc1ea823523ea02d40f3915f1b6216042d78db8811b008c0228db500e2107c04681071ab602646db86790be2174204cc03d005236bc04c8db325f614ac2e893cd1b5902661ed867f228e36e46d8873106f60c7c293408d9b5e36d40148da903a21ce41ae80991b6e18541188db1228e4f641ed80a91b59011603d844100e200a420f91b3207a010c05680451c1e09646508de51bfe370c33c835d0ed20df470987330cee0524706808d000a16341e28c4324c206541268bb4811b016c20f80652702167c089862309ca0b9c392404580f6010c056903d083e46cc0388029011a38146e48deb06ba026c70b853f014638943b4837d0e6a30fc0228df907aa085419391f5186a387462481950be62ed2022c41f236602346f5807b008602b47028dc90146389439a809b1c2e40f40f38071005210341b582a31c460b7c6c380ef008a181433b85e4814702d433c867f000a388c2f2833b1c39026e20f91b3011a37ac6e4807b008602b4702903d03ce11040388029017208d409c800505be0a44206886501660fa4047ce230cf23892046c07b008602b481e81e7083e46cc0388029011a36f46e0808f1b8a02e48a3823502720f6c00284d11b8e163400083371b96150c049c6791b99023e0388029083e46cc0468dbd207a079c29f84cf0ada372c33c8dcd195e160433b91f51b8e1634002408d80f6010c056903d03ce107c8d9844100e200a40318617011a023c049809b1c361474704409b80e2107c8d9802900f6110481e81e7008602b4046808f01260df43b4835d0e72185c2a180a3164a30fc09c88f308aa03bc022901d01aa06c423180048127185c2b486790cfe115c1e182311c0238641858e14811f185c03184131bce378c8fd88ed116e045c05a867f000a3fbc6f4408d808602b481e81e7083e46cc03880290172451c09c83c307b6028c0de8de31bd237bc18586791bd901ee0388029083e008c188828d04c6051c8d9903d0cf2061c141818503ce)))) (q (q (ReplayFast.packedGroup 6 0x382c33a8e19000a1074039867b1c02385411982a5009a44046c14025820a19f420e8011002600941318db91b5e019c22086750a7a0c8c6db876d0cf636dc1318db30ad601cc6d681b90399009633a80270e4e19f40078005083a004400a825912aa00fc29e867b004a480c2b5807301fa0f0c0dc82f5139e4b84231876d1aca07346b5403f804619f47138259004e190c33e8213001e00146e68435002a34dc267840d070a08a40f6861920322c643f38179243e4d946b84027842619f40078005083a005401f86750c9a489412c86130c3e19ec2068025004603940218d371b9a389c01c80268087119412c853d008200e40218dcb1b1207b40e280fd25c1010e29e84cf081a0e1421a876d06d622545638dc71116013402a921b1b81010600a80411a6900fe33e800f000a005433a802304b200fc69a8d3700830dac691403f8cfa19d4007800504b2008c2c0803f0a7a133c15f804101fa35ba020c36b01fa357201fc039081a3734713802783da40648824025804604d4183836b030d004e33d867d0026060400a80251a6e34b4013801100be150c01181d504fe0d8c0218553172207a46914027802a009469b8d2f0cea34d40348022804b009c01f8135008207cc0128022808300fc0088040807f008c0298013004e013c20a8023067e193c0c081d50882107403383231b9a37146e3876d0a7a06fc5e58455010a2f049168028804f008c01b801303fe19d412c8e1f082a01b43f58881014a0c1c20e800f000a164491683468027005400980290cea008c518867d0046004c0148085002a00fc693875d18ea016c0118045083a01bc202861f0c3a009a037c0151a6e06646978069824a348a022c0410027041401f80150506349c00d83c300460114009403f8cfa19d401f813500de0c1c011803d0052004401281f2807f01bc0348005001e00fa037c015047a00540348005001e00a417781810046075413f81fd06ba19f41be8043171901a61778181002a01a4698806f004619d40ea827f03fa34d40388d2b002a19d469a8d2f0882019c20e80730cfa00a41be819f1a6e0c8c04f40718b22170c1e285f511d2239c40e8889269a4042037c069002a349403486751f5a005469a8d311a560c146914069883a1044037803f0022008c33a8e1900e601a2037c023082219d4038806f014901c61e1841d010a480c0144069830200542878675083a0044034922d00df01140378013110e09643f8837680df19f433a80451c9a004c710820904b101a670a80bb1c0101966e682091b89004e0ff801b0786159c007800505520ab417285811952118400984ff2455011633e80230cea19ec320804503fe003c0028411055a0cfc6e34045801e001400881e7083a00541838d351c32389c70f84410ad6446c1e180651bda4cb412c84db0089019600a8d350822084c6e5935d1b6d011600780050022386402282591b120c1c22080151a6a079c0828ded003a372a022c0151a6a079c9968ded055a084c6db4043804619d400a8029146200a401186750c82010c022841d002a00fc050823d1a5e11043b685410646019422a91bd18810196011867b0cea19043228043008a005401f8d2f0eda00a420e80a1047a1104191814b1a62043c8de8c45186e038c2f18991124a06dc6234045883a005409a8d371c4e386c220804504b2136c6c58a3d002a34dc0f3800f000a00e4208806d0fde041441c8def08b23732022c0151a6e079c20a8045001e00141c2803900da1f9c7f48dcc808b00540ad404380460054008815b0022017c20e8641008a043c22a843d0c9219d4011804309aa066403a818702960c1c8de82290f79010e008805f083a1904022810f08aa010a022c06908ed010e008805f087a190433a867b083a008c00a8457078602140508d311a6a11dc08a82131a46174c6908305000a0f246954041810200a201fc029007b0214011403b8eda0732013c55f023d008e6dd82f7088200546928023004e375420a803d1bae00ec2678dd10cf64f9433a8dd91ba6066c6ee85c31d1a186447d84aa807b05c4918403b8076009c6ea80231b76375c01e80290cea377422280f11abd00f601d80eb004500ee0138dd500460bdc220841d002a34946e7825f007648bc6eb803d0cfa003c6ef932d000900f66e780290cea009c6ea80151a4a00f420a80231b760bdc220805d1bba18649188dd723da096c45b8039006e2d8c1e68dd0807b0bdc1c283871ba24f946e9403b859604dc05e402780460bdc20e867d02e603e40138097245d009e17b80ed005237746ef80670882375c19185410eda157c03f40238046009c6ea86750076042c6af403b9bba0bdc33e8ddf1af2019c6488105005203440418dd6804f009c0028d7905ee110400a8d2509a200ec6af8463007a20341599221023614ec0ab80b71322501c33a92a1005100f601d8d5f004e00146bc82f7078619ec33a8dd91bba4b2c1528dd2807700ec01480fd004500ee6bc84d1004e00146dd8627016200546928411070a0bdc220805d0cea377430c867b079e37646e985c308623a34850888b044a49fc90d4027804635e46dd82f727ca009c6ea807d002a349420a8dd3070e003c01482351bae19d4090819b08063772013c00f00520bdc0338441191e324433e875d0cea042c6ef8ddd1abe03446eb823925bd) (q (ReplayFast.packedGroup 6 0x385c02e840d070a47b43f3803b243d00f600b8259003a118400080150c2a00fc17a803d002a00fc17a861508c2007400b8259000234bc68d84cf086a14e4693804d00521114691404d802a08f4220805b002e0964230856b009a03ac68e404d8002005469784cf18ea08f4206838500c248d40448b6b07de1fec048811b0e6202dc1ba8d36807f118400e801704b200040078015007e34bc26785391a4e0134028c0fd0115013600080151a5e10341c28b63116e010e7f48d22807f007430a8461002e09640008039007b081c01e8ff312d23854398867f1c35007600b84610002003c00a8dd71a4a376c6ee8615086a007412c803f007a001201fc4190002375c26780151a4a003c6ed841700ba0bdc8d483d500524ecc29f88b7113247ec8d58dd2807b133c21a8615082e01741c280390b764a6c1f787f110fa01b4316839e803b00741e1921305ed00762308475000a0054692917b110e1fc400e84791abd00760078ddb002a349420b803b1609005e33c801708c2003c00e831105ee04d4103803d051a11d433b800502861634863403d801e0c4417b8207000207cc2048a6911821fc414c858d00d5007600b803b003a00a4230803d000a11d49c08085001e376c6ef8dd51abe105c1b3403d802e00ec00e802908c20004208803905ca0f0c909803d1bae375491f93b2807b005c00e80a48077003c01d8dc9040e36ea01dc00f03f607b46ed401d80b610fc00b8461046e4e6c2b580790cee001409980432752032400e80ed220204a402a817706e2097c01e401d8cee10fc9cd8005002e04cc0218461003a106c01f825f007600f41e18055008b0d04744918521ed010e91e8032807f007420d800f002e10fc9cd8133000a19dc11b805b08c200549d480fd06e20dbc1a5828505da00fc01e8055068243dc744403d8822003c172806d218e4c4c3f78537007a1794702403d8b1a185c7108b251c19007600b843f2736001400781330cee08dc033805b08c20054039801d245a00cc9d4803d007603f41b8834b05ca00fe0f38275121500f623081050077097c1724033801e32b46548c9d191a3314648402d801e00960428dda802f1184000800f002a34cc6978d25002e34b420986791a6e00b42044017802e0092016c731117e14dc2d640178002005469780171a5a133c0078d33081e0e14692823d005a40b4695842f0cfe34dc398848c805b005400b8d2d001e34cc2308d310b1a16a400a8d25000234bc0078d3314d207bc6914017802a003c699840f1a4a118433b84791a620bd42c692a5073d00461e892ca800300540008d25047a00b47d682351a56001469180171a6a004402b8d2d003f4e4c6984017805a08d4002840f002a000411e8fad1a5634946398c75087a19dc03c8d310b1a0f147f78cc524c24d7447882f5044a34844408991154e0e6409e801f08c2033a008c015000208f4008805f1f5a34ac1c38235000a154c692802d1a6a185421880571a6219fc69b81f5002e3472000c02d098600cc1ed80008067000433f80010022017c33b802d0076014c6ee861522ea0964398835b12d211840198a91026500ee0088bf900bd000601d80052702000201dc02d00763eb40298dd91ba616341e282a88077004402f8023810a0bda000c01100be0214000802d082e004402f8dd905ee357c7d68b051ba61fac3f68881203a462c00283d522ea19e46ea8ddf031e092a000c02d00a637646ee82f71f5a374c0008022805b004402f800f1bb600540b0402787aa484a012c4750009008e11a8004803b0b9c176401780c214c2009c67f1b99003e00780290026008c00a80851a45004e00b8013001e00a400a803d1a41005e00a80230cf619d4016803b004a34c41148619003a0964031801518a2005c00283870862170c29283c5004e103485088fb1a4e13441d08d1d1c8e03c468d403b801e00a433a803b004500b600780290cea008c00a8a31005a3144002402d8046007400780290cea096400a802d06d6021433e8d36805b003c014802d004500ee00a8a30805b0054530401d801e00a400a80230cfa00741b1815a803b008c33e801d004a00b40078029002a08f42208d370cea34d463a80a1083a020c2af8d2f064615043b68c4105162ffa016c015004a19f4011867503d6349c0858d1b002a34dc69a8c750142003c014808301f234bc0688138804b008c00780a4803b003c0148013002a0214690400b8c3208a42e1800a801f19d400e800f0cfa04d2007c01d060e003c0028051082200e40128283002207cc1c2818704b60964011832109a603b415a4027878a0cea00ec41d004a004433a920300e619ec01183c3003a379c70c8e01005a04fc6e2401d888219d433e8067083a0044191856b00e619ec0119203078606e4013800f000a009401f825901da00ec6f789231b1600746e6403b804a110433a867d00ce107400883230ad601cc33d802324060f0c0dc8027001e001401f825901da03fc20880390086080c03687ef0fce240c444803b1b9600746c4403b886a1db41178dc11aee371c6ae84d306620ebc289803a8087378c6f68d7b09a60c746de403f804600fc29e82bd1bd2378c01d8dec807f00e41c28def1c4e096c6e64027804a005469a8d271a5634c42e1813f1a4500960088025004e03f46b44027804a004400781f3020a) (ReplayFast.packedGroup 6 0x4b4c6c4400b804a484c9c991770786002c01580338c2a4c6a015c025272645dc90983c30abe106c005801f004e00142088385005600d401d8009155e163470f829f1b0a4bbc9fc400b803e003c6ed8dc91c4638740058e04804b003c01580330052014c004841b0abe4fe4393844109b6184c00f8035007625a401240338cee00ac2af805b003e00d420d803b0882019c000800f002a19e48d4823700e6001404a8045082200cc06593a9020a046c14d821f121e4cec5be402b803e00d4000800f1c2e375c6e28417005619dc70a836d1b624ebc002858d158500ae000800f1c2e007c01a841b0076386402b808b01da006c8d4939307860414015800480af00040208dd680a7007c01d800f0272048404280cb082e376a022c0ed003e003c6bb8d871b16185c12e81051af50106042801f8002005469780451a6e01040298d2d020a00a400f8d1b01f2347481488150a6e003c6998d251a4619fc6988fef004e0012029c015008a34dc00f8d1b001e34cc69186171a4a07bc33f80b51a62175c0024045802a003c6998d230c2e34940f780011a5e0114696804f88261cc40918b24808b011400d83c30836005400f8d1b001e34cc69186171a4a07bc8d49393000a4a0c69840458082005400f8d1b001e34cc69186171a4a07bc0008d2f005203e468e80d1205234d440a85370cee34c401390230009010600a801f001e34cc6928d2303de0004697821f1a4e010469b873306be011402780ed00520df42a08bf50a0a2fba027c0151a4e346c69280011a5e003c6998d1d09a6022416f80dd140e0952022c0151a4e003c6998d370e6634940f780011a5e34b43b48413099e14f451283dd053901060208015008a3474007801f1a3634cc69186171a4a07bc22080090836159426d93f90e2a19fc17d8d31000a0bd49418cc5078619e4695857b26bd010600a80451a3a349c007801f1a6600046978d2d0826133c39c8119002a003c6998d251a4607bc03180011a5e04a44928d2b070e10bc8628040808b0054693801f1a36349469180011a5e134c04482df01ba205441c8459008319e469a401f802a003c6998d230c2e34940f78063000234bc9c08005081e0114696804100aa34ac8fd88ed20462c9400f4045802a003c6999381000a103c1c28d231a4a000469780f31a3a011469a8435045211ac1634045802a03cc68e841b001e34cc9c08005081e348c30b8d25000234bc33b8d311fde23b480192d31a5601cc08580292466349a020c015001e34cc9c08005081e0e1469186171a4a018c0008d2f008234c47f788ed253647ec69a8d2b079e0112020c001002a34bc9c080051a4a19dc02084ba809b10641eb80490749010e8fd8e14802f003c00b403f84be017420c804f0012000430a803f15d2379c21a804316024e5c2c08de3070e4e8a021c25f083200246b088f50b02454a01fc25f009e4e0401f80038e72185420a8f350c6e000c476403f80020ca2018c40d070a00043f787e70a6e4a6c6eb93771bcd00b620783950002005412c8e191bda34d46ee8205057a1ce40998e2700da1fbc29b867f1c3e1634319401d81da007400d83c307b600ae4f9861508220e140008e151b0a00fc96287e7041d00761c28001001e00546998d2f1a4a34d46938d1d081e0ef421a806109a6422c00e858d0e66007e25d8d30803b0e1400780151a6634d420783bd2581005e0188dda8013007c00e8461009a0014016820705ca007c00e802d009a0014099802b002e00041e2800903e60c1c0a1842f014e23ec33f8155045e061a004c3c3003e002401e801c805b007c02680050822003c099800908361184188804307360f0c901802d0051010e007800908f235b400f804d000a104444387f10076010a026c4750011010e582801e807b006c052402b803e0074052800f0056381400b8e070c2a00047008435003e105c149805d00121184076801b1afe0f0c269803d000a0e142a6403d800200ac700800901da35fc269800f1c0a005c7038615003e0074103841708c2120c6b28105006a2c141868de312d21fac17c84dc8057007c004801d08c2003c015808b007a0f0c1e48005020a0e34172403f9bda4c5c6f4403da32e0022015c01f010a007200fc009002a056400a800908f211d400282f5047a005c69a800f1a660074295801e8013005401580171a6a118412c800f1a6600fc01480011a5e14fc2678413047a00f400284f3117e22dc481889907aa002469583870085002621a8ba3065616f411292bc8007104c0018009253500fe00a802b047a00f4060800480570074052803d000a1064007802b23520c42015c03f002e096420a805d007a001420c801d08c2000430a8207235211f41ea805b03e60a640cb84cf0fce1fb447a9299203a160414984f314fa0164015403f802e00f40028419003a003c1838031810a00c201ec01704b200742308001001e0054206803d1c46386469a8039040e431c036858d0fda387c80e82b1054d00f600a800f007a34cc01d803f002e0964000800f007a385c26783110882019c00a8d33007232b4655840d003a118417290c700da02143f387ed0116400c80e80e70ad603342798d870a7a389433f83751c3a179408d85911c0a449c6da805517463a24043804702fe43d201fc00f007a005c12c8d6d266600540078d330002))) (q (ReplayFast.packedGroup 6 0x5411e82f70c2e002c141800d032e06bc3f785370fce081c20b800103e60e148118143002248d415a80ed01490046000800703e610d433b8306801b001c0058283002a08f4007831105ee081c00081f301e60ad426982df002602bc06e8133001a4b6c107400b801e001c005808b002204141464011801e001c18882f7002204d430b8015047a081c000804f03e50046007800b01160dcc0038105051a03ac000800703e6133c00783110c2e005411e82f7040e105c008819700260014099838500da0e4c3f784350a6e0c1c811806a8027001c00081f3002a08f40078311001210649cb8b010526160400d4011802a001c11e82b5001e022c18882f7040e017420b800103e6487c04480cb0fce046c8fd8293002a001c11e800f06220bdc103921f0fd61ff42b781770a8e02dc22180048017001c00a80230479001e00f8011000e039c01480f1010a004400380e70052004c00f805d001200040078dd71bb636ec6e784cf0a7e185c28e84871ba64e5c0994007803e004c20a803b00ba00040079239001632b491e8ca51922323430b8c9d070e10bc8fd839310fe23b4003883b164a235465a86791961002e00f8011001e005c6dd800b1b7a0214028400b802e36ec00f80a5002e007c009800f1b920bbc0128dcb002a087c64580011b8a0044005803b046e4ea403c9049053600646e6876900ca32bc0108da50b02490a00cc00f1b92009404e4017803e004c20a803b0002003c00b80191bb6385c6c38deb05be109c151808e803300449c08017003e004c012801d0c2e000491c8415002200ec004800f002a0014099838500da0e4c3f787e70a6e20e480180270e720f8c31c81d9027231fc2c68d75011600646c240278002379c6e7842f1fde378c8168de8804b007c0098415001600ec02e803f000a04cc018806c803b00440058009005a001420c804907aa0e9200bc01101fa007c000802901ae00a400f8011001e02146ed80170fce16fc9c08132802f003c6ed8617002600a409c801f082a00ec02e9003204a47ec4d28dd3001a492483440138016005400780090022327c65082590026383c6ea8005002e1fbc29b85ef003e105c6e18aed1b5e503c00cc17d008e03f411b93a9043e03140e782770031005e007801f002604cc0058dc30b7e383a009c00f0016383c6e18617003e105c0008e0b002200ec004801508322c049cb85811bfe18d41c3842f11da48d46c080e7281d004600580150022001420c80132352503a009c01f0026105c00880050002005c0128d5f1ad235746b784cf003a0cfc6ad40258026005c019801f0022001401d800907aa4d5434740178026007c01d8001002e009490f87ef0fda14dc80e837b09123712012c01f0026105c00880050002357c6b48d5d099e00746ad8677006e0db46b54017802e19e46b8401d800235a420c800900963e2c8b485811aca006e1c3842f05a5005e04986790026007c01d921f0fde105c00880050012377c1ea868f0b02496a009c011000a106400b801e8023002c00f803b0002003c1c284110022385c7078dc91ada133c90f830f0fce14f47f4808e8023006c00580110cee0962008c01b0022007c01d8001243e1fb480e801d1b8a0dec009401d803e004401d921f0fda407491b83c30fce118c00d8411070a017430b867f003a47b41bd91fb1c12249c713401d8002375c1fc8e1a8037004400f8411001600ec000801d003600a458287ef0fda14dc80e80251c1a493c70a40258016007c01d8026803b002c00f803b1b864e346e3401b8022007c01c8411001600ec30b806d0fde1f9c3f585372006220400e801b00aa2494880811b004a009e2c68fef04fa3752012ce0d221e361200ec01f0822002c02e80012316010c706401b9ba63fbc7014011803e00e401d8d5d0c2e00446b5902311ee1fc42df40118cee00046b4800b1ace133c6ae801f007210441c28d6f086a0e4a005c01f004e04cc002801b001600746ae86171abe0044012858d05f90076085844100ce106c07980c3002a003c10f8011003e00ec33c80ff00520df4042819f027236ec8ae8dce8037002c00f800f1bb6006c6b64011801e002c0088d6d1bb6007c00dc08500550046005801f003600746e58d6f272a04cc2df801d001635bc019801b003e03cc6c480011c32105c3f392d30022381a00ec01b0066002c0048001005e007402691fd1abe35a46ad867f024a35c200ec005070a007c0998033003600bc20b800b000200746eb8d5f086a03cc6bc84d30725007600f80a5000a007c099803b020a0072017c01f082e002c01d80011b8a35749ca800502660e140798d77258a1f9c2034025803e00ec55783c30079006e019801f0076009400d8dc70082002c6ae80011b8a007c20b841b00760024580939701e616046e0802f1aed006e0128033003e105c005841b00760024000801b008a27cc00280531bae357c580939701e616046e98d79005f0fcc0174053803e0294012801b008a0c2c00f803b13e60014005939901fe3592022c01f0016003c6b585db005703fc045401b803e0f0c00d80290bb60f0c005801f007600ac6af895900833fcc002402b8786006c0208028804b007c6ee8dcb1c3e00940028133198a45dc7034025801635bc0008e190066007c20b841b0076002458093970b02381c31a88ed01e6) (q (ReplayFast.packedGroup 2 0x3c0038005051a002c1418311002a08f417b8207000207cc00180aa800b001c0058283001e0c4430b8015047a105c17b813104ca00240068197006a06bc3f7853704ba04d42b28011000a004c0a1836d09b2098a009c015000e08f4007831105ee081c20b800907ae19dc34791ff060d0046003800f0622) (ReplayFast.packedGroup 1 0xe061c00a8007047a003c18882f7040e00040f9861700160a0c002828d000604d42cc83028007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40747 : (runProg 6 (evenMask 217) (s40747,get4 s40747 0) p40747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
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
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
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
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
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
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4705 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h8 h68 h78 h85 h88 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z4324,Z1108,Z1108⟩,⟨(R u101 Z1898 101),Z5506,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2680 120),(R (R Z6851 u4 4) u68 68),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u8 Z356 8),Z3635,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1357,Z4462,Z1357,Z1357⟩,⟨Z2160,(R (R Z5969 u4 4) u68 68),Z2160,Z2160⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7052,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u78 Z711 78),Z3823,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1515,Z4598,Z1515,Z1515⟩,⟨Z2367,(R Z6438 u85 85),Z2367,Z2367⟩,⟨(R u108 Z3095 108),(R Z7338 u88 88),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z883,Z4190,Z883,Z883⟩,⟨(R Z1658 u88 88),Z5221,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2541,(R (R Z6773 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3247,(R (R Z7567 u85 85) u88 88),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1146 u85 85),Z4360,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1936 101),Z5606,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2738 101),(R (R Z6880 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3707,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),Z4496,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2254 108),(R (R Z6008 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2938 121),Z7118,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z728,Z3868,Z728,Z728⟩,⟨(R u78 Z1540 78),Z4638,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2412,(R (R Z6717 u4 4) u68 68),Z2412,Z2412⟩,⟨(R u121 Z3149 121),(R Z7422 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z933,Z4222,Z933,Z933⟩,⟨Z1752,Z5338,Z1752,Z1752⟩,⟨Z2579,(R (R Z6791 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3277,(R Z7601 u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),Z4390,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5737,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2783 120),Z6948,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3749,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1401 27),Z4532,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2270 108),Z6058,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2954 57),Z7198,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z771,Z4054,Z771,Z771⟩,⟨(R u27 Z1570 27),Z4671,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2445,(R (R (R Z6735 u4 4) u68 68) u85 85),Z2445,Z2445⟩,⟨Z3187,Z7450,Z3187,Z3187⟩⟩,⟨⟨(R Z1010 u4 4),Z4256,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1817,Z5381,Z1817,Z1817⟩,⟨Z2598,(R (R (R Z6809 u4 4) u68 68) u85 85),Z2598,Z2598⟩,⟨Z3303,(R Z7674 u88 88),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4426,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,Z5829,Z2117,Z2117⟩,⟨(R u120 Z2837 120),Z6982,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u78 Z647 78),Z3786,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1469,Z4566,Z1469,Z1469⟩,⟨(R u101 Z2317 101),Z6328,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7244,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4086,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1622,Z4708,Z1622,Z1622⟩,⟨(R u108 Z2473 108),(R (R Z6753 u4 4) u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3206,(R Z7507 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z1065,Z4288,Z1065,Z1065⟩,⟨(R u37 Z1876 37),Z5431,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2649,(R (R Z6829 u4 4) u68 68),Z2649,Z2649⟩,⟨Z3337,Z7765,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3437,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1112,Z4332,Z1112,Z1112⟩,⟨(R u101 Z1903 101),Z5535,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2688,(R (R Z6855 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z411 1),Z3642,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1369 27),Z4470,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2193 u44 44),(R (R Z5974 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2918 57),(R Z7069 u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z715 78),Z3833,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1526 u14 14),Z4610,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2376,(R Z6478 u88 88),Z2376,Z2376⟩,⟨Z3105,(R Z7399 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z901,Z4198,Z901,Z901⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5313,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2548,(R (R Z6777 u4 4) u68 68),Z2548,Z2548⟩,⟨Z3259,(R (R Z7574 u85 85) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1152,Z4366,Z1152,Z1152⟩,⟨(R u101 Z1940 101),Z5660,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2760,Z6895,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z544 91),Z3715,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z4508,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),(R (R Z6016 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2942 121),Z7135,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z752,Z3876,Z752,Z752⟩,⟨Z1544,Z4646,Z1544,Z1544⟩,⟨Z2421,(R (R Z6721 u4 4) u68 68),Z2421,Z2421⟩,⟨Z3160,(R Z7429 u88 88),Z3160,Z3160⟩⟩,⟨⟨(R u27 Z941 27),Z4228,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1763,Z5362,Z1763,Z1763⟩,⟨Z2584,(R (R Z6795 u4 4) u68 68),Z2584,Z2584⟩,⟨(R Z3288 u56 56),(R Z7629 u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1204 8),Z4398,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1998 101),Z5750,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2794 120),Z6956,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3755,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1421 91),Z4544,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2274 108),(R Z6118 u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2974 121),Z7209,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,Z4062,Z775,Z775⟩,⟨(R u91 Z1584 91),Z4682,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R Z6739 u4 4) u68 68),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3194,Z7476,Z3194,Z3194⟩⟩,⟨⟨(R Z1014 u4 4),Z4264,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u104 Z1845 104),Z5401,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2619,(R (R (R Z6815 u4 4) u68 68) u85 85),Z2619,Z2619⟩,⟨(R u120 Z3307 120),(R Z7682 u88 88),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3602,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1307,Z4434,Z1307,Z1307⟩,⟨(R Z2140 u44 44),Z5851,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2847,Z6997,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z699 78),Z3794,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1496,Z4578,Z1496,Z1496⟩,⟨Z2329,(R Z6350 u85 85),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7254,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z809,Z4094,Z809,Z809⟩,⟨Z1629,Z4728,Z1629,Z1629⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z6759 u4 4) u68 68),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3210,Z7512,Z3210,Z3210⟩⟩,⟨⟨Z1096,Z4296,Z1096,Z1096⟩,⟨(R u37 Z1882 37),Z5447,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2656,(R (R Z6835 u4 4) u68 68),Z2656,Z2656⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1138,Z4340,Z1138,Z1138⟩,⟨(R u37 Z1912 37),Z5550,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2697,(R (R Z6872 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨(R Z481 u14 14),Z3651,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1376 27),Z4478,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2201 108),(R (R (R Z5984 u4 4) u68 68) u88 88),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2927 57),(R Z7083 u88 88),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z719 78),Z3858,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u78 Z1532 78),Z4618,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2388,Z6526,Z2388,Z2388⟩,⟨(R u57 Z3118 57),Z7406,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z909,Z4206,Z909,Z909⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5320,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2557,(R (R (R Z6781 u4 4) u68 68) u88 88),Z2557,Z2557⟩,⟨Z3264,(R Z7579 u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1173,Z4374,Z1173,Z1173⟩,⟨(R u37 Z1970 37),Z5710,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2774 u56 56),Z6936,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3721,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z4516,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2262 108),(R (R Z6024 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2946,Z7172,Z2946,Z2946⟩⟩,⟨⟨Z758,Z3882,Z758,Z758⟩,⟨Z1553,Z4654,Z1553,Z1553⟩,⟨Z2430,(R (R Z6727 u4 4) u68 68),Z2430,Z2430⟩,⟨Z3172,Z7434,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z971 91),Z4236,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1787,Z5368,Z1787,Z1787⟩,⟨Z2588,(R (R Z6801 u4 4) u68 68),Z2588,Z2588⟩,⟨Z3293,(R Z7646 u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1212,Z4410,Z1212,Z1212⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5774,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨Z2824,(R Z6966 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u108 Z610 108),Z3760,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1425 91),Z4552,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2285 37),Z6190,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),(R Z7228 u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z783,Z4070,Z783,Z783⟩,⟨(R u91 Z1591 91),Z4690,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2465,(R (R Z6745 u4 4) u68 68),Z2465,Z2465⟩,⟨Z3198,Z7485,Z3198,Z3198⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4272,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u104 Z1850 104),Z5406,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2632,(R (R (R Z6819 u4 4) u68 68) u88 88),Z2632,Z2632⟩,⟨Z3317,Z7694,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z300,Z3614,Z300,Z300⟩,⟨Z1330,Z4442,Z1330,Z1330⟩,⟨(R u108 Z2145 108),Z5868,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u120 Z2886 120),Z7024,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u78 Z703 78),Z3813,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1501,Z4585,Z1501,Z1501⟩,⟨Z2350,Z6382,Z2350,Z2350⟩,⟨(R Z3073 u44 44),Z7283,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u78 Z816 78),Z4102,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1644,Z4991,Z1644,Z1644⟩,⟨Z2488,(R (R Z6763 u4 4) u68 68),Z2488,Z2488⟩,⟨Z3221,Z7519,Z3221,Z3221⟩⟩,⟨⟨Z1100,Z4308,Z1100,Z1100⟩,⟨(R u101 Z1889 101),Z5458,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2663,(R (R Z6839 u4 4) u68 68),Z2663,Z2663⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4348,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5576,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u37 Z2716 37),(R (R Z6876 u4 4) u68 68),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z501,Z3665,Z501,Z501⟩,⟨(R u91 Z1380 91),Z4486,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),(R (R Z5993 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2932 121),(R Z7103 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z723 78),Z3862,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u78 Z1536 78),Z4626,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2403,(R (R Z6713 u4 4) u68 68),Z2403,Z2403⟩,⟨(R u121 Z3138 121),(R Z7412 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z927,Z4214,Z927,Z927⟩,⟨Z1733,Z5330,Z1733,Z1733⟩,⟨Z2570,(R (R Z6787 u4 4) u68 68),Z2570,Z2570⟩,⟨Z3270,(R Z7586 u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4382,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z5732,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2778,Z6944,Z2778,Z2778⟩⟩,⟨⟨(R Z586 u4 4),Z3743,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1397 27),Z4524,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2266 108),Z6044,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2950 57),(R Z7189 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,Z3888,Z765,Z765⟩,⟨(R u27 Z1560 27),Z4666,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,(R (R Z6731 u4 4) u68 68),Z2434,Z2434⟩,⟨Z3178,Z7442,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z982 91),Z4248,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,Z5376,Z1812,Z1812⟩,⟨Z2592,(R (R Z6805 u4 4) u68 68),Z2592,Z2592⟩,⟨(R u120 Z3298 120),(R Z7654 u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1223 u56 56),Z4418,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u57 Z2067 57),Z5781,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2831 u56 56),(R Z6977 u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z640 u14 14),Z3776,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1429 91),Z4560,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2310 101),(R Z6304 u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),(R Z7234 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z787,Z4078,Z787,Z787⟩,⟨(R u91 Z1598 91),Z4702,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u104 Z2469 104),(R (R Z6749 u4 4) u68 68),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3202,(R Z7499 u85 85),Z3202,Z3202⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4280,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u108 Z1858 108),Z5417,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2644,(R (R (R Z6825 u4 4) u68 68) u88 88),Z2644,Z2644⟩,⟨Z3327,Z7728,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3619,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1350,Z4450,Z1350,Z1350⟩,⟨(R u108 Z2156 108),(R (R Z5960 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7039,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u78 Z707 78),Z3818,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1507,Z4590,Z1507,Z1507⟩,⟨(R Z2355 u14 14),(R (R Z6402 u85 85) u88 88),(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R Z3077 u44 44),Z7306,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z830,Z4114,Z830,Z830⟩,⟨(R Z1654 u88 88),Z5020,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2519 121),(R (R (R Z6767 u4 4) u68 68) u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3236,Z7553,Z3236,Z3236⟩⟩,⟨⟨Z1104,Z4316,Z1104,Z1104⟩,⟨(R u101 Z1894 101),Z5472,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2673 u56 56),(R (R Z6845 u4 4) u68 68),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1109,Z4326,Z1109,Z1109⟩,⟨(R u101 Z1899 101),Z5507,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2684 120),(R (R Z6852 u4 4) u68 68),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u8 Z361 8),Z3637,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1358,Z4464,Z1358,Z1358⟩,⟨Z2161,(R (R Z5970 u4 4) u68 68),Z2161,Z2161⟩,⟨(R u57 Z2915 57),(R Z7056 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u78 Z712 78),Z3824,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1518,Z4600,Z1518,Z1518⟩,⟨(R u78 Z2368 78),(R Z6442 u85 85),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u108 Z3097 108),(R Z7339 u88 88),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z894,Z4192,Z894,Z894⟩,⟨Z1659,Z5224,Z1659,Z1659⟩,⟨Z2544,(R (R Z6774 u4 4) u68 68),Z2544,Z2544⟩,⟨Z3251,(R (R Z7568 u85 85) u88 88),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u88 88),Z4362,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1937 101),Z5616,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2740 101),(R (R Z6881 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3708,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),Z4502,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2255 108),(R (R Z6010 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2939 121),Z7126,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z733,Z3873,Z733,Z733⟩,⟨Z1541,Z4640,Z1541,Z1541⟩,⟨Z2414,(R (R (R Z6718 u4 4) u68 68) u85 85),Z2414,Z2414⟩,⟨(R u121 Z3150 121),(R Z7423 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z934,Z4224,Z934,Z934⟩,⟨Z1759,Z5339,Z1759,Z1759⟩,⟨Z2581,(R (R Z6792 u4 4) u68 68),Z2581,Z2581⟩,⟨Z3280,(R Z7621 u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1200 u85 85),Z4392,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1995 101),Z5741,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2790 120),Z6949,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3750,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1402 27),Z4534,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2271 108),Z6078,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2955 57),(R Z7203 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z772,Z4056,Z772,Z772⟩,⟨(R u27 Z1571 27),Z4672,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2451,(R (R (R Z6736 u4 4) u68 68) u88 88),Z2451,Z2451⟩,⟨Z3188,Z7451,Z3188,Z3188⟩⟩,⟨⟨Z1011,Z4258,Z1011,Z1011⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨Z2600,(R (R (R Z6812 u4 4) u68 68) u85 85),Z2600,Z2600⟩,⟨(R u120 Z3304 120),(R Z7676 u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3593,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4428,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2135,Z5842,Z2135,Z2135⟩,⟨(R u120 Z2839 120),Z6988,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u78 Z648 78),Z3789,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨Z1470,Z4568,Z1470,Z1470⟩,⟨(R u101 Z2320 101),Z6330,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7248,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 Z804 78),Z4088,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1626,Z4722,Z1626,Z1626⟩,⟨(R u108 Z2474 108),(R (R Z6754 u4 4) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3207,(R Z7508 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1066,Z4290,Z1066,Z1066⟩,⟨(R u37 Z1879 37),Z5432,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2650,(R (R Z6830 u4 4) u68 68),Z2650,Z2650⟩,⟨Z3339,Z7844,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3439,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1113,Z4334,Z1113,Z1113⟩,⟨(R u101 Z1904 101),Z5536,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2690 120),(R (R Z6869 u4 4) u68 68),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1371 27),Z4472,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2194 u44 44),(R (R (R Z5978 u4 4) u68 68) u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2924 57),(R Z7070 u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u78 Z716 78),Z3835,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1527,Z4612,Z1527,Z1527⟩,⟨Z2382,(R Z6482 u88 88),Z2382,Z2382⟩,⟨(R u57 Z3106 57),Z7400,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z904,Z4200,Z904,Z904⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5314,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2551,(R (R Z6778 u4 4) u68 68),Z2551,Z2551⟩,⟨Z3260,(R (R Z7575 u85 85) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,Z4368,Z1158,Z1158⟩,⟨(R u101 Z1941 101),Z5661,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2762,Z6932,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z548 91),Z3716,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z4510,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),(R (R Z6018 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2943 121),Z7136,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z754,Z3879,Z754,Z754⟩,⟨(R u78 Z1545 78),Z4648,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2424,(R (R Z6722 u4 4) u68 68),Z2424,Z2424⟩,⟨Z3161,(R Z7430 u88 88),Z3161,Z3161⟩⟩,⟨⟨(R u27 Z945 27),Z4230,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,Z5363,Z1765,Z1765⟩,⟨Z2585,(R (R Z6796 u4 4) u68 68),Z2585,Z2585⟩,⟨(R Z3290 u56 56),(R Z7633 u88 88),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1206,Z4400,Z1206,Z1206⟩,⟨(R u101 Z1999 101),Z5760,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2797,(R (R Z6959 u85 85) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z603,Z3756,Z603,Z603⟩,⟨(R u91 Z1422 91),Z4546,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2275 108),(R Z6122 u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2975 121),Z7210,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,Z4064,Z776,Z776⟩,⟨(R u91 Z1585 91),Z4684,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2461 u40 40) u44 44),(R (R Z6742 u4 4) u68 68),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3195,Z7480,Z3195,Z3195⟩⟩,⟨⟨(R Z1015 u4 4),Z4266,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u108 Z1846 108),Z5402,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2626,(R (R (R Z6816 u4 4) u68 68) u85 85),Z2626,Z2626⟩,⟨(R u120 Z3308 120),(R Z7683 u88 88),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z247,Z3603,Z247,Z247⟩,⟨Z1319,Z4436,Z1319,Z1319⟩,⟨(R Z2141 u44 44),Z5852,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2850,Z6998,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z700 78),Z3799,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1498 u85 85),Z4580,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2335,(R Z6354 u88 88),Z2335,Z2335⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7259,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z810,Z4096,Z810,Z810⟩,⟨Z1631,Z4730,Z1631,Z1631⟩,⟨(R u108 (R u104 Z2479 104) 108),(R (R Z6760 u4 4) u68 68),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,⟨Z3211,Z7516,Z3211,Z3211⟩⟩,⟨⟨Z1097,Z4302,Z1097,Z1097⟩,⟨(R u37 Z1883 37),Z5452,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2657,(R (R Z6836 u4 4) u68 68),Z2657,Z2657⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,Z4342,Z1139,Z1139⟩,⟨(R u37 Z1913 37),Z5567,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2700,(R (R Z6873 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R Z484 u14 14),Z3653,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1377 27),Z4480,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),(R (R Z5986 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2929 57),Z7093,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z720 78),Z3859,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1533,Z4620,Z1533,Z1533⟩,⟨Z2389,Z6682,Z2389,Z2389⟩,⟨(R u121 Z3132 121),Z7407,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z920,Z4208,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5326,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2560,(R (R Z6782 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3265,(R Z7582 u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z1174,Z4376,Z1174,Z1174⟩,⟨(R u37 Z1971 37),Z5712,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2775 u56 56),Z6937,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3722,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,Z4518,Z1394,Z1394⟩,⟨(R u108 Z2263 108),(R (R Z6026 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2947 57),Z7173,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z759,Z3883,Z759,Z759⟩,⟨(R u27 Z1554 27),Z4656,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,(R (R Z6728 u4 4) u68 68),Z2431,Z2431⟩,⟨Z3173,Z7435,Z3173,Z3173⟩⟩,⟨⟨(R u91 Z973 91),Z4242,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1788,Z5370,Z1788,Z1788⟩,⟨Z2589,(R (R Z6802 u4 4) u68 68),Z2589,Z2589⟩,⟨Z3294,(R Z7647 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1213 8),Z4412,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5776,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R Z2827 u56 56),(R Z6968 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z612 u68 68),Z3762,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1426 91),Z4554,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),Z6250,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),(R Z7229 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z784,Z4072,Z784,Z784⟩,⟨(R u91 Z1592 91),Z4692,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6746 u4 4) u68 68),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3199,(R (R Z7489 u85 85) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z1037 u88 88),Z4274,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u108 Z1852 108),Z5409,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2639,(R (R (R Z6820 u4 4) u68 68) u88 88),Z2639,Z2639⟩,⟨Z3321,Z7695,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3615,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1331,Z4444,Z1331,Z1331⟩,⟨Z2148,(R (R Z5954 u4 4) u68 68),Z2148,Z2148⟩,⟨(R u120 Z2887 120),Z7028,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u78 Z704 78),Z3814,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1502,Z4586,Z1502,Z1502⟩,⟨(R Z2351 u14 14),Z6390,(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨Z3074,Z7287,Z3074,Z3074⟩⟩,⟨⟨(R u78 Z819 78),Z4104,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1648,Z5009,Z1648,Z1648⟩,⟨(R u57 Z2490 57),(R (R Z6764 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3232,Z7525,Z3232,Z3232⟩⟩,⟨⟨Z1101,Z4310,Z1101,Z1101⟩,⟨(R u101 Z1890 101),Z5461,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2667,(R (R Z6842 u4 4) u68 68),Z2667,Z2667⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4350,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5580,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u101 Z2729 101),(R (R Z6877 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u78 Z504 78),Z3666,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u91 Z1381 91),Z4488,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2251 108),(R (R Z5994 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2933 121),(R Z7108 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,Z3863,Z724,Z724⟩,⟨Z1537,Z4628,Z1537,Z1537⟩,⟨Z2404,(R (R Z6714 u4 4) u68 68),Z2404,Z2404⟩,⟨(R u121 Z3142 121),(R Z7417 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z930,Z4216,Z930,Z930⟩,⟨Z1734,Z5333,Z1734,Z1734⟩,⟨Z2573,(R (R Z6788 u4 4) u68 68),Z2573,Z2573⟩,⟨Z3271,(R Z7588 u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4384,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5733,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2779 u56 56),Z6945,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3745,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1398 27),Z4526,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2267 108),(R Z6050 u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2951 57),(R Z7190 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z766,Z3890,Z766,Z766⟩,⟨(R u27 Z1564 27),Z4667,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,(R (R Z6732 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3181,Z7444,Z3181,Z3181⟩⟩,⟨⟨Z985,Z4250,Z985,Z985⟩,⟨Z1813,Z5377,Z1813,Z1813⟩,⟨Z2593,(R (R (R (R Z6806 u4 4) u68 68) u85 85) u88 88),Z2593,Z2593⟩,⟨(R u120 Z3299 120),(R Z7656 u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3578,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1254,Z4420,Z1254,Z1254⟩,⟨(R u121 Z2093 121),Z5782,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2833 120),(R Z6978 u88 88),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z642 u14 14),Z3780,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1430 91),Z4562,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2311 101),Z6306,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,(R Z7236 u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u8 Z794 8),Z4080,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1606,Z4704,Z1606,Z1606⟩,⟨(R u104 Z2470 104),(R (R Z6750 u4 4) u68 68),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3203,(R Z7501 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z1044,Z4282,Z1044,Z1044⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5418,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2645,(R (R (R Z6826 u4 4) u68 68) u88 88),Z2645,Z2645⟩,⟨Z3331,Z7737,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3620,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1354,Z4452,Z1354,Z1354⟩,⟨(R u108 Z2157 108),(R (R Z5962 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7042,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u78 Z708 78),Z3820,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1509,Z4592,Z1509,Z1509⟩,⟨(R u78 Z2359 78),(R Z6406 u85 85),(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u108 Z3090 108),Z7310,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u1 Z836 1),Z4116,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1655,Z5197,Z1655,Z1655⟩,⟨(R u121 Z2525 121),(R (R Z6768 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3237,Z7554,Z3237,Z3237⟩⟩,⟨⟨Z1105,Z4318,Z1105,Z1105⟩,⟨(R u101 Z1895 101),Z5481,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2674 120),(R (R Z6846 u4 4) u68 68),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,Z4328,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z5508,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2685 120),(R (R Z6853 u4 4) u68 68),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u8 Z367 8),Z3639,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u27 Z1364 27),Z4466,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2168,(R (R Z5971 u4 4) u68 68),Z2168,Z2168⟩,⟨(R u57 Z2916 57),Z7066,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z713 78),Z3825,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R Z1521 u14 14),Z4602,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u78 Z2371 78),(R Z6450 u88 88),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u108 Z3098 108),Z7394,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z896,Z4194,Z896,Z896⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5272,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2545,(R (R Z6775 u4 4) u68 68),Z2545,Z2545⟩,⟨Z3257,(R (R Z7572 u85 85) u88 88),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z4363,Z1148,Z1148⟩,⟨(R u101 Z1938 101),Z5653,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2748 u85 85),(R (R Z6882 u4 4) u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z531 27),Z3712,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z4504,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2256 108),(R (R Z6012 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2940 121),Z7128,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,⟨(R u78 Z1542 78),Z4642,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2415,(R (R (R Z6719 u4 4) u68 68) u88 88),Z2415,Z2415⟩,⟨Z3155,(R Z7424 u88 88),Z3155,Z3155⟩⟩,⟨⟨Z935,Z4226,Z935,Z935⟩,⟨Z1760,Z5341,Z1760,Z1760⟩,⟨Z2582,(R (R (R Z6793 u4 4) u68 68) u85 85),Z2582,Z2582⟩,⟨Z3283,(R Z7627 u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1202,Z4394,Z1202,Z1202⟩,⟨(R u101 Z1996 101),Z5742,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2792 120),Z6953,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z592,Z3752,Z592,Z592⟩,⟨(R u27 Z1403 27),Z4536,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2272 108),Z6086,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2956 57),Z7204,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z773,Z4058,Z773,Z773⟩,⟨(R u27 Z1572 27),Z4674,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z6737 u4 4) u68 68),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3192,Z7455,Z3192,Z3192⟩⟩,⟨⟨(R Z1012 u4 4),Z4260,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1821,Z5398,Z1821,Z1821⟩,⟨Z2616,(R (R (R Z6813 u4 4) u68 68) u85 85),Z2616,Z2616⟩,⟨(R u120 Z3305 120),(R Z7678 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3598,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4430,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2138 u44 44),Z5846,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 Z2840 120),Z6992,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z670,Z3792,Z670,Z670⟩,⟨(R Z1494 u85 85),Z4570,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2322 101),Z6332,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7251,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z806 78),Z4090,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1627,Z4724,Z1627,Z1627⟩,⟨(R u104 Z2475 104),(R (R Z6755 u4 4) u68 68),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3208,(R Z7509 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z1067,Z4292,Z1067,Z1067⟩,⟨(R u37 Z1880 37),Z5441,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2651,(R (R Z6833 u4 4) u68 68),Z2651,Z2651⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z4336,Z1114,Z1114⟩,⟨(R u37 Z1910 37),Z5540,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2691 120),(R (R Z6870 u4 4) u68 68),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z459,Z3645,Z459,Z459⟩,⟨(R u27 Z1372 27),Z4474,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2195 u44 44),(R (R (R Z5980 u4 4) u68 68) u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2925 57),Z7077,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u78 Z717 78),Z3841,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1528,Z4614,Z1528,Z1528⟩,⟨Z2383,(R Z6486 u88 88),Z2383,Z2383⟩,⟨(R u57 Z3110 57),Z7401,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z906,Z4202,Z906,Z906⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5316,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2553,(R (R Z6779 u4 4) u68 68),Z2553,Z2553⟩,⟨Z3262,(R (R Z7576 u85 85) u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3514,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1164,Z4370,Z1164,Z1164⟩,⟨Z1958,Z5662,Z1958,Z1958⟩,⟨Z2771,(R Z6934 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z550 91),Z3718,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z4512,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2260 108),(R (R Z6020 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2944 121),Z7158,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z755,Z3880,Z755,Z755⟩,⟨(R u78 Z1546 78),Z4650,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2427,(R (R Z6725 u4 4) u68 68),Z2427,Z2427⟩,⟨Z3166,(R Z7431 u88 88),Z3166,Z3166⟩⟩,⟨⟨(R u27 Z954 27),Z4232,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,Z5366,Z1773,Z1773⟩,⟨Z2586,(R (R Z6797 u4 4) u68 68),Z2586,Z2586⟩,⟨Z3291,(R Z7640 u88 88),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z88,Z3568,Z88,Z88⟩,⟨(R u8 Z1207 8),Z4402,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2000 101),Z5767,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2804,(R Z6960 u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u108 Z604 108),Z3758,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1423 91),Z4548,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,Z6162,Z2276,Z2276⟩,⟨(R u121 Z2976 121),Z7211,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,⟨(R u91 Z1586 91),Z4686,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2462 108),(R (R Z6743 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3196,Z7482,Z3196,Z3196⟩⟩,⟨⟨Z1019,Z4268,Z1019,Z1019⟩,⟨Z1847,Z5403,Z1847,Z1847⟩,⟨Z2627,(R (R (R Z6817 u4 4) u68 68) u85 85),Z2627,Z2627⟩,⟨(R u120 Z3310 120),Z7688,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3604,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1324,Z4438,Z1324,Z1324⟩,⟨(R Z2143 u44 44),Z5854,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2852,Z6999,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z701 78),Z3810,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1499 u85 85),Z4582,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2341,Z6362,Z2341,Z2341⟩,⟨Z3052,Z7278,Z3052,Z3052⟩⟩,⟨⟨Z813,Z4098,Z813,Z813⟩,⟨Z1635,Z4732,Z1635,Z1635⟩,⟨(R u108 Z2480 108),(R (R Z6761 u4 4) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3219,Z7517,Z3219,Z3219⟩⟩,⟨⟨Z1098,Z4304,Z1098,Z1098⟩,⟨(R u37 Z1885 37),Z5454,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2661,(R (R Z6837 u4 4) u68 68),Z2661,Z2661⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z4344,Z1140,Z1140⟩,⟨(R u37 Z1914 37),Z5572,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u37 Z2703 37),(R (R Z6874 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u78 Z497 78),Z3661,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u91 Z1378 91),Z4482,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2205 108),(R (R Z5990 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2930 121),(R (R Z7095 u85 85) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z721 78),Z3860,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u78 Z1534 78),Z4622,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2392,Z6690,Z2392,Z2392⟩,⟨(R u121 Z3136 121),Z7408,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z922,Z4210,Z922,Z922⟩,⟨Z1712,Z5327,Z1712,Z1712⟩,⟨Z2563,(R (R Z6783 u4 4) u68 68),Z2563,Z2563⟩,⟨Z3267,(R Z7584 u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,Z4378,Z1193,Z1193⟩,⟨(R u37 Z1972 37),Z5715,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2776 u56 56),Z6940,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z560,Z3724,Z560,Z560⟩,⟨(R u27 Z1395 27),Z4520,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),(R (R Z6028 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2948 57),Z7174,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,Z3885,Z760,Z760⟩,⟨(R u27 Z1558 27),Z4662,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,(R (R Z6729 u4 4) u68 68),Z2432,Z2432⟩,⟨Z3174,Z7439,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z977 91),Z4244,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1791,Z5371,Z1791,Z1791⟩,⟨Z2590,(R (R Z6803 u4 4) u68 68),Z2590,Z2590⟩,⟨(R u120 Z3295 120),(R Z7648 u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1215 8),Z4414,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5778,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R Z2829 u56 56),(R Z6971 u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨(R u91 Z1427 91),Z4556,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2304 101),(R Z6300 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),(R Z7232 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4074,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1596 91),Z4698,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2467 108),(R (R Z6747 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3200,(R Z7491 u85 85),Z3200,Z3200⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4276,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5411,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2641,(R (R (R Z6823 u4 4) u68 68) u88 88),Z2641,Z2641⟩,⟨Z3325,Z7721,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z326,Z3616,Z326,Z326⟩,⟨Z1344,Z4446,Z1344,Z1344⟩,⟨(R u108 Z2154 108),(R (R Z5956 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7031,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u78 Z705 78),Z3816,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1504,Z4587,Z1504,Z1504⟩,⟨(R Z2353 u14 14),Z6394,(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R Z3075 u44 44),Z7289,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z822,Z4110,Z822,Z822⟩,⟨Z1651,Z5011,Z1651,Z1651⟩,⟨(R u57 Z2493 57),(R (R Z6765 u4 4) u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3233,Z7526,Z3233,Z3233⟩⟩,⟨⟨Z1102,Z4312,Z1102,Z1102⟩,⟨(R u101 Z1891 101),Z5462,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2670 u56 56),(R (R Z6843 u4 4) u68 68),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4352,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5587,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u101 Z2732 101),(R (R Z6878 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z509,Z3668,Z509,Z509⟩,⟨(R u91 Z1382 91),Z4492,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2252 108),(R (R Z5996 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2934 121),(R Z7113 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z725,Z3864,Z725,Z725⟩,⟨(R u78 Z1538 78),Z4630,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2406,(R (R Z6715 u4 4) u68 68),Z2406,Z2406⟩,⟨(R u121 Z3143 121),(R Z7418 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z931,Z4218,Z931,Z931⟩,⟨Z1735,Z5334,Z1735,Z1735⟩,⟨Z2574,(R (R Z6789 u4 4) u68 68),Z2574,Z2574⟩,⟨Z3274,(R Z7594 u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4386,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5735,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2780 120),(R Z6946 u85 85),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3746,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),Z4528,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2268 108),(R Z6052 u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2952 57),Z7196,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,Z3891,Z768,Z768⟩,⟨(R u27 Z1565 27),Z4668,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,(R (R Z6733 u4 4) u68 68),Z2438,Z2438⟩,⟨Z3183,Z7447,Z3183,Z3183⟩⟩,⟨⟨Z989,Z4252,Z989,Z989⟩,⟨Z1814,Z5379,Z1814,Z1814⟩,⟨Z2594,(R (R (R Z6807 u4 4) u68 68) u85 85),Z2594,Z2594⟩,⟨Z3300,(R Z7658 u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3579,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4422,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),Z5786,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2834 120),(R Z6979 u88 88),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z643 u14 14),Z3783,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1447,Z4563,Z1447,Z1447⟩,⟨(R u101 Z2313 101),Z6312,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7238,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4082,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1620,Z4705,Z1620,Z1620⟩,⟨Z2471,(R (R (R Z6751 u4 4) u68 68) u85 85),Z2471,Z2471⟩,⟨Z3204,(R Z7502 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z1060,Z4284,Z1060,Z1060⟩,⟨(R u37 Z1873 37),Z5424,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2646,(R (R (R Z6827 u4 4) u68 68) u88 88),Z2646,Z2646⟩,⟨Z3333,Z7755,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z352,Z3632,Z352,Z352⟩,⟨Z1355,Z4458,Z1355,Z1355⟩,⟨(R u108 Z2158 108),(R (R Z5963 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7043,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u78 Z709 78),Z3821,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1511,Z4594,Z1511,Z1511⟩,⟨(R u78 Z2362 78),(R Z6430 u85 85),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u108 Z3092 108),(R Z7330 u85 85),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u65 Z859 65),Z4118,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1656 u88 88),Z5214,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 Z2529 121),(R (R Z6769 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3240,Z7557,Z3240,Z3240⟩⟩,⟨⟨Z1106,Z4320,Z1106,Z1106⟩,⟨(R u101 Z1896 101),Z5487,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2678 120),(R (R Z6847 u4 4) u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3436,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1111,Z4330,Z1111,Z1111⟩,⟨(R u101 Z1902 101),Z5529,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2686 120),(R (R Z6854 u4 4) u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z406,Z3641,Z406,Z406⟩,⟨(R u27 Z1365 27),Z4468,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2170,(R (R Z5972 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u57 Z2917 57),Z7067,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z714 78),Z3830,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R Z1524 u14 14),Z4604,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u78 Z2374 78),(R Z6472 u88 88),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3100,(R Z7398 u85 85),Z3100,Z3100⟩⟩,⟨⟨Z898,Z4196,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5276,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2547,(R (R Z6776 u4 4) u68 68),Z2547,Z2547⟩,⟨Z3258,(R (R Z7573 u85 85) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3509,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,Z4364,Z1151,Z1151⟩,⟨(R u101 Z1939 101),Z5656,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2753,(R (R Z6883 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z541 91),Z3713,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z4506,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2257 108),(R (R Z6014 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2941 121),Z7133,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z749,Z3875,Z749,Z749⟩,⟨(R u78 Z1543 78),Z4644,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2418,(R (R Z6720 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3158,(R Z7428 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z936,Z4227,Z936,Z936⟩,⟨Z1761,Z5352,Z1761,Z1761⟩,⟨Z2583,(R (R (R Z6794 u4 4) u68 68) u88 88),Z2583,Z2583⟩,⟨(R Z3285 u56 56),(R Z7628 u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,Z4396,Z1203,Z1203⟩,⟨(R u101 Z1997 101),Z5746,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2793 120),Z6955,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3754,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1404 27),Z4542,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2273 108),Z6090,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2973 121),Z7205,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z774,Z4060,Z774,Z774⟩,⟨(R u91 Z1580 91),Z4676,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2458 u44 44),(R (R Z6738 u4 4) u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3193,Z7475,Z3193,Z3193⟩⟩,⟨⟨(R Z1013 u4 4),Z4262,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),Z5400,(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨Z2618,(R (R (R Z6814 u4 4) u68 68) u85 85),Z2618,Z2618⟩,⟨Z3306,(R Z7679 u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3601,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4432,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2139 u44 44),Z5850,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 Z2841 120),Z6995,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u78 Z698 78),Z3793,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1495 u85 85),Z4572,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2325,Z6340,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7253,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z807 78),Z4092,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1628,Z4726,Z1628,Z1628⟩,⟨(R u104 Z2476 104),(R (R Z6758 u4 4) u68 68),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3209,(R Z7510 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1095,Z4294,Z1095,Z1095⟩,⟨(R u37 Z1881 37),Z5443,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2655,(R (R Z6834 u4 4) u68 68),Z2655,Z2655⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,Z4338,Z1115,Z1115⟩,⟨(R u37 Z1911 37),Z5541,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2692 120),(R (R Z6871 u4 4) u68 68),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z475,Z3649,Z475,Z475⟩,⟨(R u27 Z1374 27),Z4476,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2197 108),(R (R (R Z5982 u4 4) u68 68) u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2926 57),(R Z7082 u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z718 78),Z3854,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u78 Z1529 78),Z4616,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2387,Z6495,Z2387,Z2387⟩,⟨(R u57 Z3112 57),Z7405,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z908,Z4204,Z908,Z908⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5319,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2554,(R (R (R Z6780 u4 4) u68 68) u85 85),Z2554,Z2554⟩,⟨Z3263,(R Z7578 u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1170,Z4372,Z1170,Z1170⟩,⟨(R u37 Z1969 37),Z5671,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2772,Z6935,Z2772,Z2772⟩⟩,⟨⟨(R u91 Z554 91),Z3719,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z4514,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2261 108),(R (R Z6022 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2945 121),Z7168,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z757,Z3881,Z757,Z757⟩,⟨Z1548,Z4652,Z1548,Z1548⟩,⟨Z2429,(R (R Z6726 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3169,(R Z7432 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R u91 Z967 91),Z4234,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,Z5367,Z1786,Z1786⟩,⟨Z2587,(R (R Z6800 u4 4) u68 68),Z2587,Z2587⟩,⟨(R u120 Z3292 120),(R Z7643 u88 88),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1209 8),Z4404,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5773,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨Z2806,(R Z6961 u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u108 Z607 108),Z3759,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),Z4550,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2278 37),(R Z6188 u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),(R (R Z7215 u85 85) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4068,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1590 91),Z4688,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u104 Z2463 104),(R (R Z6744 u4 4) u68 68),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3197,Z7483,Z3197,Z3197⟩⟩,⟨⟨Z1030,Z4270,Z1030,Z1030⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5405,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2630,(R (R (R Z6818 u4 4) u68 68) u88 88),Z2630,Z2630⟩,⟨Z3313,Z7693,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3613,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1329,Z4440,Z1329,Z1329⟩,⟨(R u108 Z2144 108),Z5862,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2858,Z7022,Z2858,Z2858⟩⟩,⟨⟨(R u78 Z702 78),Z3811,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1500,Z4584,Z1500,Z1500⟩,⟨Z2346,Z6364,Z2346,Z2346⟩,⟨Z3070,Z7279,Z3070,Z3070⟩⟩,⟨⟨(R u78 Z815 78),Z4100,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1642,Z4988,Z1642,Z1642⟩,⟨(R u104 Z2481 104),(R (R Z6762 u4 4) u68 68),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3220,Z7518,Z3220,Z3220⟩⟩,⟨⟨Z1099,Z4306,Z1099,Z1099⟩,⟨(R u37 Z1888 37),Z5457,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2662,(R (R Z6838 u4 4) u68 68),Z2662,Z2662⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z4346,Z1141,Z1141⟩,⟨(R u37 Z1915 37),Z5574,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u37 Z2710 37),(R (R Z6875 u4 4) u68 68),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u78 Z498 78),Z3663,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u91 Z1379 91),Z4484,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,(R (R Z5992 u4 4) u68 68),Z2222,Z2222⟩,⟨(R u121 Z2931 121),(R Z7097 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z722 78),Z3861,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1535,Z4624,Z1535,Z1535⟩,⟨Z2401,Z6698,Z2401,Z2401⟩,⟨(R u121 Z3137 121),(R (R Z7411 u85 85) u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z924,Z4212,Z924,Z924⟩,⟨Z1726,Z5329,Z1726,Z1726⟩,⟨Z2565,(R (R Z6784 u4 4) u68 68),Z2565,Z2565⟩,⟨Z3268,(R Z7585 u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1194,Z4380,Z1194,Z1194⟩,⟨(R u37 Z1973 37),Z5716,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2777 u56 56),Z6942,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z565,Z3742,Z565,Z565⟩,⟨(R u27 Z1396 27),Z4522,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),Z6042,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2949 57),Z7188,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z764,Z3887,Z764,Z764⟩,⟨(R u27 Z1559 27),Z4664,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,(R (R Z6730 u4 4) u68 68),Z2433,Z2433⟩,⟨Z3175,Z7440,Z3175,Z3175⟩⟩,⟨⟨(R u91 Z980 91),Z4246,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,Z5372,Z1799,Z1799⟩,⟨Z2591,(R (R Z6804 u4 4) u68 68),Z2591,Z2591⟩,⟨Z3297,(R Z7650 u88 88),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1218 8),Z4416,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5780,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R Z2830 u56 56),(R Z6972 u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z639 u14 14),Z3764,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1428 91),Z4558,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2307 101),(R Z6301 u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),(R Z7233 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4076,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1597 91),Z4700,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2468 108),(R (R Z6748 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3201,(R Z7498 u85 85),Z3201,Z3201⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4278,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u104 Z1856 104),Z5415,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2642,(R (R (R Z6824 u4 4) u68 68) u88 88),Z2642,Z2642⟩,⟨Z3326,Z7727,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3618,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1347,Z4448,Z1347,Z1347⟩,⟨(R u108 Z2155 108),(R (R Z5958 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7038,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u78 Z706 78),Z3817,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1505,Z4588,Z1505,Z1505⟩,⟨(R Z2354 u14 14),Z6398,(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R Z3076 u44 44),Z7302,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z828 u72 72),Z4112,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1653 u88 88),Z5016,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2516 121),(R (R (R Z6766 u4 4) u68 68) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3234,Z7527,Z3234,Z3234⟩⟩,⟨⟨Z1103,Z4314,Z1103,Z1103⟩,⟨(R u101 Z1893 101),Z5463,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2672 u56 56),(R (R Z6844 u4 4) u68 68),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4358,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5596,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u101 Z2734 101),(R (R Z6879 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z512,Z3670,Z512,Z512⟩,⟨(R u91 Z1383 91),Z4494,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2253 108),(R (R Z6006 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2935 121),(R Z7116 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z726,Z3866,Z726,Z726⟩,⟨Z1539,Z4632,Z1539,Z1539⟩,⟨Z2411,(R (R Z6716 u4 4) u68 68),Z2411,Z2411⟩,⟨(R u121 Z3144 121),(R Z7421 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z932,Z4220,Z932,Z932⟩,⟨Z1737,Z5337,Z1737,Z1737⟩,⟨Z2577,(R (R Z6790 u4 4) u68 68),Z2577,Z2577⟩,⟨Z3276,(R Z7595 u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4388,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5736,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2781 120),(R Z6947 u88 88),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3747,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1400 27),Z4530,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2269 108),(R Z6054 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2953 57),Z7197,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z770,Z3910,Z770,Z770⟩,⟨(R u27 Z1566 27),Z4670,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2439,(R (R Z6734 u4 4) u68 68),Z2439,Z2439⟩,⟨Z3186,Z7449,Z3186,Z3186⟩⟩,⟨⟨Z1002,Z4254,Z1002,Z1002⟩,⟨Z1815,Z5380,Z1815,Z1815⟩,⟨Z2597,(R (R (R Z6808 u4 4) u68 68) u85 85),Z2597,Z2597⟩,⟨(R u120 Z3301 120),(R Z7673 u88 88),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4424,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2112,Z5788,Z2112,Z2112⟩,⟨(R u120 Z2836 120),(R Z6980 u88 88),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u78 Z645 78),Z3784,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨Z1455,Z4564,Z1455,Z1455⟩,⟨(R u101 Z2316 101),Z6326,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7239,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z796,Z4084,Z796,Z796⟩,⟨Z1621,Z4706,Z1621,Z1621⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R (R Z6752 u4 4) u68 68) u88 88),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3205,(R Z7506 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z1063,Z4286,Z1063,Z1063⟩,⟨(R u37 Z1875 37),Z5430,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2647,(R (R (R Z6828 u4 4) u68 68) u88 88),Z2647,Z2647⟩,⟨Z3335,Z7763,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3633,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1356,Z4460,Z1356,Z1356⟩,⟨(R u108 Z2159 108),(R (R Z5966 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7047,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u78 Z710 78),Z3822,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1513,Z4596,Z1513,Z1513⟩,⟨(R u78 Z2365 78),(R Z6434 u85 85),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u108 Z3094 108),(R Z7334 u88 88),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4120,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1657 u88 88),Z5215,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2537,(R (R Z6770 u4 4) u68 68),Z2537,Z2537⟩,⟨Z3245,Z7565,Z3245,Z3245⟩⟩,⟨⟨Z1107,Z4322,Z1107,Z1107⟩,⟨(R u101 Z1897 101),Z5493,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2679 120),(R (R Z6850 u4 4) u68 68),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40747 ok40747)
