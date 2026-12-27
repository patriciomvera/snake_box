import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def s16173 : Store4 := (node (node (node (node (node (lf 57349) (lf 11363716799950966136882) (lf 17114734785) (lf 6174433292)) (node (lf 97316511015049) (lf 8523341883) (lf 3424585) (lf 891787497707765768)) (node (lf 10805813403) (lf 1513271053890756686) (lf 1080949679992627228) (lf 846764694902669324)) (node (lf 26940786647049) (lf 1892455) (lf 6862999535715749363752) (lf 7305757414586021543962))) (node (node (lf 10872832134) (lf 4362543157) (lf 3178765) (lf 846775146571595802)) (node (lf 12080873618) (lf 11806208975238511067168) (lf 3277149) (lf 693629115579973640)) (node (lf 105014166282395) (lf 15101255833) (lf 85771571331100) (lf 891816085010481164)) (node (lf 12483674274) (lf 1974385) (lf 9298167911833444024360) (lf 792721501521838112))) (node (node (lf 10134610055) (lf 12685107355) (lf 3277083) (lf 12013240356)) (node (lf 10268893321) (lf 680003) (lf 3211631) (lf 7305703361494888349704)) (node (lf 53330676293663) (lf 68725987057749) (lf 1080962876280012852) (lf 720654011879129102)) (node (lf 4228243471) (lf 1040503) (lf 9298239982621621616704) (lf 103359462211620))) (node (node (lf 122891) (lf 95509714830349899919622172) (lf 3424567) (lf 103366106251324)) (node (lf 837756402579759250) (lf 745539) (lf 3375485) (lf 792711602964119564)) (node (lf 6644080675) (lf 140202699579551) (lf 756690507358601244) (lf 78071500242958)) (node (lf 132503030849681) (lf 2072701) (lf 98416625664012) (lf 999895880608481328)))) (node (node (node (lf 548869) (lf 466983) (lf 16175079617) (lf 806232303759261710)) (node (lf 96766755192968) (lf 12819325087) (lf 3293515) (lf 5903597689503081414664)) (node (lf 103364831715482) (lf 102157552558725185994768402) (lf 864783491727163403) (lf 999887084514967564)) (node (lf 11879653543) (lf 1892521) (lf 9297969753449839362088) (lf 8191246166121964421146))) (node (node (lf 1105927) (lf 8120705081) (lf 3293453) (lf 98416626204698)) (node (lf 2080563219) (lf 12953575585) (lf 3211615) (lf 6936696422425988169736)) (node (lf 122606352326799) (lf 1753240) (lf 1144000076923781148) (lf 108857020432396)) (node (lf 33538393350157) (lf 7583965233) (lf 6862999537914772619308) (lf 846764697050382368))) (node (node (lf 13356032135) (lf 16845856923) (lf 3277089) (lf 891811144321777712)) (node (lf 12416393353) (lf 98531217785703672605851654) (lf 3359091) (lf 7305757404690416893960)) (node (lf 10625756950164884652056) (lf 12839492374438441861148) (lf 1008911879311720512) (lf 78070694576142)) (node (lf 97318524477583) (lf 2023655) (lf 806229004821676040) (lf 108857825738788))) (node (node (lf 1206988891270258698) (lf 106115557073053) (lf 3522875) (lf 108863664390214)) (node (lf 102265185853586) (lf 663631) (lf 3359103) (lf 78071499702284)) (node (lf 10773132750418941878306) (lf 139652943757470) (lf 6862963500321660567580) (lf 6936696432321592819738)) (node (lf 8855301943827497287824) (lf 8389369917) (lf 87968916439052) (lf 103360267681852)))) (node (node (node (lf 548871) (lf 1515699) (lf 139654084690112) (lf 1112497969141694478)) (node (lf 10109185075051814371347) (lf 1581121) (lf 3244369) (lf 639585919246123016)) (node (lf 18144022421519) (lf 12618104419007622332438) (lf 1080958476085461003) (lf 5369004044)) (node (lf 11879653513) (lf 24428544044) (lf 837761897721184296) (lf 846764694902702112))) (node (node (lf 4764803079) (lf 12416622761) (lf 3244303) (lf 806241101060374560)) (node (lf 14429708439) (lf 12953559217) (lf 3440993) (lf 8191075019440519381000)) (node (lf 122606218076303) (lf 6241869907) (lf 1008900884195442732) (lf 122052099571724)) (node (lf 4094009381) (lf 2056371) (lf 8855301941074556616748) (lf 87967104892960))) (node (node (lf 9740061028098481635332) (lf 68723839311931) (lf 3375401) (lf 999895880608145456)) (node (lf 12416458905) (lf 14362927238) (lf 3375481) (lf 891787499184635912)) (node (lf 123705863954577) (lf 69825498701903) (lf 1080987065535823968) (lf 792711605111881742)) (node (lf 855780697969049742) (lf 206716307161144) (lf 806241099449761800) (lf 7305757426680649449520))) (node (node (lf 9961593105863866925062) (lf 139100905906333) (lf 3408193) (lf 122057803939920)) (node (lf 51129505521691) (lf 5302181903) (lf 86871082819614) (lf 792718200033984524)) (node (lf 3154452519) (lf 53332689952801) (lf 9298239962830412316700) (lf 792718200034066458)) (node (lf 417827) (lf 2089087) (lf 98418102239244) (lf 999907975236288582)))) (node (node (node (lf 77978150488493595035746308) (lf 1466519) (lf 3383707) (lf 135799216144398)) (node (lf 10403111059) (lf 35737953509409) (lf 3359063) (lf 6493947543058389352456)) (node (lf 52228882915343) (lf 14967038151) (lf 1135012667535679552) (lf 891809487940616204)) (node (lf 102266259734690) (lf 8523751471) (lf 864783495485456424) (lf 999887084515000352))) (node (node (lf 9597689991) (lf 11585104751533025091634) (lf 3358995) (lf 98418102239268)) (node (lf 1261038684137005078) (lf 12953526433) (lf 3260781) (lf 74772159692808)) (node (lf 8191210140627843072142) (lf 53332555817045) (lf 837765197866680366) (lf 720654008121032718)) (node (lf 12617908397) (lf 8121131093) (lf 1080958476622889004) (lf 96762392346660))) (node (node (lf 92368641532038) (lf 68723570860061) (lf 3326257) (lf 103359462211635)) (node (lf 85232590957989897477251082) (lf 180325276262470) (lf 3506553) (lf 999873890375925768)) (node (lf 8265006124671624773784) (lf 105784551419033653416149022) (lf 1135039057157390448) (lf 846754800640425998)) (node (lf 11216124835161333678124) (lf 8523833403) (lf 135798813491208) (lf 891809488611885104))) (node (node (lf 95667176464518) (lf 4362592303) (lf 3162439) (lf 720650709317550088)) (node (lf 33537319477261) (lf 62128917192777) (lf 123154966773827) (lf 84668569567244)) (node (lf 15503581351) (lf 1843423) (lf 6862963506918730334248) (lf 7305703371390492999706)) (node (lf 1466531) (lf 17114587327) (lf 108863664209932) (lf 1466531))))) (node (node (node (node (lf 90117) (lf 12685090997) (lf 16980517089) (lf 12013240332)) (node (lf 97317584773263) (lf 4228243487) (lf 3490121) (lf 74772159496200)) (node (lf 103914654638235) (lf 5839167571) (lf 1080950779504255006) (lf 891800691847462924)) (node (lf 31338833158153) (lf 15503777959) (lf 7084360464600666636328) (lf 846761397710192666))) (node (node (lf 872488965) (lf 8120639541) (lf 3195149) (lf 891811142845382682)) (node (lf 12080873624) (lf 106115691421873) (lf 3293533) (lf 8191047997842755108872)) (node (lf 122606352326811) (lf 1835222) (lf 1008892088102420508) (lf 103359462211596)) (node (lf 1417261) (lf 925777) (lf 1134999473396580392) (lf 8191147090228696973344))) (node (node (lf 11208351879) (lf 16845873339) (lf 3326235) (lf 16576643108)) (node (lf 10805780617) (lf 811075) (lf 3285391) (lf 792708306576998408)) (node (lf 53330676293661) (lf 68725987057693) (lf 864793392700719162) (lf 8191075022739054264334)) (node (lf 11879702695) (lf 974951) (lf 1080987063388209236) (lf 103360267517988))) (node (node (lf 221195) (lf 95509714816837451367415836) (lf 3522871) (lf 135802303250492)) (node (lf 86871888846994) (lf 1486237360290545674) (lf 3391869) (lf 846754799297871884)) (node (lf 1368227) (lf 123160269340830) (lf 9297915703657241051164) (lf 999877188910710798)) (node (lf 132503030833297) (lf 8389615709) (lf 135800021008396) (lf 891816085681651772)))) (node (node (node (lf 90119) (lf 516135) (lf 139654890127584) (lf 98415820439566)) (node (lf 96767761850510) (lf 12819226783) (lf 3342667) (lf 639585916293333000)) (node (lf 1302559) (lf 14363025554) (lf 864783491928686632) (lf 96760244764684)) (node (lf 11342766217) (lf 1974441) (lf 9371756729744811786280) (lf 84668570009626))) (node (node (lf 1006706695) (lf 3825541145) (lf 3326221) (lf 87964353069088)) (node (lf 5838725143) (lf 106115557171377) (lf 3318163) (lf 7305631303900850290696)) (node (lf 122608365609119) (lf 15034138776) (lf 1008898685172187176) (lf 108857825738764)) (node (lf 4094042157) (lf 1974449) (lf 8855247897879028072492) (lf 8191201133424225517600))) (node (node (lf 1122313) (lf 1548349) (lf 3326241) (lf 98418102501424)) (node (lf 1253513) (lf 98531217821732469624815622) (lf 3391859) (lf 846751502105542664)) (node (lf 10625756967207516225564) (lf 1826911) (lf 1080969473349779520) (lf 78071499882510)) (node (lf 105015240155279) (lf 2023639) (lf 806232303356608520) (lf 6174670884))) (node (node (lf 9887652997285959254020) (lf 103915996946589) (lf 3309885) (lf 999907980940656710)) (node (lf 1286173) (lf 5436465167) (lf 3383707) (lf 999877188910170124)) (node (lf 10773096719422698307588) (lf 1843297) (lf 9297933718055750565916) (lf 7305631313796454940698)) (node (lf 8855301943827363070096) (lf 14020088513050675216444) (lf 135800423710732) (lf 999902477678149692)))) (node (node (node (lf 286739) (lf 1564857) (lf 138554573062336) (lf 78070694699022)) (node (lf 1237139) (lf 35738356162593) (lf 3293521) (lf 639585920051429384)) (node (lf 34636831121423) (lf 12618104422856248573974) (lf 1080958476085649452) (lf 6174310412)) (node (lf 12416524425) (lf 200119438671916) (lf 9297996775047603634216) (lf 891800691847495712))) (node (node (lf 1543626759) (lf 864792845361676440) (lf 3260687) (lf 891811143248035872)) (node (lf 7895918115861830975622) (lf 12953559201) (lf 3514795) (lf 792708304429416456)) (node (lf 122606218043535) (lf 8255152219) (lf 1080958478233501740) (lf 122052099670028)) (node (lf 3020201997) (lf 1728691) (lf 1080958476085690412) (lf 999887084515360800))) (node (node (lf 9740205143286557491204) (lf 33539064504365) (lf 3178801) (lf 999897535378866224)) (node (lf 12416393353) (lf 15436669062) (lf 3408249) (lf 8191246156226359771144)) (node (lf 106113677893777) (lf 69825498701855) (lf 123154966970464) (lf 792711605917188110)) (node (lf 1450033) (lf 8523849851) (lf 846775145363636232) (lf 846773492338098224))) (node (node (lf 9961593105864873598986) (lf 9298023808194401697964) (lf 3440961) (lf 122057803939932)) (node (lf 33537051025421) (lf 778319) (lf 105562780491840) (lf 846761396367736844)) (node (lf 6912548903) (lf 53332555735073) (lf 6862945487022662680606) (lf 891797393312612378)) (node (lf 417811) (lf 14093884496544902398014) (lf 103366105989132) (lf 999907975236386886)))) (node (node (node (lf 1204359) (lf 1564839) (lf 3211529) (lf 98415820898318)) (node (lf 98966516727954) (lf 11806208975238779568176) (lf 3539287) (lf 6936669400828223897608)) (node (lf 86441664369572614550798358) (lf 14967038103) (lf 131948912115723) (lf 96762392346636)) (node (lf 11678351522) (lf 1648386740367179854) (lf 9298023796645367906344) (lf 6936768493214165762080))) (node (node (lf 10134560903) (lf 94905178124558541550665754) (lf 3375385) (lf 103366105989156)) (node (lf 10805780631) (lf 12953460897) (lf 3309933) (lf 74772964999176)) (node (lf 1318945) (lf 68725987057755) (lf 95667176276014) (lf 6493974567954688507918)) (node (lf 1433647) (lf 8121131061) (lf 9298239971626505338924) (lf 96763197653028))) (node (node (lf 92369178402950) (lf 35738221977629) (lf 3391797) (lf 103366106153020)) (node (lf 85232590957988797898440714) (lf 180324806475784) (lf 3187075) (lf 693632409685573644)) (node (lf 8265006124671624741008) (lf 105785658228184424664121374) (lf 6641584557038233780252) (lf 8191201123528620867598)) (node (lf 11216124835161333661736) (lf 13946306041455445753914) (lf 98415418245128) (lf 891809489417191472))) (node (node (lf 95668115996815) (lf 4362592287) (lf 3211591) (lf 74769206706184)) (node (lf 51129505521677) (lf 12396716473473078771784) (lf 131951059927051) (lf 999883785980035084)) (node (lf 1384489) (lf 15101321377) (lf 7084324435803647606824) (lf 792718202181648410)) (node (lf 1466515) (lf 1148555360443547838) (lf 135802974158860) (lf 1466515))))) (node (node (node (node (lf 155653) (lf 103366442524850) (lf 16980517057) (lf 16576643084)) (node (lf 97317584773257) (lf 8523341871) (lf 3162443) (lf 74772964802568)) (node (lf 12684861595) (lf 5704933395) (lf 810740295393411083) (lf 87966299193356)) (node (lf 10920724719606218145828) (lf 135255433986214) (lf 8264952085320225423400) (lf 846761398515499034))) (node (node (lf 2483101701) (lf 4362543145) (lf 3244301) (lf 98416626106394)) (node (lf 2080579607) (lf 12953575613) (lf 3342685) (lf 720650709586149384)) (node (lf 88521357582479) (lf 15034138776) (lf 1080949682140479516) (lf 103360267517964)) (node (lf 26941055082509) (lf 925745) (lf 1144006672785539112) (lf 7305757417884556427296))) (node (node (lf 13355835527) (lf 138001394393243) (lf 3440927) (lf 122057803939876)) (node (lf 12416458905) (lf 1630279) (lf 3309935) (lf 792708307382304776)) (node (lf 53330676293657) (lf 68725718556701) (lf 1008908580776837178) (lf 846754799298052110)) (node (lf 12819243183) (lf 974935) (lf 98415417589768) (lf 999902477677985828))) (node (node (lf 1206980094170578948) (lf 103916399665325) (lf 3359035) (lf 108863664291910)) (node (lf 102265185861787) (lf 5436465223) (lf 3416479) (lf 891790796242665484)) (node (lf 29140078370853) (lf 139653010940062) (lf 9371702679952213475356) (lf 999877188910809102)) (node (lf 8855301943827497320616) (lf 8389566557) (lf 87964353036300) (lf 891816086486958140)))) (node (node (node (lf 155655) (lf 516119) (lf 139654890127552) (lf 806241099852414990)) (node (lf 96767761850504) (lf 17114325167) (lf 3178833) (lf 6493893499862860808200)) (node (lf 18144022454287) (lf 1761367) (lf 92367030124555) (lf 103358119837708)) (node (lf 101716705222793) (lf 16108011688) (lf 7084387486198430908456) (lf 999883785980477466))) (node (node (lf 1543577607) (lf 8120639529) (lf 3162383) (lf 98417028399136)) (node (lf 10671562903) (lf 12953559225) (lf 3342687) (lf 720650712538939400)) (node (lf 87421577519247) (lf 1835160) (lf 1080956279210246184) (lf 999907975236206604)) (node (lf 3288702989) (lf 1007733) (lf 9297969755648862617644) (lf 891800692518862880))) (node (node (lf 22541666164743) (lf 35738222026805) (lf 3227941) (lf 135801497845808)) (node (lf 1515673) (lf 98531217821735768159698950) (lf 3539315) (lf 8191201120230085984264)) (node (lf 106113677910173) (lf 53332690034775) (lf 131951059927112) (lf 999877188910350350)) (node (lf 11745419407) (lf 206716307161204) (lf 98415417786376) (lf 122052099571748))) (node (node (lf 1171471) (lf 139100905971885) (lf 3350935) (lf 12013240400)) (node (lf 18143888236557) (lf 6375989319) (lf 3441023) (lf 720660604922314764)) (node (lf 10773132750418740527108) (lf 53332690051153) (lf 1080949679992766492) (lf 720660608143589402)) (node (lf 434227) (lf 16980598973) (lf 12012781580) (lf 999902477678247996)))) (node (node (node (lf 548883) (lf 1564851) (lf 3162371) (lf 98415820800014)) (node (lf 1269907) (lf 35738222010417) (lf 3342673) (lf 5903651732698609958920)) (node (lf 52229017165839) (lf 14967038163) (lf 1135001672419401772) (lf 122052099211276)) (node (lf 828759099802173576) (lf 24428642348) (lf 9371783751342576058408) (lf 87966299226144))) (node (node (lf 2617368583) (lf 1531963) (lf 3293455) (lf 98417028759584)) (node (lf 1253401) (lf 106115288670369) (lf 3178861) (lf 846751500763168776)) (node (lf 122608365592719) (lf 6241869851) (lf 94567664648236) (lf 6493947546356924235790)) (node (lf 4094009357) (lf 137455463973042) (lf 1080958476085788716) (lf 846773490995822628))) (node (node (lf 9740205152082650513412) (lf 33539064504349) (lf 3211569) (lf 999895882286219312)) (node (lf 1269787) (lf 126458200121478) (lf 3424633) (lf 74772965359624)) (node (lf 123705863938193) (lf 52232909938719) (lf 1135030261064368224) (lf 8191147080333092323342)) (node (lf 35737416622121) (lf 8389615675) (lf 891811141637423112) (lf 846773493143404592))) (node (node (lf 96217938927759) (lf 9298023808194401697948) (lf 3522881) (lf 639585914816921608)) (node (lf 51129237069837) (lf 6375989263) (lf 9664266251) (lf 891797393312530444)) (node (lf 6912598055) (lf 1585320401457348640) (lf 9297915704756752678942) (lf 84668569649178)) (node (lf 1482931) (lf 17114816735) (lf 135802302988300) (lf 122052099670096)))) (node (node (node (lf 1335431) (lf 9076653869361316282518) (lf 3227913) (lf 98416625745946)) (node (lf 10470228114) (lf 11806208975238779568160) (lf 3178845) (lf 7305604282303086018568)) (node (lf 88521357615255) (lf 14430036119) (lf 1080947483117223960) (lf 96763197653004)) (node (lf 12483674284) (lf 1648379043114500142) (lf 9371810772940340330536) (lf 7305703374689027883040))) (node (node (lf 11208302727) (lf 12819341499) (lf 3162395) (lf 108863664209956)) (node (lf 10268893321) (lf 7121298999747529801888) (lf 3342701) (lf 999873890375467016)) (node (lf 18144022470681) (lf 53332555816989) (lf 864790094165835828) (lf 6936696425724523053070)) (node (lf 3288719375) (lf 8389566517) (lf 9298239976024551850036) (lf 999895880608120868))) (node (node (lf 92369178460297) (lf 68723839311925) (lf 3424565) (lf 103362079621180)) (node (lf 102815008792731) (lf 180325276262408) (lf 3219847) (lf 720654007852449804)) (node (lf 1335331) (lf 140202833862871) (lf 6862945485923151052828) (lf 891790796914212878)) (node (lf 97318524493969) (lf 17114833147) (lf 999897532694511624) (lf 96763197915184))) (node (node (lf 95668115988614) (lf 8523358271) (lf 3227975) (lf 792708304429219848)) (node (lf 51131384602653) (lf 1513262256791076936) (lf 131951059927107) (lf 87963346403340)) (node (lf 22542605918217) (lf 15101321377) (lf 8855211866882985787432) (lf 792718202986954778)) (node (lf 1482805) (lf 17114833137) (lf 12013142028) (lf 1482805))))) (node (node (node (node (lf 286725) (lf 516153) (lf 16980385985) (lf 135804584968204)) (node (lf 87970662170760) (lf 8523341855) (lf 3195211) (lf 999873890375270408)) (node (lf 12684894365) (lf 6107619411) (lf 810740296400142376) (lf 87967104499724)) (node (lf 97318121824393) (lf 1974503) (lf 810740299956912168) (lf 891797393983979546))) (node (node (lf 2483134469) (lf 4362543129) (lf 3260685) (lf 135800021450778)) (node (lf 5838675991) (lf 12953575601) (lf 3162463) (lf 6493974564656153624584)) (node (lf 105014166282383) (lf 15034138776) (lf 1134992877669023772) (lf 999902477677985804)) (node (lf 3288703013) (lf 7583965233) (lf 9372080988917983051816) (lf 846764696245076000))) (node (node (lf 13355901063) (lf 12819325083) (lf 3211553) (lf 846775148047990832)) (node (lf 1319065) (lf 98530627489893313900199942) (lf 3342703) (lf 8191147077034557440008)) (node (lf 10625612834976808796184) (lf 12839366271999406669852) (lf 1080966174814896186) (lf 891790796242845710)) (node (lf 11879702671) (lf 2089207) (lf 806222407751811080) (lf 108857020432420))) (node (node (lf 1206988890263601156) (lf 103916399665309) (lf 3440955) (lf 135802974240838)) (node (lf 102265051635858) (lf 6376005711) (lf 3539325) (lf 78070694395916)) (node (lf 88253503491431971867082756) (lf 1144037465621446814) (lf 6641602571436743295004) (lf 720660605190799386)) (node (lf 8855301943827497320592) (lf 8389566525) (lf 98417028366348) (lf 8191246184813662093372)))) (node (node (node (lf 286727) (lf 93696104730989123072213014) (lf 139654889996480) (lf 891811142040076302)) (node (lf 1204243) (lf 17114325151) (lf 3211601) (lf 7305550239107557474312)) (node (lf 52229017165851) (lf 12618104422856248672278) (lf 92367030345768) (lf 108856349065228)) (node (lf 12416589993) (lf 24428642416) (lf 8264979106917989695528) (lf 792721498568949792))) (node (node (lf 2617319431) (lf 12953526453) (lf 3211535) (lf 87968916471840)) (node (lf 10671546515) (lf 106115557105825) (lf 3375457) (lf 720650713344245768)) (node (lf 105014032031887) (lf 6376104027) (lf 864785696119324716) (lf 6174670860)) (node (lf 33538124849165) (lf 111830139851395718072385586) (lf 9297996777246626889772) (lf 891800693324169248))) (node (node (lf 40134926082057) (lf 35738222026781) (lf 3309861) (lf 98418102599728)) (node (lf 10805780617) (lf 15436792007) (lf 3252619) (lf 891787498379329544)) (node (lf 106113677910161) (lf 69825498701915) (lf 131951059927124) (lf 7305703364793423233038)) (node (lf 12819226767) (lf 1693419988264583224) (lf 135798813130760) (lf 122052099670052))) (node (node (lf 9961593097067773902854) (lf 139100905971869) (lf 3375425) (lf 16576643152)) (node (lf 33537319477275) (lf 647239) (lf 85771571191836) (lf 84664811470860)) (node (lf 10773132750418941878276) (lf 53332690051105) (lf 8855446047466539712540) (lf 720660608948895770)) (node (lf 483379) (lf 16980590780) (lf 16576184332) (lf 108857825820742)))) (node (node (node (lf 548899) (lf 1466535) (lf 3547567) (lf 78073312182286)) (node (lf 1728659) (lf 35738221944865) (lf 3342675) (lf 693629111821877256)) (node (lf 17044242358287) (lf 14430134471) (lf 1135006070465912884) (lf 846773490995822604)) (node (lf 12550791341) (lf 7584145455) (lf 8265006128515753967656) (lf 87967104532512))) (node (node (lf 4764852231) (lf 11584834534455804051482) (lf 3326223) (lf 87968916832288)) (node (lf 18143619768329) (lf 12953526449) (lf 3195245) (lf 891787497707962376)) (node (lf 8191210140627843104918) (lf 6376087579) (lf 810743600102408238) (lf 693632413309550606)) (node (lf 12685025453) (lf 8389599349) (lf 8855446056262632734764) (lf 891809487940616228))) (node (node (lf 83572548509830) (lf 68723570860085) (lf 3309873) (lf 891816088298897468)) (node (lf 85232590831888008332066826) (lf 44535120453641) (lf 3449251) (lf 999873890375827464)) (node (lf 8264866511433774596240) (lf 69825364451359) (lf 131951059992688) (lf 7305757407988951777294)) (node (lf 11216124826914795126824) (lf 8523833435) (lf 98415418146824) (lf 8191201142220318539824))) (node (node (lf 86871083442310) (lf 4362592315) (lf 3547567) (lf 693629111150673928)) (node (lf 51131384569883) (lf 647183) (lf 9664266307) (lf 84667764260876)) (node (lf 15503515811) (lf 1585320401323032608) (lf 6641602578033813061672) (lf 999883785980117018)) (node (lf 1532083) (lf 17114816703) (lf 108856349188108) (lf 1532083)))) (node (node (node (lf 1335443) (lf 1515577) (lf 3326217) (lf 806241100657721370)) (node (lf 12080840850) (lf 11806208975238779502624) (lf 3195229) (lf 693629114774667272)) (node (lf 88521357615247) (lf 9076798001593970114710) (lf 864776900026302492) (lf 999895880608120844)) (node (lf 12483657890) (lf 1648386740366983214) (lf 1008898683561574440) (lf 792721500716531744))) (node (node (lf 13355786375) (lf 105016045559963) (lf 3195163) (lf 12013142052)) (node (lf 1253527) (lf 581699) (lf 3162479) (lf 6936768480020026228744)) (node (lf 35736342749209) (lf 68725718605853) (lf 1008905282241953844) (lf 720654011073822734)) (node (lf 3154436111) (lf 991351) (lf 9298239979323086733370) (lf 891816085010481188))) (node (node (lf 106507) (lf 68723570810909) (lf 3359031) (lf 135802303152188)) (node (lf 102815008776339) (lf 647179) (lf 3342715) (lf 78067741605900)) (node (lf 2617548835) (lf 123710025162911) (lf 7084306414808068325404) (lf 8191246159524894654478)) (node (lf 106114751783057) (lf 139654890217658) (lf 98415820259340) (lf 999895880608383024))) (node (node (lf 88520417992841) (lf 4228341791) (lf 3375433) (lf 846751500762972168)) (node (lf 51131384569869) (lf 1513271052884099144) (lf 864776894858919964) (lf 792721498568917004)) (node (lf 31339370061861) (lf 1843361) (lf 774711502937882664) (lf 8191147086930162090010)) (node (lf 93091568025198314593337380) (lf 17114833121) (lf 16576544780) (lf 93091568025198314593337380))))))
set_option maxRecDepth 524288 in
private def p16173 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x214c36580850186061c02e486782e6017c433888d096a2202446c10b10be222c3c141738216017c32c865d084205cc21687d309ca222c3c180f510bd222e042865b0cbe048c090811d0fd6061c1978415057e1f8c441c03f00b1217e21e83351106035a062c7e90cb2197406287d3035a05cc03484cb81d6217a0b9c1bd035a10a421084cb106e115c262842d0726075c0ec818d073a01c403983e302e609ec11283f30066083c27640c586fe0312444c32f0829221621e833501b6220e00a8414818b221444180c4910f0e041f8839a910b03ac43e8883885220dc440c871072121fe1d784690471031643880c490fb21c40358873804e1f02438c1b30f81219e365885d80460192414c12905e61faa3fbc85309d721bc36544e58d96138e015806e89bf06b442940c590a6137c36540bb8176031410e44df810a217226dc02b00e1135e022807c899f06f403944cd80ce000403844cb884210b421484c500be06f40c6807100e60d5c0088414897f06f43fe43c582320f14259c00d00dd06360de839e830f061c0c6821c8957011403b44a7805610842168070892f020c03b804510cd11de172887287a30b9443841ff877607fa1e2c063105108de0f78236861f0f14187418f878a063a1dfc3bf07a10f3e1df83ce86230f1418843f387820fca166c2bf0599036e03180da81b3018c06c42cb857e0b2a164c2bf0591035e03180d680e70184039406f80c201ba163c2bf058d11b613b87f680cb017c032406980be01a2035c05f00d511a623b8468841f135c107444388da110a21bc46d086d120e259848289131394265448589ca138a048c4eb012111ae255846a88fb133c23e441589b6105200cc4db0031118626d84be8873136c25343db89be0f6a1d7c4cd075d0c2624b830885c712241714415890a0b8a107c461041d024621c80908033105400c47fd85e201843fe43fb878e0fea18fc3cb063d21ee0418879808a201226ec119066e01bc217848789ba121c171487784920ed243ac1c90439131625584c490df0214437403b807621d2439c05f10e521d601e821c90e7008c439441f88da107a439c871091e108c032487185ae0bfa437c0cf03220172436c3e9069121ae018884e90d30a44208486785de1f8a432c12d0439128e17784a28f530ae41ca478583260872231c20f08ee118a21fc4dd087d0e161c2838c8ed31da438086f301e21c923b4c76901da03ec3c247698f5203d43b446638836108e26e84228cc31984331821c90c70fa41c9476f839e0872077c76f01f203bc07e86f88edf1dbc07f80f70dd91dbe38380f30edd21860fe809e85bf0bbc16f485f81ea038c3c1485d8186055a22cc46d08b1132e26583ae8eaf127c24744bb8262038a25bc4b709ba123a16fc2df05d21f8a240c4d7090112c623a84b0889711b422542df85be0ba41f487ee829f053c20744a385d212ea16fc4a305be0bdc3ab4859816a027216fc2e905be1ca442087ee90af02d4028485589ba21623c4c593049a16223b5c09f098707f40b744bb85e61fc2251c2e90fc6128c17484c30ed612ec08f82f30e5a03cc3c444bb89460ba40d584bb0ed706ac094807f0e52215c36744bb80fe0bcc39688570da5128e25184bb05e61f9a25dc2e909761eb407c80fd0e5512ee25181ab09760bcc42a44bb85be12ec255842900d20bcc39644a389461dac3d2872101f61f923b5c85f026221743b580f30e05217e075885f0e06038c42e485f81f203fc3d744a385be130c39081ad0945130e174872903560b7c251442b88da10aa224c4c30891217607c80ef0de9127e26e849e90b701ec03e80390119216625b839280ff00e403f807690af008c42448558fce06ac1c948538046019a1b4c3cb078e0da2428c1cd02c6066a427c02300a911062618440909b0fb41da484b807e0b4a424c83d00cd211e063809c90830fa44204845818e210e04a809c908306d407f84a387261fe403442b9906e128a154c2a90572087241fc1fb03f2008241ec7f90725115e25584569077064c064805a90730494093821c906f12ac25d48358dfe03d43d0448b89160b8a419c42b08da125240fc067084a015420ec4cf083913a640f84e8906310bc417c4dd096d207640e82008efb03ec3be423b83de08ea416c46f105713ac2744829866e046406b4827887a1082412c0cb00ad117626b845c88cb13ac232482381ea1a5222dc45b0401208618c836283ff0efc11181fe840307b4100481f89d6134226ac47308eb135c26a41ff879e07fc22dc45b09a5111e0a4842309ba111a20bc41708e9132621d80b88833106426483ae903b11c422dc4e508b5117e20c845f041d08160fa82049037032c02d481987aa08e60f78238893313ac24c42a18abe160c12a858c84f309e415087ff841e1ffc23748178246038e04a80e2856f0adc153821c902b0c641684313878a0c4a409c027034a019c408c1d7101f108c26e8454901b109c250c4c30941113e255844e901706f4038444d804e1134033480987d20e52033c05f00cd201e018805480e301840384805838e01e2401c01d0322016223cc4db08f120061d283908fff13ac22f47fd806e01c23fdc421085b136c216443d89b610f23fcc4bb095610a2226c16b084a133c226418f86060c3a0c4c18f031208723fbc221049a0a6a1e6c3bf0799) (q (ReplayFast.packedGroup 6 0x39a093c12700f508ee1ec823a9167011403c4057807e0b441908056916309f414e43cf84f608a41e784d5053922be1d483d091530bac17f87ff00e1137603084dc9113009c0d9806690fb0db417d4875851e0fea439c415096a0e4a435c3a307a10b2e16580e290cb020c094815a90b7216441987d290b3008c41dc0fb00c9205e20f82fc9017040440b4805825201da3ffc43709291fae08583648fd3123421684e28fc7043403747d386e60bf220fc41f09291f0601183910ff2019a3d3c83300cd1e1621684528f07033404e432786f20c9a171c83705c51dbe01b82f100dd1d6618e82d08e470bdc27146cb88ca08e232fc335090d197601f88148cb70bdc40544c384460f3a18ac04510290b2e14480e6848f0c64191414b8ffe0a6a047c11506de22a203fc4c50869010603f87a70e460c54020814b0eb20b2c39187c1004e00e432d865f0fd20194213844905a2023c41d824700fa0c740b542cb8e4601fc3d382cb062b03ec3f442cb80821f8c15f87230f82009c0a587590072017c32d865f00ca10842138449011e02543f480cb048e20ec03e816b01660c6c17788890fd5023e3e08723004e01fc1658065084210f402087830212032c04e814b0eb2010401c883b0196016c03f87a70cb6197c0478093062205ac06987eb026a216a165c14b0eb20104040c0390101091e0a58759008200e432d865f025a04bc26180d3016a016a069c18b0f0902f606980bc83c70bcc20a40db80ee036c03c416b839a1dba099c133026a087206dc28b10e90206040880480830b2c3e087230d96008c03f87a70fd203ec03284210872052c3ac80410fc6011440a82d10fd60c341b7832f01b6042c32e40db82961d64022807f095601f40e3808c80831c8c011807f0f4e03ec03284270892109420e842108f210a4227814b0eb2196c32f803101b602540d9816b00420104021876b00a2130c0bd818101d21f4c123821d019a0ca418681c70336092403d81e3076a0e3418a83810fd60bb4166476b816a013c3b5416b8e4606cc04a802300fe1e9c07d8065084e1124214844f02961d640ae88af02d603a402784c380fe1e9c085813102920dbc3f540db80620afc391802300fe1e9c07d8065084a1074210843d0852113c0a5875900be1e0c08483350366130c02881810fa6216400c80db02ba08d40e381a090b3023c0098659814207f40b644c3816a013c26142cb8f821b2c3f48723004601fc3d380fb00ca109c2248421087a10a4227814b0eb20b2c3f18045102a1fac1b781b30cb20254010815d115e05b407481fd0216027c05a81488cb31c8c03f87a701f61e0c084865885971c8c011807f0f4e03ec0328425083a108423c8429106e00c4435805302f602d40d98329061a0b2c1c0839107420e3232ec2f306b1196603f87a706de043c1888149011e2162188c10f066e035a181c12f10c90a1618c88b0831f118c24d830f031e0cc41a3414b8e4601fc3d387e901f621f4391807f0f4e1fa407d88730fc6196432e8421084e10b421c8449094222cc01f88150fd60bd408a836f065e228c1ac835b00e605240a58347006a00cc14282270606118c24d831091671084216807f0f4e21cc3f186cb0056228c3f5831905ee01bc08588b186f20d8a14fc335021a0a7c06b40c9819200ea439c72310e601fc3d387230fd2227c3c1803701f60194210842d11460bc4037810b012a03a404a87eb0cb6197c4508876915f06cc04a80650852113c32d865f02ba05b40fe809f048e058c456c0cd017f02fc10e48ab821601ba454c8a30292112421940bd817a0872453c0490439229617b806e91470bd408a806e91430c54185489f806e0bc408680ed113b01bc3fd8064913700ac0294899834a019a44bc1c3033522560d181989127108c03344c38986028a448c4870951223e12480e690e30bd4438488b834a0604445886a8cc7214c331884e911b047c03e488191020192445c66310a52206212841d00a521c608c806e90cf1fec3fe482986fe104a3fbc42100d513fe1bf84eb88261044272c3dd07f5132e0dd81d6892f01dc020821c810b0bdc0424441866a036a20bc42b00c901fe03f8722875f031c1bec37f06590cfe216806e853f1104219806e82af031c1bf8156830f006c02b415586320b3a042c02b101501fe042807f05e60bdc3f581290eb101fe03f8085074a0bdc3e984970eb10216042842100fe0e943e988710fed021603f83a50fa6021408587e9085a05542728759023e0cfc3c1415580be223444580f50f05021603f83a50fa6061c03f83a50fa621c43fb87e9099610a441b8871072a1d6403f83a50fa61fa41f183e509d60f84210842d08561f4c15d83a100be04ec32c865d09b60704042848b05860b041d78417053e13fc2798155082502161f0832f0fd60df4209407f810a1d64433882900fd219e042875910e21fa403f810b023e1e0c07a833f084201a219fc7e901ea017c42f407f810a1d640c387d3035a0cfc429807f0d950cfe042833e90870e0418682cc867f10a441b8759030e1f4c0d68390830f020c0e3807a82e701140dd807c810b0bdc04240d9866a036208ec101108503161c082cc810b1fa402f80c5021605cc04287d3035a06f4033806900e60024217882f090e0cfc1c9408582e6196c32f886701ea1e0c090811d10e2) (ReplayFast.packedGroup 6 0xe8c16b81b30f4d26b60bd838493571bdc031833512d526a601883ab06460cb418680b5059a01441c0817b0719269e0db88da934b12d44bd44b7896e25ea4d1c70306e61caa4d0c709065e1c1a4cfc37306da1c224cec0fb126d266e07680fb0f1526660db819a904722ec03346a1904603ec07686a091b309ac04f44b3821a12cc46c461181ea0f1201ec98b007a0e12192c37b0649183e3078611076922fe2168479117d265e080809a932b043446c482390461aba4c9c0970769264608a876e81930164064805c931f1e2c07e878c81c70414071498d832224a24c5c3c9071922fe3fe8397117d25c60fa8970931311e421044978756125a432c1c709ad201615b8410892f0ac40f241e787560ac40f34367823e03a215ac1f703f20682094c3ab03cd02ee041883903960dec0948367100a010c05d8497056a21924c3c083038e20e24c2c9650969260e05d832a930300bc34b497f85d6250a45ac123020622d24bec3a3072525ee1d1839092f3019c211848f085220dc1d582bb074623741c9836b07c2104a112c0ff044925de085882087830f041e1839a87f30fe42084975906621724b9c3a305d2250a49dc2f3129d243e1b7890e91430dfc20843f381262282176c2ed12750dd61d1805f00ce10a42108423098a231c247839b069e0c0213cc3f304f20dd2466c38103760e76174839c8f4f1e9c4664971845e08724b7c2030145132e179893a8883132c45943c7861a042c220436787960f1c1b3496d840608ca1a4c3e901ee0d2243ec2e710f925ae177841492d30bbc24348a1812a04da04bc0971141259e1c082d292cb018c4b2489186da1ac219bc063066e22444a74965866a231a4b1c1fb03ea027a4b0c3730fc1257e00288d892bb10fc46c495b86360ca24acc30d0651218e08280e681bf00e440d40af815e037a0b9c10b02e506ae0d5886290e70e94439431f8126025c18f48fb80c60cd447788c70919130624988ee873f123c26088dd11f60e7a4abc09901d123ee1f888fa92ab02d4194495381a6206a4a8c8370729253e087894d866e0d624a5c1db105e115249dc0631275037e14480df026d252646b88e2928f03e407f87b0928b240c0844125866a03d41a440db81060114255812501b50b561e483cb008a0b52351c335065e1a8a4a1c7a705fd25061e482d4927f0bbc163493d85ce24ee19b8414927307ec0fb80e6926f1e5c07a876682b30dfc0ac493586d6104a499c3a71265238e1b888e292670ba41804931820e047c45a492f891e2392496c8bb00c920e6094807a892f20e424b492b879602c410e48e188c21232464c83311dd08061298200844b06d447041d5844a075226ec2f509b90a7e078829e910b018c442485f80c6217a266c2eb0999035e07a80d6879f0edc1e7418d874a0632420c05f1081098e0da8262895f06d44644309835a12ba048c1f3012107fe160830883db07b40ff48bf85e222fa47fc28111fd08ee140823a815b02b409c4929807e206a493c3a507391106197835886b70e641ad41ef81ea07cc0f78440916b025445a492586f2091a491c0c30115098e0f781ed01fe0fa4131492185ca0b5c164491f836e08f40e28198923b08f40ce491b837a204a48cc0bd00b5245e0d6891591de20cc47e491388ea119a0f5c18903d524161738904922300ac451490f865e0d22486c8d707a1242e0c08054910f0c640aa888706cd242617483a305fd241e15f832f05da10523f4c2eb0fd21f4a482c37105f912b608a82f506de0cbc2564903812a03a2192c3190649240617a806e83c70cbc0f14769834a01aa1d6c3d507d503be0778768845b08b41df4035850200d2100c46f08ca11cc22e8201075a08e2413c3bd0401134e175833f867e2172242c3eb090a134a06bc33501ae209c03448ff87b20fca01ac3d906a60fca019c033006a083a407c1db101e01a2256c4ad06b123f607d806891f70dac1b248f983ae08940ec48f7835203fc0344899804e226247ac181034a076a45ac24101c100be08288b4805b00b401748f3830223c604281bd0f0915a617a85688f0b1e140eb48ef86e60c0202ac03105ae01541e847578eae0d22476c033022201ba475c0cb00b912b6256843700dd015620f805491d303a400f8198902306f4408806891cf041425d40d781ea035a406c80d00d123961b688e385ce0c02470c3e91079237e08984e291bb0ba41d1830091b709040ce44ed89da0fca46cc33501e2035a07ec0fd06de0cbc43648d7896e0e42164c031059123560d68066882f0d2420b84a4868f03ec1a38068914f011c45348d3878a108240bc0f3078916be40b80528b5b032c196402f805e117a2d4c01f013d15ae02282d08ad30464271456783ea15a42b585ad04b2159a2b5c56904ae09542b5456983ee07d42d785a904be15a2468c2eb00e10f1621e842d05ea0f12365c6cb09a112be0da81b30f6909e641584ae83ab07540b88278919f0bac03944c38776130a270c46509c1233617282fe919700ac02a48c981e601a2463c2e9082923161d48300867f00ac19f8420918706b41d2839286c7042c1b14347901a0d1a460c32f05ce121a45fc037059122f607681ad00d122e6211842d11720192263c42b098d20f641e806a917720cc18048b9800201ba45bc24101ce007c0cf42c780620b1a45ac0950482))) (q (ReplayFast.packedGroup 6 0x10a441b897c83fb18c405780cd03ee07d42a2824d0a7d03361b9864e815f022c0468043807220fa00bc0a7002e02bc06681fd13460e8c174872b11de12542258491083a123c41785fb01021a041c7870f004a0eac0218379068a170a0fec3a305d202040fe86d101f6210447786c9091e123447384230d3a11dc03241fd87460ba423d81cb8f9207260d985f51111033605780170746029c0e4872d11c6123c246849f0e5603f439080cd005e1bd20e4c3a30102072436988e3091e108c44486b683930e8c174847b0fe6238c247842311121f22066c0f1062102be0228815002e03340e4804505a60e042b5883f05aa0e8c17488dd091e124c41784c5073a0e6c0dd83f109ae02c41c183a3062e0e1c1c4838f12f60ed41f081a307be0794057828912e204dc06e80a0819b011440a80cc82bb259434b40cd810203340ae848f0846222435e86bb06e20cbc21d40cd87460ba423d804505a60e0c2b5883f063a0e1c06681cb11ba123c211885d111203b43ba41cb85aa0dac1a640cd8ad60c74022883f05aa025417780cd013a0cb4075836b0395002e0058011118d072e4ba88dc82bb011416a83a301022374471836b0bba0b4c1d5856b0706072c18e82b6802f005c053815d0e52020436780230cce07f402088e70f0e03b40328425084e1074224804283fb1ca404086cf004603e40da8065085220dc40487ee80870de41d58323065a02d4021810b06c221a40a34017814e057439480a70fe2128c04086cf0046017c0fe80410f8e1fbc0d9885901f60cbc2148421082a113c18880170f0e0254082865883fb1fc40fe87ee82bb02040ae8683062a0c8404086d705e602042b586d5061a0a8c017869e8643010418a80810dae1b540fec1b501f2017c07e849d094a078c215800900d505760ae81fc862310f42658015062107f602288150e5e1cc42b582f3061a0a8c37b802f0e2207f402042a386de043c19b894f002a25742544245812a091443141fd81fa0fa40d887a883bb04c4432416d83ba12aa0aec315004605744cd8065085210842138837087212842b58317008a0b4c1c4883f05aa0e0c1c383b50ad60c5c18e830d05aa05b402081fd06420adc426840d07ee25b410e41fd8ad60c7416a832d019a087415181ca82db0b540da898f072a0adc1f481cb0fea0dac49d415d8ad60c5c18e804505a620fc16a8095004205740bb82ef076a03340e3802f0492223c04f819d008203ac0fe81a300ca10a441b844f072a05b41f487ca88f7232442c44778012259221dc04505a60e042b5830d07460ba4249848d098a10e41ce817306b107760f084d683930dcc1b8873280870eac0e48029008626b402841c980fa07740e48384869b0adc0e5c4eb0822072c14784d682cb05944bd42ef860608740e5807c81730adc27540a7810202fc05386790d5a0afc05c86a5004e06cc357802f0d2a1a844b287f68173020405f80a70d52020405f80a70cf21ab41d186a5004e089435740a7817e02e401182ef05ae029c1a682d700460e8c25c8477005e24da1a6c4b9036a1e42177c0b90046017c05f82bf0f2a06cc1a68041005e1ec43b682ef01ea25ac3fb434d8366008c3d8894705fb0fa403582fb92a210a2177c32f066a1ecc473876c817302fc17782bf0e0a0b5c37e83a305fa1c04017870701721bb4031896512d2123423d82fb127e0dac186832285fb0e8c0d8870707d225f441b849307a102e638389a1066a239c37640a78046017c16b803105de0afc40f8067084210942118479083a123c49f805305fa029c115841501720c1c1a6843b09320c3a121c02312e502fe05f824305de0afc2608081074616a425d85f5885220dc4bd44c181021a141d1867b098206c433f802f11f619da260c3a309820e42121c081048516a60da81b30d761ad447d89808977019c47e80270d750c2e0d8867a84871a0c36a80fb0d72009c02f8081057e06cc0358429084220dc4b58907066a1b5c34f84bb020a202402040c58846123c46e40bf85de031418582d710b6090c16b82ef10b6008c05f84b9836625ca05fc6410c860e8c23b80eb038e02fa121c02305ae1e9c12187c28617031418582d71212124420e848d018a0b5c23c893f061a00c415f84b90e2600bc4d7430b85ae24242468479127e0c34247882f057e0c2a25cc02512aa014a185c3a312f60e3c0d181c7056a066c0ce801f061612e439285f512ca0ed412486f2897306c41f4871288370e8c4864243836a25ca062c41b018a008c02f82ef057e071c0db802f056a06744cd82350486019421084b9110a241c31389930f1912e6337878b076a132c04b87f4818b106c02080f90046017c15f81b500ca10844b583ab01890d560a28050818b10a441b84270892109420e842108f2113c01882ef057e0e541f487cb13520dac1bc87f505da1e2c04a84b90ed601440a4817b06aa03141c644b9884a10742108479006224fc0298497861a255220dc031057e17fc2fe81c70e22009425c81b7005e1bdc031872f066a25a420d849702f6014405a80bf1332067413385a889731c4402081b10e5e01041f485fd0bfe0afc1ca84b50972128407e8731012e0ed44d584bb026209244a249af92ca1bba05fc1b71332067400f8163047a028404e8203017d21f6460848f10f9077603e81dd00ed130641b84c08f4f) (q (ReplayFast.packedGroup 6 0x249a2e2c2bf12d5170e07a82f7021a217c210883b0002001414f45af8852151641b8390829f053c2d78726829f01041d180410e4e053c2a287d705d2170c0338423091e21bc18087ed06e61eaa2e1c727004e1f122a2c727035a01043e284b38bea2262222c48f0966123208dc4450235053e0a7872688f70bfc20f889a829f16bc02083a308f61b340118067085220dc0a785450f56005c04345458082150e2d4897c829f1b34011806708f60224211848f0d9a01041e887e70fae023421484c5106e0bbc1c082e9118623741ce839b07c20dac0dd83f1029e135a23dc6cd00821c9c23d85430fad11ee39380230fda15143ad804105d60e8c23d87ab0b5e16a442445af83661f122d4c3e10aab0aec2a4c3ab10511516393804107460ba43f6847b0f5615142a487d68aa7123c19d88dc8a930104011887b0f8a1e9c3f345458082150e1d181ad0082008c0338423091e0f443f38421085a10a426280850eb6011445988cd05a514fe17282d70b5d0b8e17188008a7b200441884be8a7710a441b8800899f0bdc2674539884210b408687228a6f219c44c452b89061362269c78500e1133604180a689830e9c216848d11dd12ce21f842d0965016601f82d307120162252c3a50355128e1d488ef091e20bc0d5446d8ff223f221ac0f510b9106e011806a876700e403e4367821a1dba17dc2fb00d101e603c828b00ed0d861ec823886ab03d4032434d85ae0b9442d432180562402121c2430c160e8c25181651151090e1d18027036625fc0e882430b8d0bbe02282d2856b07dc0fd8366818707d40fd80c3132d048e0fb81fb024500b6016846e81c307dc0fd80e083a302bc06189628247048c074414183ee07ec08f80e18206038209cc1a3038e0662057c141008602bc0e881ad03ea07ec09c848f084601a407580a08273050409c82a3808a20fa09cc1390c7a04e405788af0b9904e605783a903a22264211848f056a04e417288af0602172c1b985da82730a8c0a080af03a60ad404688b30422085c0ca81d11132108c2478425083a10a422b8027035a0ea431981390baa238c0ed866b06f201e4295802906a90ad602181408547050402180af03a20ea40dd881303022264211848f0b960ba447785da83a302bc0a083a9008617140e881bb03da17b4012818103ae015422985f908c201144b3839c83db069c2f641d18282010c0fc81f7112a02bc0e98141011a1714459841b0bf105060a0816583760ad20a0c0af03a60a8c0d1808b042e08540fb81f507520c840a082ef03b2075c0e885370a7209340f688990ff205920a0c34d11ba02bc0e982a303460ea41908141091e108c44c860a869b02bc0e982a303460ea4190814106e6186a0a0c2eb069a133403984290846115c24781d902820c021a6c42f086a10b42118457091a01a40ec814306010c8605783a90bce177c175832100e610b424688ef0c050c862ef810d06990bbe229842d08aa108c2f384cd0c1107b60f6853a84b7096c2c042a3842e08540fc81f703a2066209cc5d5030218f2057c0af05460bbc09c85df02720ecc1d88321131a183c1b0848f07460b94477861a86c304e421188890c150c8609c85df0b8e186c011832100ce108c24783ac864306cc305413985d60d8409c810d01da134c23684a509820c840328001000a0a7c2ed44c1819a12ee0d9863c894b0bac1b08139006e227c0028027053e190224ac48f11721232236c361027203b403482eb021a108421684a300dd0c8609c810d06c203b421082eb085a01bc014876f078a134c2ea88150bb90c46075893882730d8409c8311006e0c842528423091e11b2190c2eb03ee07ec49c80eb00d21084216832086230d840da81b30c3a18ec082893882730d8424a81390b920c440d9861c86230bac4298423091e0e8c4778628827312541b082eb042a086449c80eb09761084211842d091e0c442ea84c1005214c440a81388a6307dc0fd80e8898307dc0fd83208623134c08583ad062112ee075885d00d204140da85d2892b0d8424a8421094a24e40758065004e033431e44a59112187224ac42d05d607dc0fd84a300de042c0668494894700a441f449581d2188a236c629075b0dcc46e436186c20d343018373075a10b41c743ad85d61dbc27183ac86c30bac301836106e60e3a225c2eb00c2197a21dc2eb021a138c217802b00c20cd414f8015090d0eb62e280cd0bf10e3e24688dc86c310b421e84b2869b042c0fb81fb01d2178219bc10b12050c86100806e862307dc0fd80e90c510bbe2f381c90c590a8e05782a30102172c0fa81fb0bce008c41f8029008a18cc16b8963014202d407588808547005c057c83f0c620a8c06685d1015e194c01480450c1a228c21784230c9e21642f842a38c920a8c16b82ee85470a8c177c1fd0ba10a8e32780af0ca60b9c318885b0be10a26126881d08d9080608580e883fb032c4b140cd807e20fa057c3790c6202bc0fe80cd0401094e1de83ac8403085410882bd049617c4318825304d20802129c52301f6193a100c1f50a7e14c40d981ed0aa507f631885f1015e07dc0fa81fd0c8e094c327837301f6151429f852304ee0884144855504e214c4100846c851307d429f822103ee151423683bd1039094e066854883fb18c42f880af03ee07d407c81fd0a8614f4129825700d2) (ReplayFast.packedGroup 6 0x7d40fd80c7013505060a08603028603ac0b741418762092c1f783e9035612d44208141015e04042f0896503721452070c3a10c9602bc0708391096a050c080864f0be2187c23b82248287092c1d883ef028306e42b340e18c9602bc1ad82b30c9e041c32581f703ea09d41f0897d096a12f441b842b092617c402f806700d22374004833d118d00d60fb81f50286192c057803506b60acc327814d04ea0f844be84b5085a192c05785f102ca03d430f814101860384405860d0ba2042c190865282cb07dc0fa85610ab61574109855e829b08ac1ad41438742050c0a68165006b092c0dc81f703ea15e42bb824d04ae00d42bd416582ca08a211cc5c5084108a6114863b0457041c05742298452204c2f94229902603ac05781030566180c2f082e900c60cd4057813b03ae1154229882f090e217c1c9850b079e143a0a6c14d03ee07d412782a1006a08a412b82590ab508a60fb81f50b02097c2ae414d83ee07d40a682290b1a16042ae8401080a10242ca85910b26163c1e983bb09860d0c2424229829a08a4115823b0472081c140845b0b3210042d2423b87420f8420283fd0726142c284859d0b3212d411d84c3127a13a211cc14d045208ac11c88190b3508e620083611032169a115c46708d211d427384c30b3210142cc85610b46102412983430b3d08a60fa85830ab6100420284090b16161c2c4858507b20a041db8343047213841f5414d815e04ec0fb81f5029a160413b858704520a742398475077d0536057813b074208840a68277053a11cc237847508ca20ac261822b07c20ff41c9850d0a1e169425a823b127a23fa115c8190b45053614880af0276085c10a8211043207dc0fa855d029a164c13a866103ee02bc1a1837f0b1d053611083fd04b9050e1d081f703ea0534148822b028604ec128824f008209d433683fd072612d412a822104b609762ca859109aa22c212dc22104ee0a74239846f08ea20ac261850d0a1e16940f188fe84ab07dc0fa85050a0e16042c3858b03c608a4458882d11fd093e0fb81f504aa093c12d425583ee07d42ad824d0ab909461d8810700820fbc1284143845605341d085d5052e0a640a18393097a10ac07580690bf9050e020829103ee07d413a840307fa19b412a814306de15842ad855d0aca13a426142558b0a116c2cf422b829a095411581f704d217541bf858f04ee0972134c1f703ea08ac14982990cda0f8c13484670472160422d859084d307d422e8475077e209c2c3425d83ee07d42c785850b3e0f5436584c284ab053414881f703ea0f84115804104ea03ac1d083b1042a0dac20783fb020e04142fe85d50c4a19b402f8811117a0cec30a8421062a1714332414d829a097402081f504aa07dc0fa840108120a0c2bb85810b0a161c2c5826907aa0edc13c855a850707dc1de82230afe16442cf85a504d20f542b0827986860df41f5425d83ea097420285890446168a12ec1f504ab160c2cc82238446116a0a6c25d03ee07d401a85830b1a142c2cd85090b32100c1fe83bb0b2e1674319834f06a221ca01ac24b042a08440fb81f50802101420482bd0b4e164c2c485a30b420954261856309a2053441580350ae909761258215042207dc0fa83e907ce09742008409057a04ec141825704be16542c7855d029a09e42b942838b0a161c1bb83cc84bb07dc0fa858304ae1632128c1f703ea1e24115c1f703ea094412e8580830b192c2fe86650c7e14dc30a417185fe22a41a98055091a05c4115842d030a01bc2288283014a117a258c7a30c6a1e821dcc3b9079911ee2b6856f068215c21bbc4b106ed0d4e175847a850f06b40d3871284f30f4c1a9828704f118d61b7836d0f3d18ce1e684e989d223fa318c0a70e05102e1d5840a889706d41f482fa86fb13841b0435b86b60ebc3cd436392ca26921adc7d500820dcc38b88dd091e1ed421188888657045419782eb06e610bc24784a900e60d6c47742df885a0d8c037428985d6043414f806f002a112c217427f822a133a0f7c27f084a1074210847906d60a24011863106fa07bc17282d700620b1c029830d065507be2108429106e1f441d482df03dd18c61b6814f06d6091a1bec2890046109420e842108f20dcc1b582e9065a26a406387a4851310841b6814f06e60dac19a806306fa0a24318865d10de17143d2463188420cd403183230b8a0c64364437d85d210a441b842103df07bc461428986e61afc3cd80cf819e0df213fc37306d603d40348435111206b413f85ad0d7d09fe3c8886f0d6907be4b2836d029e0dac07a8009057e0b0c160806508521084262843d0746217c44281ef021609fc44383e307ca195c43f416f8bea01a20b4c02500a1001e0b7800702d1084e11483bb0511065610d821303290e3e463838e8c5b06ec1ce44b7896e237229fc0310a7d03a60d0801f01d1189e1618161003113961aa80f511a50a3614684e48c1f09240d0445b8776116c26144d589aa130a305c9050ffe228a304c8a30ffe238a2fcc0250302201a2f3c03f00b5094e12b8252817f04ec05f42ed857e0bb206dc2d501b5063617b818c85970254165436185020d822eac0af0c690cae05a832a89830aec4144325818e0c9225fc2e5098212fa2e9c421085a196a08ec0c70239172e17a8061085a105400888a2873b0e8c1ce45c785e6)))) (q (q (ReplayFast.packedGroup 6 0x1ff447688df12420b1c46583c302ea060c231849b061e0c1c2e241ed8cfe0d6c0f6870c811f125c04741ed83ea107c14140df80c6197a02ac0df0f5e1c0c02a86ab03da0e8c420811b0f4907b606f879d01be1c0c0d6805502ca1aaa0d5c8430651046e08d81ec81bf06ac06f803d83220eac01e41d78c1e0ed20e0c19103c2070c1c2411b8322206c00e8255023506ae02a86790d4a06ac357418b8196061c04e40df81be070406f80550326062a0e0c7a10f1e06ae1d1805f004e06cc44488490842108c2a985c4832706b40b2c1650b59062e3528171835a12ca0b5c0f5014104ce1b585ac81bf1bfc1d485e50dfa069c06f80e10db9037e02a86790dfe1bf40d58039034e0ea42f582bf015e1c1c0e080df02f6062c0c9813300fa06ec0cb816b03ae255c0b88452826717ac0578303026602843848965091a23920e0c707007217ac0578851038224640c980d304b20d8c050425984820c0c4ab41c1847a073c0ce41ab8dfe1c041d482e5057e1c1c0d584b5106e20bc4b2849301422314055813102a7097c0dd83b28237064401ec03d103501560a9829d05ae09b408d82d704b224242f485e500aa1c1a08dc2590db902ae4cf870680ab018401282e505ae0afc247848d085a11e445f87fd0ede0b1c02a81bf038202ac0c1848703c6083c19a811a82e3259405041538dfa0a74317862b02a6074c1368739004600c417282d7074605c2136c26d02a70a7401882e505ae0ad401281530dfe06cc3318943050208ee0bd83a107020e320a9c02502a6060411d8054856b1e3c457848f0846137c37e42a181fe21b214ec7930e0607ce0d981f2853306b40f9426d84da18c405381b30f2509b631881f38bea214a010c095004107c60f881f30031081613682048527046417a80f51139001601b82f1053e001444f423184620812123c227048e1322141c2d70bf104e602f8139118d099613280ed0ef9099641a80a083430684132819a850324844c48852833306c40cc427981f206d403440e181c20e4213ac8e10739094e07d825284e7009c44e4269806e12b212fc3a3073d09761d188fa84b7262c1c24259804e12e200bc13b002d095e08c80a084ab07844cc4253822a2272128c3350b89093e1d3894284570dcc115424d807e0b42005c3a5001625f2123c0a504f6117a121c3c902f2087211dc3a90dfd08be03088c1065508ae1758445060108a614b80f9101d08661d786a0842f0bac411421591762262109c8d510662312108c42d082a004432d420187960f2416741fb8ba623520fcc8d9013907de1028231045e15ea0fac2e505ae1f4a0f6c19111d507460d68801096a12f4216842b0cb6000446a4199834e0d6a0c6c1a7030b0604091416586d612da0a9c2d71115053603c813682730cec4614123874a23c2070c3a90015033629d8898818706cc42940a18eda1bb40e4876680cf0bdc2454033831a00cc0e8863f03b20204336805f004e019c31280f5066a033433281b30245019e30a866d03ee030c06685d50cca20ec210842d066e1dba019c18d014207e40fb8139031a07640f680a101c200cc2e68067085213140a6863d05ae25ca0a6c0af0106011445982d3028706ec092c381073900ce0c681d903da028407080af01060ad409280670842108c24781c710f620e401982ed10d61772019c05f006619ac1d184fd127904962e480af10f61e9c31140e183b207e40fb85d70046071c0cc81a300ce050c0a68421056a18940e3887b1072038433241238b8a1fda070c2ed0ce102860c6821103b2028407085d70c2a048c338802303ee07ec0c28067084210b4100832081c307640f6831103ee07ec0738065085220dc08181650a8502860c682110426038407581f503f60282070c18d03b207b4032842101c2054c092818d03b2090c07081530bb60b5c33440e183b2090c07085db05ae19a407081d903da01942108125864a186c33983c50c51038615781f703ea04941f080e0824b07640f68065084e128421488370486085c16b8125042a1872092c1d9024a0dac1b6897d036612ec1238644842f07b40328429106e173410ac1b312f9054e0ec81ed03b205940328429106e090c0a9862103df0fa44be4153866a0ec41f7803303ee07d42d4841706d60be40f7847b0ab216f42df824d02a61702109c2110bae185431281d9004619b41aa84210762084c1f782bb00820fa407a833500be07d417b8885082a145c1268518842707d40fd8107014108460ec80af0bae185410885d5015e1894336853910b1084605786150bae00ac2ea8531021619b442c8421085a22920f6c023004e17320ecc5fd075e02ba0c6c6390be2072432540338756063431c818d075600cc0d985f0831b06340f68032831b06b401941858c7e06cc2fe416582ca06cc0da863a82cb17b40d885f2829b020c0a1c0170ba90506253885281c306dc1394033875600ca01ac1bd05ee134a019c38b0069002e17484b508c20f0425e8459085a06f40c6865b00e6076447c827d00160d5c01983d709d9026e17483c1085a06f40c6865b00e6076447c83d304fa002c1ab803309d900d60708035013605042eb80df0286220c49185e6828718540de81848283060431f409b874203840578217042a084410c8141013603ac08381010cc217cc31081ef00d220cc499409b815e) (q (ReplayFast.packedGroup 6 0xe40fc82ef05aa08de2b58383063a0a0c06941f9830a16cc0fbc0cb06520c7c0fc4197830a120c26c81f7046e010c1778383007e0b542b5831d01a60a0c0dc8196846f022c2998557043f0efc1e684c3076e087c2a082050ab107de04d832f03ee0dbc3ca870504a6226402f823883ef120c26c818503ee01040dc83e90b6e16ec20385b90b620a541df41f7890613640c2819981960ca418f81f9032f16e41dc85b4830b069c0d6871082ff0acc42688288017124c005848c81370ebc04d4139834612da058c1bd0739026e13680b10f461c7c17483a30fc224540d987bc8017002c22b84c501350356100824d10960c5c1c1884d08260a94156824e816309b41d4817f011a13f405881f70752069c06a81390332061434341398272267c3994139913210a42108837085a04e404286d881ab1d943a186eb05d22452058c26d02fe009404683a9015e0a04022856b05de22cc2558079070602c409b892b01aa07dc2ab821f034e14cc0dc819704960ab42a3854b04ee08dc48983be85030ea417480550fe6245c396417f84da0a040fb817f0513022c02c41f787521e643e7871505d2245a0bfc26d05020bbc1c1856b05aa00fc162804b075202bc0d3831d01a60a0c0a781b90b6616e416d848309b20efc261829502fe07dc2d54283862e0b5442682a5081a0fdc1da42818752015401287f30e5a06b4138c5af11f909b61d787f50fbe1cc43d98269835a14ec47e425f8116154212ec0ff01c10666013819884b30d1429240e58206039204dc3a5013508a617383748423018410841a9835208a212bc2e904b9019e030806684ab095407f80f70de90956390878101ea1f92129c0550f59093e01f824184820912123c4b106e22582122c8a70eb20872120c3cb1281039e04a80e6847b0dc4357423b86e62242117c13f048d07d602288b3111a02320acc2bb02b106ae083896e829b00ac1294077829a01da0ccc1a5042d046e08a825681a7034c48c411186aa20ec05040e9866a0d22047c7c302ca1dd2012c2c5011e009205fc3ab01d1023e0cc808f069a072405f885d04f203b43e1802f0ee902fe01882d705ca1084212842308f2107424782c9109e08ec17f408f822207240cc808f017e04ec057811b01f600140d585cf0d2e025c1da824508961ad20d5c2c50079046e01b82c50d7606ac13c811b0f8506ae0c882e5084211e41d581aa817f0b140fa822f017e1a2a117c37301022374247842304f2046c3a2408f845e023c35e87cf01f600143bb81650896053a047c991086211f401b860907420b9404786bb032206aa047c0fb011d06ae1c680cb035508be02f82bf03ea0dcc117832f071d08be3a680810d7907d63a580810d75023e01b808e81d303a426041ed857613fa0e0c203013d044616281110049067e460892e822304440cf81c90f760b14359834d031d067e08881c90f760e8c420835b05ca0afc16283af00aa09740b2877082e3108402f89068223067c0b88111033d054e1b980fb1259044608881ad074e0b9416281ed075e015448a86bb03ea1f3c06581c106520cb4211835f02a507d60d6894883db07b408881930d1507b60d6853c838306b413c88bd11fa1f0c3e788e70ee9044617282d7004604420cfc2c5004b0ebc0124199858a063e1d78054822306b412740e987de0aec1d583dd11410386197836d0eae2392059c37300a90096012805501c202cc0748055022200dc1448373057e063c11788dd0d0e1bec303848f105e067c0f7814e831f0154088803705120dcc05788dd091e1234417842d03de1dbc3fe810b037606640c783690381063e2f186f3036e26640ce801d02c608f40c741998cee269c33f40e985ca0e8c477848f091a10b43b787fd021606ec4178037051212fc3788199048203a20ebc271082504ce0db824111d102ce0128055006e03841448373057e02bc2f786ef045e237438a848d085a1dbc08580b281c31c4c0128055074607b434283a300aa00dc30487330c0a02bc070871d026607060c888eb1036025c0e0801d03ad04ce37c8367085a123409988dc81c30e8c300828701c107b612a83d0811f023c134416581960254082809c8167025c43b8902804b02cc01281650dbe01541b988dd091e20bc0f7802f0dc5067e12081b711b6067c0e0880282cb015436d82e5057e0972012c0250102015405981650e1607b4040837311ba123c417802f033107b6040805505ca0afc12e86f082cb02cc02a816506e60b9425181f1005e1c320b2c05501660dcc17288c5091e20bc1d482bf04ba1bbc0d38390804b0154059837305ca059433a80250dbd059602a80b3014e0dcc17281650cfa1c2c012c2d703ea0094246853f08f202d44ac82c682cb023417284a303da0dcc17288c5091a05940f8c1a7096d059617282bf0cf60b5c12e84f50dde078c47387148167015437480b30d0a020438e828702c902ce38986e9004a005c1d1890b0e39026648c80bd01a60c6c04c80b2831f02bc05e891912b6034a0bac3e911de2154247413d87461822089c2a707f104460fa848d085a1ff423c892102ea0f0c16b82e5058e124420e848f093e1fa40888113006e182c0308373057e0094465889b03e2060c09e818e83df06c40f74199833207bc1ad425585ae00dc305802500c20b9415f848d092210b423c81f1083a) (ReplayFast.packedGroup 6 0x3a40378023010e0ba41d1814302a61e440d980c31092085c215833b075613f4033406f85d201bc36e86e3074605d40d886de80df0e8c01582e900de1c044778609091a047c0a7406f87460ba4037881502aa0c6400e8381022605d447781a30926066c262862c822701bc17486fd03de12d41bc82de80df0ba44cf88dd091e1234417842d03de01bc37e81150e2903a605f804780ae0ebc04380330252011c36e83a305d223bc2478373075613ec27e855111820de43754047808e00ac17483a311de123421680e900e1011e2f581b7025623741b5899f102a0eac1588047022607aa095c1b700560ba4246842d00e206ec0f3412985d20e8c0118153025206dc095873882530ba41d18128825706cc1d58532825300ac01181530f8206cc01780a1133a0a4c496889d0f320dac4bb411f885a22ac14240e9837603960db81e680f70eac03d4083812a05a203dc0e503d9012640a831906f6080402481970256260a02bc08305ae04cc26680a7057e00cc02b80e9074602ec08f887d029e071c03d87150df626140f7411f8756146a074c083026604a40534083806604cc02b8033002e015404180bb0e5a0db40e3807b0e1e1bd4094872103de0ae4074407b823e01ea02bc01700aa008c0a183a305d206a401280bb029e0db402b892d01d621120d4c01700aa04a61578083038e06dc09441338352009437283a305d20ebc02a88ef091a10b4247882f004a00ac21d806f11a2042c0dd86f502661c3c0f7872083530e8c174802302a6063a0cbc37b1041039e0da80e680ef011418e831900ed05e619785ca82e306cc4bc4165874621020a1c3a3044904f6012872a824706cc0138889042e108c3a9892f0ea9043e0bd891a818b0bac44e409b804e1da202bc36d04aa24b2009c32f01fa172c24e4005800e026c00283af00261bfc1b88057011a1c741d1832f0245015e37f837105ce009438c83a30602123421c8493098a1c7402b814302e5004e1d7809b000a03140038013011a059402f824702e2043c022856b063a00bc03b410f821e1b143a9802b027905c63d0832f074613f41c74165804a1f6c02a810f8746000a009c3af000a026c0628007006605c401c80130ad60c7417782d50072065a001c0fb06e20b9c001892c8027015401287db02ca206c3bc817b021e004c3db41718116016401282e700aa1d3c1b881150fb603ec24a88dc81ab1cd43b881b3004e07e2002c3af0136001c06280050fba1c6c3cf86c310b2108421689110ea20234326803301aa1f6425588b30ad60bbc1458179063a090c1f988ad03810356361879f0e361f740b88858800b06a402c87dd0f3e1c6c3ec80d50ea200140b2877a8353022c06ac0390fba1e7c38d816510361dec0bd810f0f72004e0d9801301ad0316003809b075e07dc12380c50e3a091c06a40c586b606a43d080c504f10356197835b0e1606e41d181b101a907e61d1821683ef0d6c3ee871b0f3e0cbc184836f01cd06a6184832f06da039a0ccc3e904b9050e0a182ee832b205c21084ae824713f4091418591ca123419782e70421053619782e707522394108848c824713ec1c740d58a2614441c7403185ea00c2047c9290712212a018c0230299000e0018009033d001e003809b075e023c0188055004a1c3c0d38371096d00c6018808f075e001c04d8707050e0ea44a44031811e0ebc09180070752026c02b809b065e001c1b683a90ad60bbc186838111ca00c42464057811602ac02b825e811f0ebc00383a901360b9c0d68025011e01541b88915042a1f22047c3af02460a2409182ef0702026c00383af035a061406a8423113201a43cb80ed01f2023a06ac1ad015e0ea4173848f11c623143cb836b004e03540dc8513045106160d683a905ce0db448a88e5042a123c211806911ee26740b287908247001c04d83af024600941d4808d09f6061402a88e3091a06643954185875213ec0c2867911c612340cc8684830b0ea427d82e701562314249848d098a10b40c28911032a0bbc45983810376171a0cac1990dd106160cc870681570dc40554123800e0ebc046809b075206b409182e702fe085435289150d75048e1d482e709be008c214821308ae0dac1b683710f2e060447a852d0522048a0bfc36d047905ce2b583c709ad05a6083884682470654275412188260a3420840e781fe203415040e5824208fc07240cf8492039a018c2f3087211841ac81730b8d001e0c28007058a033c04d803102d217f438885ff03020e9409186e705de15ac1c18317063a06a4046837f055205fc27581b9032a15f20d4c5570a9a14cc10f852b05b105a61d7803109be108402f8185011a05a40ccc3a509fa078a0b4c421085a10a422b87cb0f6206044888761074a1102018c1850d06033435c4007875e033c0038185074a0234299854f0aae06e412582230a82080c102826b04b21562003c1850e5e1fbc3e586d509be00c40c08429084a113c20e8169016a0ca4003831f10c1033e1d280ce832f0a0c1c180d28027004c22640cf819e061402581970352066404541a98a9a14cc2ab82dd0a56087a0ccc0390096066416e85b30372206c0fb838905dd066601c872f0f6219bc336848309b206a40cc823705dd06a602081b9035208b42dc4199890613640cc4197830a012c0cb82dd0b6615340dc808b0086))) (q (q (ReplayFast.packedGroup 6 0xfc0c8881b0035015e0b283a301f6000c1b9827100ae053c0d98335005e1dda037c005070e0bba024c65d00370ba4037801b00920094055807b03a21a3a03dc3af00de02fc024801b035a02ac1d4807b00fe1a2448a869280df02fc0248025015601bc05880c501aa1b4c1b686d081ab202c10c40c5803601240d6816e80df02fc01280ab00de02cc368406f817e02ac03d80490036074c04680ab116601bc0dd86a1003606b4034842905de131409240bf85d2006c02481ad0752235c4624049809202ac06e404981561a1405880490156006c33a814d0d0d02c6177801b03a60c541c380048157006c1d480b1018a0ba405580bf01aa02c400d83a9030a0db40f886de81ab0a1c38988f30dd102fe3758715005606f40d3818109a502ae0588025017e02c406280d501b60ebc05540db81aa03140588733075e267a06ac2ef070215ac18680b105d2006c0e988c509261234262843901aa0e740dd84d703ea05cc085894d0df1035624984c508ae123c41782ef070202c406282e900360ea40e98715073a0e6c0d38181072606ec1f881db07c222cc26b8291011a054420740c581620314024c315003601fc2ef86e90dbe01240d386dd06e612da062c0b1004a02fe39580b10036009438781a7075e02cc25b40b18532006a03fc81502aa00a41c0865b00fe02c203dc17f04761b62037c13109550086085806e8037008403d801b0d8901ee010801b0f76008400d81f30e390086010801b0d0a072435d40718846030a010c01b004201c403d8023004a005c3d781710f9101ee03d872b099a029c1d582bb0aaa22840f6828d024d01ee0128017130e1eba038c021003601c400b887b07460ba4011879703662224424842908460bbc1f084c5091e0e0446e839b06d60fc42054071802e21ec3834021803601c4492802080ef06cc0da87be80e304f401281f30f91008600d802100e201dc3b283a3017e01ec3a040bf8746238c247842311121d2a03dc2b100f606cc3a5407b804621241f0854880ef0e8c015802100e21f040d983af0f9e18243cb40718dd200ac1d187330c121c1c15783ab00f6155445086f907da21d408c850309b900861d180210f8206cc0da87c280431ba4399802b0746182405f87068037006c010867d00e2031434c833501ea009402b86c106da01da062c071004a1b0403b80710cfa05941ad83a3000624c43534077862a1b1a038c67d00661a3401286c1074605941ad8071005e1a6411580490d4d01c61d186c706da048c359402180360084012871900e21de407a816f03661eda038c02505d21c640118071074605940a9835b116a0152038c02505d21c6401180e902a6047402a406f8202055a010c01b004200cc1d783150ad60bbc1c18381008a023445984ab00f201dc0dd892b00e203ac037407181d209d4472871f10ba131c1ce402180360084174807101aa038401181110846123c06d80c5075a1cea062c0230222108c2478429098a099401580c502160e8c46e836b110d038637086f108761bfa038c0710046050c017835a81b71e8c074815280e30ba401086e10dfe00ac1b983a311ba1824246811f0e3d008607080890066035406d802101aa0ba401980490056008c02f813b0ca219543bf8143066a10d407a835b084210940628057085a231c20e810b022e0dac03882b309e6056c0ea88568043008406ac2e906960db4077802301d224b407a80d481df0d2c37086f10ad210b424680e911c90386044803300920384010875501d205941ad81030f7a008c09180c3036610ac4248343067613bc03340e185d20d2c1b6832f01c2008c0748301125a123c07580ff08460d6c42981a3116d03a61d0800481c31b84030838f06fe13e206dc0490ea9008601980490e3d006e010801b01b60374012869d066a03d41d1805701661adc01381b30b5220f206ec0250d01036e012868102ca00bc3644047884610fc4af883a80370084023801b062a21ec06d86a10d4608ec02b40db802e19e2023c021003600bc0ee887b0746005c354867903321ac200dc03301b6011c174801b01c200bc07483a301b903a61b583730d121a9444488150632108401482de81c3012400d40dd85d203741808009004e0574246401b808e006c11d802f0d461a8402b401b808e041c42380c70036007c05182d30406247c1c1824081bb086449640db8cea00cc02383a301b61a1c06e86770456012433c40dd808e19d41d180db0d0e0ba406e867911de12342168815050a00a445540dd8746036c45a868681b701840cf88e500221234216887111a219dc068c1bb134d011e02382e901a20e8c0b286a902a6009c35a40d185d219fc33c83a3061605d2023c11d008e059410c869b066a015c1b68325029d015e02f83a305d20e3c004892c808f0e8c33f867707d203dc07083250d0d008602380570066037406882ef0ad60c7418a8113004204dc1c3828281a3036c06881aa81bb0c54177811310f615ac18e82ef062a005c1d182d50042042409b80a104360a3c031833501d20e1c1b580ef0a020e3a010c2ef008a0b540108095025e05dc12288ad0f060cb406e836b038e04e40ce4113870212ac0b684d70376077c1ce84c5092623741b5812081d30e1c402406f812a1e0a023c05705d2011c074806f0046044c1d1814302a61cf2089c057008e) (ReplayFast.packedGroup 6 0x10ac020806b005e0862008c2f301aa0cbc0a8805f035a0b8a006c001007e057406e8315001a000406a803f062a03dc1d280110206018c19a85c50842054410c809b01650046000803f0262038c0a888410081003605d81788007000c09c800101ba020402c4003850e02bc06681328003000c000813280070004001800d075e053a001c01f0002000c0948011029e04540a6832f05ee01840368151010e24440098095085e0104243810509e2027416580ac803f000400181290022053c08a814d065e0bdc030801f00ce078c21b849d04fe03f404c804101a201ca00fc001057e023c0774011800204740a6400d801a004417b801f001b0cd417b80df00ce00342218994803f005414f4003800205c449280ef006e0afc04b82f700fe07640a783b501560de41fa85ad065a0d940a880b50216063406f84e30132053421983ab019e112420880eb0522051a000c0010006007c0e880d48003000c00f82f7000200ac01181fb017e06cc444837902821f042108323124a0e5c23c830d059a03a2001c003003e0374000809702ae074c01982f7076a02bc0618421085a138c1bc83f50fd5000e00f8001000600c440580db005e00a40204031803e040c2e183af01b5000e1d7801f00da021c01182f700060444210842d09b606ec072802302221084216842b02360104084818f0449000e00f806d010e008c01582f7005e0104001822507d206d40b6833f074205042148425021606ec0df846b083a240c131823504c20a440f4817b00a204fc0a980a4803f007c4c6803d003d00a60da846d02fd007e1d7806d0116007c0148123019601740628007021d00a603683af0116032c0c5809700ba061c0fe809f0462099c137832d06520f2c1ae83df0769007e1a5806d075e022c00f81ad104a032c014805d000e00d2010c38b0009007e03683af01160bd40058115104a062c05f802901d609ca000c021003e000401d811300620ebc050403b80020084011856909ca10bc03880ae8043031400f811700020bdc010804101e606bc20d8421085a138c1d7810c804304ac000801f022e008c17b835501ea108419f842d0216043404280c7020e0564091401f82de008409580010046007a010c11d0042000417b811f022a05ac0b740218002008c0178041003f03fc0328429106e05fa000c021024a007c06d8115005e040c07683c50842037441d8047000210bc4514021803e036c09280e7003e036c02080f9024a04540b2401f804203540ae815b024a0474081801f032a010200fc0c702d206dc083801f0126028c48f82030075008605e806d03a6022409280dd019210842168611099e008408140c9913202ca05ec12501b609fc2178423117a039c081403b82c6087200ec1b7003a071448e401d836e058c0c880c9007602f448c82ab0bce08cc00e825b03c206820c7c04107d20bdc036804b09b6021c293839909de14a403383ff0a460ce42904185802e053a0bfc3e9036a0e520bcc081014e03da0bbc0a704a505d6179885e82e70e942528297129505c6063837b0659059617a8195067e040a073c0e701f603744888171015d039e04a811505ea05cc018832f06de039c0208105013a02cc05a81b302c905ce19f80dc82d703e419f411b81f605aa01dc03b12310436086811a82cb111c034403582f600d2078c0f101f60532086c10d02c905c63fd888882df00bc02040df81be10bc3f140078742001a052c0a5045d001e0e9800682c7058c44b411b8236049a0b6c1b500d5059608a81168007000c4a3415d8006175a0adc0030bb1055e001866e8083000c02041558006185a0a9c0030c6d05460018682829f000c382414d80061bda0a1c0030c3104f600182d88273000c3ee413780061932099c0030e5d04ae00187f48253000c398412780061eca092c0030dad048e00187de8243000c3cf411f80061ec208cc0030e6d045e001878c8227000c3c5410380061a7a080c0030ef503de00186ce81df000c39440e980061f62070c0030ccd037600186d481b7000c35640d580061b0a062c0030f9902fe00187b88167000c35c40b180061e52057c0030f9502ae00187108133000c38d407f800617fa03dc0030e7d01de001876280df000c3a4405980061d8202bc0030c29015600186128093000c3ae403f80061a42012c0030dcd006e00187508017000c1d7879e8007009401f801b0006020400587db0e56064c00d400b804a00fc00d800301020e8c00582e9075e01540248309122901261d780550e32128c390400b804a00fc001800b07460ba400d8081075e01540a98009122a0ebc02a81ad04ae00bc3bc400b807e1c3c01f8003003602041d780b303e21c62001c003007e00940e5872a8007000c01f818e80070e8c1748025000600fc005874f122e1b92005c003007e0dcc46e848f08460e8c17480250016245444481ad0f6d002e01287190bee1c3c0d3800a800700fc024802506e623741d1848d000605e402b872c800700943af80030dc901261d1803f05d20dcc180848f0846009402486e511121d1a024c02505d208ac024870f0ee624540178076809308ac174837306021234216848f105e012401381528093009409d80af003617ec37a81ef0e42269c0dd81c3038a233c468810b0052026201fc049007e01bc1d7803f0116016400d403f8036)) (q (ReplayFast.packedGroup 5 0x6cc00780250016010401a837905620eac29781d70a3d003e00981b30046009c41d8429106e00ec227800f041608240be815f053620740b3400f8026009c09d81b30032081c00784d1077e002c0208035036e14d2007c013004e008c41d80fb003209ec14881b3085220dc2138449003615141ca83a1001e004c01381b307c2113402689350291006e0098023004e20ec215801904ee09f401680fb084210f413d80d9041a06cc21488370076017c00d833108320244313403b87ca0e5200dc4990026008c013883b0856006413b827d005a03ec13d820d0522109c2248421085206cc02f85c5062600f41f083e5003600ec0a48545074224d201dc0fb004620ec210843d04f609dc06c820d028a00ec048401b8026009c07d80231076109c224842b0842017c313841903fe0d040a480b5004a006c18c8326807b008c41d8429106e06cc1ca402d87c60ccc1ed4019804620ec2138449084a1074214844f106e108407d81b300be011c016805100a6060c14d847308e212041078049029202a400c83e30666105a00cc05f1076108424080fb007a06cc02f82e1066200640b0848907ca0bea024c13d0b8a0cec1ca4027804a05c4013402d801e00b40c1822102cd00b6016829a808f089c05b814a8087004c01fc039000d00f62e2813c80770c141a3403989be06b429d4029800e004c01c8859004e217407f80f50082020c014403980260cbc02f8421084e17140f184a10026007400082c1058600ec09d80fb006a243c27b83e507c6106401c403b875e009a01cc47f027900de1b283f5076900d6045808701020042018c2d501c100ae0018006800300040aa402980020462013c00100f50096000807680430004037401f8002016200ec00100a9006e000804880270004012400b8002006a001c0030026004404083af001602c405f80ab01f606b40348429106e0072005c01101020ebc02180390016053c03f8099034e007c400807d096a042c010812f026a03c40a6817502510086008807f0041002e008808100be009c014800b107606cc2148421106e00440408137008600e400f807d07220e840028815026203a41288100805322640d2853a804300e44a9401f8072073c0e680d28007012c001401d900202fa009c011010200e4060805b004203044ad401180020094000801100360ebc03d826900b10046000806f000201640008013008200940d98027002203ec17e40138002050c02b801c80230004437807a801b005c0bb4009802e049a003c00d01ba001c00483af000205e401f4009800200fc003887b002e036a003c0d5024a001c0a881ad00220e4400484bd044a) (ReplayFast.packedGroup 4 0x1000600ac00a803901dd00061d780050016000c0008029004e0e0c047800700420e241c380250a5a1534456804f0a3900161d0802306320012001c003001a0ebc004802b000602ac0c08133034e05cc020802f1002053425a806304a1000e001801311120ebc00484270942108400e803300be007c1288017001e006c07e816e801f003c00840098032053c001c003007d00060188000800b0024002402985de0002013c2a30001009603c8000804715ac00040218012023200fc0090271007600481368037002409140198012048200bc0090201005600480e88027002405f400f82620002006c0090131002e022800080130ebc000800d0012049c18a817680130004004800d0142002c0bb88650216004c00a80b10366035c00740138996108444480b080230de404b8036801b005c000400b80020ebc0c24009800204740048315001900260048001023a005c43c817680130004008812f025a042c08e818500ea0024007832f000200241d5800b03a600cc0c48081000e008c00b82f302ee0bbc1c1856b056e02e418681e506d60d640d1889309510046000811d002e21940bb400f8002005c08f400b8002029c0184001803e004400080210052001c0098023004e20ec2148837003a05fc00380130052010c01380fb0276)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16173 : (runProg 6 (evenMask 217) (s16173,get4 s16173 0) p16173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h34 h38 h54 h55 h74 h85 h98 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u98 Z1858 98) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u108 (R u98 (R u74 Z2158 74) 98) 108)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u102 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u106 106)
  have u114 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100) u106 106)
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u116 (R u114 (R u98 Z2570 98) 114) 116)
  have u122 := (R u116 (R u114 (R u98 Z2581 98) 114) 116)
  have u82 := (R u116 (R u114 (R u98 Z2583 98) 114) 116)
  have good : Claims4 f s16173 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1330 u10 10),(R u128 Z3299 128),(R (R Z6077 u70 70) u110 110)⟩,⟨Z385,(R u27 Z1566 27),Z3654,(R Z6722 u70 70)⟩,⟨(R u74 Z698 74),(R (R Z2035 u8 8) u38 38),Z4175,(R Z6935 u70 70)⟩,⟨Z1001,Z2594,Z5340,Z7344⟩⟩,⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R u27 Z1395 27),Z3372,Z6250⟩,⟨(R (R u74 (R Z510 u66 66) 74) u106 106),(R Z1631 u64 64),Z3746,(R Z6773 u110 110)⟩,⟨Z753,(R u108 Z2256 108),(R (R Z4759 u8 8) u106 106),(R Z6983 u70 70)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z2859,Z5401,(R Z7428 u110 110)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1481 85),Z3446,(R (R Z6378 u82 82) u110 110)⟩,⟨(R u108 Z600 108),(R u37 (R u1 Z1677 1) 37),Z3820,Z6820⟩,⟨Z787,Z2341,(R Z4834 u8 8),(R Z7076 u110 110)⟩,⟨(R u55 Z1168 55),(R u57 (R u27 Z3012 27) 57),Z5748,(R (R Z7514 u82 82) u104 104)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1524,Z3575,(R Z6510 u110 110)⟩,⟨(R Z665 u69 69),(R u37 Z1882 37),Z3873,(R Z6889 u70 70)⟩,⟨(R u1 Z840 1),Z2427,(R Z5085 u124 124),(R (R Z7146 u104 104) u110 110)⟩,⟨Z1237,Z3158,(R Z6038 u70 70),(R Z7673 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z7 1),(R u27 Z1364 27),(R u128 Z3310 128),Z6110⟩,⟨(R (R Z402 u70 70) u104 104),(R u91 Z1591 91),Z3668,Z6733⟩,⟨(R (R Z721 u70 70) u110 110),Z2086,Z4269,(R Z6941 u70 70)⟩,⟨(R u116 Z1022 116),(R u116 (R u114 Z2677 114) 116),Z5350,Z7365⟩⟩,⟨⟨Z88,(R u27 Z1401 27),Z3378,(R Z6270 u110 110)⟩,⟨(R u27 Z524 27),(R u128 Z1642 128),Z3752,Z6782⟩,⟨Z759,(R (R u108 (R (R Z2273 u100 100) u106 106) 108) u124 124),(R Z4767 u8 8),(R (R Z7001 u70 70) u104 104)⟩,⟨Z1109,(R u54 Z2875 54),Z5431,(R Z7438 u110 110)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1493 85),Z3472,Z6458⟩,⟨(R u74 Z605 74),Z1788,Z3833,Z6830⟩,⟨(R Z799 u8 8),(R Z2353 u38 38),(R Z4852 u8 8),(R (R Z7087 u82 82) u104 104)⟩,⟨Z1180,(R u121 (R u91 Z3040 91) 121),Z5966,(R (R Z7533 u82 82) u110 110)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z1540,Z3596,(R Z6578 u110 110)⟩,⟨(R (R Z670 u69 69) u109 109),(R u55 (R u37 Z1961 37) 55),Z3880,(R (R Z6895 u70 70) u110 110)⟩,⟨(R Z905 u50 50),(R (R Z2434 u103 103) u109 109),Z5090,Z7296⟩,⟨Z1252,(R u54 Z3178 54),(R Z6043 u70 70),(R (R Z7706 u104 104) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u91 Z1378 91),(R u128 (R Z3315 u124 124) 128),Z6136⟩,⟨(R Z429 u10 10),Z1606,Z3691,(R Z6740 u104 104)⟩,⟨Z729,(R Z2194 u44 44),Z4353,(R (R (R Z6951 u70 70) u82 82) u104 104)⟩,⟨(R u116 Z1034 116),(R u54 (R (R (R Z2776 u38 38) u50 50) u53 53) 54),(R Z5360 u124 124),(R Z7400 u82 82)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1422 91),Z3385,Z6302⟩,⟨(R u91 Z557 91),(R u128 Z1647 128),Z3760,Z6788⟩,⟨Z765,(R u37 Z2281 37),(R Z4806 u8 8),(R (R Z7011 u70 70) u104 104)⟩,⟨(R u54 Z1113 54),(R u121 Z2941 121),Z5460,(R (R Z7462 u104 104) u110 110)⟩⟩,⟨⟨(R Z162 u8 8),Z1504,Z3508,Z6473⟩,⟨(R u108 Z610 108),(R (R (R Z1813 u97 97) u100 100) u103 103),Z3858,(R Z6850 u110 110)⟩,⟨Z812,Z2390,(R Z4885 u8 8),(R Z7110 u104 104)⟩,⟨(R Z1199 u119 119),(R (R (R Z3077 u44 44) u52 52) u64 64),Z5982,Z7634⟩⟩,⟨⟨(R Z323 u8 8),Z1546,Z3615,(R Z6610 u104 104)⟩,⟨Z675,(R u37 Z1971 37),(R Z3983 u8 8),(R Z6920 u70 70)⟩,⟨(R u27 Z941 27),Z2444,Z5188,(R Z7308 u82 82)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3211,(R Z6054 u70 70),(R Z7771 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u91 Z1385 91),Z3341,(R Z6140 u104 104)⟩,⟨(R u65 Z443 65),Z1623,Z3716,Z6767⟩,⟨Z739,(R u108 Z2201 108),Z4547,(R Z6973 u70 70)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R u55 Z2815 55),(R Z5370 u124 124),(R Z7406 u82 82)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1469 u21 21),Z3401,(R Z6354 u82 82)⟩,⟨(R (R Z588 u10 10) u44 44),(R u128 Z1651 128),Z3814,(R (R Z6798 u82 82) u104 104)⟩,⟨Z775,Z2330,(R Z4814 u8 8),(R Z7068 u82 82)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R u57 Z2949 57),(R Z5503 u124 124),(R (R Z7504 u82 82) u104 104)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1510,Z3551,(R Z6501 u104 104)⟩,⟨Z642,(R (R (R Z1839 u34 34) u44 44) u52 52),Z3863,(R Z6869 u110 110)⟩,⟨Z826,Z2404,(R Z4899 u8 8),(R Z7120 u104 104)⟩,⟨(R Z1225 u8 8),(R u57 Z3118 57),(R Z6000 u104 104),(R Z7652 u104 104)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R u27 Z1558 27),Z3642,(R Z6716 u70 70)⟩,⟨Z685,Z2028,(R Z4023 u8 8),(R (R Z6926 u70 70) u110 110)⟩,⟨(R u91 Z980 91),(R u128 (R u108 Z2467 108) 128),Z5315,Z7334⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u128 Z3247 128),(R Z6066 u70 70),(R u121 (R u91 Z1295 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u74 Z1345 74),(R u128 Z3304 128),(R (R Z6078 u70 70) u110 110)⟩,⟨Z387,(R u27 Z1570 27),Z3658,(R (R Z6723 u70 70) u104 104)⟩,⟨Z700,(R u57 Z2067 57),Z4239,(R Z6937 u70 70)⟩,⟨Z1003,(R u116 Z2630 116),Z5341,(R Z7345 u104 104)⟩⟩,⟨⟨(R u1 Z36 1),(R u27 Z1398 27),Z3373,Z6258⟩,⟨(R (R u74 (R Z511 u66 66) 74) u106 106),Z1634,Z3747,Z6774⟩,⟨Z754,(R (R u108 (R (R Z2270 u100 100) u106 106) 108) u124 124),(R Z4761 u8 8),(R (R Z6984 u70 70) u104 104)⟩,⟨Z1095,(R u55 (R u54 Z2862 54) 55),(R Z5415 u124 124),Z7429⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1482 85),Z3449,(R (R Z6380 u82 82) u110 110)⟩,⟨(R u74 Z602 74),(R u37 (R u1 Z1678 1) 37),Z3823,(R Z6821 u104 104)⟩,⟨Z793,Z2345,(R Z4838 u8 8),Z7077⟩,⟨(R u85 Z1175 85),(R u57 (R u27 Z3014 27) 57),(R Z5798 u106 106),(R (R Z7516 u82 82) u110 110)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z1525,Z3579,(R Z6512 u110 110)⟩,⟨(R (R Z666 u69 69) u109 109),(R (R (R u37 Z1888 37) u38 38) u53 53),Z3874,(R Z6890 u70 70)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2430 u103 103) u109 109),Z5086,(R Z7147 u104 104)⟩,⟨Z1243,(R u54 Z3166 54),(R Z6040 u70 70),(R Z7697 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z8 1),(R u27 Z1371 27),(R u128 (R Z3311 u124 124) 128),(R Z6114 u82 82)⟩,⟨(R (R Z403 u70 70) u104 104),(R u91 Z1596 91),Z3670,(R Z6734 u82 82)⟩,⟨Z724,(R (R (R Z2112 u97 97) u106 106) u109 109),Z4271,(R (R Z6947 u70 70) u82 82)⟩,⟨(R u116 Z1025 116),(R u116 (R u114 Z2686 114) 116),Z5351,(R (R Z7371 u104 104) u110 110)⟩⟩,⟨⟨(R u1 Z89 1),(R u27 Z1402 27),Z3380,(R Z6293 u82 82)⟩,⟨(R u27 Z531 27),Z1643,Z3756,Z6784⟩,⟨Z760,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R Z4792 u8 8),(R (R Z7003 u70 70) u110 110)⟩,⟨(R u54 Z1110 54),(R u128 (R u116 Z2903 116) 128),Z5439,Z7439⟩⟩,⟨⟨Z141,Z1500,Z3475,(R Z6462 u104 104)⟩,⟨(R u108 (R u74 Z606 74) 108),Z1789,Z3835,(R Z6831 u104 104)⟩,⟨(R Z801 u8 8),Z2382,(R Z4855 u8 8),(R (R Z7089 u82 82) u110 110)⟩,⟨Z1182,(R u121 (R u91 Z3041 91) 121),Z5970,(R (R (R Z7540 u82 82) u104 104) u110 110)⟩⟩,⟨⟨(R Z272 u38 38),Z1543,Z3603,Z6582⟩,⟨Z671,(R u37 Z1962 37),Z3881,(R Z6896 u70 70)⟩,⟨(R Z906 u50 50),Z2435,Z5100,Z7298⟩,⟨Z1253,(R Z3181 u64 64),(R Z6044 u70 70),(R Z7707 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u91 Z1379 91),(R u128 (R Z3316 u124 124) 128),(R Z6137 u104 104)⟩,⟨(R u74 (R u65 Z434 65) 74),Z1614,Z3694,(R Z6742 u110 110)⟩,⟨Z732,(R Z2195 u44 44),Z4355,(R (R (R Z6953 u70 70) u82 82) u110 110)⟩,⟨(R u116 Z1035 116),(R u54 (R (R Z2777 u38 38) u53 53) 54),Z5361,(R Z7402 u82 82)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1446 u124 124),Z3386,Z6314⟩,⟨Z560,(R u128 Z1648 128),Z3763,(R Z6794 u82 82)⟩,⟨Z768,(R u37 Z2284 37),(R Z4809 u8 8),(R (R Z7022 u70 70) u110 110)⟩,⟨(R u54 Z1114 54),(R u121 Z2944 121),(R Z5469 u100 100),(R Z7463 u104 104)⟩⟩,⟨⟨(R Z163 u8 8),Z1505,Z3545,Z6474⟩,⟨(R u108 Z611 108),(R (R (R Z1814 u97 97) u100 100) u103 103),Z3859,Z6851⟩,⟨Z817,Z2392,(R (R Z4886 u8 8) u124 124),(R Z7112 u110 110)⟩,⟨Z1201,(R u57 Z3106 57),Z5986,(R Z7635 u104 104)⟩⟩,⟨⟨(R Z324 u8 8),Z1548,Z3616,(R Z6654 u110 110)⟩,⟨Z679,(R u55 (R u37 Z1972 37) 55),(R Z4007 u8 8),(R Z6921 u70 70)⟩,⟨(R u27 Z945 27),Z2450,Z5196,(R Z7311 u82 82)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z3234 u64 64),(R Z6058 u70 70),(R Z7782 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1387 91),Z3352,(R Z6146 u110 110)⟩,⟨(R u74 (R Z506 u66 66) 74),(R Z1628 u64 64),Z3724,Z6768⟩,⟨Z747,(R u108 Z2203 108),(R Z4573 u100 100),(R (R Z6974 u70 70) u104 104)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u55 (R Z2827 u53 53) 55),Z5371,Z7423⟩⟩,⟨⟨(R u65 Z116 65),Z1470,Z3432,(R Z6358 u82 82)⟩,⟨(R u74 Z592 74),(R u128 Z1652 128),Z3816,(R (R Z6800 u82 82) u110 110)⟩,⟨Z777,Z2332,(R (R Z4823 u8 8) u124 124),Z7070⟩,⟨Z1148,(R u57 Z2950 57),Z5504,(R (R Z7506 u82 82) u110 110)⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),Z1512,Z3564,(R Z6502 u104 104)⟩,⟨Z643,(R (R (R Z1842 u34 34) u44 44) u52 52),Z3866,(R Z6885 u70 70)⟩,⟨Z828,Z2406,Z5075,Z7123⟩,⟨(R Z1227 u8 8),(R Z3129 u53 53),(R Z6006 u110 110),(R Z7654 u110 110)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R u27 Z1559 27),Z3644,(R (R Z6717 u70 70) u82 82)⟩,⟨Z686,(R Z2032 u38 38),(R Z4033 u8 8),(R Z6927 u70 70)⟩,⟨Z989,(R u108 Z2468 108),Z5316,(R Z7335 u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z3263 u119 119),(R Z6068 u70 70),(R u121 (R u91 Z1296 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1355 u82 82) u122 122),(R u128 Z3305 128),(R (R Z6080 u70 70) u110 110)⟩,⟨Z396,(R u27 Z1571 27),Z3661,(R (R Z6725 u70 70) u110 110)⟩,⟨(R u74 Z703 74),(R u57 Z2074 57),Z4261,(R (R Z6938 u70 70) u104 104)⟩,⟨(R Z1011 u52 52),(R (R Z2646 u113 113) u119 119),Z5345,(R Z7347 u110 110)⟩⟩,⟨⟨(R u1 Z38 1),(R u27 Z1399 27),Z3375,(R Z6262 u104 104)⟩,⟨(R u27 Z518 27),(R u128 Z1636 128),Z3749,(R Z6779 u82 82)⟩,⟨Z755,(R u108 (R (R Z2271 u100 100) u106 106) 108),(R Z4764 u8 8),(R (R Z6986 u70 70) u110 110)⟩,⟨Z1107,(R u55 (R u54 Z2863 54) 55),(R Z5416 u124 124),Z7435⟩⟩,⟨⟨(R u65 Z127 65),Z1483,Z3463,(R Z6382 u82 82)⟩,⟨(R u74 Z603 74),Z1765,Z3824,(R Z6823 u110 110)⟩,⟨Z796,Z2348,(R Z4842 u8 8),(R Z7084 u82 82)⟩,⟨(R u85 Z1176 85),(R u57 (R u27 Z3015 27) 57),(R Z5954 u70 70),(R Z7517 u82 82)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z1531,Z3589,(R Z6570 u104 104)⟩,⟨(R (R Z668 u69 69) u109 109),(R u37 Z1959 37),Z3875,(R Z6892 u70 70)⟩,⟨Z894,(R (R Z2432 u103 103) u109 109),Z5087,(R Z7158 u110 110)⟩,⟨Z1249,(R u54 Z3175 54),(R Z6041 u70 70),(R Z7699 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u27 Z1372 27),(R u128 (R Z3312 u124 124) 128),Z6122⟩,⟨(R (R Z405 u70 70) u104 104),(R u91 Z1597 91),Z3689,Z6736⟩,⟨Z726,Z2170,(R Z4301 u124 124),(R (R Z6948 u70 70) u82 82)⟩,⟨Z1032,(R (R u116 (R Z2698 u100 100) 116) u124 124),Z5352,(R Z7372 u104 104)⟩⟩,⟨⟨(R u1 Z90 1),(R u27 Z1403 27),Z3382,(R Z6294 u82 82)⟩,⟨(R u91 Z544 91),(R u128 Z1645 128),Z3757,(R Z6785 u104 104)⟩,⟨Z761,(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u124 124),(R Z4795 u8 8),(R Z7004 u70 70)⟩,⟨(R u54 Z1111 54),(R u57 Z2915 57),Z5441,(R Z7453 u104 104)⟩⟩,⟨⟨Z149,Z1501,Z3491,(R Z6464 u104 104)⟩,⟨(R u108 (R u74 Z607 74) 108),Z1791,Z3841,Z6834⟩,⟨Z806,Z2383,(R (R Z4864 u8 8) u100 100),(R Z7090 u82 82)⟩,⟨(R u85 Z1186 85),(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z5974 u82 82),(R (R Z7541 u82 82) u104 104)⟩⟩,⟨⟨Z300,Z1544,Z3613,(R (R Z6606 u104 104) u110 110)⟩,⟨Z673,(R u37 Z1969 37),Z3883,(R Z6917 u70 70)⟩,⟨(R Z908 u50 50),Z2437,(R Z5161 u106 106),(R Z7299 u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u128 Z3188 128),(R (R Z6046 u70 70) u82 82),(R Z7718 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1383 91),Z3317,(R Z6138 u104 104)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1617,Z3696,Z6764⟩,⟨Z733,(R u108 Z2197 108),Z4363,(R (R Z6954 u70 70) u82 82)⟩,⟨(R Z1036 u82 82),(R u54 (R (R (R Z2778 u38 38) u50 50) u53 53) 54),Z5362,(R (R Z7403 u82 82) u104 104)⟩⟩,⟨⟨(R u1 Z100 1),Z1447,Z3388,(R Z6318 u104 104)⟩,⟨Z565,Z1649,Z3810,(R Z6795 u82 82)⟩,⟨Z770,(R u37 Z2285 37),(R (R Z4810 u8 8) u124 124),Z7056⟩,⟨(R u54 Z1115 54),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z5477 u106 106),(R Z7501 u82 82)⟩⟩,⟨⟨(R Z164 u8 8),Z1506,Z3546,Z6475⟩,⟨Z618,(R (R Z1817 u97 97) u103 103),Z3860,(R (R Z6857 u104 104) u110 110)⟩,⟨Z818,Z2395,(R Z4887 u8 8),Z7113⟩,⟨Z1206,(R u57 Z3112 57),Z5994,(R Z7637 u110 110)⟩⟩,⟨⟨Z334,Z1549,Z3619,(R Z6713 u70 70)⟩,⟨Z680,(R u37 Z1973 37),(R (R Z4009 u8 8) u100 100),(R Z6923 u70 70)⟩,⟨(R u27 Z954 27),(R (R Z2458 u44 44) u64 64),Z5206,(R (R Z7314 u82 82) u110 110)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u128 Z3240 128),(R Z6060 u70 70),(R (R Z7803 u104 104) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1393 91),Z3353,(R Z6238 u82 82)⟩,⟨(R (R u74 (R Z507 u66 66) 74) u106 106),(R Z1629 u64 64),Z3742,Z6770⟩,⟨Z751,(R u108 Z2205 108),(R Z4747 u8 8),(R (R Z6976 u70 70) u110 110)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R u55 (R Z2829 u53 53) 55),Z5372,Z7425⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1475 85),Z3441,(R Z6366 u82 82)⟩,⟨(R u74 Z593 74),Z1653,Z3817,(R Z6801 u82 82)⟩,⟨Z778,Z2333,(R Z4827 u8 8),Z7071⟩,⟨(R u55 Z1158 55),(R u57 Z2953 57),Z5648,(R Z7507 u82 82)⟩⟩,⟨⟨(R (R Z193 u66 66) u100 100),Z1513,Z3566,(R Z6503 u104 104)⟩,⟨Z647,(R (R (R Z1844 u34 34) u44 44) u52 52),Z3868,(R Z6886 u70 70)⟩,⟨Z830,Z2414,Z5076,(R Z7137 u104 104)⟩,⟨Z1233,(R u121 Z3132 121),Z6010,(R (R Z7661 u104 104) u110 110)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R u27 Z1560 27),Z3645,(R Z6719 u70 70)⟩,⟨Z687,(R (R Z2033 u8 8) u38 38),(R Z4035 u8 8),(R (R Z6932 u70 70) u82 82)⟩,⟨Z992,(R u128 Z2471 128),Z5323,(R Z7337 u110 110)⟩,⟨Z1307,(R u128 Z3292 128),(R (R Z6070 u70 70) u104 104),Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u27 Z1363 27),(R u128 Z3306 128),(R Z6084 u70 70)⟩,⟨(R (R Z401 u70 70) u104 104),(R u27 Z1572 27),Z3663,(R Z6726 u70 70)⟩,⟨(R u74 Z709 74),(R u57 Z2076 57),Z4263,(R (R Z6940 u70 70) u110 110)⟩,⟨Z1021,(R u116 (R u114 Z2674 114) 116),(R Z5349 u124 124),(R Z7362 u104 104)⟩⟩,⟨⟨(R u1 Z41 1),(R u27 Z1400 27),Z3376,(R Z6264 u104 104)⟩,⟨(R u27 Z522 27),(R u128 Z1641 128),Z3750,Z6781⟩,⟨Z758,(R (R u108 (R Z2272 u106 106) 108) u124 124),(R Z4766 u8 8),(R Z6987 u70 70)⟩,⟨(R u54 Z1108 54),(R u55 Z2869 55),Z5417,(R Z7436 u104 104)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),Z3470,Z6450⟩,⟨(R u108 (R u74 Z604 74) 108),Z1787,Z3825,Z6824⟩,⟨(R Z798 u8 8),(R Z2351 u38 38),(R Z4845 u8 8),(R Z7086 u82 82)⟩,⟨(R u85 Z1177 85),(R u121 (R u91 Z3038 91) 121),Z5958,(R (R Z7531 u82 82) u104 104)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z1532,Z3593,(R Z6572 u104 104)⟩,⟨(R (R Z669 u69 69) u109 109),(R u37 Z1960 37),Z3879,(R (R Z6893 u70 70) u104 104)⟩,⟨Z904,(R Z2433 u103 103),Z5089,(R Z7293 u82 82)⟩,⟨Z1251,(R u54 Z3176 54),(R Z6042 u70 70),Z7700⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u27 Z1377 27),(R u128 (R Z3313 u124 124) 128),Z6134⟩,⟨Z406,(R u91 Z1598 91),Z3690,Z6739⟩,⟨Z728,(R Z2193 u44 44),(R Z4303 u124 124),(R (R Z6950 u70 70) u82 82)⟩,⟨(R u116 Z1033 116),(R u54 (R (R (R Z2774 u38 38) u50 50) u53 53) 54),Z5356,(R Z7399 u82 82)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1421 91),Z3384,(R Z6295 u82 82)⟩,⟨(R u91 Z550 91),Z1646,Z3758,(R Z6787 u110 110)⟩,⟨Z764,(R u37 Z2278 37),(R Z4802 u8 8),(R (R (R Z7010 u70 70) u104 104) u110 110)⟩,⟨Z1112,(R u57 Z2929 57),Z5452,(R Z7455 u110 110)⟩⟩,⟨⟨Z161,Z1503,Z3495,(R Z6470 u110 110)⟩,⟨(R u108 Z609 108),(R (R (R Z1812 u97 97) u100 100) u103 103),Z3854,(R Z6848 u104 104)⟩,⟨Z811,Z2385,(R (R Z4872 u8 8) u106 106),Z7109⟩,⟨(R u85 Z1188 85),(R (R Z3076 u44 44) u52 52),(R Z5976 u82 82),(R (R Z7552 u82 82) u110 110)⟩⟩,⟨⟨(R Z322 u8 8),Z1545,Z3614,(R (R Z6608 u104 104) u110 110)⟩,⟨Z674,(R u55 (R u37 Z1970 37) 55),(R Z3979 u8 8),(R (R Z6918 u70 70) u82 82)⟩,⟨(R Z909 u50 50),Z2439,Z5174,(R Z7301 u110 110)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z3209 u110 110) u118 118) u122 122),(R (R Z6048 u70 70) u82 82),(R (R Z7770 u104 104) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u91 Z1384 91),Z3339,(R Z6139 u104 104)⟩,⟨(R u74 (R u65 Z441 65) 74),Z1620,Z3706,(R Z6765 u82 82)⟩,⟨Z735,(R u108 Z2198 108),Z4463,(R Z6971 u70 70)⟩,⟨(R u85 Z1070 85),(R u55 Z2813 55),Z5366,(R (R Z7405 u82 82) u110 110)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1468 u21 21),Z3390,(R Z6319 u104 104)⟩,⟨Z570,(R u128 Z1650 128),Z3811,(R Z6797 u82 82)⟩,⟨Z773,(R u37 Z2291 37),(R Z4813 u8 8),(R Z7060 u104 104)⟩,⟨(R u85 Z1123 85),(R u57 Z2947 57),Z5490,(R Z7503 u82 82)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),Z1507,Z3550,Z6499⟩,⟨Z640,Z1825,Z3861,(R Z6858 u104 104)⟩,⟨Z825,Z2398,(R (R Z4898 u8 8) u124 124),Z7119⟩,⟨(R Z1224 u8 8),(R u57 Z3117 57),(R Z5998 u104 104),Z7638⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R u27 Z1554 27),Z3620,(R Z6715 u70 70)⟩,⟨Z681,(R u55 (R u37 Z1974 37) 55),(R (R Z4011 u8 8) u100 100),(R (R Z6924 u70 70) u104 104)⟩,⟨(R u91 Z977 91),(R (R Z2461 u44 44) u64 64),Z5314,(R Z7315 u82 82)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u128 Z3241 128),(R Z6065 u70 70),(R u121 (R u91 Z1293 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1394,Z3359,Z6246⟩,⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z1630 u64 64),Z3743,(R Z6771 u104 104)⟩,⟨Z752,Z2222,(R Z4757 u8 8),(R Z6977 u70 70)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u55 (R Z2830 u53 53) 55),(R Z5400 u124 124),(R Z7426 u104 104)⟩⟩,⟨⟨(R u65 Z118 65),Z1476,Z3443,(R (R Z6370 u82 82) u104 104)⟩,⟨(R u108 (R u74 Z595 74) 108),(R u37 (R u1 Z1672 1) 37),Z3818,Z6818⟩,⟨Z783,Z2339,(R Z4831 u8 8),(R Z7074 u104 104)⟩,⟨(R u55 Z1167 55),(R u57 (R u27 Z3003 27) 57),Z5703,(R Z7513 u82 82)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z1519,Z3572,(R Z6504 u104 104)⟩,⟨Z656,(R u37 Z1881 37),Z3872,(R (R Z6887 u70 70) u82 82)⟩,⟨(R u1 Z833 1),Z2415,Z5077,Z7140⟩,⟨Z1235,(R (R Z3155 u109 109) u117 117),(R Z6030 u70 70),(R Z7662 u104 104)⟩⟩,⟨⟨Z384,(R u27 Z1565 27),Z3652,(R Z6720 u70 70)⟩,⟨Z691,(R (R Z2034 u8 8) u38 38),Z4147,(R Z6934 u70 70)⟩,⟨Z1000,(R u128 (R u108 Z2480 108) 128),(R Z5324 u124 124),Z7338⟩,⟨Z1329,(R u128 Z3293 128),(R (R Z6072 u70 70) u104 104),Z1329⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16173 ok16173)
