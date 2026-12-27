import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s40318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358985967) (lf 140746884644876) (lf 57349)) (node (lf 125905424130211) (lf 7379472332187444281368) (lf 11811881008) (lf 125905424130211)) (node (lf 4228243487) (lf 9371981911925203976236) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 990895284127760444) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219401) (lf 3178761) (lf 114359142055956) (lf 5436219401)) (node (lf 7315234853) (lf 8855473066865280729112) (lf 129756331606096) (lf 7315234853)) (node (lf 57729796874311) (lf 9372026958916594040896) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722662957) (lf 792710503452475400) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 828750302635278484) (lf 3277117) (lf 8781587012478017601562) (lf 828750302635278484)) (node (lf 1080961229026328744) (lf 9298167906335885885470) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106587207) (lf 103366105989128) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192107217) (lf 11811553288) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 121506572181645) (lf 3539315) (lf 1062937480238137376) (lf 121506572181645)) (node (lf 9150449853405299277976) (lf 8486466136592473571368) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313305) (lf 936833390257528858) (lf 70925010313305) (lf 70925010313305)) (node (lf 974951) (lf 8559982881516640485388) (lf 974951) (lf 974951)))) (node (node (node (lf 89070240841860) (lf 70927023743073) (lf 8559982885914686996500) (lf 89070240841860)) (node (lf 3154452519) (lf 6862999526919656341528) (lf 8560181066288524214332) (lf 3154452519)) (node (lf 70922862567473) (lf 8264979113515059462196) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129454227529) (lf 1071965574978715718) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7748434236364146507923) (lf 3195157) (lf 129752305074196) (lf 7748434236364146507923)) (node (lf 130304007577765) (lf 9297915703657241051164) (lf 1062977062656868440) (lf 130304007577765)) (node (lf 745549) (lf 9150666034429723279432) (lf 745549) (lf 745549)) (node (lf 139104127590573) (lf 891794094777597960) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120407194837147) (lf 3162443) (lf 9445777885523826507802) (lf 120407194837147)) (node (lf 103916265447589) (lf 6641611585233067819048) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332377) (lf 130853897093128) (lf 53332287332377) (lf 53332287332377)) (node (lf 132506789224625) (lf 1153030364848504840) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819112095) (lf 3211649) (lf 9445804910420125663264) (lf 12819112095)) (node (lf 68723839311931) (lf 9150620980841263448104) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709823778976) (lf 1112497970349654048) (lf 123709823778976) (lf 123709823778976)) (node (lf 1121531563521933496) (lf 6936714439023520940044) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1237127) (lf 141304359002337) (lf 6493992585651732906004) (lf 1237127)) (node (lf 31338833158153) (lf 7896071238244798824472) (lf 8707908141265799938108) (lf 31338833158153)) (node (lf 141300197728441) (lf 9150620987438333214772) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803303) (lf 120958292295768) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117108525703317) (lf 3195173) (lf 7305649328194964455450) (lf 117108525703317)) (node (lf 7449600047) (lf 9297969746852769595420) (lf 130857453863016) (lf 7449600047)) (node (lf 5436465223) (lf 9150621011627589025888) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 10334978056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537051025429) (lf 3195229) (lf 792721501253402656) (lf 33537051025429)) (node (lf 1515687) (lf 7379535391378320605224) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 1112503466565697548) (lf 14698569883) (lf 14698569883)) (node (lf 2023651) (lf 1153042459476590600) (lf 2023651) (lf 2023651))) (node (node (lf 106113677910173) (lf 8855139800492854706200) (lf 108862657576996) (lf 106113677910173)) (node (lf 68723570745373) (lf 9371756731943835041836) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930430971941) (lf 1153019921635999776) (lf 59930430971941) (lf 59930430971941)) (node (lf 68727732019261) (lf 7305757406889440149516) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11544002701) (lf 141303419248833) (lf 8781442893991406600212) (lf 11544002701)) (node (lf 1044936280432255142) (lf 9298113859841822457880) (lf 127556637229126) (lf 1044936280432255142)) (node (lf 14295834757) (lf 9298276008120105762874) (lf 14295834757) (lf 14295834757)) (node (lf 9150666052579047833768) (lf 15973376110) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14429642899) (lf 3211569) (lf 8117414153830718210074) (lf 14429642899)) (node (lf 62126769446953) (lf 9150611967044938924060) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 9372063008604333998182) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913457) (lf 1153009474127265800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88521223397517) (lf 3260781) (lf 8117459193125526880288) (lf 88521223397517)) (node (lf 3825639449) (lf 9298023796645367906344) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218715) (lf 1112492471986126868) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566517) (lf 7305577262904345001996) (lf 8389566517) (lf 8389566517))) (node (node (lf 319523) (lf 6641584554839210524696) (lf 129753378816036) (lf 319523)) (node (lf 139101174472861) (lf 9371846803936382615596) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 1112497971423395888) (lf 15906676901) (lf 15906676901)) (node (lf 141304224653533) (lf 8560226075896518934540) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155655) (lf 9445881521099734106302) (lf 8781713105571002810380) (lf 155655)) (node (lf 125905692598437) (lf 8412490000317058220056) (lf 120958090969136) (lf 125905692598437)) (node (lf 12953575611) (lf 9372062976718496792620) (lf 12953575611) (lf 12953575611)) (node (lf 1908841) (lf 1044938479656304700) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3293449) (lf 9445669795834234535956) (lf 1204243)) (node (lf 33538393350181) (lf 9372026936926361485336) (lf 8781695128555888640080) (lf 33538393350181)) (node (lf 57729259986953) (lf 8265105225299742343240) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630434348) (lf 76971719622664) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 101165808427158) (lf 3375425) (lf 1044919782925336602) (lf 101165808427158)) (node (lf 434227) (lf 6420241649148895789096) (lf 434227) (lf 434227)) (node (lf 135254360244374) (lf 135803645329416) (lf 135254360244374) (lf 135254360244374)) (node (lf 132507192074417) (lf 103359999082504) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8117288054694580748428) (lf 3424633) (lf 8560280130087163756576) (lf 8117288054694580748428)) (node (lf 94905178124558541550665754) (lf 8412724196293774934056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313249) (lf 990890334647713818) (lf 70925010313249) (lf 70925010313249)) (node (lf 2023655) (lf 6493974566855176880140) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483101701) (lf 70926889590881) (lf 6051252713483388846100) (lf 2483101701)) (node (lf 11342766215) (lf 8412526029114077249560) (lf 12617187388) (lf 11342766215)) (node (lf 96718788228421268288241712) (lf 9371783757939645825076) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731139051561) (lf 990906275217506384) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83417800140907063963435012) (lf 3326229) (lf 9445795896623801139220) (lf 83417800140907063963435012)) (node (lf 103915460010125) (lf 6862963500321660567580) (lf 1153051255569743960) (lf 103915460010125)) (node (lf 745539) (lf 8265105231896812109908) (lf 745539) (lf 745539)) (node (lf 1135037413930598572) (lf 9932275720) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 120409073901723) (lf 3293515) (lf 7305649331493499338784) (lf 120409073901723)) (node (lf 6936804533563976614036) (lf 9150368779262130241576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769369) (lf 806229005090111500) (lf 66526963769369) (lf 66526963769369)) (node (lf 8892402629997261095088) (lf 1044949469739221000) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1318945) (lf 5829873772398985314328) (lf 792723700276658212) (lf 1318945)) (node (lf 33539064438813) (lf 9298239969427482083368) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214430625952) (lf 1112503467907874848) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 8389615675) (lf 90169349013516) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 141304358969537) (lf 738671708655091732) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 8855301930079440338968) (lf 8707800060372300988486) (lf 89464347826477860678582280)) (node (lf 106115288670369) (lf 9298276004821570879540) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905372803301) (lf 130853897093208) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 6641530511650192507012) (lf 3326245) (lf 9445471640749164757018) (lf 6641530511650192507012)) (node (lf 131404458762415) (lf 7896071240443822080028) (lf 140753461313646) (lf 131404458762415)) (node (lf 6510223439) (lf 9372026976508780085344) (lf 6510223439) (lf 6510223439)) (node (lf 1144046262788374758) (lf 1153006175592333320) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 51131384569883) (lf 3342685) (lf 8707655924293503942688) (lf 51131384569883)) (node (lf 1466535) (lf 8412553059507934543912) (lf 1466535) (lf 1466535)) (node (lf 53332555817045) (lf 12013633548) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056403) (lf 17180917768) (lf 2056403) (lf 2056403))) (node (node (lf 123708011454623) (lf 6198817661073102192664) (lf 114360215797796) (lf 123708011454623)) (node (lf 106115557187741) (lf 9297996777246626889772) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241507) (lf 846775147242684452) (lf 15638241507) (lf 15638241507)) (node (lf 70926889361469) (lf 8707709956493916209164) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1294470) (lf 9482770506746634698944) (lf 103364025614356) (lf 1294470)) (node (lf 1342104577880981538) (lf 9150548914451132366872) (lf 8707908146763358076998) (lf 1342104577880981538)) (node (lf 15302459524) (lf 8855392024062220468288) (lf 15302459524) (lf 15302459524)) (node (lf 893035) (lf 1062977067421630568) (lf 893035) (lf 893035))) (node (node (lf 1253401) (lf 3506485) (lf 8781496940485470027802) (lf 1253401)) (node (lf 97318524526761) (lf 9150666010240467468316) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 9372081032898448162936) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 936838887815544840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 103914386186389) (lf 3211631) (lf 8781541979780278698016) (lf 103914386186389)) (node (lf 8120705081) (lf 8412616109902717845544) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 990890334245060628) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114405) (lf 81373255860236) (lf 16712114405) (lf 16712114405))) (node (node (lf 1017911383462019235) (lf 7822176175558769311768) (lf 103365904662576) (lf 1017911383462019235)) (node (lf 139100905906333) (lf 9150548925446248644652) (lf 139100905906333) (lf 139100905906333)) (node (lf 61029942616135) (lf 1112503468981616688) (lf 61029942616135) (lf 61029942616135)) (node (lf 139104664527037) (lf 990868890010189836) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548899) (lf 2105473) (lf 6051225691885624573972) (lf 548899)) (node (lf 125906229502117) (lf 9371720692151699734552) (lf 127555160834096) (lf 125906229502117)) (node (lf 12819325103) (lf 8855301942174068244526) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 936857586157355078) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812127763) (lf 3244301) (lf 1062930883168370708) (lf 1812127763)) (node (lf 59927477755949) (lf 6641584557038233780252) (lf 1044956066809086040) (lf 59927477755949)) (node (lf 57730333745161) (lf 8855446071655795523656) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091627) (lf 1062926485121237000) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 50029859659795) (lf 3522881) (lf 8560280126788628873242) (lf 50029859659795)) (node (lf 1532083) (lf 7379472340983537303592) (lf 1532083) (lf 1532083)) (node (lf 53332287348809) (lf 120958292295688) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419347177) (lf 1062952873400696840) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8117414157133615890572) (lf 3219847) (lf 127554087092256) (lf 8117414157133615890572)) (node (lf 1126004373065261234) (lf 9298167911833444024360) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010214945) (lf 1153019921233346586) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926620893241) (lf 720652912099065868) (lf 70926620893241) (lf 70926620893241)))) (node (node (node (lf 10000375941) (lf 70926889394241) (lf 7674566191972782178324) (lf 10000375941)) (node (lf 11745419399) (lf 9297969744653746339864) (lf 120958896275516) (lf 11745419399)) (node (lf 96718788228420168508112928) (lf 9371810779537410097204) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 66527500509225) (lf 1044949474772582480) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83418980840616371656237060) (lf 3244315) (lf 720660608680460314) (lf 83418980840616371656237060)) (node (lf 846773498580074636) (lf 8855211860285916020764) (lf 130856648556636) (lf 846773498580074636)) (node (lf 1925339) (lf 9150593983432754987092) (lf 1925339) (lf 1925339)) (node (lf 62129856897071) (lf 720660604922314760) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 981886983818403986) (lf 3244369) (lf 90170691190816) (lf 981886983818403986)) (node (lf 9002857884217955877012) (lf 7084360464600666636328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8255152219) (lf 806234502648332300) (lf 8255152219) (lf 8255152219)) (node (lf 958563) (lf 720904) (lf 958563) (lf 958563))) (node (node (lf 6509830175) (lf 6641530511643681980440) (lf 7305757420083579682852) (lf 6509830175)) (node (lf 35738221977629) (lf 9372080988917983051816) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 1112510064977739808) (lf 15772459235) (lf 15772459235)) (node (lf 16980599003) (lf 6936768482219049484300) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 40134926082057) (lf 141304224751841) (lf 6936768486617095995412) (lf 40134926082057)) (node (lf 101716705222821) (lf 7896107267041817853976) (lf 1044943972181147718) (lf 101716705222821)) (node (lf 7121298999747529801888) (lf 8486403096093294919738) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835899561) (lf 1112516666074136668) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957683957892) (lf 3195179) (lf 792718202718519322) (lf 7822230220957683957892)) (node (lf 1071961176731410598) (lf 9298023790048298139676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 132506252353737) (lf 8855473108646722584676) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983726) (lf 891800691847462920) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 33537319477261) (lf 3375461) (lf 8117414157129253093408) (lf 33537319477261)) (node (lf 2023615) (lf 9371783751342576058408) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 1062947927746248716) (lf 68725718556701) (lf 68725718556701)) (node (lf 1728691) (lf 1071986461069115400) (lf 1728691) (lf 1728691))) (node (node (lf 123708011454617) (lf 7895918115857467949080) (lf 990882084149723172) (lf 123708011454617)) (node (lf 103916399599773) (lf 9150449846254446313516) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789605) (lf 990890335318802468) (lf 15369789605) (lf 15369789605)) (node (lf 114852675792889672658288700) (lf 8117459182130410602508) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2214699017) (lf 3195139) (lf 7674737328758622568468) (lf 2214699017)) (node (lf 1342130966965370914) (lf 8486511163792654336024) (lf 1044949469739286608) (lf 1342130966965370914)) (node (lf 98530627489893313900199942) (lf 9298167925027583557696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 1071986465699643500) (lf 16846266603) (lf 16846266603))) (node (node (lf 48930482233365) (lf 3424567) (lf 108861986488346) (lf 48930482233365)) (node (lf 132503030849705) (lf 9372062967922403770396) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804051) (lf 84665818103816) (lf 14832804051) (lf 14832804051)) (node (lf 62129722499121) (lf 1062939679260966920) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121508719730843) (lf 3342703) (lf 114359947362336) (lf 121508719730843)) (node (lf 12416622745) (lf 9298059825442386935848) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 806232304564568090) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549845) (lf 5903651734897633214476) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528894308389) (lf 8486258962213521129496) (lf 8117459201921619902512) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 9150593961442522431532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777123) (lf 16577331248) (lf 131407277777123) (lf 131407277777123)) (node (lf 9445872513900345131196) (lf 1071933684510818316) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335429) (lf 70927023841345) (lf 7674539170375017906196) (lf 1335429)) (node (lf 8412526037914533249156) (lf 7822203197156533583896) (lf 8707908134668730171440) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 8486529190285791756334) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 13289021510) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3440913) (lf 8560280123490093989908) (lf 10403094675)) (node (lf 59926403915789) (lf 8412471988117571960860) (lf 15570108504) (lf 59926403915789)) (node (lf 15638077641) (lf 9150611991234194735176) (lf 15638077641) (lf 15638077641)) (node (lf 139104127639725) (lf 720657306387382280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10404369013426501156891) (lf 3227975) (lf 129752707727386) (lf 10404369013426501156891)) (node (lf 33538661720085) (lf 8855211866882985787432) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106505241) (lf 127555362160648) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419347121) (lf 13288128520) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521357615255) (lf 3539325) (lf 8707908125872637149216) (lf 88521357615255)) (node (lf 1548349) (lf 9150611973642008690728) (lf 1548349) (lf 1548349)) (node (lf 123709890896033) (lf 846764694902824992) (lf 123709890896033) (lf 123709890896033)) (node (lf 141303956185273) (lf 8707583855704349605900) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1220741) (lf 70926084087873) (lf 8560009907512451268628) (lf 1220741)) (node (lf 1384489) (lf 8855274908481676066840) (lf 127555966140476) (lf 1384489)) (node (lf 141300197744817) (lf 8486529193584326639668) (lf 141300197744817) (lf 141300197744817)) (node (lf 108807751488355205353373736) (lf 1112518864292118608) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 99516339626131) (lf 3359007) (lf 8707583863400931000346) (lf 99516339626131)) (node (lf 1062952877763625100) (lf 7084360458003596869660) (lf 9445777921807710224476) (lf 1062952877763625100)) (node (lf 5436448781) (lf 8855464093750886432854) (lf 5436448781) (lf 5436448781)) (node (lf 132507192090855) (lf 891797393312530440) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143888236557) (lf 3227993) (lf 9445471644047699640352) (lf 18143888236557)) (node (lf 516119) (lf 9150395800859894513704) (lf 516119) (lf 516119)) (node (lf 12765696388745191374874) (lf 1112492471449255948) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2007267) (lf 14764703752) (lf 2007267) (lf 2007267))) (node (node (lf 6509830169) (lf 7895909108658213191704) (lf 8707709969688055742500) (lf 6509830169)) (node (lf 68723839311901) (lf 8264952087519248678956) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772442787) (lf 1112516662047604768) (lf 15772442787) (lf 15772442787)) (node (lf 17114816699) (lf 8117360102938608271372) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9887797121271134789636) (lf 141304224555201) (lf 8117360107336654782484) (lf 9887797121271134789636)) (node (lf 828759099802173604) (lf 7896161310237346398232) (lf 120959567364166) (lf 828759099802173604)) (node (lf 9445602264933327044768) (lf 9298185936127558189114) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835670185) (lf 15570722920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671562903) (lf 3326251) (lf 8707655920994969059354) (lf 10671562903)) (node (lf 4362477615) (lf 9298167905236374257692) (lf 4362477615) (lf 4362477615)) (node (lf 16107962577) (lf 9298276031209849946212) (lf 16107962577) (lf 16107962577)) (node (lf 62129856946257) (lf 10737680392) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51129237020685) (lf 3309929) (lf 8781496943784004911136) (lf 51129237020685)) (node (lf 9076653869361316282518) (lf 8412580081105698816040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121531399715726917660) (lf 1153057303689166860) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8121131109) (lf 5903624713299868942348) (lf 8121131109) (lf 8121131109))) (node (node (lf 1008911880453079192) (lf 9297870665461944008728) (lf 8707854084876131860516) (lf 1008911880453079192)) (node (lf 106115557138589) (lf 8412616112101741101100) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443580645) (lf 1153019921904435236) (lf 16443580645) (lf 16443580645)) (node (lf 139105067180221) (lf 9445624755439914237964) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 5436088333) (lf 3318163) (lf 8707754996888236507156) (lf 5436088333)) (node (lf 3288702989) (lf 8486529178191163850776) (lf 8707854109065387671632) (lf 3288702989)) (node (lf 126457260597382) (lf 8855473088855513284672) (lf 126457260597382) (lf 126457260597382)) (node (lf 1941613) (lf 666609712007053320) (lf 1941613) (lf 1941613))) (node (node (lf 48932092846089) (lf 3440955) (lf 8117504225823265783834) (lf 48932092846089)) (node (lf 132504104607917) (lf 7084360459103108497438) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832803989) (lf 98417296834568) (lf 14832803989) (lf 14832803989)) (node (lf 70926083956785) (lf 891809487940616200) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 103914654638221) (lf 3482023) (lf 9445669802431304302624) (lf 103914654638221)) (node (lf 16711688377) (lf 8855392010868080934952) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763703452) (lf 846775146571595802) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16443416757) (lf 7674539165976971395084) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274414894044026257412) (lf 9371702677753190219800) (lf 114361021104176) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 9150611975841031946284) (lf 4362592287) (lf 4362592287)) (node (lf 128108608413863) (lf 1112518862144634928) (lf 128108608413863) (lf 128108608413863)) (node (lf 9445872510601273245884) (lf 9445723834631716569100) (lf 9445872510601273245884) (lf 9445872510601273245884)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 8707908114877520871436) (lf 155653)) (node (lf 99517413499043) (lf 7822194189957278826520) (lf 1044931877553242160) (lf 99517413499043)) (node (lf 8523341871) (lf 9150666019036560490540) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 1112510066856788028) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219425) (lf 3211529) (lf 8560226080294565445652) (lf 5436219425)) (node (lf 4094009357) (lf 9150620972045170425880) (lf 130855843250256) (lf 4094009357)) (node (lf 44535120453641) (lf 9298276011418640646208) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016824881924623630630988) (lf 846753699786227720) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 87971199107220) (lf 3326269) (lf 9445669799132769419290) (lf 87971199107220)) (node (lf 1080969475564880044) (lf 9298185920734395400222) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135254360342726) (lf 108863664209928) (lf 135254360342726) (lf 135254360342726)) (node (lf 132507192107185) (lf 1044931877552914440) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121508719730837) (lf 3252619) (lf 1071944679627096096) (lf 121508719730837)) (node (lf 1531963) (lf 8855401018067335692328) (lf 1531963) (lf 1531963)) (node (lf 53332555800609) (lf 936847139119169562) (lf 53332555800609) (lf 53332555800609)) (node (lf 974935) (lf 8707556834106585333772) (lf 974935) (lf 974935)))) (node (node (node (lf 1089541) (lf 70927023743041) (lf 8707556838504631844884) (lf 1089541)) (node (lf 6912548903) (lf 7084360455804573614104) (lf 8707755018878469062716) (lf 6912548903)) (node (lf 70922862567457) (lf 8486340042399976734772) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129454227497) (lf 1153030368271532102) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1220629) (lf 3227925) (lf 130851816718356) (lf 1220629)) (node (lf 103915728511117) (lf 9371702679952213475356) (lf 1071984262045827160) (lf 103915728511117)) (node (lf 876621) (lf 9298239987019668127816) (lf 876621) (lf 876621)) (node (lf 1135039063399416036) (lf 936830091722391560) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 120409073885339) (lf 3195211) (lf 9445795899922336022554) (lf 120409073885339)) (node (lf 103916265447573) (lf 7084333443002902364200) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 140749501890568) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303419117745) (lf 114355115524104) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671579287) (lf 837753098071392280) (lf 6936768495413189017636) (lf 10671579287)) (node (lf 33539064504365) (lf 9298194933431208296488) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589652128) (lf 936836688792412192) (lf 140752589652128) (lf 140752589652128)) (node (lf 1153058410315186360) (lf 7305649320498383061004) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1368199) (lf 141304359002305) (lf 6936714443421567451156) (lf 1368199)) (node (lf 57727112224777) (lf 8265006119719660945432) (lf 8117504250012521594950) (lf 57727112224777)) (node (lf 106115557105825) (lf 9150666023434607001652) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835915977) (lf 2023512) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516071190661) (lf 3227941) (lf 7674584209669826576410) (lf 99516071190661)) (node (lf 11142328850567662002214) (lf 9371756723147742019612) (lf 140753058660456) (lf 11142328850567662002214)) (node (lf 7449747535) (lf 9298194964217533874272) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 1044919782924828680) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51129237069845) (lf 3244381) (lf 8117360113933724549152) (lf 51129237069845)) (node (lf 1515671) (lf 7822257249148155150376) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 98415686647820) (lf 16846119067) (lf 16846119067)) (node (lf 2023635) (lf 15570108424) (lf 2023635) (lf 2023635))) (node (node (lf 123705863954589) (lf 9150287705672744402968) (lf 8707755005684329529380) (lf 123705863954589)) (node (lf 95507501207548606221221916) (lf 7084387488397454164012) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 64328745918501) (lf 1153057305031344160) (lf 64328745918501) (lf 64328745918501)) (node (lf 68727731888189) (lf 8117414146134136815628) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 94568470126724) (lf 9482770506747171700960) (lf 7305757411287486660628) (lf 94568470126724)) (node (lf 1044936280432255140) (lf 9371900836136794882072) (lf 129755660517446) (lf 1044936280432255140)) (node (lf 15369576581) (lf 9372062984415078187066) (lf 15369576581) (lf 15369576581)) (node (lf 9150666052578913616040) (lf 16577839214) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671546503) (lf 3391797) (lf 103364428267546) (lf 10671546503)) (node (lf 7583703081) (lf 9371972895929856196636) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 9298276037806919712880) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202577) (lf 792723697592205320) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 103914654638235) (lf 3309933) (lf 108862389141536) (lf 103914654638235)) (node (lf 8120639541) (lf 9371810772940340330536) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977949) (lf 891811142442729492) (lf 123709890977949) (lf 123709890977949)) (node (lf 7852564533) (lf 7674512144379207122956) (lf 7852564533) (lf 7852564533))) (node (node (lf 11208532131) (lf 6862945483724127797272) (lf 140748495257636) (lf 11208532131)) (node (lf 103915996946589) (lf 7896161321232462676012) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443547813) (lf 936845484885434416) (lf 16443547813) (lf 16443547813)) (node (lf 141304224653501) (lf 8707800028486463782924) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 286727) (lf 1153061709118619838) (lf 9445795892225754628108) (lf 286727)) (node (lf 125906229469349) (lf 8855211858086892765208) (lf 8560280138883256778800) (lf 125906229469349)) (node (lf 12953575599) (lf 9372080991117006307372) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243941) (lf 1112516663926652988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1543675923) (lf 3326217) (lf 990873288056700948) (lf 1543675923)) (node (lf 26941055082509) (lf 9298275989428408090648) (lf 8781713142954398154832) (lf 26941055082509)) (node (lf 57730333810761) (lf 8486466154184659615816) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824868412175078228012) (lf 990868890009567240) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101165808427156) (lf 3408193) (lf 1062934181703254042) (lf 101165808427156)) (node (lf 483379) (lf 6641602578033813061672) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 12013207560) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419363537) (lf 990895278289027080) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8707854082677108604960) (lf 8117414157133615939732)) (node (lf 105016045559963) (lf 8486511172588747358248) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010280529) (lf 12013748250) (lf 70925010280529) (lf 70925010280529)) (node (lf 2023639) (lf 6936696424625011425292) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1409392645) (lf 70926889590849) (lf 6493974571253223391252) (lf 1409392645)) (node (lf 15503532199) (lf 8486313005409049673752) (lf 1044938474623008828) (lf 15503532199)) (node (lf 96718788228421268288241696) (lf 8265006135112823734324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642313) (lf 1112510068198965328) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 83418980732527781374738436) (lf 3490073) (lf 6051252716781923729434) (lf 83418980732527781374738436)) (node (lf 130304812884133) (lf 7084324429206577840156) (lf 1153052355081388120) (lf 130304812884133)) (node (lf 876611) (lf 8412679184486756958292) (lf 876611) (lf 876611)) (node (lf 1135039063399366828) (lf 1044916484389896200) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 837756402579759250) (lf 3342667) (lf 7674584212968361459744) (lf 837756402579759250)) (node (lf 9002857885867424759972) (lf 9297942731852075089960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426767385) (lf 1112473779751305228) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445818464107209818288) (lf 1062963868517138440) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214846489) (lf 6198808653873847435288) (lf 8117360116132747804708) (lf 2214846489)) (node (lf 68723570860077) (lf 9372026945722454507560) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 98417028825120) (lf 1859683) (lf 1859683)) (node (lf 8523833403) (lf 8707601870102859120652) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2751537159) (lf 141304358904001) (lf 8117306064141126238228) (lf 2751537159)) (node (lf 97318121824421) (lf 9150449835259330035736) (lf 9445669823322025230406) (lf 97318121824421)) (node (lf 141300197695665) (lf 9372062981116543303732) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789388489) (lf 140749501890648) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822122132367603810436) (lf 3424553) (lf 6936768489915630878746) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 8265006121918684200988) (lf 9445795942803289505896) (lf 16040468655)) (node (lf 7583965263) (lf 9298276029010826690656) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913796782) (lf 738678302235164680) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143888187405) (lf 3318163) (lf 8781442900588476366880) (lf 18143888187405)) (node (lf 1466519) (lf 8855274917277769089064) (lf 1466519) (lf 1466519)) (node (lf 53332555816989) (lf 16577036300) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056371) (lf 1062977062656868360) (lf 2056371) (lf 2056371))) (node (node (lf 106113677893785) (lf 6346391613663047041048) (lf 8707800041680603316260) (lf 106113677893785)) (node (lf 139101174472891) (lf 7379562415175108132908) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108474425509) (lf 891811143516471332) (lf 128108474425509) (lf 128108474425509)) (node (lf 68727329366077) (lf 8781496932788888633356) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1425542) (lf 9482770504547611443392) (lf 8560136008302017871892) (lf 1425542)) (node (lf 1342130966160048162) (lf 9298122867041077215256) (lf 9445795924111591833670) (lf 1342130966160048162)) (node (lf 15302557828) (lf 8855401031261475225664) (lf 15302557828) (lf 15302557828)) (node (lf 909419) (lf 1071984266676387944) (lf 909419) (lf 909419))) (node (node (lf 13745439023113) (lf 3522869) (lf 7674737332057157451802) (lf 13745439023113)) (node (lf 106114751783085) (lf 9298239962830412316700) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133264076883) (lf 98415686025224) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129722695729) (lf 90165859352584) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121506572230805) (lf 3244399) (lf 9445624766435030515744) (lf 121506572230805)) (node (lf 8120639529) (lf 8486403086197690269736) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 1062947928283119636) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114389) (lf 8559955859918876213260) (lf 16712114389) (lf 16712114389))) (node (node (lf 1351717) (lf 7895963151853741735960) (lf 8707709976285125509168) (lf 1351717)) (node (lf 7084401006900703232156) (lf 8412724198492798189612) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808365639) (lf 135801497911344) (lf 61029808365639) (lf 61029808365639)) (node (lf 139104664395965) (lf 9395961868) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023841401) (lf 6493947549655459119124) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 6641611576436974796824) (lf 129754184122416) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 9298023799943902789678) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642343) (lf 1112503470458011718) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570256915) (lf 3260685) (lf 1071938082557329428) (lf 5570256915)) (node (lf 59926672416781) (lf 6862945485923151052828) (lf 1062970465587003480) (lf 59926672416781)) (node (lf 14027399367) (lf 9150593976835685220424) (lf 14027399367) (lf 14027399367)) (node (lf 132507057873069) (lf 1071933684510195720) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 50031738707987) (lf 3547567) (lf 8707854079378573721626) (lf 50031738707987)) (node (lf 1466531) (lf 8264916056523206393896) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 120954265763848) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507057856721) (lf 936857579513495560) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 3375485) (lf 129753110380576) (lf 1302559)) (node (lf 9224227824150620029082) (lf 9371954888128416448552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976316444704) (lf 1153057304628690970) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 113643749955258445950943288) (lf 8117288045344570212364) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11074117765) (lf 70926621089889) (lf 720657310145576980) (lf 11074117765)) (node (lf 15503581351) (lf 9371756720948718764056) (lf 8560280145480326545468) (lf 15503581351)) (node (lf 106115691421873) (lf 8486403092794760036404) (lf 106115691421873) (lf 106115691421873)) (node (lf 108807751488355205487820872) (lf 1062963868517138483) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 86321931657363) (lf 3277083) (lf 8117288053041151606810) (lf 86321931657363)) (node (lf 1062952877965025444) (lf 9150359765465805717532) (lf 140752253354076) (lf 1062952877965025444)) (node (lf 1917146) (lf 9150611997831264501844) (lf 1917146) (lf 1917146)) (node (lf 69826438291503) (lf 738675003700232200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983952621714) (lf 3293521) (lf 8560027928508030550048) (lf 981886983952621714)) (node (lf 516153) (lf 8264952085320225423400) (lf 516153) (lf 516153)) (node (lf 6241869851) (lf 806241099718197260) (lf 6241869851) (lf 6241869851)) (node (lf 111830139851395718072385586) (lf 127550328864776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 35736342732825) (lf 6862891440528599253016) (lf 846766895805202468) (lf 35736342732825)) (node (lf 68723839311925) (lf 6862999537914772619308) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 12013797408) (lf 15369789603) (lf 15369789603)) (node (lf 16980598971) (lf 7305703363693911605260) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 79791760605869319544422404) (lf 141304224751809) (lf 7305703368091958116372) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 8265042148516679974936) (lf 1062958370959065158) (lf 128104984289445)) (node (lf 9445602264933595545776) (lf 9298059835337991585850) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474212521) (lf 1062970470351863900) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957885309060) (lf 3244331) (lf 8117360110635189665818) (lf 7822230220957885309060)) (node (lf 1450033) (lf 8412616103305648078876) (lf 1450033) (lf 1450033)) (node (lf 131956429430984) (lf 9150621013826612281444) (lf 131956429430984) (lf 131956429430984)) (node (lf 1974385) (lf 936836688792256520) (lf 1974385) (lf 1974385))) (node (node (lf 51129505521677) (lf 3539301) (lf 103364830920736) (lf 51129505521677)) (node (lf 1368215) (lf 7822284270745919422504) (lf 1368215) (lf 1368215)) (node (lf 105181121531399715726983244) (lf 1071955127001006092) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9224480056518695862450) (lf 1153051255569743880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 864779649745649816) (lf 8486213926217247342616) (lf 11006574628) (lf 864779649745649816)) (node (lf 139100906021037) (lf 9298023798844391161900) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081112293) (lf 12013830180) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224768237) (lf 108861046964236) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 3288440841) (lf 3227907) (lf 8117459186528457113620) (lf 3288440841)) (node (lf 1417261) (lf 8855446045267516456984) (lf 1062963868517204048) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 9371954901322555981888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943843) (lf 1112519965682810988) (lf 16040943843) (lf 16040943843))) (node (node (lf 48929945329673) (lf 3522871) (lf 8707755000186771390490) (lf 48929945329673)) (node (lf 132504104607919) (lf 9372080982320913285148) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785941) (lf 98416625664008) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084153425) (lf 1071946878649925640) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 88521223348365) (lf 3375473) (lf 8560226086891635212320) (lf 88521223348365)) (node (lf 16711622837) (lf 9371846801737359360040) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520916) (lf 806234503587856410) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549813) (lf 6493947545257412608012) (lf 16980549813) (lf 16980549813))) (node (node (lf 88253503491431971867082756) (lf 8855193843688383250456) (lf 108863462883376) (lf 88253503491431971867082756)) (node (lf 9298023808193998979228) (lf 9298167914032467279916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608643271) (lf 1044933531652653104) (lf 128108608643271) (lf 128108608643271)) (node (lf 9445872513900345000124) (lf 1152998479011446796) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 70927023808625) (lf 693635712381304852) (lf 1204359)) (node (lf 8412526040113556504708) (lf 7895990173451506008088) (lf 891816086218522684) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 9150611976940543574062) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 16577511494) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3490065) (lf 8707854076080038838292) (lf 14161191059)) (node (lf 59927477723149) (lf 8486258964412544385052) (lf 15838576728) (lf 59927477723149)) (node (lf 127557309112518) (lf 8855473093253559795784) (lf 127557309112518) (lf 127557309112518)) (node (lf 139104396091621) (lf 738671705165299720) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10404369013426366930962) (lf 3260743) (lf 130852219371546) (lf 10404369013426366930962)) (node (lf 64325524299813) (lf 9150359772062875484200) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426882073) (lf 135805256138760) (lf 66526426882073) (lf 66526426882073)) (node (lf 132507057660081) (lf 1044943972181000200) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805829787) (lf 3359103) (lf 8781695102167609573408) (lf 10805829787)) (node (lf 35738222026805) (lf 9298185926231953539112) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474209) (lf 846775146974248992) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153058410315284712) (lf 8781370831999322030092) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1351813) (lf 116061638501487749844697152) (lf 8707583860102396117012) (lf 1351813)) (node (lf 22542605918217) (lf 9297996766251510611992) (lf 129754989428796) (lf 22542605918217)) (node (lf 141300197744801) (lf 8855464075059188760628) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789404901) (lf 1071971072536854608) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117108525670547) (lf 3178785) (lf 9445453626350655242266) (lf 117108525670547)) (node (lf 8707709976289488437388) (lf 8486313007608072929308) (lf 8781713149551467921500) (lf 8707709976289488437388)) (node (lf 7315628109) (lf 9150611998930776129622) (lf 7315628109) (lf 7315628109)) (node (lf 140203907735787) (lf 936833390257324040) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 33537319477275) (lf 3277145) (lf 6936768493214165762080) (lf 33537319477275)) (node (lf 93696104730989123072213014) (lf 9297969753449839362088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 891811141905858572) (lf 14832853203) (lf 14832853203)) (node (lf 2007251) (lf 1044956066809085960) (lf 2007251) (lf 2007251))) (node (node (lf 6510092321) (lf 8264843990133075312664) (lf 8781496945983028166692) (lf 6510092321)) (node (lf 33538661785629) (lf 8855247897879028072492) (lf 33538661785629) (lf 33538661785629)) (node (lf 1053968771944571042) (lf 1062947929088426016) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 16846250171) (lf 96766418878476) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 94568470126724) (lf 141303956250849) (lf 96766955749396) (lf 94568470126724)) (node (lf 8560118009301034123428) (lf 8265096191712208519192) (lf 8560280150977884684358) (lf 8560118009301034123428)) (node (lf 9445602263833815416992) (lf 9150620990736868098106) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9150666052579048063176) (lf 16577790056) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268893319) (lf 3359023) (lf 8781442897289941483546) (lf 10268893319)) (node (lf 62126769446959) (lf 9371954881531346681884) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 9372063007504822370404) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946225) (lf 1044923081459761160) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51131384569877) (lf 3178861) (lf 9445579730438756728864) (lf 51131384569877)) (node (lf 1515577) (lf 8486367057400671240232) (lf 1515577) (lf 1515577)) (node (lf 105181121517887267174711324) (lf 806232304161914900) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8121131093) (lf 6051198665889813790732) (lf 8121131093) (lf 8121131093))) (node (node (lf 1008911880453062808) (lf 9371657641756916432920) (lf 8781641061171104284708) (lf 1008911880453062808)) (node (lf 139101174472885) (lf 8486403088396713525292) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638241445) (lf 1153057305299779620) (lf 15638241445) (lf 15638241445)) (node (lf 139105067049149) (lf 936825694213242892) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 5436219405) (lf 3326211) (lf 8781541973183208931348) (lf 5436219405)) (node (lf 7315267629) (lf 8855464059666025971736) (lf 8781641085360360095824) (lf 7315267629)) (node (lf 126458200121478) (lf 9150620994035402981440) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129722712165) (lf 693631310173929480) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 84628054252200188107210772) (lf 3522875) (lf 114359544709146) (lf 84628054252200188107210772)) (node (lf 132504104607913) (lf 7084387480700872769566) (lf 132504104607913) (lf 132504104607913)) (node (lf 134705007206549) (lf 135800692178952) (lf 134705007206549) (lf 134705007206549)) (node (lf 111225898279995991730552880) (lf 936845484885409800) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 121506840682637) (lf 3539313) (lf 990879885126467616) (lf 121506840682637)) (node (lf 12416524441) (lf 9150539916047970631720) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232471708) (lf 1112492472388780058) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9298276040562678857908) (lf 693631314334793740) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88255274414894044227608580) (lf 6420241640352802766872) (lf 8560226095687728234544) (lf 88255274414894044227608580)) (node (lf 8523358271) (lf 9371972904725949218860) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526599) (lf 1112519961656279088) (lf 131407143526599) (lf 131407143526599)) (node (lf 2089087) (lf 127552744914956) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 286725) (lf 140204578824383) (lf 8781695091172493295628) (lf 286725)) (node (lf 125905692565667) (lf 7895981166252251250712) (lf 1062946276331159600) (lf 125905692565667)) (node (lf 8523341855) (lf 9298239971626505338924) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 12617932860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225005489071423496) (lf 3227913) (lf 8707800032884510294036) (lf 1225005489071423496)) (node (lf 7315365933) (lf 9150666008041444212760) (lf 140751448047696) (lf 7315365933)) (node (lf 57730333745223) (lf 9372062987713613070400) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824881924623630630956) (lf 891789696731021320) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 828750302635278484) (lf 3277119) (lf 990876586591584282) (lf 828750302635278484)) (node (lf 1080969475564880040) (lf 8855473070163815612446) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 135254360342678) (lf 135802974158856) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303419363561) (lf 1062946276330831880) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 121508719730829) (lf 3375481) (lf 1153009474127724576) (lf 121508719730829)) (node (lf 4094124059) (lf 9150548923247225389096) (lf 4094124059) (lf 4094124059)) (node (lf 70925010313297) (lf 936833392875012122) (lf 70925010313297) (lf 70925010313297)) (node (lf 2040055) (lf 9445426597056309575692) (lf 2040055) (lf 2040055)))) (node (node (node (lf 872488965) (lf 70927023611969) (lf 8781343814799604269076) (lf 872488965)) (node (lf 6912598055) (lf 7379508360984463310872) (lf 114361826410556) (lf 6912598055)) (node (lf 70922862469153) (lf 8855274923874838855732) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500738633) (lf 990906273405468723) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004497941) (lf 3277077) (lf 140747421515796) (lf 29139004497941)) (node (lf 130304812916909) (lf 6420241642551826022428) (lf 1153049056546455640) (lf 130304812916909)) (node (lf 745551) (lf 9372026963314640552008) (lf 745551) (lf 745551)) (node (lf 1080994218402152620) (lf 81369766199304) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 102815008776339) (lf 3244363) (lf 6493992592248802672672) (lf 102815008776339)) (node (lf 101716973625493) (lf 8412499016312405999656) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 140754065293320) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445818464107210014928) (lf 990906273405468680) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12819095707) (lf 837761894164414504) (lf 7305703376888051138596) (lf 12819095707)) (node (lf 33539064504349) (lf 9371981909726180720680) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214430625952) (lf 936847139521822752) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 8523849851) (lf 7674584201973245181964) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1630343) (lf 141304358969585) (lf 7305649324896429572116) (lf 1630343)) (node (lf 57727649128457) (lf 8412580072309605793816) (lf 114362497499206) (lf 57727649128457)) (node (lf 141300197728433) (lf 9298239976024551850036) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835915945) (lf 129754385449048) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117110136316053) (lf 3260709) (lf 8117306067439661121562) (lf 117110136316053)) (node (lf 11879702695) (lf 7084387479601361141788) (lf 130857722298476) (lf 11879702695)) (node (lf 7449731143) (lf 9150666047623862812768) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 1062934181702746120) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 33537051025421) (lf 3277149) (lf 96767761055776) (lf 33537051025421)) (node (lf 2023609) (lf 7896044225443127574568) (lf 2023609) (lf 2023609)) (node (lf 1126020867820241050) (lf 990890333708189708) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2023603) (lf 15838576648) (lf 2023603) (lf 2023603))) (node (node (lf 106113677910169) (lf 9297861658262689251352) (lf 936838888352776228) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 7379535393577343860780) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134604255219359170596) (lf 806241101328810020) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70926889492573) (lf 103363488743436) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11745353863) (lf 9482770506747171700928) (lf 846758099712180244) (lf 11745353863)) (node (lf 3154485283) (lf 8265105198911463276568) (lf 130855172161606) (lf 3154485283)) (node (lf 15302557896) (lf 8486403099391829803072) (lf 15302557896) (lf 15302557896)) (node (lf 1925227) (lf 17181335680) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 3424565) (lf 8560136011600552755226) (lf 14429708439)) (node (lf 7583834161) (lf 8855473069064303984668) (lf 7583834161) (lf 7583834161)) (node (lf 14698569875) (lf 9372063014101892137072) (lf 14698569875) (lf 14698569875)) (node (lf 70926084202545) (lf 846766893925957640) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 121506840682651) (lf 3342701) (lf 8560181050895361425440) (lf 121506840682651)) (node (lf 4362543145) (lf 7822320299542938452008) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 936847138716516372) (lf 139103053766869) (lf 139103053766869)) (node (lf 7852433461) (lf 666609716570521612) (lf 7852433461) (lf 7852433461))) (node (node (lf 15235063971) (lf 7084306412609045069848) (lf 846773492874969136) (lf 15235063971)) (node (lf 139100905971885) (lf 8265096202707324796972) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 936847140595564592) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224522429) (lf 8781587004781436207116) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 286739) (lf 1153061708850118846) (lf 9445804899425009385484) (lf 286739)) (node (lf 125905424130181) (lf 9150359763266782461976) (lf 8707854091473201627184) (lf 125905424130181)) (node (lf 12953575583) (lf 9297996778346138517550) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 1062952878165819452) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812111379) (lf 3178765) (lf 9932832788) (lf 1812111379)) (node (lf 59926672416805) (lf 9372062965723380514840) (lf 9445795929609149972560) (lf 59926672416805)) (node (lf 48933703852041) (lf 8855401035659521736776) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016824881924623227781164) (lf 9395339272) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1269787) (lf 3440961) (lf 1071941381092212762) (lf 1269787)) (node (lf 417811) (lf 6862963506918730334248) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 16576610312) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303419363505) (lf 12616957960) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8117414157133615939724) (lf 3473785) (lf 8781641058972081029152) (lf 8117414157133615939724)) (node (lf 138001394393243) (lf 8855446054063609479208) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332287299617) (lf 1062947928685772826) (lf 53332287299617) (lf 53332287299617)) (node (lf 2039929) (lf 7305631306099873546252) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 70926889525345) (lf 6936696429023057936404) (lf 2483134469)) (node (lf 11745419427) (lf 8855247886883911794712) (lf 1062952873400926268) (lf 11745419427)) (node (lf 96718788228421268288176160) (lf 8486367063997741006900) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66528037642281) (lf 13960110160) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980840616371656237074) (lf 3162395) (lf 6936696432321592819738) (lf 83418980840616371656237074)) (node (lf 130303739076749) (lf 7379472334386467536924) (lf 127558113624156) (lf 130303739076749)) (node (lf 876635) (lf 9150548947436481200212) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 1062930883167813640) (lf 1957999) (lf 1957999))) (node (node (lf 981871590655615122) (lf 3178833) (lf 738678305724858400) (lf 981871590655615122)) (node (lf 9002857885867424759956) (lf 9371729708147047514152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297449857048) (lf 806232303625043980) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9445818464106941382832) (lf 1071971067906097160) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 35736342749209) (lf 6346382606463792283672) (lf 96768029491236) (lf 35736342749209)) (node (lf 68723570860061) (lf 9298275998224501112872) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 990879885126164512) (lf 6913040483) (lf 6913040483)) (node (lf 17114833147) (lf 8781388846397831544844) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2751668233) (lf 141304358772929) (lf 90169885884436) (lf 2751668233)) (node (lf 128104447402149) (lf 9298023787849274884120) (lf 990900775847395398) (lf 128104447402149)) (node (lf 141300197695649) (lf 8265006138411358617658) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789388457) (lf 14765416540) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230220957885309074) (lf 3457321) (lf 7305703371390492999706) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 8855301932278463594524) (lf 9445804952201567518828) (lf 16040452263)) (node (lf 7583965257) (lf 9372063005305799114848) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374702) (lf 792721498568917000) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 33537319477269) (lf 3375457) (lf 7305757417884556427296) (lf 33537319477269)) (node (lf 1564839) (lf 9150422822457658785832) (lf 1564839) (lf 1564839)) (node (lf 68725718605853) (lf 1044933529236733964) (lf 68725718605853) (lf 68725718605853)) (node (lf 1859795) (lf 1071984262045827080) (lf 1859795) (lf 1859795))) (node (node (lf 123705863938201) (lf 6862900447727854010392) (lf 8781587017975575740452) (lf 123705863938201)) (node (lf 103916399665325) (lf 7896071249239915102252) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906676963) (lf 936847139790258212) (lf 15906676963) (lf 15906676963)) (node (lf 68726792364093) (lf 7674737324360576057356) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1425566) (lf 9482761497348356702400) (lf 8707709960891962720276) (lf 1425566)) (node (lf 1342130966965370924) (lf 9371909843336049639448) (lf 990906273405534288) (lf 1342130966965370924)) (node (lf 1630279) (lf 8855446067257749012544) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1153049059969204328) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346057) (lf 3359031) (lf 891797394520850458) (lf 48929945346057)) (node (lf 132503030849709) (lf 9372026939125384740892) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327672078421) (lf 135799081369608) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926084186193) (lf 990882084149297160) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 103914386186381) (lf 3285391) (lf 936836689329520672) (lf 103914386186381)) (node (lf 12953526453) (lf 8855337967672552390696) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 1071955127537877012) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114357) (lf 8707529812508821061644) (lf 16712114357) (lf 16712114357))) (node (node (lf 29139809902627) (lf 8264898033328603856920) (lf 7674737344151785357360) (lf 29139809902627)) (node (lf 9298023808194401697964) (lf 8486511174787770613804) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029808136231) (lf 990890336124108848) (lf 61029808136231) (lf 61029808136231)) (node (lf 139104127525053) (lf 1044912086343942156) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1106053) (lf 70927023841393) (lf 6936669407425293664276) (lf 1106053)) (node (lf 8412526040113757855906) (lf 6862972505321892069400) (lf 130853695766576) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 9150593962542034059310) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243913) (lf 135802974306374) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 82814444134824463330082835) (lf 3293453) (lf 1153002877057957908) (lf 82814444134824463330082835)) (node (lf 33538124849165) (lf 7084306414808068325404) (lf 1071977664975962200) (lf 33538124849165)) (node (lf 15638012103) (lf 8486529204579442917448) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639781) (lf 1152998479010824200) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10404224882845128286226) (lf 3162439) (lf 9445723842328297963546) (lf 10404224882845128286226)) (node (lf 1466515) (lf 8412490009113151242280) (lf 1466515) (lf 1466515)) (node (lf 53332287348761) (lf 1466376) (lf 53332287348761) (lf 53332287348761)) (node (lf 132507057856689) (lf 108857557303304) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636831121435) (lf 3391869) (lf 130852622024736) (lf 34636831121435)) (node (lf 1126003273486450842) (lf 8486529186987256873000) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12987084341976047943712) (lf 806234503990509600) (lf 12987084341976047943712) (lf 12987084341976047943712)) (node (lf 113643491687329514818043960) (lf 87970325725196) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1155205) (lf 70926621089857) (lf 8117288049742616723476) (lf 1155205)) (node (lf 15503515783) (lf 7084387477402337886232) (lf 8707854098070271393852) (lf 15503515783)) (node (lf 106115691421857) (lf 9150593965840568942644) (lf 106115691421857) (lf 106115691421857)) (node (lf 108807456308923179341512744) (lf 1062963873282097232) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516071190675) (lf 3293467) (lf 87971265249306) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 9297933718055750565916) (lf 8707908158857985982556) (lf 1062946280693858444)) (node (lf 6241787981) (lf 8855446079352376918102) (lf 6241787981) (lf 6241787981)) (node (lf 110621361578709332567834702) (lf 792718200033984520) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1286173) (lf 3342673) (lf 8707601881097975398432) (lf 1286173)) (node (lf 466983) (lf 8412526037910170271784) (lf 466983) (lf 466983)) (node (lf 6107586587) (lf 1112485874379390988) (lf 6107586587) (lf 6107586587)) (node (lf 2023669) (lf 129749620555784) (lf 2023669) (lf 2023669))) (node (node (lf 4362346525) (lf 7084252369413516525592) (lf 8117414159328276348964) (lf 4362346525)) (node (lf 35738221912093) (lf 7084360466799689891884) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 16577200160) (lf 15772475619) (lf 15772475619)) (node (lf 17114816747) (lf 7674638245168773726220) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1155085) (lf 141304224686305) (lf 7674638249566820237332) (lf 1155085)) (node (lf 128105521160357) (lf 8486403077401597247512) (lf 1071965570348023878) (lf 128105521160357)) (node (lf 9445602264933595545760) (lf 9298113878533520130106) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803273) (lf 1071977669606621276) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5838659603) (lf 3260715) (lf 96767358402586) (lf 5838659603)) (node (lf 3288719401) (lf 9150485866255372320796) (lf 3288719401) (lf 3288719401)) (node (lf 15034097864) (lf 9150666049822886068324) (lf 15034097864) (lf 15034097864)) (node (lf 62129856946281) (lf 87966836064264) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51131384602653) (lf 3359079) (lf 8560136014899087638560) (lf 51131384602653)) (node (lf 2023591) (lf 7896071247040891846696) (lf 2023591) (lf 2023591)) (node (lf 105180088500219139439820828) (lf 1112519959240359948) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2007157) (lf 1153052355081388040) (lf 2007157) (lf 2007157))) (node (node (lf 1008894837821505688) (lf 8855148807692109463576) (lf 1062939679261392932) (lf 1008894837821505688)) (node (lf 139100906021021) (lf 9371810775139363586092) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906709733) (lf 1062947929356861476) (lf 15906709733) (lf 15906709733)) (node (lf 141304224768189) (lf 8560181039900245147660) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 5435924489) (lf 3260675) (lf 108861583835156) (lf 5435924489)) (node (lf 3288703013) (lf 9150593950447406153752) (lf 120960238452816) (lf 3288703013)) (node (lf 126458200129735) (lf 8855464081656258527296) (lf 126458200129735) (lf 126458200129735)) (node (lf 16846282987) (lf 1153051258992459884) (lf 16846282987) (lf 16846282987))) (node (node (lf 48932092846101) (lf 3359035) (lf 8781541976481743814682) (lf 48932092846101)) (node (lf 106114751766697) (lf 6641584558137745408030) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916693) (lf 135800021008392) (lf 14295916693) (lf 14295916693)) (node (lf 70926084153393) (lf 1153011673150554120) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 103914654638229) (lf 3441009) (lf 8707800039481580060704) (lf 103914654638229)) (node (lf 12953526441) (lf 7896161319033439420456) (lf 12953526441) (lf 12953526441)) (node (lf 1008927827197329564) (lf 806241100657721370) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16443547861) (lf 6936669403027247153164) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274414894044227608610) (lf 9150341748868272947224) (lf 8560181059691454447664) (lf 88255274414894044227608610)) (node (lf 4362592315) (lf 8486529189186280128556) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 1112516663121346608) (lf 131407277777095) (lf 131407277777095)) (node (lf 9445872513899808129212) (lf 120955675049996) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335431) (lf 70927023808609) (lf 8117261028144852451348) (lf 1335431)) (node (lf 8412526040113757855876) (lf 8264925054926368129048) (lf 8117459208518689669180) (lf 8412526040113757855876)) (node (lf 1581121) (lf 9371972905825460846638) (lf 1581121) (lf 1581121)) (node (lf 57731273269289) (lf 1044943977214443590) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10403111059) (lf 3522835) (lf 9445723839029763080212) (lf 10403111059)) (node (lf 103915728511141) (lf 8855193845887406506012) (lf 15972810840) (lf 103915728511141)) (node (lf 647245) (lf 9150620998433449492552) (lf 647245) (lf 647245)) (node (lf 132507057823917) (lf 792714901499052040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87421711769747) (lf 3293511) (lf 140747824168986) (lf 87421711769747)) (node (lf 93091568025198314593337380) (lf 9297933724652820332584) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 129754385448968) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303419314385) (lf 1062958370958917640) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 105014166282395) (lf 3383707) (lf 9445777888822361391136) (lf 105014166282395)) (node (lf 35738222026797) (lf 9371972902526925963304) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345375905) (lf 846764698862321696) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445854497302812360888) (lf 9445453618654073847820) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1105927) (lf 141304359002361) (lf 8781370836397368541204) (lf 1105927)) (node (lf 26940786647049) (lf 9371783742546483036184) (lf 130854501072956) (lf 26940786647049)) (node (lf 106115557171377) (lf 9371972909123995729972) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608659657) (lf 1112519963803762768) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117110136283283) (lf 3277089) (lf 6493992588950267789338) (lf 117110136283283)) (node (lf 1433647) (lf 8855247889082935050268) (lf 9445804943405474496604) (lf 1433647)) (node (lf 6241755149) (lf 8855464099248444571744) (lf 6241755149) (lf 6241755149)) (node (lf 132507192090799) (lf 84668301131784) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51129505521691) (lf 3490139) (lf 7305703374689027883040) (lf 51129505521691)) (node (lf 1515699) (lf 9371756729744811786280) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 1112497969007476748) (lf 16846135515) (lf 16846135515)) (node (lf 2007219) (lf 1062970465587003400) (lf 2007219) (lf 2007219))) (node (node (lf 87046201075363972919820312) (lf 8412417942723020161048) (lf 7674737337554715590692) (lf 87046201075363972919820312)) (node (lf 68723570810925) (lf 9150395803058917769260) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1112518861070893088) (lf 1876069) (lf 1876069)) (node (lf 16846119099) (lf 8560081960708442816524) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10470137988) (lf 141303956250817) (lf 8560081965106489327636) (lf 10470137988)) (node (lf 1044931881915957412) (lf 8486457120597125791768) (lf 8707854103567829532742) (lf 1044931881915957412)) (node (lf 581699) (lf 9298194943326812946490) (lf 581699) (lf 581699)) (node (lf 9150666052579048063144) (lf 15839158380) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429659287) (lf 3440943) (lf 7305757414586021543962) (lf 14429659287)) (node (lf 7583703087) (lf 8486529180390187106332) (lf 7583703087) (lf 7583703087)) (node (lf 14698586323) (lf 9150666050922397696102) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202601) (lf 1062937480237678600) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 51131384569869) (lf 3195245) (lf 7674737335355692335136) (lf 51131384569869)) (node (lf 4362543157) (lf 8855301938875533361192) (lf 4362543157) (lf 4362543157)) (node (lf 105181121531399715324264476) (lf 806241100255068180) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8121131061) (lf 6493920523659648335884) (lf 8121131061) (lf 8121131061))) (node (node (lf 1335331) (lf 6346436649659320827928) (lf 9445723847825856102436) (lf 1335331)) (node (lf 106115557073053) (lf 9150485875051465343020) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 846775148047990832) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719085) (lf 8117504218126684389388) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 3288604681) (lf 3514795) (lf 936830092259754004) (lf 3288604681)) (node (lf 4094009381) (lf 9150611964845915668504) (lf 9445723872015111913552) (lf 4094009381)) (node (lf 1646665) (lf 9150666030031676768320) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 720652908340805640) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 88520954929301) (lf 3178813) (lf 8560226083593100328986) (lf 88520954929301)) (node (lf 864788446912544936) (lf 9297996769550045495326) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443416725) (lf 98418102239240) (lf 16443416725) (lf 16443416725)) (node (lf 132507192107241) (lf 96762929217544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 121508719763613) (lf 3391859) (lf 10738139168) (lf 121508719763613)) (node (lf 16711622825) (lf 8265105207707556298792) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 891811142845382682) (lf 1843297) (lf 1843297)) (node (lf 991351) (lf 8117261023746805940236) (lf 991351) (lf 991351))) (node (node (lf 95119098552483) (lf 6641602569237720039448) (lf 8707800048277673082928) (lf 95119098552483)) (node (lf 4228341807) (lf 8855473077860397006892) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 891816092325429308) (lf 131407143297191) (lf 131407143297191)) (node (lf 115457138711704186634747966) (lf 129751768203276) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 548869) (lf 1153061709118619886) (lf 9445777877827245113356) (lf 548869)) (node (lf 95119098552453) (lf 8264916047727113371672) (lf 1071953475720118320) (lf 95119098552453)) (node (lf 96114251527134608856825886) (lf 9298276000423524368428) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870067985174806694) (lf 16577429564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1225023082331373580) (lf 3260681) (lf 8781587009179482718228) (lf 1225023082331373580)) (node (lf 7315234829) (lf 9298239960631389061144) (lf 8707908152260916215888) (lf 7315234829)) (node (lf 48933166964745) (lf 9372081002112122585152) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016382146554406048989228) (lf 936825693675814920) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 101165338640532) (lf 3350935) (lf 10335485978) (lf 101165338640532)) (node (lf 1080969475564863656) (lf 9150620975343705309214) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108003719927611542) (lf 114361222430728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507192074449) (lf 891816085010481160) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6936696433977169445004) (lf 3408249) (lf 120957017227296) (lf 6936696433977169445004)) (node (lf 8254890043) (lf 9371909852132142661672) (lf 8254890043) (lf 8254890043)) (node (lf 53332555735073) (lf 1112503467505221658) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089207) (lf 6051252709085342334988) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1409359877) (lf 70926889590897) (lf 9445426601454356086804) (lf 1409359877)) (node (lf 11745435815) (lf 8264952076524132401176) (lf 990895278289256508) (lf 11745435815)) (node (lf 96716463925156082222497824) (lf 9297996781644673400884) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66527500738601) (lf 990906279244038224) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801187861) (lf 3293461) (lf 9445777882225291624468) (lf 46732801187861)) (node (lf 130304007577741) (lf 6641602571436743295004) (lf 1071986461069115480) (lf 130304007577741)) (node (lf 876623) (lf 9298276015816687157320) (lf 876623) (lf 876623)) (node (lf 1135039063399415980) (lf 990873288056143880) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 120407194820755) (lf 3260747) (lf 6936714450018637217824) (lf 120407194820755)) (node (lf 103915996881045) (lf 8855220874082240544808) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287234073) (lf 806225706555179020) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445818464107210014896) (lf 13959299080) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 855771900802187414) (lf 1134999473396146216) (lf 7674638258362913259556) (lf 855771900802187414)) (node (lf 68723570860085) (lf 9150666016837537234984) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589553824) (lf 936836691409895456) (lf 140752589553824) (lf 140752589553824)) (node (lf 8389615707) (lf 738667310608580620) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355901063) (lf 141304358969569) (lf 7674584206371291693076) (lf 13355901063)) (node (lf 89464347826477860678582308) (lf 8486367048604578218008) (lf 8560226107782356140102) (lf 89464347826477860678582308)) (node (lf 141300197728417) (lf 9372026952319524274228) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608430249) (lf 135805524607064) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136348821) (lf 3309861) (lf 90170288537626) (lf 117110136348821)) (node (lf 12819243183) (lf 9297996768450533867548) (lf 140753327095916) (lf 12819243183)) (node (lf 1712209) (lf 9298240000213807661152) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1071941381091704840) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129237069837) (lf 3293533) (lf 8560081971703559094304) (lf 51129237069837)) (node (lf 1564851) (lf 8264979106917989695528) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1112510063635562508) (lf 1810525) (lf 1810525)) (node (lf 2056419) (lf 15972810760) (lf 2056419) (lf 2056419))) (node (node (lf 123705863954585) (lf 9371648634557661675544) (lf 8117504231320823922724) (lf 123705863954585)) (node (lf 95509714830349899516968988) (lf 8264979109117012951084) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307766132963) (lf 1112485875990003748) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889492541) (lf 8560136003903971360780) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11678236806) (lf 9482770506747171569856) (lf 8117414150532183326740) (lf 11678236806)) (node (lf 3959808035) (lf 8486466127796380549144) (lf 140750776959046) (lf 3959808035)) (node (lf 14228717700) (lf 9298059838636526469184) (lf 14228717700) (lf 14228717700)) (node (lf 7449976939) (lf 17181892736) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3473717) (lf 8707709964190497603610) (lf 14429642887)) (node (lf 91882494649641645491191848) (lf 9150620974244193681436) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 981902380739747986) (lf 9372081028500401651824) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 70926084186217) (lf 891802890870751240) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86322065875085) (lf 3162479) (lf 8707755003485306273824) (lf 86322065875085)) (node (lf 4362543129) (lf 7896107275837910876200) (lf 4362543129) (lf 4362543129)) (node (lf 121510733455517) (lf 1112503467102568468) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980582645) (lf 8117234002149041668108) (lf 16980582645) (lf 16980582645))) (node (node (lf 15235080355) (lf 7379454317788934766616) (lf 8117414165925346115632) (lf 15235080355)) (node (lf 139100905971869) (lf 9150539918246993887276) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 936845487502917680) (lf 1892455) (lf 1892455)) (node (lf 139104664527069) (lf 9445669791436188024844) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 548883) (lf 1148555360443678910) (lf 5903651739295679725588) (lf 548883)) (node (lf 99517413499013) (lf 9297933715856727310360) (lf 8781641067768174051376) (lf 99517413499013)) (node (lf 17114341567) (lf 8412580084404233699374) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498697) (lf 1071960077420576828) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5570207763) (lf 3195149) (lf 1044916484390453268) (lf 5570207763)) (node (lf 33538393350157) (lf 6346436651858344083484) (lf 14764703832) (lf 33538393350157)) (node (lf 57729796874249) (lf 9150548940839411433544) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873125) (lf 1044912086343319560) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 50031738724379) (lf 3506497) (lf 120956614574106) (lf 50031738724379)) (node (lf 1482931) (lf 7084324435803647606824) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 120952453488648) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507191877809) (lf 1044938474622779400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8117414155484147122316) (lf 3187075) (lf 9445723845626832846880) (lf 8117414155484147122316)) (node (lf 855787295844221082) (lf 9150593959243499175976) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010280481) (lf 1071955127940530202) (lf 70925010280481) (lf 70925010280481)) (node (lf 70926621024345) (lf 7674566187574735667212) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 2483200005) (lf 70926889525313) (lf 7305631310497920057364) (lf 2483200005)) (node (lf 15503515811) (lf 9150395792063801491480) (lf 1071960072789884988) (lf 15503515811)) (node (lf 96718788228421268019740704) (lf 9298023803242437673012) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129453998121) (lf 16577593424) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980840616371454885892) (lf 3195163) (lf 7674566195271317061658) (lf 83418980840616371454885892)) (node (lf 130304812884109) (lf 8412490002516081475612) (lf 129757136912476) (lf 130304812884109)) (node (lf 12175328519692063703106) (lf 8855446078252865290324) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 69826572574823) (lf 1153002877057400840) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 981886983952629915) (lf 3211601) (lf 8117306070738196004896) (lf 981886983952629915)) (node (lf 9002839869819446395028) (lf 6862999535715749363752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1112477078286237708) (lf 1794139) (lf 1794139)) (node (lf 9445818463007429755056) (lf 120952453791752) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 4362346527) (lf 6420169582758764707864) (lf 8707655926492527198244) (lf 4362346527)) (node (lf 35738221977645) (lf 9372062974519473537064) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 990890335050367008) (lf 15504023779) (lf 15504023779)) (node (lf 16980599019) (lf 9445471633052583362572) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4899151881) (lf 141304224751857) (lf 8781388850795878055956) (lf 4899151881)) (node (lf 128104984289447) (lf 9371810764144247308312) (lf 13288276038) (lf 128104984289447)) (node (lf 141300197630113) (lf 9298023806540972556346) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899593) (lf 16577691740) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230218758660702340) (lf 3162411) (lf 7674638252865355120666) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487368) (lf 9372081019704308629600) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144046262788341934) (lf 846764694902669320) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 51129505521685) (lf 3514795) (lf 846764696781946912) (lf 51129505521685)) (node (lf 1564823) (lf 9297996775047603634216) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 1112516660705427468) (lf 68725987057693) (lf 68725987057693)) (node (lf 1859763) (lf 1153049056546455560) (lf 1859763) (lf 1859763))) (node (node (lf 123708011454621) (lf 7822131139562495524888) (lf 9445669804630327558180) (lf 123708011454621)) (node (lf 139100906021045) (lf 8855301941074556616748) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 98417297260580) (lf 130307497681061) (lf 130307497681061)) (node (lf 114852675792889672658419772) (lf 891789697939456012) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11678236806) (lf 3162371) (lf 8781496937186935144468) (lf 11678236806)) (node (lf 1342130966965354530) (lf 8412724187497681911832) (lf 13959364688) (lf 1342130966965354530)) (node (lf 56630687883271) (lf 9150593972437638709312) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726115) (lf 1153057309863182440) (lf 15906726115) (lf 15906726115))) (node (node (lf 18143619751945) (lf 3408183) (lf 8117459189826991996954) (lf 18143619751945)) (node (lf 106114751783081) (lf 9298275991627431346204) (lf 106114751783081) (lf 106114751783081)) (node (lf 51133264076821) (lf 98416222961672) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926084186161) (lf 11006148616) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121506572230797) (lf 3309935) (lf 8117504229121800667168) (lf 121506572230797)) (node (lf 12416622761) (lf 9150485872852442087464) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 1153019920830693396) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549861) (lf 9445399575458545303564) (lf 16980549861) (lf 16980549861))) (node (node (lf 29140078370853) (lf 8412471985918548705304) (lf 891809489148756016) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 8855446056262632734764) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118798886) (lf 12013928496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9445872513900345131228) (lf 1062926485121859596) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204357) (lf 70927023841377) (lf 7305604288900155785236) (lf 1204357)) (node (lf 8412490009117514285188) (lf 7084333434206809341976) (lf 140749300564016) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 9298167915131978907694) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243881) (lf 990900781685899334) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10134659219) (lf 3326221) (lf 120956211920916) (lf 10134659219)) (node (lf 59927477723173) (lf 7379454319987958022172) (lf 1153042459476590680) (lf 59927477723173)) (node (lf 128107132035271) (lf 8855464086054305038408) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900350637) (lf 693635708220506120) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 127553684439066) (lf 10404368998033204142098)) (node (lf 1482805) (lf 8486276985408123666472) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 2023432) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303419347153) (lf 990900775847247880) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1288063580436160538) (lf 3416479) (lf 140748226822176) (lf 1288063580436160538)) (node (lf 1126004372998078618) (lf 8855464068462118993960) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474257) (lf 1112485875721568288) (lf 141302345474257) (lf 141302345474257)) (node (lf 141303956283577) (lf 8560009903114404757516) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 11074183301) (lf 70926620958785) (lf 87970862596116) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 8412553050711841521688) (lf 8781641074365243818044) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 9298167918430513791028) (lf 106115691323553) (lf 106115691323553)) (node (lf 108807751488355205487591464) (lf 1062963869255565392) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 117108257235091) (lf 3326235) (lf 8560009910810986151962) (lf 117108257235091)) (node (lf 1062952877965025420) (lf 6862999529118679597084) (lf 8781695135152958406748) (lf 1062952877965025420)) (node (lf 7315529805) (lf 9150593984532266614870) (lf 7315529805) (lf 7315529805)) (node (lf 110620845065368920025317422) (lf 846761396367736840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888236565) (lf 3211609) (lf 8781388857392947822624) (lf 18143888236565)) (node (lf 466967) (lf 8855247895680004816936) (lf 466967) (lf 466967)) (node (lf 8255135771) (lf 846775145632071692) (lf 8255135771) (lf 8255135771)) (node (lf 2056437) (lf 140746079010824) (lf 2056437) (lf 2056437))) (node (node (lf 4362346521) (lf 7822122132363240767512) (lf 103365099356196) (lf 4362346521)) (node (lf 68723839311917) (lf 7379508371979579588652) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 1044933530578911264) (lf 15504007331) (lf 15504007331)) (node (lf 17114816731) (lf 792710506137124876) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 3020136461) (lf 141304224686273) (lf 792714904183635988) (lf 3020136461)) (node (lf 128105521225897) (lf 9150485864056349065240) (lf 1153030364848652358) (lf 128105521225897)) (node (lf 9445602264933595480224) (lf 9298167921729048674362) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132506789159081) (lf 1153042462899437660) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268893331) (lf 3309867) (lf 8560081968405024210970) (lf 10268893331)) (node (lf 62125695688745) (lf 9150593952646429409308) (lf 62125695688745) (lf 62125695688745)) (node (lf 16107839688) (lf 9298240002412830916708) (lf 16107839688) (lf 16107839688)) (node (lf 70926084202605) (lf 990879885126008840) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 33537050976269) (lf 3424615) (lf 8707709967489032486944) (lf 33537050976269)) (node (lf 2023575) (lf 8265006128515753967656) (lf 2023575) (lf 2023575)) (node (lf 105181121531399715726983196) (lf 1153019920293822476) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389599349) (lf 5682263784414951669772) (lf 8389599349) (lf 8389599349))) (node (node (lf 1008911880453079196) (lf 9150296712871999160344) (lf 120957285662756) (lf 1008911880453079196)) (node (lf 106115557138605) (lf 7896107278036934131756) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132901) (lf 1071955128611618852) (lf 130307766132901) (lf 130307766132901)) (node (lf 139105067180253) (lf 8707754992490189996044) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 3288604685) (lf 3293443) (lf 8560181044298291658772) (lf 3288604685)) (node (lf 4094042157) (lf 9298167903037351002136) (lf 8560280156475442823248) (lf 4094042157)) (node (lf 117661167575174) (lf 9298185939426093072448) (lf 117661167575174) (lf 117661167575174)) (node (lf 1126030764565946594) (lf 1153052358504087662) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 48930482233353) (lf 3391803) (lf 936833390794637338) (lf 48930482233353)) (node (lf 132503030833321) (lf 6862945487022662680606) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443482325) (lf 98417028366344) (lf 16443482325) (lf 16443482325)) (node (lf 62129454063665) (lf 846773490995822600) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506840682645) (lf 3457393) (lf 8781587015776552484896) (lf 121506840682645)) (node (lf 12953526425) (lf 8265096200508301541416) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520860) (lf 846761396367941658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16443547829) (lf 7305604284502109274124) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274378863047984037892) (lf 9297915701458217795608) (lf 8117504237917893689392) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 8855464070661142249516) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777063) (lf 1062947930162167856) (lf 131407277777063) (lf 131407277777063)) (node (lf 9335178535360133824700) (lf 8560280119092047478796) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335443) (lf 70927023808577) (lf 84672327663636) (lf 1335443)) (node (lf 1368103) (lf 9150368770466037219352) (lf 108864268189756) (lf 1368103)) (node (lf 35738221944865) (lf 7084387492795500675124) (lf 35738221944865) (lf 35738221944865)) (node (lf 66528037642341) (lf 1062958375723958342) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 3178773) (lf 127553281785876) (lf 14161240211)) (node (lf 97318390243469) (lf 9150341751067296202780) (lf 17180917848) (lf 97318390243469)) (node (lf 630851) (lf 9298194951023394340936) (lf 630851) (lf 630851)) (node (lf 139104396091565) (lf 846758097832804360) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102815008792731) (lf 3342663) (lf 8707908122574102265882) (lf 102815008792731)) (node (lf 93091568025198314593337364) (lf 9371720700947792756776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 135805524606984) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303419314353) (lf 1071965570347876360) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805829783) (lf 3473791) (lf 8781713116566119088160) (lf 10805829783)) (node (lf 35738222026781) (lf 8855473075661373751336) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752589652176) (lf 1112492472791433248) (lf 140752589652176) (lf 140752589652176)) (node (lf 1153058410315284664) (lf 6493992581253686394892) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4764803079) (lf 141304359002353) (lf 9445453623052120358932) (lf 4764803079)) (node (lf 57727649128485) (lf 7822284261949826400280) (lf 140750105870396) (lf 57727649128485)) (node (lf 106115557171361) (lf 8855473082258443518004) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608659625) (lf 1153035865829670992) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 86321931657349) (lf 3178789) (lf 6936714446720102334490) (lf 86321931657349)) (node (lf 7449485359) (lf 9150395794262824747036) (lf 129757942218856) (lf 7449485359)) (node (lf 7315496973) (lf 9150612004428334268512) (lf 7315496973) (lf 7315496973)) (node (lf 132507192058031) (lf 990876586591076360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15944730714125) (lf 3178845) (lf 7674638256163890004000) (lf 15944730714125)) (node (lf 1564857) (lf 7084387486198430908456) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 936847138179645452) (lf 14832853147) (lf 14832853147)) (node (lf 2056439) (lf 1071977664975962120) (lf 2056439) (lf 2056439))) (node (node (lf 88521357631641) (lf 8486204919017992585240) (lf 8117459195324550135844) (lf 88521357631641)) (node (lf 68723570810909) (lf 9297969755648862617644) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162520101) (lf 1112519960582537248) (lf 59930162520101) (lf 59930162520101)) (node (lf 2072701) (lf 8707655913298387664908) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11543879812) (lf 141303956119745) (lf 8707655917696434176020) (lf 11543879812)) (node (lf 1044936279962468516) (lf 9150539907251877609496) (lf 9445723866517553774662) (lf 1044936279962468516)) (node (lf 15369674953) (lf 9298239979323086733370) (lf 15369674953) (lf 15369674953)) (node (lf 9150634525732254580904) (lf 16577822828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546515) (lf 3178801) (lf 846761398247063578) (lf 10671546515)) (node (lf 4362477609) (lf 8855464061865049227292) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 9298240003512342544486) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1071944679626637320) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88521223397525) (lf 3244397) (lf 891800693055733792) (lf 88521223397525)) (node (lf 3825639465) (lf 9150449844055423057960) (lf 3825639465) (lf 3825639465)) (node (lf 123709890978005) (lf 846775146168942612) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389566565) (lf 6936642381429482881036) (lf 8389566565) (lf 8389566565))) (node (node (lf 303139) (lf 6420223625954293252120) (lf 127554355527716) (lf 303139)) (node (lf 139101174472877) (lf 9298059827641410191404) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081079461) (lf 891811144321777712) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224719037) (lf 114358605185036) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 5436088329) (lf 3547567) (lf 8117504222524730900500) (lf 5436088329)) (node (lf 3020201997) (lf 9298185917435860516888) (lf 127557308317776) (lf 3020201997)) (node (lf 48933703852103) (lf 9298239982621621616704) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722662989) (lf 738667307118723080) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 101715631349909) (lf 3244349) (lf 8707800036183045177370) (lf 101715631349909)) (node (lf 8855301943827497320616) (lf 9298023791147809767454) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1098999269653364884) (lf 135801497583624) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363565) (lf 990888681219162120) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 103914386137229) (lf 3506547) (lf 1044923081460219936) (lf 103914386137229)) (node (lf 16711622809) (lf 8412679160297501147176) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800657) (lf 1112497969947000858) (lf 53332555800657) (lf 53332555800657)) (node (lf 1040503) (lf 84671790792716) (lf 1040503) (lf 1040503))) (node (node (lf 99517145063587) (lf 7084324427007554584600) (lf 8781587024572645507120) (lf 99517145063587)) (node (lf 8523341883) (lf 9150620983040286703660) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 103366106218556) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 14093889002893577470014) (lf 130851279847436) (lf 14093889002893577470014) (lf 14093889002893577470014)))))))
set_option maxRecDepth 524288 in
private def p40318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129424e895b12c6263c4a588ad112a045c0018058a8034faca008fd2a80b3f4c0398f18a7c3129c9f0540180da0af4253849d00e63c74344895b12c6263c4a588cf112a5002a01d30912b5500602c800504d54ffe8b180771fa54ff645b8689120e25929fdc59d27494fe6252938ea7ef167426c53f58d12256c4c788ad070a04629f9cfd3028a43c29f8c05d27df018401982b2a7db09cc14482912646470a480c96d12014fae148828f1fad225e48388969da33b440c993eb0336487c9ea90f112b6263c45693ed00f63f4a9f6c4a5070a04640a4814124b24c7c83a53eb8106458a9f4c70510021b3245ec96d11794f66467898f11bd25064c889409da3130c9ec8ed0a7cf4f5c00a8068a7cb25849828558a7c7129c15e93e1870a09b29ecc27704f6488a768c4a7093a4f64344896112da2514264807b0102020c76884a5093a01a4036801b002a010c0208e851e3e340c7838d0527ae0b3c78b83590aa615640ad84e9026a3a8407f80caa7bf1dc43f853dd82aa15629edc0990ff14f660408f1ca7ab129c24e926327aa487a9ebc17b00b94f561488688a7a70d243a78600a7a31c2436553cf82fa076a9e6c2cb00d522ce4b688b2a7970a7417e53c9a75e251a21dc43b089a0d629e3c315062600829e2d2dd0d114f0e9e1857f0b1a461a9e1d28f0b0e45f29e0cff50afe3faa9dfc57f1e614ef62fa849508f14eee43686c110cd4ee69dc93bb0afe4aca9ddd2852773162c2c09274a76f00e427c8466a76b067c0d08358a767088c10353b1897e00ac02c92dd0d0d4ebe4a58962a75b0dec08446bb8d7612ca9d5c0e10a094d7e3c3841526bd202e3c3880aa7530f4c3d987f0a74f0df4130438f86220e3a9d2c70b09b14e8e27a8752a743263c440539f8e3a13629cecf89028e450a495c92b095d4e6e44b890712690e3e209838e8f3f1e143cf53178f0a4c5a442c98311094e663c2865526391e8e3c287a2933713a42b9497992f2266a9cbc99112b94bce3c292f2a72b4d8418f438982a6434a185c30b07114e4e4849391933a266a9c7c08d022d4e3648a895aa717045c96f888ca62f196498b499989b6141a488c91112262662472c98b11c923d64ce88f4a71308ac30153878b8e1d4a9c2d36f063d4e0e3b7869b0fdd4e063a487f2a6ff106436553718ede4dc29bec773065d4dee6a680751a314de60a0815711d7056c7be487f90fe23aa18fc309063d201e3c387ad100d0f6e18783db06da1dcc1964979933a26123cac36b0efa1e52466c97911994dde34f87f4a6eb24344c4c98b131126363b787f286630c3c198479584921e54466897913194dce187836d06594dc634d87f083df0dac3be83090eba07bc3ca831d26df238c4c34f7182863dc280ad015028e419a9b6c38521694dae3b987f2a6d321fc4885367850e40ea9b2c7850eda0dcc3ce53638b5e180a9b0c90b11c7265c471535f8f72202a465c98b119525564ce8954a6bb08cc35f860492ef25e44bb500f82a6403a9adc74b06b122ae0a38139206921f643e88aa86570c3c195432f861e0cba9acc27f05023efa9abd1af050e3e7a9aac4bf050e19a434453538f5a20229a8c0d7020d4d3e506851f140508de0f18236914b25b445247f98a7e04b2194c30f06511fd63fc87370fe94d3654a8b31074a2cfa9a5c3110f660e529a4c7850ed2297a9a3c76f0fee4d163a385e4a6870c441c7533f8f0a4cfa5bdc7710fed23b6217833b11da24225aac78516f52d4e3c4822f0b6e180222dcb5f16aa14345a9410b8e6e1d2427f410382160d0c081445788b60cfc22b534196c62d5c40e8b5ea67f0df43b587a0999331cc664883519994cf61bd810906a6097a99dc33f069a097a99ccc7d19c62064672533782ee13e42ba5335813204b2999c17b266300d402e532f86f60982996c109020e4cae0b99326a6530304993c03100b925661bb81c5021110e6225843906b121e643c8958a64b0ab4991c03300bd4c861ba8261069a114a98fc0310302017298ec3790f4523c601a846891bb0b0c19d88dd131623c298dc785262d4c6601a805ea62f0df43d14a3d87fa100c51e531586ea0dec0ec5313853e017a131c22b0c09097612e834104c5297e1be87a094b7296c52f8a690a1629d2988c37f0f452dee1bf87a094db29b45c28b8f0a162dea536ca6d16fa14345bb4a6d8a26147c5ba4a5b94b229942868a5a94b3144c28f8a5894c72a34536850d14c54c3e11985af0c014c363b4879aa617039420d85050e92202a984c98f119d4c1e449930592da2512981c4dd0ea54c063b78752a5ff21e446b52fd8cda12ca97dc71b09b1231e4a588c6a5f31c0433686a491a3264446852f78e0e135a97ac66b057e09aa979c7670f3d25f64cb897c922b263c48a52f19182264444152ef8cd21a1a476c99d11d94bb6467898f11194bae15e806aa5d31c0426b52e78bd22f6a972c41b25b31eb496c52e38e36135a970c5e10d494b7e4c788aca5bb258c4a58894a5b72244461c98311850ce62e08686866f0cdc19c842aa5b31e1c420880a817f02cc05f8020841b1e241158358840308041068020a5af08cc30352d5a5aa33743118ba0a5ab182c3088ba6a5a7182c3078ca0a5a3037428252cf84ae093c1ac4047808e11ea517c35d073610a2103c5ad0bdd07f60fe820700410d9e1ae8367145d) (ReplayFast.packedGroup 6 0x31c416a8b61274e320c40e8c870d7651f63db880aa7f344749fc90a4a7c30af4a3e842105ce51fc12293e11d8151fe9f09116a8fb4f8488e5479852215f40e193e500da4acc88782bd28f151ee3e68688a8eb0a44262946d280e4feca3a8f391e924f942c08f30a8eb0a440398ff520024f942c08feaa80f0b4c9f7940728e33ff40398f44a80f0a442cc84d90e160b4c9f784a7093a51c40c9819b28ea3a347a48ec10f8e501aa3ac29128de10843e38073288e3dfaa38c2d327de01b4a0482cf0d820adca30856928e251cea378f48a8e30a4416984210f8e2f4c6058bf308a620741bc8c06a8df01cc800546d894e129424e92c5052251b495887cd0d1225844b689450ab651bc7ff80731e8d51be99590a309de4a72a36cf47266601cc7ff4963975a2e4440e8bb091771264393483b90760b4c45d813512c605440aa93f11fe9258e09a918702ba4fc47ca48bb9076262c76884c51176258ca3d546984e60a2499191e092c7262c76884c5107622ec14889630afa4f94a374963917651b44b1894b128e51bca349470a8df01f479c546d89b20a4438592b127ca160c94e54199e7203dc94753fd8f8e1f3495949a190060b3c36648bba30e46548c9829127ca15f426c870b232e16048be483b9da213144c588bb27fa04d416984a7093a4fc4a36841f02a204ec0a68d491ffa3dfc7b482910a7e0264098812d082651bc2be85971fd6115c80094190f8e1c1c3448ffb12ba1e3c4c889a1107551bea058576a8db0b4c45d813527e251ba9fec135232a05440a68fff264e428a45dc98b1da222ec26282d30b2e115ca36947527e206040b7856f0ac651f49fe94732812064ca3f5473883e51cc63f53fd8522465c9fe84210f8e064ca048c7ea8eb51d47fe8077232551d626282d30b2e115ca36857d094e1274148946f083e506438394750f8e1a244ae8991134220ec03b94779fd61e3c7fd547580ee400245dced1098a262ca3682d328ea4fc40c0816f09b21c2ca3b81932902464c8509119258e107c94d858f11755206385819305224ff4a3fc07d12c6252c45a8ea927f23b029fec4a7093a40dc85a919727f21f1c9fe547785a6136438593f102de01b403482bd002a017c139947728fb464ca3dc07d1e8951dea3d841f00fa3d24a3b8ec0a8f742d48cb9479884251de3e39400a8eb51bc03b807d1d190e4e18884130725258e14884a7093a258c34494738f8e51c603e8f48a8df3e540398ed8a8db465403e8f46a7cb129c252849d0f9a4f92988c785262151ae0dc8a4f103a292aa34c4a5093a1f24a33c5890ab15026a04806ca8cb0c441c9545f86220e42a21c7c70f9a463aa03d4070d114f9e03b8e9293173b44260922528863b4426082d328be4f9c4c5819b21f64fbc0a49274a7eb04d402e53e7a886517c76884c105a6129c252849d1316064c0cd928121f64fbc13b92750f9a4fd24c5d44328be3b4426093e700d201b400a82bd27aa09dc253849d250249d4a3290fa8a0f1e2c28349579316255aa32c7cd27fd518e7ef80731e4d51860eb81d506ee114aa26c0152899517e76884c11e4e3b44260945d80e63f7aa2dc4db0ea5515e3829456a8b31e641ac53e5a7ca1a22a2bc79910c9511e1c284a5288d515615e826ca8a70e1475d5451870a440aa27c01d042d513600e8212a897006c0345449a892046a564c51b159106ae57f81ab14995126006826e91774fe407888ad117606f2a23c3c502324b7c47e46c58d8a12caa22c13b029a4062a21ced1098251068b8943f80fa3c9aa1ec5bd0d0d50ee03b91709da33b4490f54398aaa509e4a0892ea7e725744c8892e9da33b449f99426a86f220c450c991114150161a78450a7e7501499993f2a85f50bc2b9543589ee13c4a115433844e0b42a18c03908d550be27b942d89e25092a15c86910c60de422844d38e0e134a451c983114550a638e84d292b327044ac8acc9177263c45d5427a4b21f3493153ef82f64fbc9eb5425a84612ca4ccc78b1331508e33a86730ea5235e46b93e0a84323544598118a83f10ec1ac879910d9507610c832506b1506e922926589864992a0cc2b7179d505e04680a8a82b166426a54138e721d1c3fb54118ad212caa06c7670fed502e3d98390a7db0e141e24ed19da2487a9f1c117001a09aa768d3e31da204d416993f09da34f8c9f693f31da2502c0cd90f0a817129c252849d27ce01a400a93d521e643bc3448961265625b480b89450ab613bc87653d582c20172768d3f327c63b440c9932b20ea4f549fc926ba5be256a768d3e327da01b415e940127e64f8c768940b265601b415e8069007a4fb420e82df084249ac2ce84d503b211f4a06526b894e12749ff926aa81b03a4a06540f969e0e6c59d540d894e12749ff8f1d20f2009c9f093a180a64e84467540b80da0af49f684a7093a4ffc92454098d7a12caa00c38527c20f14467898f11f94ffe344895b131e233c9f053f3a2c601f478c53e3a43e4ffca0093e303364fca9f5c0ff09f2032a9f1d401026a4fac253849d00d201b400d94091a763f5c344895b131e233c9f18f77025a04ac2a1841107214f8e9f1806ca81304d4039815d028a3c5c3fc8eb8a8034ffc9f584a7094a1274a008193033650247eb93f51eed50260398eb900e6129c24e94070d123c7246bc8d712960e1445a8118a80f)) (q (ReplayFast.packedGroup 6 0x539620a87b9101d4e1e2e99386a9c716bc30054e1a8da12caa6fd3b500d201b402082c706b15376034804106b1536e26d8504a9b319b4a6bc7030d49535645984aea9a719b437e86a48f631ec425954d18a66046aa67c41128c953362ee86a90ee211aaa65c0c7065953263b887f2a98f245444054c58e2a175435254c389be0282a60d2ff04d552fe9d78876a97b02340a18116a9771ef41c954b981be038c01054b782f60182a5ac03100b552ce0ef826aa9631edc3a954af8eea1792a56c02f03f602bc2de84e908d552ae25d87c50dde1a22a54c66903be21ec49554a7924e250aa52d4a104d5528e43a893f0aa9528646c892aa93f09cc98c549d901e21922e5c1e50b95526e0af9334a9331ccc12088f2a92f1ac423948f791ee242aa4ac7bd00da524e163945ea923078c010548f8a660462a46c44f0e1a0c12a45c15900560162a44c4ad0ab151ae2e885e30ea5506e01b9488a7d34b7c29993e9022d502e96f853302364fa60078874a7a714cc9d9c08d02354eae2f48472a71711cc969c6b712962472932c03909f211aa52cd2cf060928be24a93b681fb03f407f83588b97172c2f885ba933b0b2c0364997808a01ba4cac53b0a7a17443a94991808a4ef24c7c04500d1260e12983069303002c135497f837651aa4b6c02b2715259e33a93e8929f1e049d9493d84ea4d62455c13f11551e4e2948a58840f1e0410345ef8f0217ba3bec77d0f251ffe3bf87fe8ffb1dfc3fe447388ba11ca18ec60d25a50c26184831c88e31174238493b87ea28ba467c15f119d244e188940a920f506c2609264812b244c04a48fb922623ea43dc90710f5240e483890291b3241c46c48c9920e232245bc907116d22a648388a8920b26444824871932221c2460c991118114e64a785389137253c44d4939932e265247bc99711ed236e4ce88da9173267445c440792da101a494c96d127521ce4c18872924f260c49c49199306246243ac98f10e921be4c7886e924b263c4b3473393021cca491c97f0e6514e649e8538895f249c2574921924a12ba482c923095d227649484ae90eb24842574407920a101a04ac89d0129004e43a801290e321c4009487b90f6004a43bc877002521ce439801290df21bc009539990ba4e629c4c78927114d8e27193aaa6a71e1c9a9535d8f124d729a4c78926c54c2e3c3930aa61b1e14986531d8f0a4c7252fc78514bd4c3e3c4930e84c71e24131436786d20d9a1cbc311072d0e561888394901f1e1c40748098f0e20223d0c7850f411e763c2879c8f371e143cd480d8f0e2032050c31501410cb6187832c8c071e2430152d78f124b5a303c7890c0d17fe3c485fe8c031e2430046058f1218120f4c31303d14b463c592d08a071e2c28145058f161412284c78b0a111d163a293d28ca319449a4538b827e02349c58058a9130d6407f83250191521601d84f728f3178c235546d8a7a51b221bc19b0ff2075c00d809d086e1124033896f858a0d624a5c94b12dd51c62e485d90ea551a624d93b6a8bb126c23454478cd20a1c9d8540183364fbea2587f883db014c0f680a8a7ab0b2c36552238bd218ca445c9071115410e2b8942e92fb00ac016904291df165c26c43918f9a156210ec21d0722489219dc33b0e6625f44774391872213043789222843b0e44a34821d25021bbc942421d872251a4a38947904ee0b4c10e8193033643ec9ea93ef24ea0524a2382db11af129446b53d5a1f609dc7ef814505ca511a10ec27705a601b403482bd002a3c9ca2e93ef27aa49d487d814905ca500210ac21d00320852a3cd471072251a4a0d87bf28f2166ca4386d31c5a38bc94086eb24fe52140d0819f283d521e02182cd00d552160368069059a0b3c020941e954b2aac16d8aa4a88f511c87d54838ede1fdaa40c4dd0a8951fe0d18358a8f349d43e69280a8eb01dc7ef5471872251a4a20546d8a761d4aa0dd41b098a4a0aa34c4c10de2498aa06d3c90d154ffe13693fda5fe22d29fcc319015d23ce19d891311e54fc6434940d10d522be4c888aea7d74fac0a48155215d4fae8b7813b21f13b461ba8450928b0adc10e439187220b4c4a2813527e24faa4a2c39113163b4426284a7094a127491d923d27d64ff49ff923127f24cac9fd9069247e1f14344896112da25142ad940789de48a29ffd3eb05a64fbc9fcd3f922a54ff6139828d264646da9fcc07d1e194fae7e280731e194f86441888f9322223a9edce011c060d624aec20904b922b60608102907700ec23443919076262c76884c505a622b409a93db12ba4fc41c8819b27c23ff40a29118a7c3066c609813527f201ac00d801500864f846a48d4b1efe4ed40a093eb1ed14fe6148819b057a4f84253849d20023dfc3e393fea7c305140398ec0872304d40368069059e006ca308599182604ac09683110a860e429edd3fb12b9304e6098ff502923dfa609c14502ba443a4aec13512ba4cc47ff495d826a05140ab815d2236428c95888cf83364f6a456c98b10763b4426282d328da501c45692af28e24fc4a3493fb02c24b1c88c84210f92233c0368193288d233e15e9400915b1314a36940705a6129c24e829128ea4fc40b093fb28f24ff4344895b12ba263c4c888ad119e238426c8707280e4fec3fa82d327e2058499593e100da01ac0c981a10382010c9fc84211826) (q (ReplayFast.packedGroup 6 0x8b41ac47af8f5e1ec2ab5c37f0211100e20187fcaab3005400e821aaaab0b3ca9dc1a100d9540e15f826c90d321ac434876714bd528e2cc84d8a9331eac1855313808a01aa91ad199233a1f148c4522d9032489e1fd842a8727047c1c951e7a3ce2dbc5b5860d16d1479e8f386270c3632528f3cc9d0c2232628f2c66d0d4d46d63d6880aa36700ecacc515b8e061b2a89dc45d2b3943a62f486358c6a21e448e50e78836203a86fc5850dc6133a86ec19b2669432e01993d6a17f15d42bd852f0f7e239e43a895b0d1107860f0822504d5233633686a2848f07c41848247119a239a836d57326694196a9d812ca0a3104c4894ef78e12540a21bc165086d380625886a49b3b05946ccc53f0ae935ee258857483db07b47864d77a90e0c140358d61808210e2498c4fd27451e0e38a8035054e175449841eda44a01fc912958f2b7607b47838ef71d9e1174995933329da3a7c78593311e223c242bf84b509de04d40b086691d6e14cca5141edab76126c91281ed096a12dc3c18035227645448ab82a70baa1c54498c06308d615c435547838f064ccc8f348fb8a7e04c23c1d3332b4107b6add81ed2656454a0f6d5bb244a07b4831914d2666009c90e9331243615fc277813502c203cc6bd90dc83db56ec912958f093600fc22e847d006a4cc498c827303da44ec6cc8d9d205a453c98982a7004e03cc893915703be19a43c188fb099e24bc4968931272e23444388905122a2214343868904de09ac047808b08e6014c2d685c30f4e08941fe949891f704d422e857f22a205bc856808d10e221bc48b889f0a391e0e6cd8d9f0da61b64376915922b61406a4382cb133a01ac0208439060a4b3c323841b0d9d07b69988135006a4194999816121be3804497892d1262228487481ed20a2432c01380f309de54da0f6c03f122a11c4280878308e64cc40b0931904e604d401a845d29da4c4c6b088fb20da569c873802701e607b247dc8d1272e19a43438689120a16b43af87a70a6642fc6bb88fb2ab143a601f845d20ce479c870802701e607b498991b4a1bf4ccc2bf92309c034cc40b09333026a133c7008d6120a2432c01380f309de35ee299808d2aa935869988161026a00fc22e94ed1ac241b4ad390e7004e03cc86f4d618da619a436c8d6101e613bc6bd80272ad535ee6bc8d7b2a0643a26b0cd5f1ac2540c8374e018da6479c7018e0129da540c91a86d9246d437e277853303da250c2aa5065806a00fc22e91e520ca4f5ca768027244e4cc4989922d02c246ccad190deab87051c2998554ab831e1432e551f8d561a943d7951eab7f175493255bbab763c321edc7150baa1aac12995bf07b60852adfc25305420c1aadec27f03be01644398890a9a71754a69451d88e2147428a80aaab774894adcc0751f8956de3a68676ab6b00ec2ed846aab670af403655b18ae656be338866f09ee13c43a955ad804a009c7af55ab81e602aaad4c44f060d569e01a931926260a9c8dc55a590ea24b2ad1c08d0a6652a2acfc2812b3d5686a769234ab3f12dc37486690b821a1caca88c991922592aced3ab0cce2482acdc7e10ae51ee62f087b8ab331784a2e5597922604caacac1df03ed564e48c8930ab1b4f34021958cab235434a11558f8982487aac6c99d05964ed4224825105f9562e33686ccab13025c1ac54d5a9aa046a9f1c2bf0cd224ac45b88d927c554562629514ab0f22bc46893e2ab0b19a413d8687275e2272ac1c66910e9248648c8920ab03059c998557f8cd209ec135557d8cd209aaabdc18b00b955e60b7805caaef1f142c4855caaeb0d8c3be41ed811a221445181ed10e555ce2098130aae30a9c02f556f896600842dc81e8aadb150c2a09568aad7023429980ab115224aaab4c5cd0bba1d4a28ec51d0a1611c2ab3c16f266155962ed8218aac722cc0095561806a4c4aaafc7690bc9557644b8058aab70394284555983be19a4137826b10ea0ff4298830a92df01a44b7806aaaaf0dc419655558aaa02acaa9c8a91291554616682cf06b125be20b896eaa9f138c283554d832601a2aa5c16b013204c2aa4c4b302621eeca2f48fb91f61ccaaa3c33f034d5516335826aaa8701040218358aa8300ec2a185412a7f51ac23553ab898a4eaaa3fc1a528fd54f604c93352a7715e409881a512251ee61508214882b10543dc945eaa73007410c553589de54d2a9bc08d015554d607880aaaa67199c358868689f71f9c27d8578aa6354343a9552f8bc2535aa96c5e124c954ae97f8876aa530a9c0305527914622c2a87c76d2a1d54969da81d6991717a4645552386de0caaa90c6712a3f19bc3a9551d8eee0cc2a8dc91912855466a3687530ce212caa84c6fd0cda175ca8455178c4a2a7aa8ac66b1209544e35286a90fc21cb2a88c74d0a09543e1b9879eaa1b026c273550b803e085a069c5e1107503360698017019954262e59500a8cb14f429f9464aa0f17342ee845f28da15e434ac695096554162a08752aa07267416594870342067c9da92cf08920c12a80c6a329c31f9ca70549b8336526aa7fc41112254e3e09f938ea9af19b415094d6a9fb06fc4c754fba5fe229aa7cc52917d153de35b896912d6234448c92f529eb002c23954f38fba1d4aa78c7e10d4553be1b78779065953b61539318a9d70ac4a74c03b0bc211aaa73c7ad101d) (ReplayFast.packedGroup 6 0x5bf624a81ecab3f090cacf56fb80725172b7cc4990baa11a2a5dc12929755bde08594c8adeb136c28156f38b3215dab78c48127555bbe24493aaaddb199c36a8686ac2f0714b0b56df87a653fa9b7d6df26de55d2a6ac3850cd65352b75c099025552460249490add305640ab8f0aadcf20349af840f07e11f3e3d287cf24591f463d487d0adcb1d8c18f55578ef20314aab4207844a1ac4103436b8eb2189c1b5877cad830ffcb6052dba5b65652b71c76b2b315b86463887692231d8418f475786d21d5c1d087a908561f3e48887ceadbf1d7418456dd8ee60caa429c85306f24bca758c3851d615b6e1408f98a97f19a40ef94bf0d0d5b663b3879aadaf1ea418556d588322032b69c8192da31e943ff56cf8ada11aab66c3ef2d9710441cb56c988221b32ad1c02f2b4509b698492df04da09a4256800d0235260e38f8982ad8f1f4449c8986ad8b1f942bb56c386de1ddc105832ead831eac3ff56bb8eda5aeab5fc40d08a95af6063857102162deab5dc3730f415ae61b9876d06555ade0ef81f2ad6b4b6c0f956b38e1e528ab58c2bd06095abe3bc80c726e55ab6b568139027e40cab56d01b029642c2b55c7190fc61a9ab54c7ed0d4d5a9e14396a5897e01627bdc1431ef520f641e92f2ad471dac5aa56a18a660e14b3093fd2a055a7e1a982d0ad3b0f7422b569b830a018ab4cc1df25e95a5e22395f88fd71fac3a95695825601b41c582d0ad270114010569196aa076ab47c0650041018e0198062ad1b00cc154805ead1714cc1c29661001a5922031c2a900c55a261ba8458acd71084b3555038cd6540a975c03d25d55a1e1b88328ad0b07a401056838cd6077c13f86b712e209aaa05c3850cd6502a0d6c115035a0f0aa13d4270ab15a061659312acff0a5402c55a5ab4a133ab3ec01500b5279e07989e6a89f0054a27567b898a5902969c4c525a65902b3ccc7b104a3302b3bc6b712e323644b856758b5e17fab39c053286e02a2a63d4c700a559c61fb88dcacdf01acb36c01500bd59ae3e483c4a79f110c9e756698952003c2559661070a599e45a9665a5fe09bab31c1790546016ab30c3850292046a0ccc09d033204b2b2fc36f065159760bc805aacb70c9c10945df8bbe173c3a956598386263ab2bc7cd0cce4f12b2ac371018a041aa0dc1e32835594e1ef87f4a7a30b2c9e856518e26135ab27c66d28fa12cab26c669050a0e14257889d11664bfc08d800d2b39592e1578060ac934b7c984811904d2591e0c995b2ac8b4fcc343564389261192b20c03f08e558fe3df8682ac7b124c26b563b8b9a1774a368572ac73102c168563789b658d60728504ac6718ec98756318336263ab17c49308cd58b604f84e6ac571dc427f5629887a0bfab13c7e30d55589621e8251060d2f0e1c28bc2ac470e1c19d56218f1e2c6ab0fc03508d5587600f8019019d586e20681a706861152b0cc0ef063226c223bc04508ed585e1bb8454ac2b0d3c19f8108aa730054a9c5613806e033cb08c01f0431583e33b84b2ac1b195c12e560b83060332b04c56b0ee21fbab03c41b101958160c28062ac07141452d5601a8d657ee01d846aab5b0ed41dd83a9183d2ece5d983a5154e0e6c555497d92fa56b474143a597660e7c1d28bb4abc7578c5b7861316d54906143828324812f261878bc92bf62efc1d68aa6abff17d402295fd8a0a11ea5d9caa917660ec45e155fb97920e9c1d28ab4996f37340408cf897930c441878bc917660efc5544c8f86220c3c65b4519abf6323c28c55fbabf63ec614382851f6157ee1478fbeabf305f41f855f7abea57dc141827d1f5557de14295f5abea2f4c5df839b179157d6afa8bc3074e2ed2afac3a107662ecaaf9c2450486371a293c0c50a4d1a3600c805c81af036c06b80208d0b1a14251868cabe305dc27c803901a157b635f8478a34705f47e4c7e50af532de0be84470fca0fba649c23f172d323e149828e99132c5433e8b1c94d31bfc8f24a65912a016252bc23f047a3aaa529c5c728d9294607080208a5717ec23d45278ef20cba292c29b0532468a147c28f23d60a548d7428f851e0a2c8dc4519abda3f241448faa8a23144428c852514a6144c52b45258a36145464945198a2232245288529191d1446288851914ca149453445198a56149c65b45118a22145c28c8a74abdf4e444a655d7867a1e825b4d5d716d12abe5588aaf0cfa2ad2af6c293051a0a447d055eb941e282c33e8a08abd31bfc35155758eba55d2af3c98912e9579630d8ae4abc718b430b8c9cabc31854315862f1741577e25895dd8f121e1c36455db806e0322656c47f09063cca52dca5b0f2632a665485150a1e32c2654ccad0a4232da3c9c5230f26146c65455d98c7a4d22ac4c037019a032c1879588abaf575caec862f0c422e62aecd5d7174e18a466a55d78c5618c43128b9696d32da4aeb8c970c4e3282aebc6230c5a32625b4cb6d16de187c5b455d58cce130c43a55d3828e14cc08b50518a7e05bc02e8577002e04c4828812caba30614ae7c2a300c157361bd825ea78b12fc9e28058ab97110c18154bd82ca1fe2265c5332979132626484cb27c9572622381daab8f223402c55c581fe11240ed55bb833601a2ad3c341020d568619180c8ab3b19a41374471807e11c2accc65914bd563e35f9573846618023d8c021278e)))) (q (q (ReplayFast.packedGroup 6 0x640685861861e0c441f5585f8dae199cc2ec7c702ae4f12c2dc58b0dda133a9cdd39b099d5fc636b97f0b0b3055c02c5857925e4e5cc28584b8886612ac2ac7850f0e21aac29c1db01b2075abd0c29d2f41614633386d90d11613e33386d90d0d6136a828132b0970a74183565782ba595a164c2c910061b3aae3c385028a09b4ae354678f8a519ac24c71d11dd1dfe3bf87810d69611e29f81710aed5ede19397b6b08b05ac29f953ca853165ca1457bd82d65ef2c21c38504d93f260c18fc8afff01c477d4097812e5ffac20c1770af55e4e0b2853f2f2560fe0ac983d8f8a4f12c1dd47f132d60e60f28020b06f189c56f55ef846618123ffc53f0265164e3ff95ef0b2560d619083808a73023c0468538b06701d403c8eccb06305f42bd582f86da0d62b2ec0332cb960b6022847930574c4c1199716b0530c8c066582781e6050c0555503870a540ac12ce2f1c5a4ed2c11c6c10d8e19729e4d3c90d096086034801b01920db40e9581f864a0332c0ed3f3099d606e1928380acbb0aa4b2e5819a90e5554187836d29b9605e14887cd0d0960563e681490ab1604e1c28aa8b023210c9a954bd833652f2c07c7e510d960369b1847ab01714ccb265417827603bc18c9416b01310848bc58078cce131443a49238cce131448245398a72248ac02c1492d15600e3dd83948bfb17f423d580182824ecabffc099034d5ff60f285baaff719a413d8688aff306cc54e57f7a6de300abfac5f508f55fce3e697f18cce1a22bf7c07d1f7d5fb61229002afd715f426757e98fee2192bf3c3e30431575629995d4af875f0c267569f869e5a7a9ffd3ff02295f961878313043129160dd81b914895f8e0c282b2af6717a4bd9405b82fe016abf0c16902615f7e06c8358824b037c09257dd8cd20a04a5957db8a660524b2657d98a665ee2bebc41105a15ece33597b2afab0b3c4cb57d38832102c43342d7851a4ebc33482d725dd5f46148947aaf9f1f1c34452ef84f64bba16bd2ff118e565416b94b28aab14cc2aa57cd8cd25654be5c8c90d15239e33386db11cd240e4818964af9319a40ef8875117e07e22aac13d0aa95f1e03e915caf8b0c5c05857c3abaa24b2be0c09d02655efe0418ef8af7b14fc2bc57bb8bee08dabdcc13b2c995ede04c81692bb55c5e4c7971726255ed615e9312af670afc35b4125882604940d3554b8a7e552a807c2c700da103418148ab9156403c0a581592165403e455900f2039542e00b950aaf630c3c189821aaf5f4b5c24b8600af5b04cc18a809f2a415d660c8975903195eae9838058af53341c0388da4af4f14cc0a38558af4b471caa2927aaf4701bc00d8132af430c9c0ba979f88860fcabcec4b10d4d5e6e01b979b042a556410d824b04a25e2c18994dcaf370c3c19294df06a65e66021896eaf2f01144c7819f12dd5e563c4878b008a11eabc9c19b025d5dfe15087150bae094cae08215061e5dfabc8d79102ba05648165791a2a2055c81a578f89861b8c2c584ceaf1b09fc14191baaf170b1c0d08066af1314cc76057878986130478f57858b0a3d22bbfd77f2f070b1416394dd2f03112412b8306aeff01ac03683010082068496757458596555433687030d9a5d14181874b089e202abbec2a52ef71fb435557798b0a465abbbd18902b240e2bbac78908f55aa615296a8aa8b077caa257738d4612c42b9577189861b7c2674471898a11c2bb7c2152ab20bc4035575b84a25d6abb6c53321f55dae18a831102615da606f80d92bb55d9e2c892b2aecb01a40d1896ea8030594a005763813205a401b832701a154162a19504aec312c4354575f8f1e14b249ac8d912695d762f492d2aeb70c8410a5759813204cababc777065553769da94dcae8b0b2c3369745279a1b34180830300da038c20d837504195d563c580e506b15d4e1f6811f07e55d463f191b4ab831e24ae0574fae1e07caba6c17501fa074aba5c653060d5d26180830306ea097ab73c86f1101299697f8a64ad7b10f418356a1a5da09a23e7c8190f9d502e0a4940aacaf0a6cb2b55bd805a56f2403c8072dcd56b613b96a08eaf20ac3ab43a5ab5a0e92aeac4b72ba9437e26190dea6df0d8c9b756618a665982b34c3e72d79578e0089668995b1204656452585261492af0d5e12bc51e4e0748792ae8f1c8c47757458596456a04ac30d01295d0e2dc9732ac2f1034b0b42078c16081ab69c3fb2da5468e2cd91a2a9330ffca4c548b897a522a9e9c14327a5253e308894ead5f0f64b575741806a119a293c3710a4d172e33985caa6c71e2c9b1573f8cd609bab9ec443060d5cee29f84b2ae73125cb2857378a7e05942bb57358fda5c72b99c7bb0ced5cc640586ccae5f09741c0537fa6fe1b22b96c0fd2b41596e01b965aae5721ec49a5729914a004ab93c8a912695c9601a805aae4753ec05457218a7a55a2b8fc4c109065902b8ec53f02e215e2b8dc163071606740955719855e017ab8bc41705a15c561bf879eae2713bc2aa48f9931223e2b88c16126615c3e46188d2816b02d4010570d8ac212caaa6c03d2a995c2e0b7853f00ba005c3fc81a52a9154de09b9536ab3f00a4acf57098ed61e6ab83c4f10abe5092b82c4992e07176c41d54938e1e135a86ed0dd0336150c03694932dd54bde24c92f6ae031b2c367841b0cea202ab7fc4892275) (q (ReplayFast.packedGroup 6 0x23498c82730d0e16f4478961f03da13a49fc4cf18a8e3adc67885391d795e9636c95d1098a11b435684cf0b2216340dc8eeb02063c2479b831932415ca603f830ca8ab0e0c9849454861b248cc989171061a5ca47519083208e588ca769084ae533c9c8b8830d3262009c07791c9120649fa2a4c1df32250c36840830d1e4e11f4c988923004e03bc99893192e8223c409a8273054613a42de922523920c6405888a7118e077c0fc430db262248cc889331263204d413982a705463c9c940830d097649d2186d22508ba472418c80ef004e00fc262846d0d5a077cb94830d326a02c427497412c3e192c31e85bd020616849cd8a2d14565f240fc8a270d6222fc2a493092f4964d601f84c508ba227c04589150f025902c88d93112465744998993532223ba2c9ac16f244a03bc013803f08ba472487d81df011a5ca2c99c439060d64c6ab08922af8b53a4be287b8b25f11b48d9592d893620eabe2c4e92f8964ae97f957cb2531b6436f8f4a93070a744c147a789721e9ac8dc04d03e5603e222980eac7f16f4b1f492392466494c8d50df896a437ac93c4b721be4fccb4357218a765c82c92c07f324701d47ca59218e3e4e6c516591f8e3e1754b1356ef807e5bbac8dd91b22e1647604695bc878f053418c82970f8e0f1ac8dc923323301c47ef57278052077ca5f88710026220c452805303e202a29cdc3310eee4e6ab5cc37d04bd4e6eb5c833106520dbc32e87390682181a491c5bf1e4d1e9e2bf939b291516fec8c8e8c8a730a5c25b86d9098a117423f858d2e4e133c497939712466144c2787a70f9616fc29c591980f23b62c8bc0791db964562ea84648f830a942ea87c0b22702341c2887311a6637ac81c27d3205644609a95d102de489475d990f84fa06b618c808d070a637c46988d5114622cc48081ad31c16436299838512562364c6f5729ae526382c85d7d92185642604c97e0b20f077c33393af118e4bfc34581f9074e637ac82cf0b1d7e640e1c298deb203256c34356ff807e1314b7f5871aaba2592c35c305008610e2b43c4bb30e159ee3e2986aac4717a436a84890486170431a967aa98f0a8c0b680609207122401f8243298e4eaa1e3c3c712061a129c6d3ab271a1a1aad1c9ad2d0e2a9a047c4bb2b45022e18c81df005e229c44f88c725fe21bc0fc81f32fba5cfc047808b0b7e170c11d82410582588ac7fc15b31fb1f342ae58fb8b6219daa7ac773066125ae33384c50d6e25a44b588d1123253d4abe58f9aa425deac7bc8790c6d63d625b9644b1e72324343564585025912b93c58d01e2133cb9398e0ac8b19a42e086e92c8a133ac78c53309765ee2c77c1452cff00b4b3f58eda6223302c75cb5303d2544423d58e98b6219dc39b85e4930319ac44a888d25fe24544c056778cd659dcaa258e78c4607ca317c6210c5e56524c0c981275563962e08bf495bf2b7c54e81f115796386017814d31c12fae5dc8b1303e22faac71c935099d638618c80a881bb037428458df83be5cfab33c38503be19ac13e96672765637618c81f8ad7b0a94b5e405b8546016ac6dc2812b2963661ab94dc822b0a1408a58d79a5634a41ac4fc184fa3f02c6ac5e931a71e3c36e8cdcb1a309f469b58cf89863ffac66c6f320195b0eb6183ecb0fb10341824bf597ea2c5430d8bf89ce704fc8704e719ce239cc1ac55fd833661f29c0c73b270140763a887452bf9405680a814502ba4072c65c27f1ba936ee6dd8dbd06b1630e15298c2b193252c35a5883854a1c64c4158c781b2069ac62c133025a058ca2f58c38e326262c60d2ed2fb9611e3f298468fd71f6c3f543c9826604b41e483d1060d5d9e2c39766b17f162493a58bd95962b6440c8adaa6b71cfc9ad58bb8fe262e639c8676b16f0ecc55a51b9850e46e2c5ac175064e0faac59c4f30136032ac58d5e11942326c30d8b6cb15f12b413758ad88460f128dcc28304fe46e2bafc5812ebd62ae12593caa6fb0dbc9be424b84a2092c1ac58a98a66156ac53c6ab0f7e4bec2be855c87b70a841ed42318f6208c41ac58a58fc2166cbb94ee585063b92c43c283244909961328870af0b148c2908bf0a5af1c5435586a529b20c1c180866f10a64b5c32e5531b10e016227dd7851e71129e27d85790fae54c2252c4a5094e5122c51c2a50d561fa4a8f5627854a589ac50c4b10af13b9613f8ee4879f0f3c068589f84fe44d2c4ec0892ba5626e3e98752aef71fb435447c18e2a5dea1c3c7c1070e0f12bc7d7f127e65e3a99ac169266919863c487850cc162662228306b12f0c3c1898212930711144c1588b80821034c455429a8521e7c3315895a59e0c02c49c43d05f962461219594b1175704c45588fa5e61e7c3b58578a83b00dcbf2801d00825072c46c49709ad622e10c982f861e60bac44c29d02e2542c3fc5887922a2232c42c71f31095eee02197ba822b0e14ace800d0229621622282feb107111418143c78f8e108c1e3588181b20402bf4c7350e7e1e1cbf4587f833604cac3ec16303a561ee7368e6f276961e6227871f060961de0ae814521f161d62a284b2afe31f1cbf8575b853a5d6ac39c07519f14f2e22193cab0e31f14bf8586f82fa0fba257c4af30db4c142ad4d1b8e921fba68ccd1b1a320d62c35c6670dae1a0ac34c7870d9d619e2688724b0cb064c08a5863803e) (ReplayFast.packedGroup 6 0xa8485650af8fc60fb2856c313061e178410d4f1186260c3cab24e37826a056409f8daf0f8635c2719c495322938a62f2846a9c4b14cc260964c99e30b2c336915a94a705bc3e14a3787364e5449d48f395a20e9c56247d18ec21f423e5c7610f52243448488e511ea0c7c18580a3021a06223e1c53f2ed51e0e188830f0f061f0c62b839b186d1f0e188830f07420ecc610478386220c3c6158c4d074e31c2399d2df2cc117ae065837101a114dea8f87e70d5514d6022847708f24d8c2fc96848a63123c2468fec89db02641c697e089d70554c7e4471897e0a6cbf84407892a5c0a11dd6bb07d90656678823b03290e1e28287492b6d0c6ea6d857884c716d43004195b2323c9a06ac5050e9219da042c0791d09016e0498ed9032a0214018957100b64c7c04984c508ba558498c958104e6098c8ba9157231644d485c84b501a9098e0ca931904e64cc409a80852b025584018805b263e024c262845d08da0b4c333826309061b6425b831b070e1a2434387cd0b7a07b44784387896e1b644ad93af2baa24cc858833b8afe133a18dc4b70db2120c333931904e64cc409a9581007e4c7c262845d22a244bc859917b00520e14b2698df0a5e234c97f93090966221448c893312b6600c23884cf0d0e14542de8a3700a5098e8b79225215e12ecc05419581263b640ca8075012645c20cacf9501270214262845d0126065498f803100b655c4ab093312632560409a827306360cec79e84b504c50cee262845d06760e1c23f8f0931e23af21c3c587096e1b64262845d0f06133c75b95d512590cee25b86d9098a3bb4797990508fe1634c71431b9e4a489479598f11d75098e01895710cd64c7c79e805b1e2256047628533070a24aca6a88d9001a5cfa0cac093032a08ee03c8e8c832b024c79341118ba6294a04ac2632cea2d4c10b409399e20214018957100b6558403f9581263e131422e92250126121c93690f731e249ca049d225263209cc99881352b024c7c01f84c508ba02540888029067638cc71b927321fe49e40ef80f7070a637c46988d5110a246443988b31202014c23980930122523c11d82410bd606bc0ca83c3078a23cc18d87c30e650cee01484a1007e131422e84bb21f23894714926d070a077c07b98df11a62354442891910e622cc480805308e6024c0488119047609042f581af032a0f0c1c388f306361cca088d1cb0976471a04ad225263209ccac0931f098a1174856809521fe49e406ac66b32190256912931904e64cc409a9581014604443e68029007e131422e81df2fb2360487b8d850b060cec2ae855909d213ac27685312c3e16f4c83891d10ee11c423980d5012a17ac399433b8cce13144a3893f275e4bfc48a8689292e5512088c6670052489498c82732b024c7c01f84c508ba43e47128e2924da5ee429a8537070a077c07b852f31be234c46a930909662214461891910e6256cc01805308e60244088823b048217ac51b85bd0d0e1a2ca9981f90d5e1f2c1d98407067528de998961f2652031c51b81f1144142b68e5990b238d33c603f9918926b5704a9048cb84fa52ca44cd8c912391dfe0c193b70cb3541c932464386ee04222f6d3b724ca176c24d45398062016a186d89704a63532124d4ed1db902164918539010a4c6407ac2a72325021629c9931061a248c3bf8ecb03be0a0449a8ecb1d3200bc25b86d900aa11b435682d31d9e0c6467885bd0b82170c76d88f108fa040c76a978f1dc21c7c9cd8a2d010a03d444c898911961df462186590c862cdc61f85ed04911dfe18685393262248c3bf90ad2c464642856c923061a64c429c877f096e11b489996ef122e4c649cb8273309e344e2de8d0f893623c23bfd037263244c413982a30efe4cc409a915303be00a425b831919e216f4b0f84e9230e1f34c288961260a4f0c2ae4cf1896e613c46481f88eff4cc41518273090600fc25b86d908ba04d40b781030efe42b48a7808d01e65c9a3bfc029090600fc25b86d908ba11b435683190a9242c4079978f324242ea29cc30d124633c429c9931061a248c26284b700fe343c3bf8eab26624c6414084810b825914151984f0b0e3a7c4ad8ea7261205bcc6f83851d2d1dfe491830d326214e403f8d0f08da4c64151849b0efd343e03f8eee8a730c34491853919e301fc98c82a71e8914e6186853909063aa44919931061a14e42418eef08fa24d43bfc4b7263223c413985bd309e257c461802f03be07e418c8f0c8a73248c18699310efe131429c807f1d4e3a6c98c828105461e0c74f453980fe3bbc29c893585464c6229cd31904e601fc786807f098a1e0c6878d130a723cba3c1c4b70db2161c3e69857099d1dfec98830d124657443bf848308fe3bac75289350f063cd249ac47f090612dc998802f08fa04d40b793192e8223c41398ebd1e1213a42de808d063202bcc8388a68eff248cc98830d0efe128425b807f266224d43c18eac926b4fe4ae8813502de33c43c196671e211dfe49195d132620c3426297290efe3a6c74f827d26621e0c0b78ead1d4a3a5c36c858d070a133c49a98de8eff5ca449199310efe4cc409a816f19e24fe4ae88783321e3c429fcc7831de133c63c18ec48eff248c9988923061a64c4b9486d90cce5744262846d05a604d40b797a5125e24cc9cb88a112961dfc777802f19e2))) (q (ReplayFast.packedGroup 6 0x46dcab09938a80f135439185a2915f22bc391805722a60a04b1e921f280e524c24c92391e1a48a412185c12c8f00a401f80f725e3014c9789890a92722bc39184d6a80f1c8c23e84d6915f48fc02b91530cd20a04786993904ce48c43e284bb00ae454ca0390e3027a14cc4579466a80f00a413392310f8a015c8a985890976501cac09069029e03bc2ae894712864ebc44288a32d0e1a2c05580b1247a00240f8949308fa014a457c947275e5a1c344923d0dce22bca49540784ce48c4ac0940720d1015e02b8fc52ac246dc0ef932b20d25c44871808d1e1a00bc1339231263253b4139923b245213bcc1388a7113e4bfc96f957d2c8e132a02bc05724725e6e390849909ad015e304805721bb124ca8840579e1a48a4248860904ce48c490f805720d2056407984ef21ba48f49fd870f05962674a4384d903865c040e38603136e54c63a6873909fd43760ac8f0d007e00949d58903122e247c8db888f1142222ca45805304720a1cbe2923a80af3c3490f803f245212440128267246212f4703803921ba5e6c91e93ab00ae54c2bcdd3cd0e1e0b2c4ce9487003613640e181c703920324c9b8304a1bb04d40a390dd21c5015e90f8f0d2452124401f93ab122e223c2f486ad0c12009402b979b2cea629cb53923ab14f182438d92fb0b3a48fcc9f98d2af37015c1398f0d2452124401f93ab122e25041339231097a381ca18979b09d246dcb11923b0e36629aca2c5e12f3564fe98697092861099e1338f0c89a71264269593b892650529b8c7072945099ec9f91530b32135413388af893248e2133d945247a19acc9f915329461b4c2cc84d508fa4dc483480273276438c04684932666487c7e2845d007e5bbc2f4813f122e4b4c4578871057a099cc32806cb28b64fc8a996b323d24ccc0398fc4a6e33c34c9f9153294616649958fc5266e13e4932853d30824dc4ba3807323d1650e01c962eb27f64fc98f9938b28312649db593fb27264ec8719069011a3c34013807d23d255848db81df263253b4139923b327a124c24c921f2472117401f85c12dc26242c9ed33109aa15b4ba056338d7e58cac9dd40122a65c2cc9ccfc500e23c32c9bc30f06de4ed2c9ac15d2cfd5f9e36a85e90cce131435b4525afce085a147c525051d64c60f8881723c56486a5082d0b233339c99c991599ce645263fd9192672339c63f59199036208c40a8c82b22b20bc6744ce7906a207c6734c7f9036204c63f4ce79056339ac89c813103a31c2a88c477008a11e426b898f00d60394a88958eb22314fc0b58574b21f1b0c119826289db150c27643cf879e5c72c86c733127d642e2de961eae4b587cb9286a10af1641eab488f0a91b0b2ca4659058b621792c7ed5af09654c9e0bf9326b1e3010cbeb806cb1c7199c25d86db2fa163463b587a0b1931c3cb1e55edabda135ac3ec70109b15e9e25e97a680c705b40315857870a09b4a44c8fd07852ece11785b70c052b16a44868a879f060c04c83cf2a951926324930c874b2ecc1d28ac5156e0e7455c4ac5875e0e8c5624821b0ae208463788231999208641088391909615e41a8833103631cabdcc037064e086abd2c0d901b601a27bacfc31ebe050c7ba5777a7724a7c9378585251d569e33785baa9870d4cad340df81be047405d94c2a94301ac20b8068a8935124bbb8f96a89351247fb814b213151260a781531ed529a63f08a6889c7138c07080a0a7f31dac3cf4b27964e0b9416e8b22964f2c9c16c8b5ca7a7097cc3e835891b322dc46c94489ad717a44b54d5d996e19e4939874b0e7a0c4418784432f720a740be87ef07d934a601d82531e21349e0228478996f49cc65b93f930ae02046938d51265635aa693cd291a4e53b46ae4d29a4e61d2c3a8830f062a57c401c932b1a8a637425a969327a65e9469d8d3731a2077c22e84c12d1634a429983850a8a6324a50826eb1931994259568b86220c54b45585799d64cac67753f9996e49cc188830f062a12e403d80751a3a33f467795f1007234449e98d01050605748588cf92cfe22349fc8cf32d17066c0af812aa7f34b7cb4553d382ea615a65bccb71b1b01d468a4cb79b1a632493984c731ba456c9fc97e126664cc498c803d196e058413981df005e638c0408d011a224f4c67958e39bba37b46ba93d3870a4f4a65bccb71b896376699808119d56326a768d489c1b263c69d4d8da4e634746a88081004e456c9999331263237dc01e80451ca605e40b0829f1c3e38346c68dd508ba02340ef887311625982ab1c1df070a00bc9e9c08d2bc6558c9e9585786220c3c22182a507d55fc6189830f006e0862bf0c1792c955f6613c8df2ad270c4c18a9692af9305943e157b986220c3c221829d07d5599e188830f0546599abd2d4ed216234c2bb5c349067a42b4b9482a104c142be188830f054a42bab94c313061e178410c57278e7a1d442ed84ff2c3d5a162ea849508d1599e22183eaac8b1f8c15855b784f209fc6e2556584f2354271bc5d50d450636090818c9b5f1f8c3514d7180760aac8564d5b862238dc0ae81451ab636bcaa58d70aa670ec4597552b88ba1304047549787660e8461253f9806a0ab485653c3918607ca939d2731a294e6ea95959ca4e701fc6d9515b806a4f1a8abc311062a1ffa8a7c1df005e6372899c2a3031542ee08480c8a163) (q (ReplayFast.packedGroup 6 0x276453583950166313a535c737268902cebcd80312ac214e4ac0899f012206f44ec805d265606bc0db81bb14d60e3c51d8c57265202cc23384d1267a5ea418285b32d1d29ae29c9581133e02440de932b15fa06acb0a934293b331649a1838f081229aa0dec1bd120314e402b41bd870a06f22d9c5b303d122f661b839b18e118be3a687470a8906f631780912f36267c018805d026a017c1399581263e55c499581bd09d24ca427e88bd2212447c2c184bb0cd250342ae48bd917a117ca0384d6917b29fc0db8c7705f20bd466b8b9b0c5a33641bc87a0837b017409a805f04e655c4b17846708fa06f20fcc941272e2b120ded5611202477c7619109223e077c01480f70b0612ec334868b12b6257c4b09309118622f4bee81f9057a0e6c036819303792406ab090c71202442c75e84bb04864d82480cec1048600a407b9891118e2224029803f13b243ca317c0912f3600c402f82732b024c7cab0838522224414862862f2c5e119c877847d1d7e1e0612196468c5f267c048862f2ac2560498f80312ae25e6c27a84fd0bca1d1c2d898748c5f560498f91052c3e3afc99480f714fd0246bcd9581263e00c429c932b012218bc859838522a118be99580310a72560498f979b012255c458184bb00be09ccab0936d224e19a4345895f1186455408d8ece812355c40489192823700a4c48409180ba04d402f82732ac20b4c048811b0cd21a2c4ad92df261209bc00681df29a242aa08dd12f0cd2077c345940304dd024624e84a1094612ec6d6912f216645448c481df11b209bc4b2891f11a6235434288c31166240436986e70232046c1e2963d0006002404883f922c218bcc6d878108e5654ec3689609607015c1c290b8951716242c7928e94d731dc0d78b0293b312ecbe640db90be168a05fc0db017d06ae4ec81aa8b7307a43a687470b7261d2530ca8b14c2143453549d9835e06dc4ec47958b4613623adc75b009a148c3ca59518c2e182c5ac4235846a01aaca7c61717315b96b72994f172e18345cf594f8c4e186c66854e7a9ce1df2b72c62d0c26187c5ca536180525f3251bc72309b1267e98f8539006255c44cf876f0ee2587a4cfc7af0fed24ee1ae893b07364d84b7249778d5e1ff24bac3690eba28da4abc0e70a111ff63fe86fb12ee267a398c6fb12ea255c4c485ef0e621df22dbd23f070a4482117c22f0b6e07a2ca6c1f123bd2ed639187210f4505fe0bf8bb4b2974d0ca2f80990a865522ca4c34d067e0962c9cc66b3271651e46c8964b2731b84b4352efb1b62324977591391b22522c7bc4f509fa547ac02d2df3009631e141923eb14f1a4425958958d9a1b2411986028773124c01c8467077211dac28c0392d09125e24b9414b09f5854c63583391b224aabddd3b724ca0604a83465982ee19628f5c08d0a66009c8f547338e66227aa5ac4dd2c1d2efe2f48a80976b0abca5a43c1a6624c641ddc17905650ee6b1b898e876b0ed41dc83c1077630ba1dcc3b517a60efc5da43b5876a0ee41d88bbeadbb0b34a3f55e792ae25d2a73d5e70df5538e1b796dc91db1b1c98747818f020d9411188eca72b0c3c1b7835888631064a73442d8c7a538a199c431066610b2949c35d272a489a1dec0570f8e1f2494943a987520e8c1de83bb158d0ea61d48ab70782309a1d4c3ab07522b0260fc3bd0756307abd7c84d10194e163ae93852ae94d669ba9574a6af207c4118ba6a6734d649ab43af873a0edc1d78c2699cf1fec99c8ce719015ea61a0835302115e5e2e69518aef363dc48e576b847a41a612291dea0cf054c0a5906698ff0a0c83447fb8ff631fab94c81f322542c601d90b0ae2700ecbb547d1874e1f42b3dc4bb2cf5024e0d48092849b0934bdd56fd896e613ab4cc4b730a150ee03d943aace701ecc1956678b0e5de2b12c29d2c49589e11997aeac0f49ccbd44ca9af2a5e5a3abc3f50ead1e4e3c98ca8aa2b1174a8a55b984ea5a62703c5cf1c0d553e0bc9666a0db02648364f1180763c42a88c03b2e5142b601d90ac9ab705446ad50af888a42ba9dec7192c4d48f600a957881c30384aa74da5a4e6369271accb71c6948ee0139672a277131489d49218cd62484b7752398f6a12ca918d6072daa01b2914c8791111240e0148902a43f124cb1e87212a21322e2428c8aa3d713bc8f49553304d47a625a857f2e2546dea43955529b9454e22e9806a1c71e3c5595069850e09e48f54fc585664c62703c1e50bf6569a702d3cd00820b2c384900f3129015e7868057244a56e4702906929da47a2702ce051c0e015c83491e91f8a1b4c91d92250dda48fc37492390db248f49e682cb262635840208303060a07b412992cf057223c4401863f0d9d35869e694871ac13f1691d8f0d00ae489403a807f1f8a454c02b922520d247a47028e071e1a55848db959f24723bdc91e84c3050219a4b8890e3096e4cc4999813524625bf447885bd0d0e256caea93e908ba064c4c7921ea0d33c3402b80812449099e9de80152d09015e133923100ae3c34039807d1f8a454c9959711266241a48718135004e023491480f309de02ac44f88a525be221c265819300d2263c01e921f090e014c11e8245236e5c1491c57c58e9a1792b43c5e9057e4b4aa49c6c926fe51f2457c425247d015e8f488af2476015c8a994ed327122be02b9153115e) (ReplayFast.packedGroup 6 0x435409f905a8d1f1a3cc82425b869a096a95ed33d050e4af299ec15302b24d9a99cc03b08cd3df640a8af09eaf103c40548ab91563d5c7be8f67026e3e4a972cffd1e8a01cc9094f718e8613fa7abcf571ee23d627abc14f027a3d5a96ac1431ee54b3613d9338a57b426c0a5918aa57301548f3914300e23bfa92fc0552ce639f4a1d97fe9ca31e24ae08c591ca1479e8f3807d00ee3a2a8f3cf9300e63b5a8eec829102e30228a8d6db1f0d448e29f853b01410c6e270831aa21709e499c410586e20314082510585a201b2877c3552f3142767408fbd04863e7a7bdcf7b028e050c7b74f7b9ff204fc84e4c5d9eca3dec7f44add8f6201aa114c227045201aa2c9c7a5080a164a54dca9b18ba2b8254dcadd1532183454d4add8c36189c56e50c98f5e4daa73ece7d287659cc89f4e7d9f1239f40408f8ea17301cc7f950b7a7225b02318cb1f0c4e2fea314c829102e2bc230ac6150c6218a4a8b463195c218c454c50b380ae09dc7df4ad38c12180c31249798a7e15ca315c9792d8118563158ad2863b0c7430a50ab83ca1d4a834d22502b6052480c4f0b9d7e3a2c0a28f0aa02b015c0ae81491ee5304e60980569eeb352c68b8f4180e637c276ac2832b8d2bce20681a695b3207457945fd95ae2b644098ada809301242fe4eb1993239ce413881315d936b66d691909c07570472d4dad9e8634e60388ffa99b3078c10b48eb91d6336480a81591ce533664758f7490c71e143c3886299332bac577881b15e5325e0388f4898ef01c4803461d8c3a62c4af086190c622e7a56acad518ee2a6c3098a9c98ef18b4af24ad5953e2ba430b8ae68c3b62c4af08cdd0c3a2e9a310c1d102110c7618e8621193a187c64d47ff83221ffc0c348eb95aa23ac7ab81491ecd23ae0a088ea95ab055c80a4a9790262e4a315ca970c4e2b52312d1e70c1f18ac30786290c4a2e82315c62b0c3218745cc462b972a18c4669461598ee1854668862b19a5185630c861519a931de64c8c950c26325a310c6210c4a3372630cb130c4e2fc262ecae70c222a7a62cd6e525aa3354ca78cd298ab31546978d4702aa34e262acc551c0605446d84c5582a605746cf4c0d808601a2061c043058a019a05ac0c30169100e3d59391057e100a5cdc4b72f852c0601384ef304d2bfe24c84d495fb00cc02e4ac583be5b84aca4a5f892658bc2b684d493b312ecabb499f920260b24abc6990fe924662c087c52f4d240602295ed262523feaad85888f031e3c66e477da6fe46d23adc66d290e0b2c67895d900da1b3497286a28cff1e6c98687670d4502de05b93508ba71d6430f877c8b8f077c1c2985707860b549e188fe83f71c440fd45b7a8d658043a98779043516ae2498f148b13263c4ab806884d30de4c4741fb83f654843ee85d30d5507ee35286a70ba6171cc4d41f583f600140fa40e381c646ac8348eec81c7038c905823d1e75038e11f82431dfd024613489010122038c3e687c7265600c4ab8931f00be09cc2c495610b5616dc391870f0e423d048ee92bd2c464ae22dbc4d723ae0e1423e81df1e725064ace8029007e234c44280530486126495645ab9202024407187cd0f8e00c498f805f0b5658f492c45ab8e460bb4989925e84d3240404880e30f9a4c7cac0910e81c700c4ab89581223200c4ab8931f2b02017409a809112024cac02f85ab0cfe4abc0ef838504e61f24299875b023222d497f98df04d209bc2db82bd0cca01b403580e3034e4b144d092c68eb70e14139819300da01a44ce82bd05da00f413484d711a6246423e92c52756126495f467f84e61d6c33f8193131e498a3adc53324ba58f417693128cff16ac1c28119116a4bfcc6f92c53192498a2dbc7230e1e4b322d5d56123c116268c987cd230d06ae2428780812314e40488056817f45542e09126812316ac05f80912f36560401885392ae2558499581ab160616242e08385216d16261c290aa835700c402f899f012216f42c4806d05d616dc0d54589af36162404885bd00620174ac0931f2ac24cacb0f80bb0cfe010c0208065034e0d441a3833f27a519fe0358021058a16e22dbd3292c3d16262d580bf012216f4bcd899f00620174ac0805f263e14e4ab8956126561c8c17c82f711e2587c2689329018e16dc02b88bd0b123ac40dd81b9149916261c2867f218a42ac2c490c88cff170412190b92246108c5b0467b8a665bfa2dbc5b70cf645549158f0f0b1e03dc53b467b917a0e1485b858f221117be2f78c71035e2c022f7c1bb03622bfa2d5d5810a7206f61ca87bd300612ca05fc0910b7a5e6c4cf803100ba04d402f82732b024c7cab8932b017e587c05984e9265228ec0de88f118be134439182f718ae64fc5a78c61009a14a476a41bd837a466485b91890cfe19ec29988d91292156a0dec61f0c46318452f8b4e817f02442de979b133e00c402f95612c3e00c402e9329018e28ec61381b7189e0be417a8c5f169e188cca640b389fa587a048d79b133e00c402e958100be4c7c29c95712ac20b4c99584c7012206f44ec8a6b072a02cc17c82eb05ea317c6068b4f044216ac2f287350e7a13f43b48c5518c218b43ad8a3b2c2a0ddcbd483590b6602fa2d5c2210b5616bc62e86b10c2e17bc4aa89730df62044c9f8c611066168c62b40b3ab0200c429c95612ae25e6c4cf8091037a))))) (q (q (q (ReplayFast.packedGroup 6 0xefc7888dd6877f32dc25b92730cce01ec15f83bf1e2234c21dfc3990cf21d2c39e817b0fee2cb417388e1272e5f443438dd10b7a2cd21d6c3ad010234021d6d27302f24d82185c609196e0eb4334830a875b0c441878ded269a21746d583bf074e0eb454843bf86220c3c59783bf15250c2e304881106220c3c18583fd167e2cbc549884b10ba215c4308b51169a2d3c5a387a50eba55d42a796c687fb0c2c304927310220eec369842b0a2e152c20183fd07fe0b9c47088d10a9a2d7c4258bae8a9b52cc9b745179022215c41f884f16c618ac5af440386160eec939842b0c1232dc33c881106220c3c2a5851706c655d49b78985130e238c2018b0f16c20fbc2a6440390220eec36984471096383c2018bb10a9a2c7a201c4032b724f64173451790222d7c28b8bad1096264c5d793912da1152e4088311061e217442283ef16c6152c85b89928a2f2d7c42b85168a97204442e885b1b8237fc5ab857f0fa1145e4088b5f153e2eb443087d10a9e2e3a215c30f1662111c28b430ba4e606a41dd8311061e10741858b2f08560fbc28bce0f06920d1c18782bf05a22c82215c3f5102220fc4278b3d16720da4712842a861710743049273035220441ae851707ea10ac4868909121623944c488f5272224e4aba830b107e213c725430b996e12dc40883bb06920d1c19e834b06220c3c1f78e0f09860c2c9ed87d10f86269c5508d79021e239a185c6790a961ea4488854d0616050c547454b934e2a845d688e710b6152c5c8454d8ec20c240f582b28a2f1074304927303520eec1a48347067a0d2c188830f15264cb45a783ef0a9a383c9ed84c30a2d153620e831124e606a4304932d169e0d74408854d108a2d44b699393244d15362cd874b068e377a28bc311134a32dc25b86d30696153c2a685512b4a2d1c5a1885b29b62d346ff851716894cb61ae8811107e213c5a88b4d26b2489a725d6c1175d38969c996c09bdb0c441878ded073e54ca6f6c311061e2a441cd8a929bbf203c4334dc190ba213c5b04dab90220c44187884b10ae2ec45a78b3b175a18ae31595749b370c441878b31074e2cfa596c311061e503c188830f07420ecc597472b87761d2c1a48347067a20243958679196e38ec6f28e3f05a20afc5958b091b9a0aac2298d9b24492cae1dd86d306920d1c15f95b905a22c2459693090d3e237c595881905cd366e2108b22884b10842128d9a9b2b124c4784d758b8234c267ec5bd06920d1c19e834b1a32170467c8b4980765f9227dccb71bc90eee36983bb0e1a1c2c37f93611c6a13ec6f29273096e5c446ba915b26624ccc022813502f237b46ef8ddd2bc6389227dcb491c6a4d84040807d1b4a5c446c1915b26624ccc022813502f2389c4c59225097613ea5a4ce3526c2341c67e9273096e5c44679915b26624ccc022813502f234444c58d0109f7578cc0543bb89f60eec5a48d1497131afc9894b4980e635221ddc33d06920eec27d82d304c22d2459a8e451712365403e8dc1196e0b4c1a3833d061e114c6d587011c7e36946e69225265610846b28319166136ae19e834708a61d2c39e8311061e1fc46d580569b830cf41a48347069637049a28dba9b831c04bf08da49b2b32dc68387011a392e261dd84fb067a0d24169826116922cd4722873d0f3a0d1c1a58b891a46346467c85c116b22e625c4c679166a0b4c1dd874b0e7a0d1c19e8311061e01f47258b890fe2114c6ca8dab856657d26cac6791b9217041598b1497130eec16986790e5e0cf439e879d17124d146e04b89966a2e242e093451b292e265cc878f1b562e643a5834702f2017400a806b10161afc5ce8625103a13445c44e4b80fa0b4c7368db71c964d147044e4b8cf21d2c39e83990f8e1fc41598b1c9c8b5dac1a48347067a0d2c68c823f19f12d2619e834905a61cf43ce874f0e960d1c1a58dd30bca5a343f88453169234746808d231a321f1c2108c8316b31e3c6854b4985a60cf41a38dd30e7a1d3c2f2968d08a61d2c3f8834b00fa2d24026824505be39b47048e690f8e4cb45264b4985a60cf41a3834904c2374c39e874f0bca5a34229874b0fe20d2c5a48dbb1b82366c3e3842116c12d26169833d069209846e9932b16922d626e9c69d26312d66169833d0e7a1e743a783470ea20d2c2f28e7522b64cccb4680451c8a13fc22980570a0e108422d4b49867a0d24130873d0f3a1d3c3a583470ea20d2c33c872f0bca00d4999968d0fde13fc233962f09a2141c536880b1bfe392c3e38962966b00ccbf244fb89f6374c1dd833d0e7a1e743a7834906220c3c9b68def0e1e1c0c9e695611c6238d4022825f0bca373430185c131ca090c15182f9166a2d24912839b16b14f0e2688a74a6db4db46f7499f8926267a9b6c4fb06920cf438782cb1a7e01b4c1296069ba7341c3878cfc89f713ec3c1cd1500ea352227dc3bb196e19e439e874b098e1cbc939954f0fe21d3cab085e506920cf412f879d279a267400a804527ae180c02f805d05f2070c27d87830936189470444fb996e13ec6e9959f1cb10eee38486fd0e0e4d841dd93671bc90eee9b38d0700fa0eec6d25367a4e60eee995933326624c64b9383baa6c34d846998de500ea33f29b0d36100f663729b0cd3f00e6341a9a2c17926614ae623f84ce90e321c4089959ca3cf4ae48f38fb8a67b) (ReplayFast.packedGroup 6 0x18660b98d070552199c36996ef2c46245c6e69397287a0c2a2a8d31907761d1415486670cf205cc369874f0e961cf42a885bd0bca00ec1d6989704720bec33b84b30a5e18d430c830d0c62387231ac66719d6340c318c4bf08ba601cc8046198c3234ec315d6ef0bd2122431a46198cce0c4418784bf004a1a1cb7f8965112e5a9c09a83a530c237f22c9ce6d1a46388c6ab845d098a12fc4904551867a1cf40b987230f3a0eec3a28349061e5dbc12f85930aa239b4c728dd88b272fe458d8bbd17fe1844ca6455182e60d2419e830f2ede097c1a3874b07761c8c404855117f62f0458f8631329915460b98349067a0c3cbb7825f0e7a1c8c3ce83bb0e8a20742a88e590c4a13446304551867a1cf43ce8bf51cb1153e19e873d0f3a2c946078c1b183a306440f861b1cd9141e9928dcc884b341c38d8d1c861700ec5a482f72f610aa61dd8d2107760aa471d830b07ff01d46a943bfad264c4c01d82bd2fba375a185c3bb055238ec65b84b724e605cc369954f1c1e55846eb97110cd2363cacf81df070a39acace871f261239dc4ad97ce85530eec0b987231cee1c8419e873d0f3a0d1c3a5834b06921c6c7388e6b0e8a1b4c3a78313061e34841549867061618942f295610076354c1098467004a0a7470786770cd21f1c25993c50abe057472a430b877605cc38d87230e420aa4c33874b06920cf4188830f05f60bdc12f93392c120fb4afa8e0e85530eec69081730e461c8419e873d0f3a0d1c1a583490e3639c43a286d306261d4418782a904720bdc12f95610cd2354c25f80250076086c9e385bd007a1a1c4af888509aa0eb423e845f00a6141c3c98e4885530eec0b987231cee0d1c1a58349067a1c6c73887211cd61b4c189830f062a0aa41218dd72ac2354c012803b04260a74707866930ba1f1c9e28d6d02ba356caf88e5485530eec0b987231cee1c8419e873d0f3a0d1c3a588091cd61c6c15482f916262c7c40e8b1a855339dc1a3874b10120d2c1a4833d1ce21cf49a084030f7e1fc43f795d11aa612fc01282a9053a375c2e097cc85532c4c41b8b1a82e70c2c1dd82a91c4205cc1ff87131cd61c5c73b833d0e7a1e741a3874b10121d146f783491a4209841228489077e1344724878f16362ebc5c7869f102e258a1dfc6250d3a2c42185c55126250aa61a383bb06920c2c19e834702e60ffc38b862b08b21c4c3a583bb10121d146f7834904c20aa4722861908fa153c02f971905a2164c34f8425077d145e03b85168c3337bc0b983ff0e260cf41a48261055239141a387170c56116439e879d07761d14188830f0cae1ca434e869b162e2c6c58883ed2bea186470447298e9e0d245698db700ee353232bc17307fe1c4c19e873d0e2e1e743a783491ba62b4c32b8e6c8c5705cc1dd8349068e18ac88284d5282a1cf43a8830f062a070c0e38729019213fc233472986920d1c185462b8ea20d2c0b983ff0a0e1344389833d0e7a1c5c3ce8def06920984a888e450e5218ac01a846114da350c0398d0a8e530cf41a4817307fe1c4c13084d108fa1cf438b879d068e1d2c1dd88091bde1a7434d8b13163a47742c9462b88fa11ac3948def02e60ffc389833d06920984a888e450e2e164c32b862b1a291ca639e875126564ccc27f4657868e1d2c1dd817307fe1c5c40487131bde2cac8ef462b80e664e469d42a985525f922c9ce6d1c4664e4691455186920d1c1dd82d088074d044b18819105620c466643ff9bde100c1ff8d510a9701cc68e451780fa33aa1ffc34707760d2416884031bde5c5c03681930a2e164c2a5855107fe01cc68843ff8a66051c1dd8def0c5634841ff8d028c5701cc6f745518b2605cc1dd8def19d6354c69d8d45098a117429988e712421f142a84593897e12ec6a2454b877637bc201834706920b44036854b0a9f153c675807d1a5915466a6871d1aad153e039807719ed152e1a48347067a0d2c0cd854e8a2f0d1c1dd834905a205cc03697170e961d3c33b84031bde1b4c1a584b30a7e069ca0a854b0a2d153e679807331ad152e23e8669097e33ac6a98d3b09325a1c6a6451788060d1c1dd834905a205cc036874b0e9e19dc25985170a7e0d2c0d3941500d600546f786d3067a0c4c18783150a96071406484990e4e098442b8c8f056e084c5e48e451b9225f4704854d8b824bba2a5c313061e152c64798610e4e0ad432586570431152e188830f056e0e9468080731a6d145e1a3853f0696069c188830f02fa15a40e082b7085757d402b440387761d3c3a58349068e0d2c168867700d601b4259801500ba048420193d7034d100e1a383bb06920b44036806b002a0174090874b0ea215121ffc45d098a4f8a1fecd9b16c10efe188830f16462cfc5ad8b3116c62d8435983a71c1d0eb62498d2686170054168806a85531a74c4b41cb80660aa4bd8417382e60d2419e826102e6072c32688f126c1072e1a4833d0cae09820b9c3bb02e632dc33c872926c232dc33c936682e737bc0b98d07048a08f47188f111b9905ce6f7872b10220eec369874b0e7a0c3c7169273196e06a433c87290c120c2c1d68399077e07ac1fe82bb02f605cc3fb8b2d07fe366c3e6884b10ba21840e581c11ad20c6459e8b391666278457a85290b250ffe5968dc11b562d821fec311061e2c34585839b074e2c3c6e08daa877f)) (q (ReplayFast.packedGroup 6 0xc2e17d81730616141c13b83ff061a34da283c17f1a664c946e243ff85f60c2c1868d711a610c36304833d0e7a1c5c3ce83470e0205fc1a482d104c24c946eb8dd91c8a0afc594878f1b9d0c2e33c8cb70a0e34fa17dc17f02e60bec33c8cb7061a0c2c13a8de4861b05fc0b9827504fa3772185c2fb061a5f84185430d82fe05cc13a8d3286170bec1a3870102fe05cc139834905a201ac185801500be34b2185c2fb0e0205fc1a4834702e609cc168806b002a017c28b8d3285f705fc0b982a904ea37da154c28102e505fe0b9817f0e360c3415482fb0502354217dc17302fe1c6c15481eb0532632a154c30d02fe0cf439183470e3605cc139834906960aa46a88d1d0506015c18580711b750aa60bf87230e361d2c39e82a90fde0aa4186817304e610941dd82fb02fe164c0b9827306220c3c1f5856902fe1c6c387874b0e9e583a154c30d02e609cc188830f05520eec17d83ed050e0ffa1ddc313061e00ec10942a9861a10940b9417f82e61d2c39e8349068e0cf41a582a9077619e438a87030e3232dc3a28e3b10121e7471f8e311b9a09fc13e8d3f244a553c0bf8d0704be36946b28101048603bc4f889f913ea1acc40f89df05e627921ddc173293e0aa471a8173077610961438d30877705cc1408e34861b527c0b9430b888618c2154cd29216238d41dd830d05520c2c3868d5d02e6558403a83ff850a34da186ce3502e609cc01d9561050e0c32185c72507760aa4185956107fd0eee71a81732ac20a1c675430b9c6a0aa4939844f098612dc333817304e61b4c1a48347067a0d2c188830f061655842de8075050a34dc64783ed07d635143df813502c61a0cc6b895b27d214cc0c996ff1c190aa671a81732ac20a1c69f417382e6153c2a88e35216215442a78cb702e638d438c8e3f0e2a0cf439e879d068e1d2c1dd88091c621d143039225054a1094154834904be37341218b17163e2c6c359881f16120bcc587455182e60eec39087450c320eb42a8461982e61c8419e873d0e461e741a3874b07762024303854f0e36015c73a8e690e8a32dc21282a90e9e12242f4861905f20bdc14e85e51baa189412184d126822e9440f8ba08c332f6c6008bff09a220745f6460782e6153c303871b1cb9181e30381730a9e42c471a4607873205cc2a78cb7084a0aa41dd874f06920cf430c86070aa21904390871b0b2639a412f8dd5048617a45968b1717460be46cd46418a9e32dc71646198732153c0b9874b0e7a0c44187931305e60bb4afa83a50b2638d438c869128221fca2c9c74b0e7a1c6c39187f08aa3153c65b81731c221c6c70f454f82e60aa42a885930c321904394875d02e6153c38f86790e7a1d2c3b083990fe20aa42a885930c321904188830f26260bcc17695f68ec31ca430c92730aa205cc2a7871f0cf21d846e58dc92626110c17686308ec31ca415486190986164c23e86d30ec237f49898d27057a1e0e2f396768ec31ca40b982a90a9e15442c986190c8249cc38f8679088618c417693130eb91ca62c98619090611fc6854641898649cc8ad954f2e224cac307803d08ba120c02b8cf919de33cc01785488c6b00d4b49461982e6153c3908e2c8b2705cc2a7872105521c7c2a886190b2638b2318c74b0e7a0c4418783ed07d605f43f74593a4e6130c2c9860f0eb918660b9854f068e1d2c1dd871f10121824188830f092a4c4c69382f105e60bb4320863b16222f145db8bcb17c22f745ec81f10736207c9b7460f806a456caa7971126564cccb49803d1bfa35f46b18e171b96578c0474593a4e611742c98d231bb200fc03a80291aae553cb88932b247e36442a48d6e8b2711749398349068e0cf41a599270b2637446888029007e01d46a2954f2e224cac9ed8d890a9235a22c9d27326661e0a2a8c1731a52153e33c86190aa2153c72c455182e60eec3a7874b0e7a1d44ab080912662179433b961f0966159c27f454f868e1d2c1dd81730c321c8c404855105da4c4c17b82f90e8a0aa433386d3061e0c542c98d3b1a06388c012854f053a37f43e3985d2cae4f146b18e172be2356a2a7c6790e9e1cf42f28dcb0b82090c2a78b950d662e722c9c1730aa20bb430c806b007a0cf439e87230f3a0bdc17c83bb0e8a0aa433386790da61d3c26285e90b261794312860f09a24eac48e894b0d6a17a431885c12c46334c5ac8d228c6337646e7878f2cf1164e15485e9098a05cc2a882ed0c321c8c98986670cf20eec369874f0e960c2c33b85bd096614bc2c986352dde122448b891d272e252c43c86850d6a204c911461982e615441769313055218c46838e311c22588c30c8dcd097e558469f46318cf20eec0b9855105da4c4c17b82f90e8a0aa4318937b0ec21e4c3ae85e906220c3c3948c651866314414e839b00ad1e4e24784811a051ca633c873d0e9e1794394875d0bd232523b0c1730aa20bb4989849a8ebb1cac69d472999fa01d46ba8d4c8c631d3c39e829f006a1794a2e4551a6320d241a3833d069618c42a88d1900ea35322a8c3bb0c62195c0b99319055215446758d3b2dde588c48b8d31272e0c2c2de96fc8aa30eec3a282a90aa21ca4395c0751a051ca624092e68aa3154424d46578696011480e463182e64c642a883bb0e8a1cf419e8e311a7e12fc30c8e112d264c4c693803b05e2118c6e687a131c9) (q (ReplayFast.packedGroup 6 0x64ec8784b2987d65e7c3ed8396964b2c8c09f9117029604fc85a8aff8b322bfa591c13f02b2443a590d5af1c6d2c7629d853d28e2119427b84b128da17cc2dd801d08f12bd66668ccf105631ca578c70323c92b6e2fd97fc95a752142ed85cb08d62a4ea36942c9523422c0a3901a94a7029c18f4a51867e0d0c0e1811f034d10ae1f6842a93c327845e9881317a1278640f8819180d277e6058bd5105630221e7c03909f20f3a4d3c36d06ea08624d2c71711dd264e33482810d0d262615597b886c70d8c9c249878f5e4f7a4c2c34d067e0982033d4bd0336006c033497d872e0fba4b8c08d160124e69eb94a3296e24ae00a82ed00d52446125830491eb1ca4ba048e786ea089c12c48e19cfa497c7da807f1d01187630e915090c3042cb0f485d8ef2532a425c17111f513ce04d803703060c9c27980d0908b2114578882515ad211640f883715b520fe24980d290131c2c47747d1a942069a3e1c4f12f2d1ea667187938f5e58223c1c7010d991e0625a9439099d1db62f482bf2ced1d862f482bf12d51d764b892f48eb71dc426e84fe8ea3256c98495b88e8b19a4142947a8e57111443247298ada159c82147138cda1c0cb5446b7a63244cc99846b38cce1b54242938c8d2313dcb834683a79a01b402081a708361b3c36685b50c05195e249883b075a4c3c98946418e364b8c249875b25f518d624c84688c63090c89a461d850e627a126c2cb049a1c2412993cd00da0c1400a801d31150c0603580410602403c12546198c320b8c16f8acc8c332a741728a948c1f2a3c02689ac8c0f0de43ce459386f2217c9fc4551881e51f22a7c4552d7e1024097454baff227ca20bc4172fbd145e08f838e8a0f1db41b9832e81cf039c52844fbac46457a264c4e932151096390988c877f4c64bf1933087770614b25430d8cd6131449542fb9956146c65941cb84a608520bfc1cb02fe05cc26b84991cb1072e0bf8def02020d241a3833d069638b40e580751a31072e6f78e2d196e040402a8d2903960a6421241cb9bde04046948e2d039661ca154c19b1339072e6f781011c5a34a40e59273196e12dc17d83bb0552225497f894b061a1cac0229313092a4f3423c82bd077e0ffe33485e709861b6435b42a9996e12dc939830f062a016403a8147055257c4688430d8202225497f888d0982117465b84b703be19a4ace88751a2a044c087803f2b790bee1888315033604ac0368135057a630402c42a999e604fc67741cb804a00b467c417f8c1237bc0b9874f0e960d241a3833d02fe0b2c0e593cd2626005430186cf10164fec227948d0606097c104945c83973454154810082ff37bc080817f055234520bfc2fb1bde0ffc33c8cb71c5a18240bf847d0cae04040e593c7007a398470c93ab122e393425e830d2a290ffe6f7817f08fa182432b874505f604040b9873d067a0ffc26c81cb0b3a1e849e3803d0992385c7298e411caa395c2f486d50f01132625e830d1cba398489d8e18861b14bc299830d1b150ffe6c68e2c877701d4679430d86220c54c3f417f8c12195c3a2810102e6135c0bf90b11c6a0c346838e111c7612242f486d519350c36304874502e61ba43c98c9b00ea340c2f48d2082ff18243a281730e7a0d2419e825f02fd0bee17d8dee86170a1c4b642fb9a2a040417d80751c590bee0b994a3055301c46d94101855204046a441cb89320d2419e803b08c6097c0e541018e7a1d4401a810129da0244ab0805d05f60c2c2b684fe861705cc26c42fb8e9e1cf4235846709321792080c0350e961cf4188830f020253b4aa793332ac24cac02e8e35244a389c3fb8dcd1aca05843e683191b060e1461341018c6a384401a8da52632016c68395612ae2017413982a31c76373471a8135244a26740ef8029032604046c183852b3a234c46a88a31166505ca478d65263e389a080d2251c6a341c6d2874b0e7a0cf41a5830f14a6560471387f71aca04043e680ef063228c2154c2a905f649cc01a805d026a4c6413995612666553c65b96930c1e385c2648dfc85f70aa465b8d3b2d2601149e693130076354c32b98cf057a34c436c849505021e0c69342a9855200d46a442a9855235249e3803d24e64f5c995805d1c9a04d4939954f2e22362c17d85330982117465b84b7011e59346af42fb8982117465b84b71b92602c6b942a9aac23522109c7fb3232321a0e5c60902e61d3c39e8349067a124c3d0860318b105fe3d0861c82e705fc109830b1bee0bec6f9817304e60aa46e28287050a34cc02b803303961934c4b42a9842605fc18582a91bed0c2e0bf82fb042637cc33c871309f5084e0b98275061619e465b821305f6477c3898dcc861705cc13d830b04260bec0bf817304e61d2c39e8347067a0c441878e351cd237546a8871d0512015c030818502f21fbc22c83ec8617084c0bf95b702e5084e0b982130cf24c9465b830b0e2609e469f430b85f605fc0b997d91a99084e0b982130526152a109c30b02e609cc189830f04261934186821a842705cc1398313061e084c186c03304f63542185c17f02e609cc1a4833d06190bee185817f05f605cc13990ad2b6d0c2e17d817f02e60c2c1438df686170bec02a81730526559217dc60905f60c2c1dd817f02e609cc1a4833d04f60c346e243bb82fe05cc1398349067a3754186c2610775) (ReplayFast.packedGroup 6 0x117470c8dd5232a4f3400a8e2300524c6499882730546162c98f957911ea42d40ef83852736023481b45a985961c2432993d10d9e0c1433a8d611ead162e99881351c324c6415182731c46268c07a8dd5232a19a4acf8e250b164644165867909061c242d486ed1c1e37fc8cb45a98cf237f4b338db51bfd162e33c84c71b6246246ff870922f616a48c787f528861bb42c58cc69c4b386498c82a300ad388e70c95612261388624d97409c3f42d40c58b4db00a5bec45f85bd023503d603a8f950102387c8a280f51c191df633692fd0dfa2d3408885f10d4653c43be8b9c9c3f38646ea8e1da9da467a70cc0812289385e3358533070a236418648f5a4e6131c6cf81ed11e9383e3c498689bff0b2c4b392731c1a0a8c9e680410e12131c6ff4e0dacda4f32704c2a32c0937de336871519e257742f88b4c9baf09f48a74843881e210c8da43db9bae0f6a6f9c29f05960c026f2c53b09e258b26eec5e10d55268e4d191651be637946ee912900ea3e349e680152b3e55c48b34dd9a9b22bc41658cf125fa1ebc9a4956906a60d041a685411b11268e4d18dd8872305741c84b4d8cda2d34a8049a39be637946ee9129005236849398df722ce38144ce93cd04e60a8c00a803d0082077c334914d266204d428b915f091a382498f9579205e040c85a80f3011a0e144d1939a9c13457c8a682cb22ce1c246d09273098e45842bf8dfd0dda45ac4b38dff9ac20c1496788030b424fc26fec7cd096e1a249f2981c9bef37cc6f28da124e60a9c7024df39bca37548b44ded8e7615126eecddd1bcb020489e4dddaac2376603a8f8c9baf0a842f096fb04a64b5a6eac4c71ba7016c8b14dd182ca15e26e7c217042a07943bc87529b97026401c80209b93057cb754dc58ef20dbc1974dc1845618fc9a44dbb8ef24dca6d5c77528b507e625d81f8816315b42b583f2815b02c400180ac86bf61143f697bc848f0d7c31182469b370dbc10597569b2313c42ba4d8f9bde53744704d8da8fa48e44054d8b8056052c02c4d89834e2eb21c4cd8902720e226c4d39d216935f625f96ec87ff011498982bd07fe11ea6bcd76b242235d61228243235935ce223886c9adf023491d48499002219222ac40f06f2212422a4d6d844e1b2a6b4cd69256a483437092ba9ad335a490586d5241d35a636d86eb256d358e1a194049abf460407790909abb408c02b81492135356e9f5922484b70dd45de820904b5355e1a884589aa75abc43346b185b61ac26a8c07d22c935361f493769a8b0d141a884509a871ecc20483cb28bd34eebc6827d1f5934de8a1807f1dfd34ce33e92189a631e143c388649a5b0d0c1a982609a536484035442986ca0fd41d0842899f30a6c67c4aa78ce22a9a599c2772a05294e0be8b328ecb1d94529474589761d12691c2a52d550c3622e830c9a431e147284c1f891264e2310c3770c410ede1db8c1e99d7208c6754d19828647aa666c02b1999344620797ae9a1721342a84d0389c258d2680c40f3021022e140808a8f970e9c3e54549850252fa0d6c27d0a9104de09b81ac99fb03fcc104cf98056617267bc02b307d33ce25b978e99df010ca0e4ceb8da66452667c14f2a6913ae25d84ea999b0a6cc2f4cb38f0a5fa2655c4bb28cd32560149416991f12c4bd64437af9210da639c4d10b51319632a970898c30f4420a479d867a1cf43ce4c5d897a5eac2ac4c5180fa3e72619c0712339309e3bc83308fd701f490b45c7801a07ca16cc7eb0af109b61c281df0b8e0b7c16c81f304da22fa60ec073242d083e14097cc8407080c107802098373de47b181431fb923ce479839b07662b1a60cc9df247e0ed455598b72b45303e29f92fc981714cc0a191e88f0719b43c14c098e2e4fda474c07d1f2d0cde474833702a205540a68f66980301cc8fb4bfb974a4d243644bf9ad764cfc067490b87d2242a5f0c4bb2e8223c427485bd2792156a5d1c4c527152d1e1bd8b4696472c8c96a8fb8921715c4a6448e9af220cdc7ac815b1f25238e9a785210a522f9a43ec27b1f110ec61439174866f0cdc8338ba31f850cdebc88f8a863f18f4b3a40fb814a0ec418f88e911c621f4485833701f52f66206840b00d9239e17788e6885320bc1708428840f182c1034bd5ae822f4ea9894ae97971a84a414bc98ae22dea5cdc4c317352f161e8851697831ebc3f84bbd86ea0bd422846b187ee10a22e9c369085e4dd42e942078d62081caf386fa976f19a4ad24a9198ba052c5484badaa8601ba5d2c6c904661b325d1c14f02aa3d7a5d0cbb300412e7633686fd0d912e5601f80f300a52a9e38887d30d45253685b894c927b4b34885893d1f5527861d38aa693bf27844ef4b598cda57745a8d46d25f92d3608892fc968f089c20b4b458f5e1fba4cad265266e52144ca4b43855663e2279d26509e651aa59ec53d0f5e15e24c4c7d90fd253a42f084f52156262259cd7f7177520ae6628cc7105631b20a5c14b027e3b0259ac86721ce075a599c59b2d892cc6497939726a92cae3b5969096534c34b84846a846b18149ae8234829704fc0a59106913317a444c96ee964b5c84bb0414b829601d409f90fa829701cc0798b23029604fc85a8157014604d45928b2b267a1664b59805708864f3c0eb9853020e06841b88b29053a446c48190c6965f1fb43f287269657)))) (q (q (ReplayFast.packedGroup 6 0x3a1a37cc6f926561be437e866d26c25554a438df72bba03f4a6e8f5d064610fc0ba80cd2bfa38dc25984f50fb2151237cc6f92e221be437e866d26c25554a43819b181e577403494dd00362c047ae8163087e0e3409681d70a824e1c6d7859e9ebb0ac4a694dff9eba020403d8e78960304ac09981630a86150415893870d563804acb46f98dfa19b433c95dd0df24bf45808cb70efa3702580c6fd0df24bf4bf0866d16023702591cee9005e37fa580d22508ba11b483293db1b9a360c6b2803f22651be637e866d2bba521caaa845d26c24f24a6e8b010df23d74591940d1d023dcc7dc8d191f6d503603a84b91d6a3b8c77f808d04fe14cca01d4032b79501e02b80751dca604c75a4f5d9d3a01d47ae46f98dfa19b4040807b1cfe39e473d8e8b02863864741843f29a638dc1f487e30c323a541be86f915d22b346c68aed903e2bb270cc2751c312c0637e866d2bba4d849e4845d1602469c77d8fb5219e41548fb803f0296023425e95bc96031bf433695dd26c24f2422e93ff280a3a1c7bc8fa51fba00fc014808d03be21bc44f8b011fb5501603993e304f23ba475d8f252916077c04684bd0a6622344379403aa9a25b29ffcea300e63d8a8a1c08301e944ce01781df070a09f4858808d2265434e869914322a14fce0a5991c9bff0c6477d8dff1d754fb61c28f78a7d700e49c953e3805a00ac82348dd8e060b2cac592fd0cda237483686a31b1a159420d846b002a01ba9efc703059633c4a4395552b164d24836964ea7bb05247bc47e786621de43f38578a1770c54187834b067a42ea9edcd091a0e389a9ecc16f00c14f4e0a5814520314f462a886cca79354246fb40e781ce14229e3cd671aca1d4a9ced39d28612b2e1558acb003e5ee29d9c19b1b914e8e71b94e9273b1ebc4984dc18baa587c26e85d51c6e58acb0f475b896638dc3ad94e891bb1c0c165958b0cda577497e8cf121564db46e0934928fa0d4c1a0948d1b11100620088dca70b19b4a6686a50d521bfc9c25393926211aa272c5450b7213940105367a6ce5324a745391a6e608fc73f538d9002168a9bac09b013215128d7c62f0965171e45088c10b8d37b63d78ded0fe542aeab684b29e53090c8d744cbaa4e132a05cc0b924492a7e9ba938d1e5102e68219809227d02d60f2803719de60e410c80b5017202f48554a9d953a2a6430f8a9ea71b4dd477d823f1dd14e2eb0f86a30ee24e163d787f2a6f716e4010937789ca02829bad76b23f6090c8d35373aed642726ecccf12e8a1e246ec4fa18cda09cc9b9870125f247945fd936d04ea09dcba88fa0a6e709d47d2536d869a4d249bf4ad380762b4a9b3c66d05564b829aec47d2e0632b29acce9f02ba3a9a49ad48505a605fc2f091b324e60a841298715126a53129a7c09905a605fc01d829d064e13b4c1c85d12ab13c2e76081471e154d060a38ec0a673075c0ed8b4706052b2e19381752bb50316062821889db13b44989762931353a427e84f52a4217844c44845908a2b2a996c0e114b516de29f803b053a05c4c4487f9025e174400f809f071a16da973c4f928da564425944f389f22cf427952d785565dea96ac66d0dfe1b22836c6ff20d94aee3e48056a56f14ccc0a52b582c60e34097527389e253a291ec0172c21489e33797fca41f086c6969394995704f42998caaa41b1f842cd979d10c656c4353520b964a15e26eac59b1ba947ae15295ca9def1c2477b4dd58baa1c54169817f089e62946ea98552b5d4776328886c9def0b2c7078ef68fa71f4c43251ab8ef213fa8c7c46708d213dc2e48a9295a7268c569849aa2d7150409851698afe37f28a7c2810b82453a735c41f04ee39aa8a8d20d264a46aa8a1c08d070a077c858913390ee12b4b32510b8b0e03d22e3c02f02b60a2418c85c705120c64a5650b78eee587a858c141011a077c1c2887311624eca856c3852c9142aec0f95889ecb1f3491f4e178292385a734c4c909d539260778f649bef19b437e8df725fa577472481111cd11c4638885a6a1171644800506d8cda53c2833d23d2799419633686fd2bba1df2821c8af242e108c02b49059106228405641ad805e06b2438c1df050219a4468887112094076334828520371f3401a974108d213a42de940d09d53f0e1658e0e9ecf1f349ee4f5f813241b4aa440b3ac3e02cc9d14f1180b64aea73bc0ef211539d61538e0c84df09bc47e4e6d863213bc7364e71863202b2736c0f1015922be20f88ae9cd704ec9f64e698fda1a8a598c4b930b61f1c598433985320ce26e7c29d31311f5e15094e90bc213c4ad786a90fae373a730c1412169262615589890d5139763d785449cb355a4a784e57828e42d272ac6692fba500c19c4e5388363632728c33b27e61d12726d667231d392e13b82bf0cd653da724c6fd25fa04441588e00867312dc19c451d8a3a133a19cc6e906713906c73914e8ca719a413e8652895705bc04f90648023004425598f303ed38fe15f80052afd38d623f833a9c4b0e147124e27a5fa1df429d853d2ad2343a712c08d27fd0e563de8394817f1f3405f4e23abc65f6a07ac0f51db10cee25a833a9c3300bc18c826c9bff0504136426fa61209ba6eac71129e103d607a99229347521423484670ba22a4a47ac5db0499194ebe5914e8b17250c45180ac81eb03d404089a3007e) (q (ReplayFast.packedGroup 6 0x1e40418679196e1304a43824d0cda1c0c67893cd1cea57742f393490c06005401e8e8f0e9a1ce42408473122e23047478e7f09665bec234846b0d46628c73c81ed0aca0cc40c8814d0632390455e41e19f7a0204747401380260934c97413f82823862009d0d3290e5554126846d0cda12cc2e397e1002605d412e96fb26c217349a480eb29ba03f421f83230702033449897090f6e4b52075c6f718022d0467f40138b8e5f8433684b30a5e434ca439555049a117423686ad26c204fc54f86f729ba2c8c1ad801327fe03ac7bc8e871f4a4164046803f004e077c4378881172a3f6a075c13f0cda12cc2e397e10d5a0934869852f08da5554a4393610dee2c8ca6e835b00264ffc21f8a9f04ba0e640d4845d0cf2052ca02853b0a7a1fb40be86f32ad22a8454a964f15321d7c3e78aa280272a7c22e8efb1f6a469c6f18de723f64154867803f004e052c13f848903be023443b886f10f6004cade92ff1102247c459849d0946014cb20938f2966078407584008def35046f480731a1104fe86985c72fc209346ff86f7027e36be040807b1d1904febf0866d096614bc22e813f090600fc03a9373004e3dcc7cf808d03be21bc4408b951f6d04fe75a8e811dc604fc04684b904fe500a37bd0d30b8e5f849b0824d08da19b4607819b02c601b403482bd003604ac1c18b230dee3006040807b19d91bde37b8b4180ea34d2591c19b00d2005437cd0ab28b91bde7408eff1dc609fca4581df2d41171e8699555049a171c99582b10dee4d0c37c922504ba2a7c5858277161a514c03993ec961748941588fb5234e433c13f8b0a8df3015caaa85c70dee4d0c869932b056219b4259824d04ba1be4040807526e63e7c7b9827d16151be612e8679196e0ac429793790df201ec73f8e8f1cf60a2411f8b0b870a2c3237ccee31d6a3a0477f901503be0e1413e84b92cfe592444646f782be652c9d945c7a1a65554126845d08da0974585971126624c649a1813504e61bdc9128a9f164600fc69b8c010912171c5a090c28b8f434c236824d16165c4498c82730dee48945918029266204d422e803f1a6e300424493330df22a7caaa9343006a09746d785c711062e5471b42e788420b9a71bc45d2e2239aa6d7d71116824062591cb231d451bde58593332e22434c33c86f7010236bc8209151217a34648d44dafa1a61bdc0408057007e2c2cb88824d08ba36bc1218e3720b936be37b90d30102015c2418b0b263209cc99881352aaa5c449a193330cda12cc2978ea7063200a401f86792e2211740ef91331b5e07cc462930523d24342753d0d300ae5c44126825d08da404c5a0c38509362d0237bcb0b2aaa5c449a190d3049a015c33c8cb7263209cc9988135266600d4b88825d0cda12cc22e90b10dee3a6c7768eb3011a3d7477546f794ae38642608ebf1d86120411f86f70b8e24bc19d8ebc94af3aac7538e9714ae1bdcc028385169623f437f966b1d5d42c6b8894871d3a3b8c67f8eb5226646dc01e8fa186864dea585d0d3049a11749b090b1244a2c2c6078fa1007e34dc03993ff1ef244cc7d24fa19d0e3bec7748ea305162c8a585c24d153e48949c38b0b234e01cc7d24b0ba44a093454f93870efa00fc158936104ba19b4259845d08da00a487b80731f424ffc6a0831922662c2c9a58f78a1ef48947da905504fe43da9c3ce871df63ba47518f2505164f8c87bc31903be5ad4a4550b18cda12cc297955508ba37fc02b90f7181e51949bc803f010201d40138f9f21623dca9bcc057056209749bc807b1d1e4e4473d83851cfe09f4586537980ae0ac467f8eb51d022c940a28569280d43de6ff82b104ba19b4259852f08ba43dc01f808100ea009c69a8f9f213a0c64858827d1ee62c2c9a5d56d06621dccbb050f7a1ee39fc03d8ee2a1ef37fc158825d21ee4de40c7934b00f60a245479375a7223a3a9a5d40d1d0143de33684b30336150c2a08069002a4e14ab48ced00f633fa869d487049a11b43368cf1133a4f7c301819b235d416674384891fc139060ef827d063200bc7204f5db21a302a735d13321ed1f9e0b2853f0fce2af271bd1df2266435a6d7d05921a600bc8a84d37a34e415489990ce9803477c8418e1921f91be68e391f720fe386487c45d7896a1f24a1385d68de741b4b908a528baf161437984ce849b1be499285d7180209345804c018df2172c99286fd0cda5dfcaee936127921d6a3becc011fb91d6e9d1875a8df31be42a8c2cb00da1bf4ac5841b05a605fc70793cd00824b3c1828d610cda154425946f98df22c043be8aa7806a5c623bec6f916021bf4236866d0cf22a9c65b80f5010601fc67f80571dc64bf43be852f1a6e12d42c381551b5e3ad4ac08dc09b5f09f4c02893f1b5e1562553c66d0df22c0455395810dfa5c2c6e092fc954f489437c8b010dfa11743368e371bde469c77d90cf1bd21df497e803f2266415401885d5271611ac27a8aa70a8938de37e86f91602489422e866d04ee521c97e95dd0a5e38dc01f807d1b4a44ac85a877d047a00a40ef83852266356c8b7826d2c9240c418b88bf11fa00c4aca966b0b7a45e43518aa70f7e4d2c1e282e50a8a4dd45a584dd04b20dec0674e378df24bf429786fd244a09dc3368ed31dd23aec09d81df070a592447e8e6b1b5f1efc71b4b01a4be39f4470807d0106) (ReplayFast.packedGroup 6 0x237445e8c5691bb23741d983a71899237661083a118551c4e02483b70ebe1c4a440d48729b91d7e1a4875e90ef525c622839b18bd1fee63e860d18f11d7e19e82612fe10eee1dd92248e2719b4aee8e070ebd1c0e696871304c10e5691f83950e051d5e1ca923e8e2708346b643958e260e547fc471382ba051488a470391e62afc55c8ac10eae2ada2fdc3b71601128e2518fdd02b63d8a251c15d02ae41fa1ddd87727ba3f721dbd52f00910ebe1d48ab513c22aa21d1c8211992331440f8c6c872b05247c24213953a084c316983684272ba43118ae082230444afa83b7185e0e8c62741e18ff6084c6738ceb104e3212088c41d075e57d205cd7671c99012647084a3244a004c02491bd1e26078473a91ed017243ac03e813f22ba4cac83840b98946004c02481e11cea47b478997112f8d012633692fd009214ec05c86fd0bea2e749bf8703022102e60f080490776078401a84a3244a01242fd8a9f04ba4bf429d853d0cda5cecbca93332d265eecab4839520da587c05c84570e5213dc198934c8bf70b4c0bf85fa8e070d2caff404984ce2384024416790c25204b0f404982ce1c4c2518a9f04ba01140f0915b006a237402292fd094601242d087b70f5e2204381416783c24bf42a0854309461c4c54f825d008a5e54b88915b02ce641c37f8c730e0702e422b977716ad128e43b8703002634142518679196e389c0f0487783c239d404081e109461c0c33c8cb700263784713470383c2128c33c8cb725fa14ec29e9795006a55a4998872908d517ee97e866d0e060a9c57895dd14d253842fd94928fd31fa435444a38026128c43b81e11dce39d404091a494af1ef4a2f48ddae222372470caa703c1128e0f08aa7002621dc33c8cb703c239d425192fd006a4cc409a8a9501ea4cacaaa9711268618bc470825d15323be47838a571c323ae254cc08123e2015c86691f520a66014121808d0632227c45f94ac952b01fcbdf48e1a5fa19b437e8dc10baa57743af487783c24bf433c8cb7008a4c4c4c78d0308f61afc01a816710ee2376bca804525fa4cac8db94871f41220633686ff134250aa3bec77d16ad21de0229487131e1ddc2dc94b88d1b5dac8a341678cda577497e8541006a42ac23586a30ee213fc0b395dd2a0a17ec34685ba8b0f161c76c4713a9da07822a8c41b236914ae07e80cc83c307842958fa51dd2154403991a68aa3078429580132d0246f2295c52b03c2004c7e68f1310ee15440f080130a563c4c7e6871310ef01cc8f6471383c2004c2958fcd0e26490c0098e1111b91c4e0098e110e2648941528dd88e2709fc0ef84bd1e26491c121802902ba016444a88c72b2a07cc2de83192df641c2295c2670a5607847ef46f99a062e2423d452b8df221dc3898c0f008a5e5492f93610a5521de0f09225052a1be4b408a9f2d02097497e81e1244a303c4c794bb05622c2c586807328a51be60f086f91fbd1f46a5c87768efb2e4440c8b928ebf4e7435146f9805a5a040f080452f2a4bf4297827f0df2341c7928efb097a1d7c75d814700b2223496f877d2876521c4c794a129ba064c4b695d31d46022401c81752e591df625e802d03c23aec0a38059111a6014912475f83c25a0413f86f91df658c4a1d46f9ad0207843be92fd0a5e5e54022802d2d02078425e86f900e623849b09313290e263ca5094dd219e0af40c9814712da3b5402c9055244a223401c817501fa0c8c3af46f9ad0201ccb1888e083c3078433c8cb71bee004c37c87d11d0a2a543e881e10cf232dc46e47d183c219e465b8df70fa21be40f09681181e33b433c8cb7008a14ac58047d184ce078433c8cb72d025e540228c0f00f62384295d313290e263ca50852b29b91be60f08679196e37dc37c801300ea078433c8cb711ba21da37cc1e10cf232dc6fb81e1181e19e465b80452f2a4bf4b40853d0a7602044709313290e263ca50819f0df24ed2088c66d0dfa5774259964f022241b2272c7af0d4507860f087d109ca5a0403d8f0089cb01d40f0c1e11d161f44b4080811f71078674687d1008a19b4a4393cd09ca26440f044e5810201fc73e9795008a52846c78609131e066c259862f01023dcc02294a126265e5433c8cb71f6e340c68c847708f637fcac7803901fa13943d786a70d460ac422f817530511f4644087d0952b01ec77c488180ea004c78c487781023eca3e8c0131fa51f3e03f80f48eef1f44034452ba5fa14f468183970a551d7e96f989d01911be61cb85050a574bf429d866d0a5611eca8c94e12b1e1a8c8f28777056210fcc3746f7845e11ea379d8c30ca221922e3c34108a1128e24e91a504ee46c224ec27d00ad10062008fa3050646c2200c27f1f810126272854509c20122126c08d1eb9004e3368013049a4c9458082d30e060a84165817f2bba0c02126c49d00262c0497e8401049a11742369331263204d415792250946303c98f8d0f27b614f429d85dd0b9a1a7401f8b59278e34dc6e68e191b05128e200866d08da0934009849d1602128ca1f9319055e4894139933108da44ac8b9916f1da6387c6d28da9006a11b437c44a3a6320abc91282732662469c8fd91f71df6128c0c58b4d219d128e6f48def006a1be224ec24d290e11b467893cd002a4d24a2e44018802004c23680f5010611ce03f8f008803004c23680f500fe))) (q (ReplayFast.packedGroup 6 0x5aec99f8218841b08345a8cb8f23f24ccca20425b890a1d82106c20d23f24a0493f86eb04b62a848e49347047e170412e8b96954300ec3d7828d8fee2deca3c425b8f7e47e493f86eb1712472414685c10d0a257c461927f239217048fc828d02363c9a106d27523f24a0493f86eb250a2d4402b87cd0522301410691c9057608fc2e08ba919ae366c622831921024cac12d85a123b908368fc928124fe1bac9428b5100ae49d45ac820d0afa2e543a28961260a2a84b8890fa972b47e4940805705221f3415b8c04841b47e4940927f0dd6015c14887cd180a38b49428b8f1e4e09145d48209130a34b466b961f11e25b8c4368ce3089a18341068cde971f518c8fc4b59a50249d402b87cd23f21bac8b885a124de160c6634b51a50249d425d91f924fe1bac5a88b89239208fc2e08b590b412e265c491f896a347e45a88b8997125974a314b89a3f245c4b46947496a34a0493a84bb23f249fc37591c9047e17045a88b59a68a3f7c01692ee96a347e48b8947523f249fc8e4823f25020a343759171250249fc8e485c124ea49bc2c18cbd17de2e34328839507ba4cc25a6c2d302fe0a84a4285e124e6547a5a3d63b2ee52d063f48b23b1fa38ca58ed90f18b12c2e89b91db02a63eb257ac2b10d552bc6602881318052bbe2ee86a295db1784bab4ae184c611ea56cc015038601a2567c78d29b90bd617a978d1f9501e6567807900ea3b7a567cf9b00fe3a4a566cec11d5204fc7774ac999520a94bc048e396ba4d5c5d540d991c60362410cded09651d6e2b594e8874720841d1875b106e2094672475b87462084640881d18f904be0b1812e8e075ddc2cf83a28dfb2ba45768acc8bf71d7c57445cb854237721dbcca1194a204c651438f94ae12ca031d70929d101261db8703029641ca009c38f0dfa01242e5866d00c619e400985fb2bba41943ad4ac1af2a60ea55fc4b127a12af602a8f0a95735ba49ac4aab8dc25eca554c4bb1ecd0e4625d8390954f12ec711489989765f6a255c53b0955091e3b182468edb131444c438980aa0e2217ac3991a75096e17a825a81f706cc07d476184f61d8213ac2750ed9233626288cc954312ec95b49899ae2262254cc78b1b5524861408e5490c714fc6e8479d890e1e723c6c3490f190b2638682c88b9f173c91346c18e161b04729806c8e630fcc60c427790c6507a136c27704d90d86309873081f70d8407d49138cf24b323b0c6db0ec11db6370876c91e71b645cd48cd88ba248209bc27d026d22061c795128fd3125458e47d9896e616a3cec0271729174e41a85d28f1b0d4c877475f8f1a3ac2381c3b7028e052c80b46ff841a1b3a37cc2270d9d18a61a2835504c117ee65b8e108bbf48f405e91aa8b2303d48ae44a3828a055c80b43b79fa23d840a18f76871f018c24d8aa081a711f4069426786420fb2031c26700920e3c25182ad00c6535c836866d25ae303c33c83b7067a0d240b98cb71a7e1d7c3ce82610d46489471893d325fa15a410943b78092018cbca948500920edc03144a38092018c33697951c0e1a94354817329c10ede7038b5081b3281cbc28be4817302e425198bf22e102e605c928480c70edc2c8804901b20aac703866d00c64bf4bca85410a864d84a8285df0fd1164602480d9055619b41c786a90fb22ae497e44a38b22599c8c344159ef61052096c19b025910567c2814b204d0366024932501b110361d28056872b1684436438f8bc2012206cc0490bc20362170ca8f15620b8455540eb88a6074a06cc6ff076e012407580d90d3e1ebc97e936b2ab22c04554806881b303ac1db80d9130a1bfc9908d2d009217ec9b0866d0e060dbc5808057008a01a4489819b031e23cc1d241c589464892075c3b70dfe036498d8985264217ec33c81c501d62c0402280692626521c44099370352066c360818f11d64d0c3148394838b0edc06c89850dfe4c842fd93610cda1c0c1b78b0100ae0114034819b031e23ac20a871281b30edc37f8049119a2c042068aa7038a10341db8b0129fa103402483b716024d8406c8215289e0dc447091b681b310342fd86f911d6263c02480d9071e015c0228a990e251be655f898e881b2af44c78049076e1bfc466840d08a60db4a9c86f925f92afe1db819b16012a9e34f90c90429233655388cc957b0edc2fd8b01157a58c40c74abd876e1bfc580859f03b507160e2898e9573151426e94e88dff2adc37f8aa6956f19b4af44aa9833637b2479c8f303f92a9e3d7866d0966012470395dd26ce1f74b89930329d12a860698048953b26d45648ace882b1054b6493428c5318a4c5e4a99840623ce9bb92fc91031bfc2cf482b90562204665883518e12206417882d104e31ba389c8f3156e2b041d08ab88bf71c4c4408049064a17ec0b99795236d2a5e4b18a97171d29a65f98bb9074e2f1a2fec5fd0c5318a456c8aee91030edc4408049130a54e4a504881931e17ec5348713110229a40248037008a4e140fe80df29d122060df80492f2a1bfca9c9613037e07040b9806b11021afc1c08c651a4d29a653497d514d20edc2fd87130dfe167ca304a698bf606840249769006e5e542fd871302e629a410c8173008a4c4c35f8b4708f62a56b1b80cc94d3007ca0d49e195ea5ca4665881918dd23863c5977491bb0264a8281308fa71f4ca798864917b) (q (ReplayFast.packedGroup 6 0x130c02b8e511fd504b65dc817f0d5601d4263805b0db2199c261845d0906110c25a8547098e3fac9e08d4b19ce5694496852f0a6624547bf971f0336058cafe9335256a179c0eb812d0332041c1bd837f0b3e027c38f94710cb92ee63e7889d82fe01d43558fd326320a8cb8884c300ae36ac87846ab8a8e131c355889d00b62ee4ab094ed2656126c5ea4bb9913a1aac03a8acf890612d42a38ffb2782366a44ec4c3096a21cc98c82a31c3a1f3a439c0751fa51aae03a84c71c3e016c35594ed17724a6a355c6ab098e016c7fe977f098612d44398fa900ae37447bf4873807e117426184b503363fac7d480570052077c13e866b1c22234c97f88a310e62274044852f293604b47b4813509de03cc73846ab898e016c356854708864d147fe87150baa0a94c8f86ab201e5e049a992f3159e1c0c6ac4e239f0634647b64e1f80ea1f3c70f84c3096a38747e94e1f8f9e4d147eb8d3d0e2a0a94bc191ea9c3b5584a7697112386015c6e890f29c2319acad994b297ab2f544784df7891a3942318d5212155023e04786311bee384403a807f1c333e6cab0822f226e1254acf919a9c2301d403f8e06845f349c02280352ac25d0402e822f19fa263a703ce1d1f3537de04787ce8c630b2c04793130f9d16163189198811f151c2c280751bee023c7ff8ddda6260b14b18898f008a00d4ab0932b266216e401084e301be11dc23d842d2c3d023e7ff93452ac24cacb888ddd08ba130401f808f2235377687a907b1a324952047cddd1b56023c8374df780ea3ffca7692c495931c545644ded87b646ca6f3c19b0186110c0b195fd03ae5734c61859e8b0b05fcb40899d033601d46f385852ac23f4c6a58f7f098256346d58de9853a015a2c2c4c702fe01d46f38ef7133a004c2a38ded1bee4c649a2933104e604d40e181c11bc637a402b87cd091e1614acf91e29bef567c7d44ded82fe01d46f38ef7133a066c9e6803d2d02477c7fd932b24c2445ca95909e9bd3521c386948d2d7221b26f3c4c70026379cab08ffc9bcf131c0098ffd133a066c9e6803d2d02131c00993452656015c93191e12142446422e91329bc71ebc5e493472c3d3706c3197b8955337045544ddd9b5646ea6ecd4e90bc263da2aac5552aa654da2c5c14f0b1613aa6e8c5330cd6640c13e92ff2bc622726e0c385322536ae1428aa69b375bbcac997709b1f0e2c07e448f891e1ba46484d738db2595a6b8d6312d964c4a6b6c7bd0965324e14c95d5192534ee11f85c1005e52ccb8798da9a6f560c44696a699fb037c0104cf18f9a15fc648497d8a4e14f44be4ceb8632055c054478189161e02397c43b10cd07d61488319047e17040fa472d8e5e004c3964c91896e37f49f284ad284e133a1dbcc910ad60eda673c4c12571153611f854c8bf717ec0f0814b03a25cda672c1590f8a522c67b8893095a61b266bcaa721a13326299913a8f0315fc277853302861e0221ac43f086a0d6265ec16303ad329625a8e1721a92f8604695ac8bff59d42ff953108d50a2e016828b00b12d461f783f105560cba476d32b02c2417c86c8d1924091136102961e84ef2d444764255a6564cc49a283c12aaa521c2ed961f1856042c5bd91b7068611343cc825528ae09dcc1181c300d9133623e84cd17c1328e07b8c72994300e467e4c93911a5a92640d527271d31ce8a08efd01de415a0eac59b119e05940cd94bd03aa075c226935098db00acc2c4c5f8daa595a5c6c6eb171912aeb9d86730a7e5a6ca429425152612aa626cead1e6a03c476e4c4581e640ea476c8ed078130be022971730566034a4843e187c204aa615c7351ee130869999142983323c4b0f84e908fa1e025ced76b26e92cae2cd817d088e2e7459591a2980b235c55348edacba00ecb88932b008a4cc498c9313131e5284b2c81c1033e3014102802126c6028423d874911da4fc2607cb3716960e6c5ae4c0590c2059c9f886c5101d300e4a393af0e89132e26589709803471c18c907e973b166c3f28d72833b1cecbe2412f833a0e2c0974b8f897e12ec7ee4b8d8b82324a5b6c4b3321e11ea5a8d32b173922662b6933088e70034055420d841a22645a88b8f08e64ccc9099209242211cc780848f0dd248042bf8b6d2cba015c5c6892f06764cc498c813504e64f925c6d3970e892db69088f01091e09746bc8b6d171a126cb2c933097e701fc8a24be580ea3eea44cc20d01023d14106808111321bc46d7933326564d14b888f391d52015c760808d2cc249ac3a24bc7a3a645a48eb4bb9ae224cac9999119214234649574b8980563aa256dc4f11526508c56d45af9a4e16bca5747d1840a1f425a8c20d16a22e245c7971121aa4cac999905b24123c0468c9200971f3eec03a8f0097132e245a8820d00f602049998e8c971308345c480811e892e265c48b51171e08320fad817119207d25c7c6f1268a4cacb889331026a2e744c58b8f01023ce47988ea92f1211fc2bf84ef0f012e7601a84952d2623c4ba084770b922a660858a98971f496478c907521e234649274b899b5e08325a8c20d113211ce23991449133083429ac08301023b6223cc495008a11e42f98407006a14d2106cb51041a47e45c78b89268a2e748e49275080e491422e805725025c4410e889921f52e760f583c0973702bc5cad5530ab52e26a2091f896b3) (ReplayFast.packedGroup 6 0x1404790424da6320a8c02b932b2e223a8475c824d1e2904b60bf8f19025a16fc165806d098e004c25a8ef703360e447468ec11a2e3d147a181470cd20ce4777829d2b190e46165806d0336131c00984c1072212049df8547059601b40cd8abd1dee5e24260845d096a0f6c2c3860087b70b2c036819b2f12555477b93cd0082131c0098d1f07b6092ca464481898e004c26083911dca17aa1edc4c100ae3d2c1ed8f5287233a0c73d8dab1d2104b678c84c7025a016c03c412d9e3204b41c88e8d1e8e120422e84b51d823d1436c95d50f72256c4468eef050e4d546c587bf2f423aa23dcc02d028e324a3d3c02d05325a92240c4b5098e5e2476081471bda3bbc016830d04fe55721c8ce8d1e8e066c22180c32bfa05fc1c881591a2e3aa404c971b01f90e461c884c10902345c7a2934f050e1b647988ea908fe1e9a240c19b096a3d147778287005a299470843918a8e131c3dc412d9e3224b402b812d098212d42408ac907220a1c36c8aed1c6a2a9a564cb031ea11206240812c8baf00b476a44818a8e2af45648f47098212d42eb84809593131c6f645d7898212d4b3f888d28163b02240c89d1d650f6e24085d6825b130422e84b5098e3a4c7418e7b029214cc0968dab29aa54547488009122e0f6cb788e8e925b3a345648ad1125a3c32568c19b293652549d94ac980ae3d142638ded1e8e05740cd84b50f023bba496cf47171235ca44ec1470a6635b23dcc1630336110c0eb859f323e1f8c38c85cb1bcd1e06141967f25da3842300cec31b563c3a2c3c6e909022eda2acc4812ee10b160478547008a0b1498c80352ac208bca7693cd04e60a8c02e847d092a377402b81350b0e138c2ac87cd192264a43748f4c8ab312d47a884c315a1138e1178495006a01744c78045279a558444e42c5ad020b12246c4c31cf63a2473c8e8f0dbe1e021c8cec50a663742096ce7b025a3a0a162c17f011e0b142df430bb0a20114bca8bb9054217846ec83252edd0b167a39631131e151c654830b26260d0c3dc82c50677141468187490e9a583a162c4c30a8e0cecb18931319520d0c3dc84e3131e064c2248341008a12d42638ac9188a0a94693847d277e1414681874909b612cc6b894e90cca63ac0108463277a167c5638135072224b449f977105890e4625a93e91d810cee98980452f1658c42468ca886173d1c022978b2c624d0c4c7819308925e2425a854709860cec475818f0722374436c93bf0ab23a0c75b830b1d3d15663e68c030ab10e462a3931306861ee472a898e8677130c4c7819326260af41a083432c625e2402284b50a8e03fc3008dd10cce4efc71883ff067625a41438abd1bee25041c84df7ab0e3ada300c0392d0a18026e8c5471d22015c7628abd1adb19ac14183852bc660ca300c341068638c43004d5f8b82194a245caa71abe1ba42454d5f9e1e3b0c1268eaa8917122c6788eb70f023a7a162c2c51d55302e756824d1e692c0e6d58ec6954f3cd402b8aa71d792bb64979397125a5fcca058ec495a3015c7628dd11de117ae02b8f45154e3b0219cc02d053261c419c42c59e66302c761412d9ba239fa05fc039286217ac57680d0811f151c04786ad025a01141629319006a55846ee822f29da09cc1519313131e017424a82ed05d2064c09a8517017e227608e889d004102fe26184b515a2199c03f90b527d2256cb7e80bf2d312b4626184b500ae2b4436f807f0b0a2c0c5a54ad1a23e37448ef42c5811e04b40bf8ad105891eee3dd8d6c988b4c4cb188ac91c4d2b460bf812d15a26492575cd5f01ee3112568c6ad0a8e32a4b189313131e0d0c3dc85051a061d243a6960f00ea32a41a185470d5a58c498980450f7214143a48d7109b61d344c78d0326c6064c1a08443098612d42638ac9054a53a425985312ae663ac3328d270042118c9de97770b3e2b1c09a8ad1125a4fa47bf4ad1896a437cbb89006958f0fac1b881da8f730114719448d86820d0c02297951c6d0b1603a807f0986123436c82c51f1637dc7c842c58db219e44c79313058a0114a5097950a8e32a4b18819f08924d0c19d85050e761d243fb87b911d6063c02b87cd0e262bac5688ac7326e0dc4176839d0c1d1ee607e8e3086771b6426183ff08ee252c23e893306763faa246c547098e38747c58f991f2212342bf87b9066e06440818f5901e616844dd47b98cd64c4c15e80452942263cbca84c3096a61447cb9771125e24b4468940b119642d47c381a32eca092c19287b89c3b4c4c16280452942263c3568547195258c40cf8449268639347118e1d1c5a151c0c788eb1cab141468180570e76136c72a4e239c463fba72ac4b329d20cc4728c3a50d321c4a726c0452942263c0cf93132f2a1ab42a38e3781fa38c4719c47708f612547134e3180724d8c28280210e9a13d40f483252c3938b623d8e27aae6643c8d74e1f80fe3e62318c5dd0c61387624a847701ca536c719460188f6180413191ae871f517c3dd838e97ab00e4a1885b315da5ea40674bb986860d04c75489d808a4c4c4c782c5034663aa355c10b0ced04b63e7889d090604b40bf8bd50d552b3e7fd8873ac463ea2096c12d00ea2b3c439412d898e05fc3558bb900b6120c0968bd5ae224d1436c84c300ae39446d59106825b2ee4241817f0d5601d40968bd49ab31f147b24bd58db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc640ef808d070a567446988a31186646c054453b80ea023c4c7931300aa4c64ab094ed266208bc27182a3178a0bb417484950a764ccc98f81030ac22bac03f8e072332161436f89f28ac301fc70c90b50db215842bc91272b3e45522bcc57f2b3e15e4896457fa2fe15e607983851471158681c959f205114ee117849529da55846ee853b00fe462a29dc07f225e567c8c44531a6661f3a28ec24307b5136e01480272095067e0148027209d01d603a819e89832bc440a881b180d10de0a59446880f03cc854419f833e023c0bf8ff52d021f3c9e68015290e3bdc263849b08ce11a427b84f126920f3c6a59422879f555416593d50da21c346c643b789f214fc0b583cf2a79099696f9309022906b69769902833f023c0cf80750d5209943e78fff1fa600fc22e84c7126a06b424d93b71ff63da47d484db1fd506b6adf87c100ae50047b48fa9035a3dfa132c7cf1ffe101c26386a9098217b47fe803b098e126c233883b0b7a14c425b86d91fa6352c1329793086e0754a72857d2e121c941db8d9b200d099636c84b70a6200fc22e86671ff63da47bf8feb2dde17a4013808d0d66245c13292d28983131c24d93b70982400c7eb8fab1eda3fbc26dc0f3120513065678fa32b3e3f52203c6a91ffe131c0bf8407007617b42ed82532e0657ec0cc8fd309823ff20ccc53f02ca52f40cd8199311248f4b2a8dbb03a51306274847d1fd600fc22e825309863da47bf802701e602342608057053a260c10b900103ba5cac3ec44c1811a0a140a08cf30156400444f871f089e5ac4c2144079ffa1b6433384c31fa6120c6a583931f5212dc36c8d4b0906130c203843700ce15f415e84cf125e2344bee44079fd600a401f848308ba12dc7b48f7f011a077c438828129524e6c4378917125e043c44f851c872712dc93283930b9217649d7946d12665fac99b4393a4ca05dc2e485d928da15fa197c19b1c210cb60cd95b2833f023c354840700ea067a12ac273237205f4afc8561158d067e0bf85e72f2a3ff4376819f04775214a969273169a0a842f087032ede2d0c196419f8bce5e5411d830b0206067c03c423b8afa09543f08719100e2d1a0cfc19f00fe3e420cfd795098e08ec29f84b32b5e067c2d384db12f2629cb6c8a73195e148c662419f84765e5429f84b32b5e5cd433887e10e3214ec26086df00fe4c4c4c78f871f163d641c9824301e6067c17489f284775e5426387e9054a1fb459284b30ce256bc2b985a70e324ef422285dd065e0cfc407839704762192197c7a1065e2194a7283ec8a771f8438c88070af22cf4c50853b1cb1201e27b84f12b5e54642e694f086175e54022803909f249943bf85dd0b9a546404d802106162f52376cfff02fe5e54b188ca906861bb4022870317721ee43eb8feb0fd34c4c15e8f7f1f523da402b866b011a00a4079814106325c8c46547d7854a1fb40be920a8f73011427880a10a0a008423084768e0700ec12887d68ddb00e427c926502ee03fcc598b3d2ad1179e03a97951682035470f44078d5205fc20380750bcd1b1e0f0923e8bcf179c33c85f3098e1afe0ca8f948be700ecbca804519525e2c989898f06860d04128833b08f62d4cc879573261e008425980b52245179e26385e7032a3e1cacf8f968bcf32a41a18fff26260af44c7867906760ffc4b488d12fba3ea2203c17f0cf2035424a840700ea01e469385e70cf2131c26181950db23e1c30e97b52ced035624a8d270be65e543f484b308ee32a41a180d48d5301d47fa41cb82fa0a749e7844330a659540e5457f89f24994b1f857889b73fec36f98cc898301fc7cb44b5a9ca201c3f183f086bf13e41af448f8d522384a90444d8e3248321edc08d02820c6491d43ab89f2644212ad08b1f29059e00296a4811f023c780808f02ce0f6c25a8be507561174260848300fe4cc407a813502f2015c226980b266205e402b87cd02c204d498c8273098e004c2a3817f19ae15fc678848f0da61bb486b8255242d113699884c7002623b21d5c3ab0f9d0f6e0b3808f17ca01fc07a83ab266205e402b971126564c641398ca507b50eaeb88932b20a6433468c91ee84ef04f429982851551059e0478166833f28e41d58a0a82cf2fcc0cf8991098e004c02297950a8e05fc5f2803526565c441e091b72626263c98c805d06860704226847b0d861afc36384b304ee08340b3930d0e05113601a93630a0a008426d844c8dd31dbca184653a29203dc90243ab87562a1a300cca318e603cc815419f82fe067c2f5c035008a161e9898501a94204b2126d90f301904b6b4f80452f2a04b20cfc19f098e2c020cfc17f049a00d40cf4481804a317a126d63104990f6e90390611a32436a1c8c9852865093612680751bfe3edc68c8f72858b078490b424d82fe08c601c819f808a5e54989898f2942067c096d71730560d0423d93630461023e0bf808f058a04b498c94ed04e60a8c12684c1072203d488585eb096a131c02d8f47279a01044ce82cb006a017409a93190546015c13994ed2ac205fcac081a5024212cc3328d171e8a3bbc75487cd2036194c23e85c11bfa3d0c36986ed259e35dc7a44391849a130498c82a304e653b4b8885ea849b00d402e813526320a8c02b827329da12d46828f1d0cd2093407a910b203a11f46fe86d30db21ba43768f1f1e36) (ReplayFast.packedGroup 6 0x19c1698495305908be169893d056a5dac12e8b18844f089c07b80f32079089e84980ef230507b6263806705a6004c01d8c2e83ab004cc879573261e08cc39c888105a25f5c158833f08161fb40be8b5083972b3402b413982723b02040c08100cd06e61138bac83331c2452c41579b1e372209bc2a5096a1f8c38c86f3277903869df8f3881ab05d407f8323152902fe29f816b1ebd02c6163953a815f0e1414284a4813b19a413b408f808a263c3bb80e50dee52e203cc27f2261019e0338f0100ce01e4047803527ae2fca047c067011e4822042c035185d01e60338be480eb19649db406780ea023c263817f017e3ce40338079002616a46879561266218f47104079a66603d401a8e09098e558402b931f2af201e402d8f4680f33c7c7738ea1026e3ae2033c08f00ea02fc79c817f00ce16fc26393cd1dee0054021849b08d2119c9a484f709e20f3c68b942280cf01d405f84c700ce03d403c805b0109019e03a8f47011e01d405f809d1e725e1c263817f015e3a3405894691e8a24d425c8f431d523bbc33585e90dbe09fcb4182bd00ce052c7608d8b035a22544478057129624bc0be82a50fda620c35a8559156a205c7a440b1898e3d1449a8dd50f821c5402b95bf09723bbc7548f49035a0c640ab86e30fce3b02057c4c71a0a3a1478e84b9126a3b9c13f80af28d23a841248f07088605f415287ed0fae113425a970913be3c82057d5bf0f823a841248f06813b3d1c2638f390cf21b64333809d28d202bc74680b101aa019c0ea849b195a57bc3928c9b0bd23d0a06ac4c728d21b64777992d0b7a10dc75440b188ba1b6425b8679098e00b405894bd00ce075424d8cad002e022407095ef0e4a11a46468c9b0b7a11bc2a440b18cce0e4c11740af896e131c7428f1b050e3a840578ee7325a16f4a2386870296256cbc9945500cd02be25b892106720af4033814a813b1b640bf8f392f0e3c6474680af0372072c0b29793297a066c03381d529ca005c04f809d08860e34afe81d726a20dfc1b8834504ae51c42db846b1d363bd42b580b105da17ea04ec19b018652f404e81d500ce5e4c33c828729fe035443185db04a606620e5c6670db212dc0f6844302fa3bbc01d85db04a64d7414e93cb2bf6085c15e81cb03ba15f42b584cf07e224bc1c188d104e107b6263817f03723bbcb81825326ba07b476086d9096e3aa47988b3100563d2411d8ed48373199c36c84c70bda33ec0dc40af8db212dc33c81eb053202bc46781652f2652f40cd806703aa539400b809f013a030c06a8443071a57f40eb93510afa0d14a38846908fa133c49788d11c21035620881650572517ca7f873726b60cc422481d301d25c5439840af815e110c06a839382fa0a6401686670db212dc754814b1b164f14446888f0f7e454c497852f1e6215dc2be8ce681ab05f414c845d0cce1b6425b93b709f249940dc91a3217e192c32787871a1a33d4692857d0dfa077c06a4249835a055c75c819b0f0108be25b8ec100ae08bc7a140af9d820a6401686670db212dc02b8d1731de05140dc888d11224f14754915311461efc3e3808d063214bc7a480af0b36266a11dc2bd30f108be0a2833883734edc23e8392835b06b4c7740d588fe0a1c36c84b908ba339c479892f021e2344b9f40bfad0202fc047807501aa08ecab080351c12092419d81b929da55e402b8f511de23ab409b8ec48373092401a8e090ac24ccc08193192662015c1179313131e11f415e82ed05d62f141ff81b91e9a248477941b98cf2130cc94848301e206e479998f51dd5120e5168a49073628e21ffceab12423a6a19dc495045d09561428056849300d470493331dbe3a647658ecf049212dc14b822f092a3b6c2e096ed12be230c6eb423b817e023c03a931f01ab5a04ab08f3f1dda377476b84c31e5e163411794ed08fa125479e98f51e7502feb40817f011e01d479c85bf01aa3a3425c80bf008a5e54b188ca9168208ec5dc834326261ee415e87d704aa00ac25c80571daa3b0212ace9b1d2e175c74f40d58b7e3d1474680bf01aa3d1c25c80452c6232a403580690be60d0c224819306763b041ff847b12d255ccc8793970e8e12cc6b8852f04aa25b4b7e8eab0b823a6a185c29b18d902fe05f8483094e0c2cc8b44a79d220c2ea96830a890702fc93293b702ee3d14bca9506817f16fc33c9265145e0114654806b00d20d0c987833b08f501fe2e680bf28da4d8c2534075811e01d42418579098e004c2f385850a62497484d845d007e01fcab0931901ea4764151971100ae44cc88945e782fe161429885e68c7b1ca43a094ae8b531c2401a82cb1c1e4cc48c787292c3e18f42d445e78bce1aa403f971101e91aa6ab086a926320a8c998813509b609cc37691112b3e4312376d1d72b3e02a491946a9a132567c82545e79dee1f3a2c2d32b0f9d15e6b4084828a7703bc07b9048890701d4047853b098e120c29885788aff3254a7d99028af353b498c82a300ae558492e91d908ba00fc78897112656444c899909a890714c42414561866213dc85b44838f9e4cc409a9319054609ccab0856123b646fc02b86670db2120c5e34561aac24cac26d9711096e4c6415184c7212e158490e923721c207b422e803f0db2023447885bd0a911586b88932b263209cc99881352ac2136c84b910f0153)) (q (ReplayFast.packedGroup 6 0x155a6b3c7e912e217ca0bcc1792b9d1ece3d987ef0ee21dbc6e04d5b89de356a6b2c15b1a7d356e25d98e30f9a654a6a0d3451685022e04580ac991713bc645420f8b8200a4121820e958f10fc563428d80760a3269fc0272b5534f60ad8e6c84e312ec1384d19897663fa44ec4bd113931365758c4c893f4ccc6ee41f58dd607d2003c49f000d34362589492955713145554cf18e7a33c23c6c3410f1934262a0962c8f071e0c00946418c82004a683d2f900253416c3e801299eb4ba400947018e02004a549c4f7152502d63a080b499e7131472549a38076268a2efc4df0bbd33c639a873b0e6e13f4b004cebae124c34afd4ce78b02278210dc21729de086a18dc59d0e460c6a49fc543256902ae25d87cd02b6156c49f894310ea228c00780aa993717a4bbc40cb99364cb406540118b3a4e7a003c0070021322e29989712aa6154a435c5dd09fa50c2218c86b086221b252ac5e9090a322c64e851b14a916be249962f0b5e11a266bce8d1fa6588c7fe4905920a014a65bd8a90bcd32b625e9934994b4c1c2ab455d89de12f465288911146328c07988068aaf15742508556994b0714b3f8b42994707147388b4299374d94b8480cc992700b4675430b897e0c2a2e3c29b2d49102e20585c695f703dc4814275898a09d257ccafb074e2be2648c4992ca1035e06b8108991b0784636c111247d317e2cb9846988b311474284911fa9311624384851d1d0e0e014838297b717a42428bda971f08f4253489991325d02599cb330cb1019e0338b8e9803019c60043bb80ce0eea0e2c06703892a7e0338a9e985f019c9f14c2180ce5db260dc067288930660338d5a8763019c1d84c0b80ce306a103c067040d301e03390688ffb019c3fe436180ce0d825f9c06729cd25de033897697cb019cc434bd580ce51425e3c0671b092f160338d809773019c6834bb780ce4a2a5cdc06725112e260338d0896a7019c6c34b5180ce38e25a3c0671c552d0e03392249683019c69f4b3180ce3f92592c0671fc52c0e0338fda95e3019c8bb4aed80ce359256dc0671c752b3e0338da2959b019c6d34ac980ce3a1a55ec0671f1d2ad60338f789553019c7f34aa780ce420a54cc0671c792a560338e2e94cb019c6d4408780ce021a37dc0670df51656033859494bf019c9434a5980ce3caa51cc0672395266e03392489327019c940499180ce4a324c5c06722e9260e03390849267019c8fe492f80ce47fa496c06723ed24860338fdc91e7019c93c48ed80ce49b2470c06724ed233e033927c9197019c93a48c980ce3f7a440c067250921c6033917090c7019c937480780ce3c9a3f4c06721011f9e03390868fc3019c83f47d980ce3a8a3e8c0671ec51f3e03390888f73019c6b3478180ce40c2381c06720a91bf6033907c8def019c94146f380ce3cb2378c06724f51bb603391f88dc7019c89f46df80ce43f236cc06722f11ad6033916e8d53019c8b6465980ce4062327c06721fd18f603391008c73019c86145fb80ce360a2f9c06721f517b603390f88bd7019c88145e780ce3aea2edc06721d5175e03390ce8b7f019c93845b780ce49fa2d4c06722e5163603392448b17019c838458580ce3c4a2bcc067237915de0338fcc8ab3019c921454980ce47b229ac0671c2514c6033924a89e7019c8e244cf80ce3c92266c0671e45131e0338efa8987019c8e444b980ce469a25bc067239d12ae0338ee8894f019c89544a580ce471a246c067208d122e0338fa488ff019c8e6446f80ce3732226c0671f6910de0338fe087ff019c6a043db945e17b21e7c72327ed0e4ea988a98871b00d452f933087071e3c12185c100a648a431c435f81e60f6a054c02701510ce6bca8d3c8637113cad49855267109de0158ed481eb14fc07a427189de63fa12bc3190a6602345cd40f582de15da070c18309e5020e277831901e2162a040c8c9132501ee0c2933080eb04dc2cf406780ce01ec0408e8d04ae019c0408c2101c2019c12b8c2101023ce412b8067010603d49a2933102c209c422e84c700ea1bc433c898b026a020425b9789183216f4ac2427184ae019c04180f52662058409a931904e64d14610808100ea1bc478b8f071d721f3429984cd1921095e0408e8d26260af402294a1131e019c0419795006a456c98c827104ee0c6c19c84ab26661f4412b433980ce020c98982bd04e24c64998813506365a3423c833926565c441af808101c10d7e0408f3904e6020403a8679091601d403386f127ca015a19cc53500cd0c6e040806705a601d433c83c112423b2a13bc04522b600d403382d3025909c623c80811e85095ea42804522b65e5456d961e84a714146818d9084930e1446c4231821652d427f41cb8e0a083203ac0810396019c03a808301ea01ec74897111d8a4d1402b8c211e7a4cac60541d585a60f020e5c1d500ea019c04180f526620584bf0932b264a02040e541ed8d3a2e7a0eacdaf00cd01d603a80811e8901d603a8cb7098e004c03382d30bd501d60408cb700ce01d403d8e9080eb07b403382d3098e08c403a8b0100f637fca0081d51cfe3a0c09f8e7a83ab1fb4bca8b41008a05f40358013008a5a7c0ea847b0636141211dd69f0eed01d6bca803906be01d40474231898e004c022806705a608ec580807b00d2066c1188e93091a3a2a11dc4c70026) (q (ReplayFast.packedGroup 6 0x2b240fd8ab4826f04dc48386f7113a17ca09bc4bd26260af409b87d904ee179a09bc4bd004a06b206ac2d302fe04dc197844301aa066c6e4838b01862a54ba640d5826e0cbc6c182d302fe03541478907100e11344c9802518420eee2c6845d1a6d03560228ca9131e4c4c06a8e32865f2b446c188c91686201c012832f120e264c6d585f2865f4c4c15e81ad9daa17ca09bc86b035a110c0ba88c9065e0a940ba8443026e12d49dc859f2b8a1e7c1dd844d828e17ca1ddc845110106b656888c9168612f41dd86f31712179c0d684ab054265121ddc025077612f45a1828300b22234c0285f2865f066c03ac07503ad0b9e141827d0915021604282890dd90a2e6d38bb68513087443842578fce12342c58275154d087603e8806810b02141449345119107b645180891a7d067e25e95c281570a2c44a92ff2b7102164318b4303da067c05588f30de224b426782911cb22484b88932b266217b43f08085026a02342ac8c1f057e2384c218e1281572d0c12b80ab125e2cc45db97110c7a021410e8daa81572d0c12b828f05ce1134263870312665c4407984ef004e199c2eb80850a66152426280aa85cf2d0c17384bb0f9a638c4b09305065e2b243ec971109de056c65b432f9686638c4af88a312b64c24148832f06bf5c44464432f865e19642778d65001a4bd2197c10d12e22cca173c983164a5c445f0864e851f4cac464425785ce2d0c12b84c712660094b2b86d30dae083212bcb4300e62964c7186db12b6595c9848e3e833f2d0c197828f09720d7c379847f16622edc3f3819f2e2212ec3e6815b04ae18f225cc3c112410d7e5a1835f089a12e4263870312665c44014815b09761f3412b85d686bf0f045a18b2509162b243e898e301e613bc4af88a319450a3e02a8e59051e11fc2ae87e6851f01540e28c2f051e2d0c25e8059112a4ebc1af98e309721574381435f80aa260c2ae8a38865f2d0c197932b164a122c5988921089a1d44c71432f96860a3c1738e59065e296425584c70db600b4b2b432f897a05740128059112a4ebc03989332cae11c4369820c83db07b4992828911910b9e3798073125d0a2640380730dd907b65a1886303da1bcc49786f100e62cc4b88932b0c7a1f9c0fdc08d0e6625c20f6cb4310c60cbc2c38501168607b4490892d099e1564b88932b047a121c01f85ed06be1f820f6c501168607b40fd8ac9098e1f64b888be10bcd07ee5a1802903f65c4414485db0cb2175c243803f01e608f49d095b885135c44c8188d31146359a0fdc44d0fa215dc11e80f309de1e74a1b8ca283db14045a1932b16822b241ff844d0aee0a2411e848710d607b42ea943109ea548415895b9057e07ec352930915521b4c46f82e683db15dc226843704ba126cb7d86e10bd22c44b3a81ec8a032d0c2808587894a122c25c9711265618e45f0848c8a03201c0228b430a022a7c8ad80350b0d2a7e0ef827d005211343e8823d2b720c64ba74501968609f4022932b30a200e45a0844d05622a7c12e82bf0a022c22197cb431cae39641418cad097a22540d692ff2b720cbc2eb4e59925a01cc2674e57897201cc25544cd96061aa403884cc9cab01c43544e4d9e6a53b47444e4ba3523bf412192029c7b19e41de8f65252d38ee7a785c11de938e680385c11f5d38de1228ffa8dbf1b7c2f34e35891a2a9c10787d89c63047cb0b88bc847f5dac799823f1dd525360a98e568b2b25342ca4b9d973a4272057c0af1b5538be038919299cb0a4c6724cf78cd20a1c67b4e2d829a3982672c6ef19c938ae76487c71d6d01fe43584f924ca05dc3eb807e8b5f195c2d74d8b897e362a713c7010cda17545fd936d1b191e0eb6f935f0f05031699780c49c470aacc5a4e21863230da70fd709261a587a270d319268a09ccab18b4281d7340c270850525a20d0c1a780ea8dbf1b7c31c4b9589de2e544b8425789de095a70ec6d30dde083216cd50d05b1072e40881ca8dbf17b436f87cd041d38663e387cd119d384e44f95b51c1313a469f4ca582b213bc652948a9a371cec68d43ad8bea0eb2703c5c104860a049784d9d9b3a50d4b9d4dff82ea56825eecdd72c3d2f5e3f981e08d731374a5844758e163e721c9c1731b2a124cba08775006a13fc1c984dd0d7211d2500cbd71402146c5ee4dfd9dc203cc81f4df78f8a3e7267bc6e719ed37b63738cf89bcf1c043368d0707d21a8a6eec71b2ef9375e26e8aee9bab1c4c91f4dd19cba12ca577d62b15de13fa6e6d53104612f46375943c979b2f3428d8bd09b1f1bac37a8f528d731ae4259450389aa363c26b40dd8a060374c5941f992821f3473481f89b8311041c04d3b8b06232a4ebcd491a9651aa4e8c27b1a75273e4eb89cf0a1a27426ddc5c10502046a6d7cb290b1e1e3c53a438389221b9c1c14cab92c24c146554da98b06130c04187e89b4f027431e49d98cea19cc9c9414f89de053c07889d899c72d1467149d9aebe529c4ec4da38052009c7ad4d9b8f9a015a6c8d61f2e821264c744d7d9afa3d2c2428f1c9b1f1c2c2d146abaa621aaa6c3c4bb0d65361601c96f89b07151c25e806716493606243849124c135f6243849124d135de96e8d7c8727124cb17839308d1251ea8e83310ef2587a275c4eb050a64ac4a34d73854237626b8c99b013a176a601cc0304e135b64a083ed0f7e) (ReplayFast.packedGroup 6 0x7848ef9121242e04fc853423f8d321a7c2b88dd70965038e073961f263e13d4071866d0e02374435140e3806a0174073961f018e13d498f886b26562a7c1cc81bd11e25be486e932529da08ec00e80430c0a2484ad38351068e0cfc5ec87532a421e843d784b30d461edc38b84d1117a038c0d5892d03cf01f48cb41ab81c609742018a8b1405038e12e92170806038c6738e4a823700740f38d2881cf039c1fe958126564c6434b84b30d3a135c26c845f006a01742b185dd264a53b454f83990b4608ec20c801b008601b4490984f067e1df2073ca9f073200d41fe9581037a4cac98c869d09ae1a5c25984d908be017435085bd04e604d4b7c90dd29da4c9412e948717f64db49a485b31a1651f436580e7108e0af411f81ab1dfa46a4868811b240506ae9088ab1235a45140d58f009563433477c91a50237046cc2188be8957185c3168c7a874f31f463c8c6b18d2186c2869202847f0e9c11f82df05c631f4635850d18d10e9e13983a709560e841728ba889570b945a543a788b62d6c5ae8b3f16c22d7c30983a730ae12aa1fed3190d2e12cc01a805d0d3a13642b186a12df24374a76932504ba2a7c1cc8ab12bba2fec9b68d0b28fa4fdc0c590ab02fe391459683fc95634c9454f8399128e4c6434b84b30d3a135c26c845f006a01742b186a10bba5be486e94ed04ba17fc55881bd031630240e7879b246223fc0f09217125a5dac60782e508b62d6c92b92a50bd24aaa496cf4f125a3d52558d3190d2e12cc01a805d0d3a13642b18a9f07325c4409085a3083201b254fc0352e32015a4d2d58109fd106638b89a527ee00d498c805d2df24c94a768a8d181a01a4beb82d12c72006c1a88347067e585420c8a9f031621ac19587a1019e219427a86991ba12a7eac08133096255b45ee4a8dad3e01943bb8d29023a08b40104a8988323632543c64d04b908ee11d806a9467439c407841900d9280e11f80e32ed6339c77041ef916a24fc0f786af10362a0a0f7ca63151a28440f78a32927f24cc0268587151124ce5d58ba710262ea2496cf2104ea3bd23bec32b019d181e54b86070ef924866948041034e4412488d7110a89241e3018d0c91bf261476848b593f227c435789f291532d8c40b8b6091270244a6386b6908b1ebc43387b724711f965a28ccb09a2329a3d4d5fb10761ea426887c319951ea63d48cc48f871dc45a240cb89f205dc06545ef84fa5ada2ebc8070c721964077831900fa09f44fe82a70bad078e0f18d288a6b1dd43e1440b881658e20ddd7950a6906c645e81b103762be42f747d99146324a0f6c07103da004c59241ed80e207b458047bd8e1a0b2c9e6806d1ac201040d289108e8b19a43a28533328d1c165588a8f0e0a0972254c6791c39003e00784a9022d1e7e3cf8a0517d2148c5f1479f8f3e280c28d8be68f3f143c2868a0c8eff1ef4b65476d8fca5c740d340a7814e4ec23aec5910b52129c13a8af08ea31dfc07082b48a9b1bac2a645558b0603c401784ef0aa91cce1d083a714451bce31e805b0bb51bc603e870283f707ec09b45e7882201b22d7c01b002a03220b3c8b511664bfc44981672b39161e54388131509161624992e28abb1e34add947f0346168c12899328ab309e43ae8aaa8a9309ec7d8448d8e0655842464501a9ea0e92270d4c700ad133e7a185e91e31131e33386d50ed912e6b2f832906da0c1a25ac0910d6d12ae88484992e81127e8a480912075113640098948777427cb779074871712c47af428b884a16ba0cacb9b048611fa0abd2112dde47ca0aac245048646a2061d5af2d51022e01682990b8235dc02c407580ea232a042c19b01862b440af844302ae074a03ac08510c601d4a768155032a022cb8881372ac2531c5a18da905072edc02d899a8117218c0428075032a022c0d486b68117218c0428075032a0554a768137268a558498c8b43180e09cc14184bb0f9a0a2c2f3863d178a2f1c32c85db0c7203cc277845d007e0c64045428b8a660a2c277808d321a156a145c7e71c2e162a141ca590c9e260c4cd8a39007e13820cac15529da560429c8b43265604dc2c18d7100b60a2a0aac4e3032a06a435b85391686138c0ca81550b06263c0c994ed2ac20cec13b84bb013a1b7a13bcbb70c9e28e429983852842640a0cac195093e138c35b4195a6260af44c7819329da14e424f898b09c62d0c14290b51832301203ac195010a218c03a8870835b04dc0d681fb80e207b6598805b0aed06b6379805b0b0904de6e98af0825f0354403409390e21bdc049858c81ab01c4438407581aa01d46c18137035a58c40cd88c9100e241c3f4815909de009449f899307765a9c2978891025e07b4c6241c580b2225c18641ad9b0623244038c21035a264c2c68d67113e454c37b41ad931e064c0fd413780ea035409b96311192201c48381c51686360c16980250506016444a888d11224ebc97f891511461fa44c986f70b1a13bc6668d3f0f9a19a43a28487001a1a2cb2082072af901d60d6844304ee066c0b1807484ef035413b88c8865f05640a3865884ef09dc0c9898f100e1bdc61084bd1ace1634454830c84ef201c0fdcc210fd2359c64085f2835b03545a181c5026e23241418807097a009402c8895111a4bfc48a86f72c6216340cd8e1109865bbcbbf85b6826f03545a181370fa2)))) (q (q (ReplayFast.packedGroup 6 0x4002196c881007e199425e807300e2485c8cb979b25861d7496496ff0bd21b542998ba3065a44723aec78d2aaa1c3c16586750ce6202c30186ce8e8b19c444084111922447496185331199104625895bb0336006c036813308226312388c8a9106220945d84703ae0a1bfe01882308de34bf433686410e02038c7138d070d461fb42b294ea8dc7042ca40469d801619040718e8d0a6b3b6403b8f00801730242ff800b0e024bf42fd94a30c5e56ec00a8534801730246488f431e623d243c780e31d1a17fc78c8f47099e131436e869d1d82002c97d871b0f1a4b8c2cc86051e72337444e93170f465af402b400b9e863d247a386dd099e3cc478c848501c63a340058f008d3b30246488f431e921b742ff84cf1e623c6424295bb033600f403682bd0cd62e8a349c4b1033601b4a0084d71bae117c9d986a52dbe1a8a29ac7010cda4bf47138e010a8211ac3518aef0f064eca08dc4f709e214d4a8c811b2b4d17feb9c90dc8bf71c04604948725ee58f4483427b84f619a465594aa8baf302424145598b2e1364c2482c086a70d4c0208d288a7b54a456c9570890701dc76c4031a64e00c404882b300bd000e1c2828502ce19a43e386e7278a120c001986489cf20443e286e70f1e1e6c6714483850e19a49aa93c512b6001498495b32af9002e15f866b0ab2002c5d1446f856e513a229c70f0609109e1c287448833009c07989048807429488e80f31add0ff6673840307074ab41229208820312649fd803b2aaa3634a4381012fca0ff2080c26102020b2c38786fe85ab117c020801d0076028c16a9655020e0dec10c42d58146117c01d93fb09325554a4382d509a21c3c1c184dd0776076c0ec85670242042c2a243bb803a269c2298261289e0f5ca9c42d58146117c00e849927f633ac01d95551b1a124ca4384d9294654c40858c2b0c066254367866d0596582416a81e1134e6064130821885ab4fec24c921705aa401a1c1c45f09d200f400e84b30076126423e84d902e61c3ca04819b07060eec09a81db134e0ff66a591b68777023407980271a7e229444380531c6e3eea1c1c673093234ac7c08f7315260b56020803d003a006c30493fb19d600ec24988ff0ce6521c301867509625554079802701461244169824500a6220c45082d52bf613a4615838309b205cca0483590336269c0ed81351a7e02347bf438389d2007400d93fb2aaa363433a866d0962521c30484d10d9e0194c629609070631644d382608707074c09a8d3f03c202347c242d588be139c4eb41a19b5e485a0c0c1a103520e640c09333010d0606a00817f296e06020d0d401294616640bf8273296e24f416a8fbf1a6a06842a442d584e652dc49e9401294616640bf828718fe37e40d0c17d058246dcaaa843f158e0c841cb87db07e506060d0937124223c040d094a30b324e9490b941526e2060412b92012c1a35d4b1042c182fa16643938b2f14a6111c29e84d504ae2cd20d0c17d0b32528c16a81a1058214f41cb8aff0e4e2cbcb4b42c18b321354a518a531175021e0bf9401010e0b0216acc0d00da58e40eb42c1856a09cc0c0425782fa4e640ed93112d46468a0c0c59929461b4c7dd92130cd243546f88f012402265482d933d1b1602349d888910b7a228c70495fa810f166426a847d29461b4ca0097472d661e3439082ed05f201ac03693130036005401e81a1046a2ca40438057053a4f3c074818104ae0ab67a291e1257e498c48192c484af0f94af887bf04e64d544ad8965122a225c6c590a307763aa20c0c17d0b325bcc4be9830810f37a47fe827305724f3c07481a102fe021c6aa8e931f5a401407e8da31c0d021e0bf8d4b276a0d6c04390071d2a3f644818fae810f021c44d890f1ff606047d18fcf07063a120c0c5e912d60b04213947718f504fe5c786e281eb0d0469440e381c6004c03a9333027e05cc0c0816f27b214fc34f869d2e4a039c07a87111a1d06069928a9f0732038c0098075266206042b0933329da095c40381030bae130c37882d50831095e0718013047f01d40d5d33310e104fe54f80e3002601d409f933103024c6415681ab0ae2159c99994ed047e039c1fe880704ae106603e892e87fb004c3718a6516421d7212bd4ed01c6004c03a813f266206040d5857126320ab454f9333047e159c073825702060e642b085d705aa130a12bc0130e061ee4590825685ab15fc403423f8bf611bc5768bb91b4a15fc56d41ab81c6004c03a80352c3e119c2e685dd0baa126cbca969328da12cc34b9318827f038c009956700e9039ebca98fc81c700d4a768a9f07324c94b7c805d2632097486e80e72c3e23c407195812e225c2c4a3823f021604fc26c86a30b4619b420c85ff00da145c0d580db18b248448c8807d1e8506ae408825d03560b5477e91a918e647bc903890324050b560d88103235a081c82e8103040e418474e90530c02240a103c0f10632284c2418a29040e28aa0d8d02b2296451c7669125227a240c0798c7283572c9c16a82df05c6304209fc3990e021a4c38b84d1146612ccb8484570242048c45e81b10356465a071c0e72c3e4c6401a805d153e0e64071813f0d2612cc2b384dd021624440c5413f806a017498c80e72c3e038c11f9325153e0e64b7c90dd29da097426c86a30ada19b40c585ff1812073cb84923118b2) (q (ReplayFast.packedGroup 6 0x3b0404e8056800b00cc00293272b023ce47a28ed91d823cc402b8583013900160198f391d52075479884ef1db203c42c1840b15fa04d47a280571806346416e894309d6228c002847288171fb40eac1d52d1a3bba019ced9100e0b4c98f81030816202420f8afd26465a744038809083e5a3457e816f037a22bc760855500664c8c98f92f70a3d155679a8f371e1252143e383851782313a28fc807101222bc28f80f11d51147e403880919d628d4525851f0ada15bc02b846b149a0844399451f900e202426c8a4302e6147c2c78a3f1a4a1ca220fc2d3077d102e403931f05a600d4998827b093255e40c28ec1037a102c20f803d0475102e0818ed905a63aac7998f4d08163c3a20fcf4708fa3b64403849302060b4c2aa8ea10b563c1c205c0f1070a107c15f8a35081628522aad3ab123a252c55541d585a607ac07183bf03a909ee44c84d5100d075679c81d501c63d120eac1d51db2202c993933102da3b0440c84bb04f63abc2aa8f369033075476c880b266205b4403932701c607ac40c84d72e8223c438e8bd290333b0425d84991d5200bc2aa854d1e65202e07181eb0fdb0b4c7e241d581c607ac0ea47eb82820e1485694888fb7090c12291248f7314cc5ca47a189d2052c3c1c08d1a7d197e0be8ac6837306e41ac42338466197a3becfd71d223eac48190088e8b1f34383cb4f16760e6c5b046e9aed63ca232ac375272a04422f7c6693079132e47395230221125e5bd86e90fed103e3b387ee865f302c0a5832f0fc1085e90782168807204420789ed09a227cc20189f7104e20bc4fa89e509324c72201c40f13da13444f9840313f2204424b89f5106a210c4f24497907a0cfc8da4403903620544118402881f103c24b89f8881f103c26589f70bde27d4419883713e627943838d008bdf132c4fb865510a627cc41c89e4899720a441689f50caa27ca207c811081e27dc414883113ea4c744f2440f90225b644fa883713ca103c6c64497902e2074412840393ee27d442989e487274c743cd96d90f46279439b89f7067e206440589f88517157cb1b8b6c83eb079c07780f72129079e6fe9184829b19a44e840e181c242947a4929f01e605348cb888103ce485c19692c30516478c86e926712064b244ce875d0e1e0b2c3ed41f39e920cb4961929f092203840a6919703e640041c988810516478c12181f5080600fc86e926683eb05348cb81f320020e4c14591e31e920cb4961824301c24294a0096312b764acc933803d253e13bc244841883e705348cb81e7242e0a2c8f18f49065a4b0c12180e1214a009c0bc9711247e44740ef827d02820c641c281f3117e4c24c5790ac829b0a2c8f18f49065a4b0c12180e1214a009c07781f5247e053418c8c97200217bc46288c7114a2224c7080ad001213a4029847d2e8107d67a487450352079c90b88812ba2224a0f3cf4903ce221c800832d25860a2c8f180e1214a038c9a29333258e48fc0fa92b287270384852815902965004959432d9e92220419691972f361faa196c881065a5e6c90b432d865a22047a492f7093232449649415258e4acc33387b8865b22047a4849709964aca145c881065a0a2cb1e432d91020cb494f88810f06485c933877d20020a2c1c992c91e92038485296ef122e247c038888f1116465c3ce94a304724accc2598c729151e0e93394730efb0e4c9648f491102558490b8c1f065b5c14961428b8726220414590012ac24c94b82872685173d2460e832d25660e4c96480e1214a3d2401388810e361c8496392c300760a2c93380712dde465c48b9401111e195e0a596a6865b0e4c9648881110e485c38d8721258e4b0c32b8f490f06499cb7f852f065a12ca1c9cf4911021fb4387921728de22043f6870f242e21d49638f490cd21b4c94f877d25660384852968d072648fc3d08c030b06465a3f6c77d256621d49638f49110219a444d92170fda400457e84d90b4659643d047ed8fda226e3be92b31e925a04165806d065a1f6a3bec8810efa1c3c90b8f4928de3d2490b90cb03cd1df67a488812946465c03e80710efa485a43ad325200219043f6c887242d03860708f488fb7394c36640e18fda0384959832d1102499c3ed92c710ea4004259852f097e399c732807100e6465c90b80850f1a5e6c31792c30c065bfc964870f27a9038643a90010fb64b1c3f692671102226c90b9941258603848f180712c46465cb5992c881c3220443a9001253e1f6c9639941258649942de87ed11fe12fc933803f1cce3994a4280e10ba24b9c91f92c905361aca44dd46f10eb220499580910fd6465a3edcf4910ea465c44087db200202443f547db8fb621d644087ed24ce21d495987831e920cb4259852f1136485c32092c9119a3614961489ba65651ca443c0731e9121d6440932b29461c6ca3992168fdb0ee444047db80e2465a3a2c0712001132e022929f110256ec4c7911d0326132c1dc90a4865b0cb48cb87450fd50cb63328783065a485c3dcd46f0f43220494f9267090e00fc22e87832e224cac88e90a50a66009c0798971113e229443a8887098a014c964824525ee4b0a3c1c4bb097a4b1c07190008e8b499c94f88810a8e168c8cb84d901ee1c8438792c32592240c8f180710ef90cb694f9267090e2204bcd92c30eba4b243a292c72c46478c196877daac2) (ReplayFast.packedGroup 6 0x34e45b830c8067201c01984ad21b9022e2d78169057100ce04584ad0786201c0028e8d1a2a345c7a18f471e721c3c06982cb1db2054c26c857d0b463584229830304720a5477787bd053a00ca14ac287005a170496d87a6811712b41e1878d0d5a3ce43028f191e86133c36a808b1e921f141538f491e863cc4242878f0529022e1e18807095a3d0c36a8d171a2a00147468f390976002c3918a370b3a3b640a9808b15ca3bbc1808cdf1b360a741438bfc86031e3442c8aa118f258941f481b7035e0c04540841716090a9e7988f4300163d243e285810f1e12bcc3382a6895f330cb6c8cc0895b5e6c40343c3878612b43908806895b001474684af059612b400583c30e4a145c33482f305da5b5415e86d3050e12e426a90dd0a3e3d0c07089df0f7e4d544ad89252fce3c6228fc4bf0da64d94b6c8c65165264fc2bd857312f2005401181350a5e1dfc03493c507da04440c98e2b12da3a7a25cc4af059612b400583c30e4a145c17982ed30ce12e41438f431e621664b6a90dd276e57bc47f810317b61e7c790856b13bd145e25782cb1e8d12e6324970908c912be1e188070e1e3d1c2578ed9100e0f0c3878721262608d40358015095a002c5948f311e923c647a184cf0b1e12143c78c9d30ce3302257d31300d601b400a8807095e0f0c38784ad24621e342cc8721046a05cc5948d171e623d247a184cf276a1e3c224967919c112be1e1870f1e8d12b6ba388068787201cba384d70f1a3cc47a4979b21ba0e5c7a18f191e8e1814373878f0bd233749b29317261a33ac61f8b9f19a207c4777439789b25e6c86e82d302fe1e3426b974705964f34707806d002a1a44b8095d908d50afe3dd8396854f139c66f876719b90a5664e96d9193d09be339860281a70b2c03696810e1e3bdc9fd8e530eba1b32005c00b1db2034c14a82a104de3c0214ac2951ddd034e14a8eef01a60f0c40384ad1e720a9c0028f01095e32447478e89057e20fc74242bf8dc2001467682bf0cd6002c76c85e9155633cc5d189691d06000400488a1199e262473c42a7895a0a9a257c00b1db2201c256869d1e0200149f344ad8016201c38d900f07864bec2d1869d0f1a0b4c002817f0b9653a497087bf0fba21643f184e9060e0e3c12884ad08ba3d1c2628e8d0cca0f0c0058ed91e72054c25e84af1a2e5e24a3f8c8e895b201c41f8f1888171b745df43c3852a3bbc403840b25f61c6c16ec75b0b950a9e1e18f00852b201c64882dd100e0a9c14a85d71e010a5640382a7052a07ac38b869d00ae11ce3c687e3054a348c222847331850b7640382a70e2e0a540f580051d1e3a0c34e87e305ba0a94691844531861e34239d00f0ce2097c1be949c85bb001434e8e931e0209d44cf8e84854f0014746880705ba06a440383c31e020a9c2d192fa854f0a9c205cf01001609ea1e1c00b09050a9e14a8057000a3a34403871b0f1a07ac1529749057a5d1c34e90dd0815002e0058806852b201c153871b2c7a1a743c68605040e0a541e1806b057a102e0708f471e863c6426786dd098a5a0a1e1c015165203847a38f43099e634c798438dae763794ad7863108d50a56103869d054e5d1c79c8cad0e3658f4971847d052a223448a8f471e863c649d592eb13010b760058ed8854f3c04005827b9db209be03b8207800a3a320b7c7af260102761c781a50bcd0016002820702de02740718f0482df081c0718a58813b09ec048956104de2a7c97d871b2a520a9cab8853d07323ce4477816f097200540de809d2c3601a2137d561012209ec1038f3d1de23ab4ae897472ace24e40ef80571ea63b147168ed9063209f421183850fd60f0c256826e84f7081c02a8547100e0244ab080e326324cc4bcd8ef11d5a3d2c15190dd00ae251c6f183191c9a35f40788ed9079e3d4c70f878f0f923122078c3190352160c0788d3d0206289c4538a2509a2231c7208a2c840f09ec403931904e6081c79c84bb05ba5584048979b0546015c3e68ea9071a3d0c33387cd09761b54344895f1dde230c8a7438d9de6357c7a64207900e0014103870f1e01081e13d880725ee521c98c803500ba00140bf84d709b258f41c6845f05ba558404882a3059626749e689472a6230ac02b8f310a2e070c02085a30c063b64081843910223aa41038eee871b0b7413d88072c7a135ca43803508d6576426c92f72632017433c956101220a8c165899d128e378c02b8f310d9e5c0428b955b038621344238ed902063aa40788a610f9a1ccc7768319144109ee002817f006a201c13d838d09320b74ba3878d08161c3c165899d09b2383cb808691269211aa205c80705ba558401a805d0cf2102c26c841f8ada158c6c884b288174ccc76c880704f6126416e97471c3e00d402e8185263e55842b09579037a015c081838d26321b4c26882f9246223fc205846b14b616f47758f37078e3a92205c807093215c422f88bd148a25fc71d42dd800a3c020ead70d0f5e62ea04ec0610ade0442002c0e3100e3d14002840b21963ce4205932304e6001404e93fb2d1a3cc457e8161026a4cacbc484bb1ab25c147a18d8f2ff62584982855b00ae13bc2138e96813b001416983c1000a5c44995965d21962bf49918f311e7204d4139809d00ae5e240ea8e971ab63b1a0eacf470db6109a04ecead00ae3b145f08f508067))) (q (ReplayFast.packedGroup 6 0x1c6c3c684730792030c1e5962526b615242d140c38e36455c0619734879715cc38d8c9100d2010423982a525f60f2c35386710822168a1e5c5730e363244034804108e64bec152801b0f1a0f2c18395cd0b550f2638d8c9100d21624152801b0f1a00041a283c90bae097c18383cb87960f822ebc73f0a9201c46da454988224b821e4c7850e7e15cc38d8c9100d201042398589054a006c03680010d4e5e7420883c905de03442a444738c8211cc85798c30fc61114698824a8b1301a400a95711a9601a402080150ae6324497d871b0c821e34169817f06b2162421e96bd2c4a0e34ae684730b5757f42d14573858e0694036455582ba14f22a4c0711b8514f60128c5c8a6b5e6c94c452b90c6126494c45238bc2175412e451f856a24f454742f789b20bc417b966e8a2f409480890212046588c80b406180ba24ac030450b8fb61a32229c2cb08a514060388fe889cf01b41748380899f0c1c25c937d07d512e62808056890b121403e80731f2112168a080711f6d0abeb4682af04e603dc079860115d642d481a902f205212ec299845d0cd2077c01494a50a9a131481c92f7044d120e28589ea858b4c64ba0961f093213444ae8e1f05be0b12171c78d26b619dc3a0874f12dd0b7e1718a4905be27ca171c2e505c62792202c2bf07d90e5e7c482451f2d0d2e07b80f31eb10c6e63f854921650bee50589cb141e27fc50889dd080a1e94417976b0ff90b5e90b80731f390b360398600854f03dc7244293850e21f213dc3d529fd09e64ce8074840f3f648038faf120640320c1c98f2626064c15e8e2482bf26149ca4139854655ea096d70d0d45045e2cc8102810317040408dba81a7034c53d80eb94f2184c53e40d385f6148c2878cba81a336340f040af850e17ba055c17508860a7419398b52f420c6c3d9403780fa0002019c071000100b60398000805701a4035947f059a2a32005d4a115b90006000802b1a2e081c0198535000b133cb45819b02be32848db40019a2e002c7a2802d000a081c9a084bd005609e40008669286216f402b87cd0d16256c96f9309015e3b02016c207000a4d040058f45006e3bbc3d3802d112900de7608d15005602ac0ba80052f12081c9a084bd000200cc01b832701a2033400d808901fe5284034806b236e064c0968f47022e034c78c40ab840e00cc29a402d80163d141038005097a00b40554005800a3ce2015c0051e723aa41038279291622549d7802b054e12fc4038001006619a478080ab1dde5c14afd8bd11e8502ae0198f01100e00042a682d71e8616f424c8464800b02ac754880732820d2c0198f030002201c1498485242e33fc075827b1db2060c1038279000a0edcc9f87510272438c77e434b840e03ac241427b80020c3c1a5833d0212582a075c29304f6201c019800b26e2060400088070b3261043df820701d612fca5186d32ff6256c98486690526060c242827b2aaa3634a0082bf02e635eca43937104f200cc002943132864d2436882bd296655fc0ee83971a2e1d421cbd48700662b1c8db82612cb633ea149c807000261140de8033000a002c15b827b040e09e440482931db2115c8218ec11786015a149d48710121664a51955502ee61040b98b3d0fe21cd43b9852a81d709ec0558807040e0004019800b1e0a347468f8ead00ee2024a438ed90b3255549b88177052661042ba80fd2db23cd40758a5a85270004403800b01563ab40c18d1f1a3a09ec2cc9415294646dc2ba8257194203fc79a8d0314b509ee153827b0156201c00084e71d5109ee0198f01040e120c7a3827b1e861d84403993b1e3109ee23e80ab006609ec9db8e9c84f7201c23e941504f502ae10380331e020e5c0198f0100163d141498f470db6199c10384bf04f200040a580ab0a2e4ec2149c2070056201c000800b09720a4c76c940129464dc40a586d31e8a3d0c25f94470a9a145e2de95fb1ddd13c60cd8cbc89cf126401c8466890b165c7e44397a802120a000c001100d096e30295ef008601aa000c0010932121425c839700163d147a38f3104b63d0a000c0010526505476c44859e32201c1498ed9092650540004293840e01dc25c4001800a3a341cb8f390002054c9a08ed9052600cc26742939e72054c76c9341026a00cc55c95bb0336006c0219694800312e4241800b1e8a12e42738f39100e000414986db0cce4f143e28f311e92004486e8f4304b63c62000c4e7072e3ce425e880700660004016802b1d523bbc79884cf07725c14bc48f191e86121489d44e7872e3d1a267d3b32b76066cc7844b980663c021cbc033072e3c02256c34506aa0964330439784f600cc780880727f64bdc7988f4900160e5c3778d8f1e950e5e10384e900160e5ca518f451e723d0c25f84e719ca13f47544397aaaa3634b848173095a0e5c7a144ad840e15f42c08f391a2e500427c84f709e21ca47549423029612cc2b285fc872f1e3c86e9709040e13a400584ad097213547a28f391e3212fc3e28ce5090a0e5c75444b98f1e134422f8cbf00163d1479c85c10f8a1ea477744ad82e65c2410394010b3213e468b8ea90e52052c56b444d8c5e1134a4042798066002c14382791e09099e13982671279104e2098129034d0f0e39b98b8872f00e426887e509fa119a186c70f072d0c0630490dc806700cc153c00b1e89) (q (ReplayFast.packedGroup 6 0x112439083ab0002360407083310ae6203400c84c109a205ac26281d32bfa048c3fa80572576319c5ef839d18a513162b9819b2b76006c055816b0a86134403682ed002a0cc41b881cd0256295cbcf938308d113060cd84f103b21fd49888ce6893b168c8c39163232646548c887c50b020ebe3c785e9095d0eae055872121b90cc619880e0870f01141c3847a86630cc405587210f1a5cec1319567280200641d783ab1b5911ce802807123350eae86e9401075611cc7ff878f0002124486e846d9fa6335c2f4846d1f510eae3c780010afa163c1d5919522c6040c81b96230bd203cc8988ceb150511ce239940100664652239c78f0002124486e94010066458cb1185e9226211b66758c9d09a233021d7cffd1c5e0002198d4012ace07560008163a2fa01c47f540abaf3602aa061c041034601a2055c2d302fe030c034801b002a136405581632d9e1fe20b1c0ab018601b403484d9003a005400d878d131e18142b9880d0032168c235970902d612c42a185bb2c12075409593b302c6073c0e6823118561de4a6e838105d232320eac0c300d2136405580150ae6168c2358019003605ac2a196092e12295c22183c882d704cc3dd98c4815700640618069003605ac98684d90ae65cec2d180ab0256058c0e787f5079102ae061806909b2006400d816b2e76168c259930d0ae6295c22180ab0e7206365a283c8815700640618069003605ac259857314ae1364b9d85a3031a021405587350bc90636061806909b2006400d816b2e76168c259857314ae110cafe8541261a0104083834502de0f220b5c4b10b625ccc09940c3803215cc0d1819b01860754198973b09b20ebc2b795fb02d6040c2d8930d0f1a098cab0880d000219dc39f90dd049606340fac1f5017e102e2058a8513e6186c540440b881627c430989f48817185c3168a82875f5cec00c8b3d31f657ea198c19b0f2907560ea819b076e1e520eac0c30336068c00c810303aa1e54b9d8331002a63a4235418d927e06341d786dd0dce467a1d7d19b0dae46620c6c103031a0002198d73b00320cc41e1879a8663559cb9d80190ae601ac17182e905d60ae41c083e52e3907560cd80c303461e34ba480650f2a1e340818573101a0064000973b2ace136413182e3078663a43cd81d502e210f459e86770e9a141423d8331031a18743cf918122fe44b427d9182831b01c4153818c8663040c00082d303ea081c19880710c390cc64d689ff1412282c5068a11036a0fec2e941d5ae760f0c3cd98e9013a07541988c8d06ea31641d483e103ea57ac96543a9893a477a061c19b09b2168c2b680c3003623ec04e878d0336068c26c85a30ada030c00d88fb0f765cec2b597090ae6203400c86770e820d6421e812583c20382061c19b09b2168cb9d84d708c2006406181252e860082061c1a30ae600643c6819b09b2168cb9d82e3068a01ac27b856d09ae118402e845f24ca15ac86e86052e12203406183a904960dd417484cb0d8d0ea61a2810300ba1e340008c59075e0344c1782eb07c20ea402b43e189822c7c0268a10875f401c019919c81875c24000843d2c4a07841f781f51b8a081c62c8c32803315cc38d92fb25c6324406181a30336006423985a31bba117cb9a438d904e24fa1c5c6970d321dea05fcc33200d006600c80c303360e2c2ff91628033190438d8c910186066c00c92fb0b460e2c6da82d302fe02fc08192e3000211b4aad8de505ba18c41c68537002a09cc03582bd05d20ebc0fa919d2342240c89c43af875e466c89b82270486100a1d7c4c5232244c42f486dd2ced0e2e00080710186324486e92fb033600642d1871b05ba02fc081878d0c825cec131956700020a9c103818d9fa63fec2058ffe81af03dc73b401f8c16187c5414019ae8e030c0cd857319224bec2be92e30e3619043c6800105a605fc86e80e30c0a0064274845f003e035c43584f5071604d40c684b32a420f2c3c283450c821814071800118b2097c2e587bf1c360ebc6a380711b610ebe2ab951b2dde36fc0388d54871715cc38d80c303365d1c00c82d302fe3244320878d21ba1814971845f003e035c23080e325f615f47af838b0a5e3804351827305421efc42883af18b25734a7180c8875f000402b8ffb0aaa4ab206bc0e3032255242588dd6803f5d1c06181a30e3619042b9878d003e026404f95a7185613fc085843906b21e5c51987d28033030c64890dd2ab619043c6860501c60b4c0bf9747013a066c38d94e91a12006400b801b01320474093846b00d60cdca8e84b30d2a18c434b8d31075e1e144738ad51c150066061857319224374aad8d090c821e3430280e305a605fcba3819b25c64bec38d800101ae50c42358191002a0064aa4806b2b4e12c42a18e010d4628cc17482eb10a231641e587d281af3424a7480e30002118c2d986310bba0d143c28c5504be0cac06b80cf03222b541e5cdb900e2353a061c57319224b8c97d871b0c821e34169898f00d201b4302801b002a0074ab880c3013a04ac099817f079630243ff886b0a92178422f83e08a9304cc29f852f096204ac09a857d00021a9435185bb04e60ba43df8851309a3164690853d1a9d0f86435846b2ada0d1419580d7019d0f2e2a1853f096219fc2d181cf0d2611ac4c683c981a20382061c2a500d201042b98c9125f6) (ReplayFast.packedGroup 6 0x64bcd82d302fe4374302813126320d8c9d680d310220274095806d06060ccc20e843910be21646888a3d0e7e1d0433b84b3024225644df89c3138a271c309811c8257021439184d90b3a030c9d6801500365e6cba3801900ca0bbc099812b0a860644519849704450d8e00083070872217c310840b0795088e5fc8864826309cc069803d2f3643743c680850e4613642ce84d708fa0b4c0bf9747018600642b9813100da0bd41b1830504720d941ac824b06fa088ca6393311bc6048443284b3055b1ed4519422380020ab4111839d804a5a949f0805286e700043be8fa306d700a47034365868a32cc14e825e86c71814222843910be2ef42058e5a8667030c042872309ae13642ce82f500da5e6c86e88ff05a605fcba3881100321e3450d89af023e048450a84b3066610e439f87410ced0cce1e182d3060a285cacc8a1f0a1a286435580c7014625d450942f58c424eb4182413181a6006cbcd90dd0f1a1814042872309b21674169817f1022030c00c8573021a019417482eb02620b8c09985410a8628cc17a8103021203040488169068a580415c42f585ea0ccc1b283628667293c523833314910d8e169836313b627544e989cd0f560fec30b897686c706bc0cb43338c2e1abc960419787f20b4c21789091172065a17ac9c9116a27940d7919485c70f4404e4131902204aca7296df10ca34c41ac837f135226d44e089bf1356271c4e283f90c2e04763d2897681a75e6c86e878d0c0a021439184d90b3a15f4169817f2e8e0064086800100d60af4069809d023a5584550813105d632cc17182e902060eac19b8191136627044e289ab136a0fd421483a111ee5b5a171c273007602646e58cf1307207740fe820528622374a8284e9026a0304259866505c606d407b8f95004a091c02c96a5097a462a171c24703d23f1c7fb900309d63e5a123d4c1112907a601280712d4a4662098d56100d601a4bcd90dd0f1a1814042872309b21674169817f2e8e030c00c8573000215741a287851966315408482e305de12cc0908ad50c1e49046a7411d81a65e6c86e878d0c0a021439184d90b3a135c169817f2e8e030c00c811d057204c46e581e90e821ce43a39413087228cc183959910c904c608183ab026104760349331006a048408e956e82630ae419b8191135a26fc17a83a90bd21002069c06b00d25e6c86e878d0c0a021439184d90b3a135c47f9747018600642b98001298e034c0b4812102060eac25983c305c61aacb1298e902620ba4acc879f0c3a01c4111cfa903ff3ffc66b8ffa82635894000813123be06d6199839d13e2188c53c41318262090c4f9839d13e104c669c919081a7021422294c72f3643743c686050e4613642ce82d302fe030c2b9800101a60c1c098885107ca06d408183ab0702102c1e58358836b0214391844501a60c1c09883e500d65b7c26c88510ae64b646e794c707325e6c86e878d0c0a1674408810d00020b4c0518dcb0b6631648ef847303fe06d41118c3b166e311c6128c43293223e41b5422386c633540f88ba6836b088c35781b506c6318c66d893b190906d66188c4b187a06d46144223844630b46118c41187206d61fa81b50ba5088e1b18c7b18b624ec66941ff98b22b7c0ff86af15ce0d8c55d41ff95462b8c0f88ac28263021422280690e4613642ce82d302fe030c00c85730f1a34c41ac835b03fe12cc09899092e86372a0ffc0c30a86104c51983ef06e62192098c0192f364374042872309b216741d5810301a6373c2228307298e0e643c686052e8e204416984b331d21aac235801702620f340ff89ab138226c44de89bf0446091a1d5c001066303dc1d541ff82060004169944903fe0cc41d5c0f3206d0cc61988333950227cc3088a7a86630cc4199890d11ca0e74515876514b90e76305861713dd0cc6ca88a4683ff03dc0da8a4732a22922069c085088a531c03580692f3643743c686050e4613642ce88ff2e8e030c00c8573275a0ba40ff83eb082612cc17197432c4a372cba980010faa21443ef86770e9a16c427f879f0c3a03dc1989449257a1df40698681036a2922198c9b9136e14344e141ff80d25e6c06180190ae61e341b782e304be12cc01d81ff024e0082179ce5f06b105ae218985528b1053e029879d01ee40da042c085059601b40cd80ab8e1e0c343ca40858032000405586d302e60cc40a7816b033658c429a806d057a021495492ab24ae199c0e9c4892eb9021600c85352e22390c042928f25363fac67b908c82d702ac39090dd01c202ac390878d0c0a0cc42d1814f00320004947929b22fa4a7494c924f0f8a2a2cb1185e923a612bcab0807128ed053e19880ab0e4215cc406801901c20eac0b587350e7e1fbc0e985a30f1a181472d849d029e393a0e9c78500325c440cd806d05e60bb44ef8e5f050e352a0b5c0ab02e615cc061878d06b202ac390878d075618140708331003200040b585a3093a03dc2c7839d029e4afc3e280711ff60244a6381030fea29da0a7c58f000203dc6c0878d0c0a1e3c0e984c100e217a49628fff029e024485144c180023604931814f20ea02440388fd2873b4ab492c92b10f1e17a40e9d8ed14e105ae0558721075600046c083310da60064b88819b00da0af40b592af1fea4ab492c92b1050e35aa0b5c0ab033601b417695bb0036))))) (q (q (q (ReplayFast.packedGroup 6 0x3483388c882a3088c29f8165001a05440b881fb018606b402294a10f1a4c4cbca82d302fe10e40b584b304c611ec1c394db2b3507ee169800d02fe004c165870d290e030c707806d08720694098415184460594169800d02fe00040fd81a3034a09bc165870d279a5a04a4388ff1c1e61aca3f87bd259e4eb49ca837d093616bcc07851100ae2c0c35486fd09e60544b0c426f8a7e07ec0d281a305a605fc137979526261e3421c816b008a094c57084b282d71c7c0b5426f801a088c0b281ac83f7088c0b2800d0002263c3fc801b279a07ea0b2c00d0336113c4ce807502ca166c0eb4223aba24142107c753284617c49ea41f780e21afa0f6c343069e068c5d641bb83465f020a7c5a900e210da06ad4870117053c165800d023a0b4c0bf81b9089606ec182800d002600041b795cd279a00f404580d503da262a06ac00d000203540068001157a10dc24587d11b4603bc70341bb85965d220dcd47f1759065e169817f0f79053e1a689a104de0b22099c5a90102129a095d711001a138c049411d8376016c7e18a98821b06ec02d8a9881e301a4036801505da017a027cbdf009e283a069c5470f8a31dc91a4085aeb6477a041c78d0e1e5a04165806d2e02180c3a386732e61006696296ef24c5003606180190f1a0b4c04297470e4600340bf80831c8e10e4078860927ee04347f78091298e55840819091189a015c04e91d50632251c9988a231442378c1d08a308107003404297470002034c01f80f10912020c08e850100020244ab080d709b6381c8e8411d81e2003400084bb021a3faca63956100ae1f3410791d2821b00cc04140f1801a14d2069c00d01a65e6c86e925081a70034180924e8107021439193f722fa003604287232e8e030c00c85730f1a0004169979b02fe135c26c847d0b3a034c9e682cb1c1e0bd421c83590f7a114c11c812b001a04348c9400d8256034c06180850e46135c26c859d05960bd4169817f1c1e1ef43c68439060615cc2299395023a08e49e6803d0afa11f4bcd97470032000407b81330f3a220c4a080f100e200348eb8fa904e21382006c0850e46135c23e80d3279a00f400080192e8e5e6c26c857d05960b4c0bf8e0f0f7a030c3c6843908a608e42ce82f5060615cc9ca811d025603dc09980f100e21e7444188c11142009c139800d1c0e4ab2006c001004e020c6678057001a531c0fb85c11ff503c606993cd007a021439184d708fa0004061878d05a605fc1658e0f0872114c00c97472f3613643de859d05ea0c0c2b99395023a03dc09992bf255e478403880f109c23ff2099d04d214200a4703909e8257034c06180850e46135c26c859d05960bd4169817f1c1e1ef43c68439060615cc2299395023a4f3401e847d2f36437400c8001025603dc0999079208a0dac83b413380325e6c86e92630002006404297472f36437439184d708fa13642be859d01a64f3401e82cb05a605fc70787bd01860bd43c68439060615cc2299395023a04ac07b8239004e014c44188c12382000403881331faa496ca638083244104ce6dd80008257464c8b29129205e00a40798e06823b4f3400c8091011504368c3803d097646448988dbb041e00a44638d9b111204cc0a740d3810a1c8c26c859d09ae11f4bcd90dd05a605fcba380c300321e3400080d3002a007401e810d026a4cc408e81970256088c0dc833322ce467c8cc890322690cce1998f8706d63e5a199c0252322381c89841b9800201c4bcd810d026a4cc47fd8019010a5d1cbcd90dd0e46135c23e80d3003a00f4086813526621e3406182d302fe13642ce811d032e04ac00a822303720ccc000836306d62c2a1b1c87300010cce000807106e63f52111c0c30f1a0b4c0bf857306b20214ba3872309b2167409a9331023a5e6c00c962515420cdc7af85410a8628ccaa0946b16b221920dcc00100e21df48014197810a5d1c39184d90b3a043409a933101a600f4bcd90dd09ae11f400c80010e7e1d0433b84b30a5e065c0388d4a832f36c46de8db91b7e368425d913a823b111462a8438821b021439184d90b3a5e6c86e82d302fe5d1c06180190f1a000408680f701e6065c0dc8445023a10e20dcc0850e4613642ce810d000203dc6da812b80325e6c86e80850e4613642ce800101ee03cc0cb80d305a605fc06185730f1a0d640dc812a832f000416980912ac2127c0cb8226837303a4042872309b21674bcd90dd00320004b128133044e31340cbd0292072588c8174133802a006c0b495a08257034c00d80850e4613642ce82d302fe030c00c8573013a04c4032812b075604cc18385410a860ae4a358cee82630c14181824b057104766d88d9f1b7a34bc6dc84811b7d04363c680c3010a1c8cbcd82d302fe13642ce90dd0c0a04c498c836301a615cc08e844506060194086878506fa06e2086c0d3003602143918131023a11141818065032e13642ce80c30f1a5e6c169817f21ba181498c8363275a04341114197946653943db8132821b05a4042844501a6006cbcd90dd0e4623fcba38811021a1cac1f383d502661504b1589cf032e2904525850d147d065e0d78367032d088e06980850e4604c408e84450606019426c859d01861e34bcd82d302fe4374302931906c64eb4408810d135226d44e181af06d2065a08ec0850e4613642ce80c30f1a) (q (ReplayFast.packedGroup 6 0x474169817f001a023c04982cb133a4f346f99487011601041ac8af308360c14367933b0c7e191c478408f801a558401a808e822b045409b82970002077c1c2959d11a6228c64a812f00b604ac3f3412f8b1604ae98f8074822b0034379410d82764c4c15e898f03260a5c000833b11ae15fcc218dab117e36ec553931f11c103e60008dbb0b520cec09b40ed801a00041418bb70c9e262c51c898f027615fc0c9898304ee4c7c47940d5878a23f496f93092b3a04540ef863881731b644c88bd50a6212dc2f5813b08ba077c899959d0f9e235498f88b3291e233a045c3432a8d019e07188c8804f1e8c542400d804e50040068027033609e2013c027001a248a013c00d00ce2d0c04580270002038cb889319053e559cac09331128e1fd42d280b901aa386461b8c01097603e471a80ef025629dc718899c81ab264451c88f313061f24710406781aa019c9e6816d054659f2033c00d01da009c554808b086e03540098b250dce00040978577091200fc0868abd0266122c01480811c0e019c07783b70fa104ce076800d07fe0a7406a82d302fe0b2c0f68133008601b40d2947f0496624a099d3cd01a904beb4080d5801a0354ae88074821b03b4006835e81db03b4154800d025d03e636c85a90dce04ca076c05501ab003406a819b1245035607c817127dd027e13f84c281170b4c006817f01163bdc03a94010117027c045800d0125022e0fd808b004e00342d380d50e2a263c0d1850529b61cec3a480ed0fe205c412940d5a6c6009c00685a701160354163814f01da0544282873b0e9236640458027001a027c086853f05a605fc0b88b230fe1054629f81a3037609ec3fc414fa6c614fca6d81a303761fe40b8838e81db009c00685a712f103569b18027001a169c04f810d01160b4c0bf81ed132e1414a6d81a5259e03b42fc8ac1029e03544bc414f8116003404f810d0a7e0b4c0bf8b2281ab1d2439d80270fe20354b1440ed892a349a06ac7490e761fc49d4884a813f009c1658709013e01142fa89972fea4c2c367409f85a600340bf82cb0e12383c0f6808b20ce004c29f8027000203540a786cf0bee027c0a8954b2f4651fc28485a701da040c21e898714b605aa0a8c09f0e120b2c013808b0a7e03540a79067001a00046a180ed8b4e03b204fc7090596009c045853f01aa053c36686750d9e383c006801305a605fc3b3864528461fc404f8171109609a49d482fe829f4d7c2a897a281ab1c2416580270116003470785a70a7e0b4c0bf942e8117003403a814f0116003401382d302fe004c16587091c1e07b455f80d50d9e17dc0a8802705a605fca3f835908661024bac854e81ab0b4c006817f05961c247078013004e3d5c06a8151887a0b2c3848e0f1c0a23d415c414f8116009c169800d02fe000407180f905961c24707899d1c1a521c5ec947f05462ef4b29837706f2363405c85a501c22a5c0268a75071a29da07cc00d00e9022e006808b10c503b61d18aa900e21b6206ac7b505a605fc9ea88050bee06e2045c00d004e02e42d2860905a605fc03a86ad00260b2c3848e0f03da022ca87814f01aa55ac07c40d5804e003403a801305961c24045814f0b4a02e4169817f1c1e07b4a8780d50d5a000407b80ed159e2b3435a86d913161f1460b8c712ce208841128b910c8a330a07cca73143a290c51380f914ed053e20787ad044503e61fb83b3105e066206ac00106b603e40848a4306ba289a045c2d3001a05fc03a87090596383c0f68013004e02e42d2808b10560e8c68d91b50f5a1414b0a87ef0ee2296a045c0e1004f0b4c006817f1022059401380750b421ab400982cb0e1a383c0f68151035a07dc0458197049a0354304814f08724fc440192cf03720bfc1ad8799041e21b42848b7b0fee29b43aa821f18de305466283f704421bec16188db12e5087e5f98cb50a1a32ba0a7cb430596004c356800105a6087c12797a90bee0ae417386cf05fe2fbc5038bed08aa03e41b08bf081ab00340b2802700ea05440d6814f032e1c3406a414f800212440a7424d9002088e33a86cc841f259c2fa87990cba2f2c4364197801a009c03a870d0596383c0cb41998df625cc4bd88db26d20b0c19a86b0811700340138075059601b40d68151001a009c03a870d0596383c0b282d302fe00040cc814f09225a04a4387bd011506660cc87df0faa0694169800d02fe009c03a870d0596383c0f692cf310a083c1e983e9013e45aa0ccc1a5088a0b4c006817f004e01d438682cb1c1e07b40cc800d02ca009c22280750e1a0e540d6815100025aecba9829d029e124406ad68101a907de69d8870835b05440068165099905ae72a8b0282a30b4c006817f004e01d438682cb1c1e07b400981650b424f34b40899d290e3584181986b2ab606940dc82a3259e21a49d6837d0936200443685111796504c2df86030639009eab3800d004e05940fb8000804f00341db816b02a214fc0b282d302fe0004532813715e21e042718027157a06b415e82c70446093438c973516462d345a18be50b52129c18c81df04865d3caa2424d857a14fc2598665008a262c1d8826f112a4bfcaa2826b094e0774ada803b049a0082137c30b1686030c3b6806884470114061806929b60a2c0fdc49508ed06b60b2816b001a4c4c09b416b82ca0034438800100e2) (ReplayFast.packedGroup 6 0x1c00693f280bf003485a80070002464c8c8918722c612fc33d405b8e1e023a007c033000f003c02d8007279a0054013830d00bd003e00386410105001e003805b001a003c04880e30112019c0588179079e0afc02b87f50156112405c80e506e21c4c0e681bf01e21362072c0670156112402d800f079e05e4ab0809101ca136417b87211c3e251c1c040e58156019c007805b08920f3c0bc956101225e6c99893191c3e251c0e184e68173015c6ae815b0282444a055c06701620b4c0bf800f01c6001c3c698d905e5019e044805b00ce003a044c05b001e038cab08091000e574449c80ab00ad020e0038ffc801f001c0078ffc80531d7c64c8f7d15d1003e02d92e325f61c6c05c878d001a00040148599001e011c16e8fff1ff63f4c7d48afb1f29011e022898f26261ddc04180e5008d00a602d979b011200a47ff40898b0a016a014c0b91fa63fd47fd805b05a605fc07c8001007e117438d878d2dde245c48f88a111a225c46a58f691ae600e47d480291206077cc8180e901ee21ec02b8f95011237fca6f40f9801a3dfa05ccfeb01c6001c94d40ab801a00048509119258a47842bf9192810710b4131812d0171003ebcd805a800f016c00780071fd603e4007805b004e5e6c3c690dd0c0a001c1e780b101060b4c0bf8d4b29ba11240558599001a00046228f7f1fa63ffc7fa803f0976332207cc05b001e001cbcd8ffa81573fec7f584d508fa136486e867900021e3c7e98fff03fe11b42f484c71f5220946758c7a8107016c0079001000f19e4bcd90dd01620b4c0bf878d0122558449c8179079e00d499893191c3e251c041800705da0ba417584d9039a0e04a6e87350e8230ac7144007826a0f3c0bc9561012202c401382d302fe1e34006800100d601b401e81c1038606fc26c82f70da60e04a6e987b1bb6001c6c94083879e05e449c87f5012202c4169817f0f1a020c035806d008207040e181bf05ee0e04a6e87431856580c721408385da0bac06840618e7e1d043a185452c1d009eaaa82d302fe3bdc9fd8082801f009c030800f00b600340008ff51efe12ec299979b2c7a3fec7e9808f2dfe3ffa013c05b2f36009a049c00d0125009e007805b00c23e540008feb01ee5d1c0708d4b1a9219e43c6800d28ee02ac7fd8fff0daa009c0ff8fd30c0a3ea42f48ceb19b9009e4c793130116105c01340ed8daa074a047c78d001a0b2c341406180b61c843918173001e1e3400680011a963e540708061008a263c98994a10116105c5da94771fd65d5407b858f278611da030c00f00b61c3c7ff86670e423fec39180e11f2a1b4c33c800d000208d40ff8fd31f5217a40e982bd19d601b4c2794771fd603dc541400f80b600340078061327a12d2030d561011e03c4030870f0e46024433c800d0002134417b931905460be402b81bd031603b407c88bd2462022cc4091e30e221f1c0268a3114760e6c52640f981160ca2076c7af0ad21fc41e184b281ab03b49b780d481db29f45068681150903564fe8a290d0228b205cd6270b6a46ba007c05b001e023a054d79b20d5017e048800d0272017a049c06b060a01b40208af2811f1364ab0867900ce5d1c055841f2661003e02d870f0e4200040149561012219e400686690502019c00790b5011e36ec45f930929660af40359313007a145c0778e0708fa64f2047c00d001e42d403395d10e421c8cab0809100024394810912108460c6407793190ac2040c17c8a22801f019cae8828103be03c40c98061026a1c3c39086d30122000486e931905da01ac01e800700ae0e14ace88d51166003c899909e800f0a040ef80290b82090c0408dbb000e2b1425088bf011a42b4837962320c5019e00684b480b70034033808f0da604dc46480a901da016c049814f0a722d0c60c8297021a4c4c08a870d0e1226749e68e19032600f405c80d50bda12ec36f40d582920e1406a86b481271b4c0068639094a05245a185390d6d016e076800d05a6574498f8b4300b6129c31c848d183619a412a80f90306024a07cc00d0c720e14386899d096e064c3e380d58846035202dd5d116864c7c07686d3001a03e485a8659021a4c4c2ed811500b61c2409d8d13078d03e6076815101f10436176931881f303e4ae88b43052e00340008115070a4c4c0de82ed05e20cec0868195161903e6ae88b4301f22bc445f930932050546ae88b4301da0a5c369800d0e1a1c244ce93cd2d02064c00a803d27ea02e43e38d130d0a09944ad40ed801a0004327898b14720544ae8931f1686260c07680ef0e124f34b408a5f007a266c244851c82a328e40ef898b001a193c479813d0a66053c29c8b4301da09f41c2870d2c92264447e92bb3159053e00686b68153019c4c9813711924ccc04786d3001a02a431c84a51a8205260a4812a8153023c4648281026e1b4c00680010be64cc49a29333265604d45a1812b015104ee006863d0e1a17aa09bd561119104ce165829d279a0bf4a268433305d04be5a98b4716a204ae1428426811f2324ab080671192023c169817f001a00d49eb96631686264c09585ed09761b7c77b80748257019c464808f006a4f5cb318b4313260034000933126324cac09a82730152308408ec7cd097619a41c288d912ca252434584c90ab502a625280a90fc103e607c84a6812711fc02d8578811f))) (q (ReplayFast.packedGroup 6 0x53a400682a1201e0afc3c693bd2c4a168ca6e84431c4630aa024c8150b0d009e54a80190c8201d4169817f00b6009c02487e880b70064320807505a605fc49a94e924e61784a4282a1008a039c2b2848e804f00342f9808d00321904431800101e601d400384c300b616dc01387c111a61f645a1405b898600643208863000203cc003800d0296016c37b85f3004a240c2c6809f00b21284989898f057a064caa293fd271d016e00c86410dee2a5400685f300ea218c169817f000e000444a889125fe228c02d87e90296023469f84e929d2130cc81800f16861f5c438405b8032190403a8a9505a605fc024c07f0091009e00c87150c821bdc54a800d0be601d43e08b4d1686640c2614019800e0034000802710c617cc02f807500c2006444880851146130c1ed95b50f421fa200cc065000e0064013805b050e018402f8075001a17cc25f8001004a01646c581450fd22d0c9db92650886192cba54065800e0064013805b050e018402f8075152a0b4c0bf800d00ca0a740be84c3010a362c3f48039145e499427c80dd0b921764a3682d8810b009c0ef800700320a1c02f86f70cce00342f984bf0002009444a888d25fe637ca5982bd2626163422e803f22a6044c437406580c20064003802700be01d400685f310c60004012805516860ae40a285c707b656d444887e909d2228c3c140618032009c02d805f0dee16dc36a800700ea0b4c0bf84bf001a000404084c300c22d0c221829d02fa01940228ca92f160c8415f83ea80cb009c0038019097e16dc000805f0dee1b5404084c300c22d0c14e803b050e218c2c6849b012a2f6a030c02700be1bdc00685f3000e006425f8001004a051476a85c7057a223498989152dde163202fc02700b62a5400c8007001a17cc169817f097e0004b4093cd1dee55544ce9487008216dc0c9828700be02042618ad3049604cc04180891685017e02d82d3004e05fc54a91b708923bdc2db93cd0082005400d94872aaa0b2c00c800700aa003436986e7060a04c4440823904a2573459584c31bfe0cbc14a405b804e01260078870804f016c05882d302fe1e34bcd83cf009264fc03094dd01fa0d0c22480270496606a013c00d00b602c4169817f009201843c680fd057e537422483cf2f3664fc02f80272462019400d809b00d60214a1884fd017a02ec5a2838107de0ba41788c8c810b29acc74987480cb016c02f878d001a0b4c0bf804900c202c407e85b9057e53742248343079e5e6cc9f8039004e48c400c800700aa00046ff80210fea0a1c15c89df0eae48fc32a81110c1e0bf418380c700ca119c26881d880c3016c02f8027001a0182024c05f00b6009c0068061010a02ac02f805b079e006404380e105a605fc3c680b129ba0d0c2be921f2f36001c25f8001004a003433386d7011e595c3e2805701260124b7f962301da14cc15e98ab218d01260038055001a0124000408580be487cbcd801901720212055c05f00b6487c47f83cf2f3602c4169817f0f1a02aca6e87a306ae30ac0838a5b1c8502ae02f805b243e5e6c013801906860d1404380ab0173001c25f800d0002493c88392990cf64a3a055c78d0c0a0f3c0588007097e0154006800101c2023c2c087c501260ebc024d07500921ee48784093801a000488b8c8b213d023e33382d302fe001c00092ad212e4964b1180ed199a475c15e98ab00ad021e02f805b079e5e6c0138019000e038496092b119ee428a042c05b004e4a7202fc05b004e017c94e805f00b6166401380b105a605fc3c6808502ee571473194dc810b006402d802700be50542cc94a3079e5e6c0d4800700aa00341698669010a038496090a3073205f412b878f02960a1c0438ab2810b001c02b80e1258237b4851405f8032199c02d94a30da616641e7921f00be02140478007097e0004012829b0102024c9e287c701c1024e169817f000e00340a284a31afe2654860408f80be003402d80b1057e166490f82d302fe06a43c6800700aa021c70d80570cbe5372042c05f243e5e6c930405f80b6505400c805f0a56000401f845d0cce528c3698599079e487cbcd80b105a605fc3c68e5b010a00e407e80ca810b0b4c0bf878d000e12fc00680e1222e427c72d814b19f2511c03394dd00ae16f4042405f801a016c05882bf282a11f4a5186d30b32487c3c680272f3618141e78007003212fc00096ef2dfe17a448b891d0a5e223c9cb887909664cdc1e1879b00be03843c78471011e488c31b8c5b00ae16f411c810f02fa2a6a047c001000e00940068657203d017e00096ef122e223c0008007004a003432b908c80b7003c8be8019011e003c02d921f2f36017cbcd800d2e8e024c3d18b29068600543bb4093800e487c04980570f1a5e6c302800101564644070878f2c4617a41439131053a2ffa055d21f22c5024e00690b50002001c01281450b8e22549d7847101c10246a508015058e5e6c233846b09a2024c80782092675023e007919500b7487c02d40198032487c4c940199326016c3c6929b00020b4c047817f0162498c72f92c529ba121cbcd8449079e181400c92bf01c248c448e891b0bd21b743c78879125218cc31b85bd0486478467595fb18f63384274804d104a14b200cc019257d023e007919280b7009cbcd805a811305141c281670231020e61088ca80cf) (q (ReplayFast.packedGroup 6 0x1e6caaa8493290e363403c8545057e12cc339860300f6508c18a830f0626032406281d100c101ee003862918b2380a03cc007000a577ca4d4077800e4bf433684dd0abe577c3518dd70b4600146e84075867a0984bf240678f121e1c62c81e11cdd017e003800100be451c032c0711f79017e003805f0712479c7c4813d1ee501860039609056a0fbc646405b983a016a02fc61509a2084a02dc00718a2485a02ac0072172485a028c0072332400c03b9218809327840248829103a20dc6434049809220944188ce88093320c40b8c84808f001c2854029940e282450889fd3262283a013ca8f155a01444d64023800e08ac32293a6801f003c00cc0072401003e01b917c801b1bac37092a68013001c004800d1fda00640bd800e8033001c004800d1fda4c7c84780192e164424915814124062bf402e91df00460c641364019801a3fb403d8009800e0024007d17f006e480a004c00d1fda5c44884800901c64a82006c007005a480a004c007252214cc901932b211e050c9a2922b05220472003c027243e0024927800f000200fc22e8009000e00a425e805f001a019c883400f8012003c014854700b6474a004c027001a006400780b1057e00a42a3800700be052c05192e308fa4bec2be871b0002009402a80f309de00240c781c3039e0a94034973d007a08e4029841911060c5c6b640098052017c277800101e6009c00780b105a605fc2a38007001a052c051801925c611f43c6871b25f600940248d3f0012018444280530472011c4a48897291609cc183844903a2537461589b6808f006401392e308fa00a402f84ef000203cc97d857d00c2249c296800f0c820f3c9188007001a052c38d80470aad018602f800101e600a42778007001a052c02480ad062e009c00c800f079e4bec2be88911286522c2ab827301c21efc3e4979f00ad0126014805f09de0004079800f0032009c32083cf2462001c006814b25c611f497d857d0e36228c4508943126e155c29680479ce60382007c02900be009c00c92fb0afa001c0068001001e42d4023897109de228c4a1819e808f00a40068007001e42d42998027003212f4320800123065e6c90f917f119a457a014c05f0032009c97d800100521664024804701de45f2023c04900ca009c3c680190c8200a497d8599008e181402f80a302065d1c9188007001a052c38d8061001e26fc4e089c70d5e460a030c0610092009c00c92fb00521c6c0328599008e0b7447f878d0c82181402f80a302065d1c918800700aa0034000856d0ade061c0488399054a5df4ba4930d01a20f64177840b03de4a8a030c0490032009c01492fb0b325d1c003800100e24612024c02700324bec014871b00ca166402382dd11fe1e34320860500be028c08197472462001c02a800d000203cc030856d0ade061c04882a52efa0afcba4930d14c6298402481f505de5b0a030c05f000203cc013801900524bec2cc804700ca1e3432086050146040cba39231000e00340a5871b001e26fc4e089c70d5e4652014c029001e461a014d28f004e006401482a50e365cf4032878d00c20f3c98d86410c0a038492c92b131aa4ab2014c019004e19041e79231001a02c415f8065000e017c0a580a30e3601540c7807900fe00a498e950f00ea19fa03fc027079e038203cc00d00be028c0038055031e016c013801901620afc1e782d302fe1e343d794c927025b649b587f31ba21cd41c594dd089212e202dc02700320f3c169817f00be028c38d94e90b96016cb7b4065af36009a02fc00f003219040008007004a003402f8065216a011c03f84bd129a14cc8ca916300f2071203fc065001e45f40078065008e009c3c680190e3619048c39747206e46548b1919700725e6c594860531aa4642023c0270f1a006438d92e325f619040068425008d0196013979b05a605fc02f8061004e00641e7871b294602c43c692fb0c8218140328449088607440e781c9263a097ca6e806d00d21cd415e801b002a0cac064807e80cb0b4c0bf805f0032009c32083cf24621c6ca5180b10f1a019412f87a329ba0c1c39a873f01c20a945eb406580be0184013878d00321904302800d01620afc1e7871b068a0194ae6931b06de021415283eb02ea03848519075213e6354846408585a605fc00c80850cde19c40448931010d0226013800d003202c415f83cf0e36528c02f800700aa063c0448957099d02160138019079e1c6ca51800d096618bc04280871042022601380190e36528c006800700aa23ac0c780b1057e0f3c0688dd4810f009c00c92fb0072033406781c328950216013801909661c6c97180871bad01961a282d302fe018400c802725c61e343208605079e1c6ca51800d060a5af415e8065096619fc317807f010a021e22f84e5126101fe00c80270e360004003802500aa00340c788eb15aa4264810807f0151021600c80270e360c1c1a2878d079e02c407e943107021a8418b80d103e501fe25e8ed480cb009c00c871b060e0b4c0bf866f0ce21a5c9f58019004e003405882bf079e1c6ca51800700aa063c47580652a1e01d6728805680cb009c00c871b060e1a6434b83cf0162084c06890a680c3487c013405f8032009c15082d3001e05fc38d92fb29d2172c16e87af00b653241e78db51bb240da02dc02700324bec38d82dd0bc2) (ReplayFast.packedGroup 6 0x11ac268970900ee1e4c0f092170056012e02a807327f60b547b7402b800e000415a893d04ba5dac11782e5161d008e00380170002040c011856d0ac615bc2cb95fb08ca590c97e82b5127a126426888ff04ba012c00480bf23be1e7c02996bb072627f40f88a0880474bdc00380170322379c1cc85a30e16204408181350002008c11c825d1a5a261431481eb107657ec23e84932dc654c4a439389272a017c015827300a2498401f80851ff5017e003809a8057002402980d500a1008e0038017032206246f385a30e16040c35680010046036cb5d8851108e00ac08f83d1042a24f4025800900a60bea025c007127a040c000804b2bd61ba44ee404b800e00043008aeb0dd608ba015c0070322062406d96bb0b46214401584b30cca211c1cc8103026a00041f68273056a00ec41d95fb0a4a54e424998d103ba2ecc035835b057a012c0da860115d609143758b3716ba2ea45d58b4b07ea06dc3e5922c8097001c004824700a607a416f8fba8057001c2a0812307da0ad4afd876b09fd008e0038103002e06242d1870b0322379c0118c2b2a6220443568001009611a424994870c0631640048053004e01d4292801d00560c846e04027800e0ad449e802723bd012e003803b08c20ad449e8b690012477c029802793ba28345048a0b2ed609040434023800e005cafd964308d623fc00a806b00d20ad449e81210f3e12cc58e8008802f001c00080610b3a1c2c2cb80172bf61194b21943108d6126447f8103002a0974a43806b00d2027c15a893d0112183c3c486c30c0622ac19b84b30e9e5b74220812907e221443cf8484802f001c030870b0b3a00040258017007242ec31a89d90f121e143148c590795005e003804b0cda01842cb870b0b3a0004081805f09325c1431a83ad056a24f400b80150046198c01380db0a0e21441f983368047001cb7a8dc500de008c1be88470df20962037c007329208e4336893d056a182408184b110221ab4000865b0d8617dc037825901160d6c1ba9549073201fc3008a0d1412021c505407f820601fc4ff8a0b05b627ea03fc10300022bac03f80f701e62804243902e80ff000403f8aa50122035c0a982a681233e44819815922f501fe00388110e0a2ce45dd8bf7179e170c07d405f800e01842ce8103009619b433986750b2e1c2c40886ad000201fc24984612dea521c301805f2dc609841ba835b0122512404dc01f0127026c3004091800e0244049801f0137121404cc0730695024e0048053153a0b944e04091800e18044e189bd1382007c043c75917e5017ea43859718561674081870b0002022403a8091010e1dc442087f710a221643678619306a017c0619550810f024c62c800900a6021c0284093800e036c30c8601010e06d40284091800e204419b9449073231640da80db2d76211c3008aeb0dd6091459b8b5d172e152c5d58763014a4a4a044c007056a24f4307944918b206d406d850710a2024c575407f800e16740818597000220ec15a893d04ba009c19b944916d2036c283885107e5014e07b80f32071012e00384b309ba14bc030870b1342577427485970b3a15f400084d725ee521cb1e847d08c21134061854300fe13f485d80990ea60d6404d80b5013e0ad449e809501120244557851f0f7e012c029409f800e341cb228ab68137001c12e932f272a576a04ac00725c9024600389a1290e577423090bb06b211f4274857d000202240488621265e041405a80930f7e21043648ba1007a014e003800123ce12ec2a98943110a02547dd802500e2011c029409580e601f47ca4093800e19e415a83b507e6015a048c0070cf203241918497056e0c6caf54089800e19e407480c906de0c8c24b82b7063601346448b1880ff001c22680c32dea521c26e95dd10220004081953115de58ac27f98950c061cf43aa87790ed621343659551070208e412e807f007a556413980892892007c3008aeb0dd6024463a8c3b1972335428d80fa81231fec0d9808f80e63e5200fc01f15022a143068a7a803f007c0754089820600040448c4d00a226f44e0861f13850226042808706960a9c7c84087937a270433e89c4810b001c166839c80ff01a4093812903fa0fc4088805680c30184268846908ca005401c806b0d7a12cc2af810b0b4656eca404061800e000403095fb08ca590ca18846b093223fc00a825d290e52846c6807f022e1bc42cc82b5127a183c04287390ce61e6cb86973b0f3e0f84b568ff2810b625430198a12db231643cf800880ff001ca508d8d00d223fc2d195bb0392071c15f8079312a19b415a893d0c1e2a44475879f0a0e0faa03cc673235d019e3a3867531290186030873f0e961d1c33a8a930966042c68687b700722e9431a83b90c050186003807700f2168c27b806109325c142568691067a0d2412c942880c3001c3c9970900ce1a441878311067a0d1c22c8d8d069209845a4806080cf001c1a286291aae019a03ac00700e901e6003807900ee1e4c2cc84d72aaa4bdca43963d2a6230ac23097091b1a6254208807f00ea001caaa82bf290e46dc1a18085056e0c8421a83ee810b001c1a182bf042e007403481c901a20fc490b8415247e0c6c32a82e080ff001c000825d056a24f403f860f07c2105203fc0e903a2149c3984079800e01dc932803909ea13f42d184690c6a)))) (q (q (ReplayFast.packedGroup 6 0x1af4035955912160124025921680eb001c1ba8987056e012432a923e80c3001c00b802309b205cc682805100c200ecafd8075236e02144a29557056e11bc192836d2a1656ecc1c81db1526063a03ac00700c200041ab83451e8201d2042c0610076008c9fd801709a633acafd84d902e63414aaa91b7064210fc10c953909e260d40f2806900d60afc0df8a930d7a0fbc68d8dd080eb005c01184d500a20402030c007002e3414028893d000e008c00b84d327f65554682805100ea5aec988931d2db207640cd82bf00c101d6003801709a6014401193fb21ba23fc26c81732aaa36346828001010a02240708075056a2fc203ac0072aaa36346828d7914da2a5c5c98b13130e207c03a4089800e00040448513012220746bc8b868123001c90b976b00e602445bf4089800e000404492172ed601cc5cc80919c72402a044c007290e00047ba8d79236e2c6c5d783430576209421a8b5e810b0144037800080eb0f7c5ab406f800e3fac039920080bf0d2403a405b800e0e0a014c03b134d008e0038051002e134c00093a51a0a437402f8029286213f4c9f8b45010e008cbd286430092016a011c0871a0a50c427e8b45327e521c0008023009a001c47f8485000e03dc0378049010a2f6422c83750a5214545c240879ca62a240364085800e01243038bd92d1101be00382d68047001c03781d5010a27b44c2826106ea3634011406f800e00042428007000202148f38a7514de29dc313923501a601c4bf74029800e005c2698d05274a135402880010206021c03793172d7633ac3d196d9067e363415a893d00522772037c0070002005c26980511a0a4374043810300be23fc9d2948709aa1ab403795311856180c0b1808514e229d453780890c1a1d640c48191017e030c1cc8791012207ac15a893d00ed024600385ad0b8a25444a9895510fe253c184840302be289a042c007010a479a044c9bb14e229d4537860d289102162c080e080df001c037800080bf001c00b84d321ba23fc68293a500a20004932810300be0214afd857b2db20ad449e807e810b000400b84d300a2499404384d5274a11840424087800e024a042c1030002021c7ca80851fd5021e003800100e601c48a2408580fa001c0d08fbc80ff001c049807680f702640b14077800e281c5068a050a26121202fc00724ca005c68293a509b20144269805f0a7e5cec0b8809d0d761af422b82b7063601ac00a801d08d62ca410d8571184e277c636405f800e4994081801709a6437447f93a509b20144000805f08d60054034808b0f4601be52d848480bf05cc2b3806e80a3005c01a84d92c3e4cc40b9805100be159cabc806f8e5250241ab8351034d017e0039331002e4e9498c80512d3a587c47884d918ca1b046a6802280a3001c998961f11e2005c9d284d918ca1b0407183c102c24ccc9a2932b15422184a4094090382008e02480e0802f001c00b80e311e2587c99892f709a215b401183c1268a073caaa93fb19d62a841e44023800e005c998961f0ada23c4268948725ee365498c803501c6168c01182b300ea2a8402880c72b0201e402f801d2a722d644c28629177a21949c680b280bf001cac0961f00d21ddc04583571ac6634442480b280a3001c00b80e311e24c646ca961f26624bdca4380230ada0acc550800f0b46134401a8001020654c40c5860305c600ac11c8051036a48440da856d09d20b7c42696af0d9e086415e81dd00be01f48c4405f8afa4afc8c884eb00ad01460038601048a014a015c8f102064cc4b0f856d09a2038c000802b267e0cc40008d9511e21344998961f0ada040c028801f00be01f481c405f9aa24cc409a931904e6038c2be879d11064afc8c892ad03f2015a028c0070c02007c908402b800e0144300802b13ed014602881b513de27cc4fb807d0cfa4662028caeb00a603dc0798c590dd640b406d96bb181d008e003856d09a20004993968d02da0f741f483e3020654c412e86030046009c0158b2705be0af457582af00122e3429d917c8057001c30081b513de34cc4f94027800e35e40004023800e008cbb58601036a29fcca68a308047001c5d489f716c20b9430040178046499402885a3002e04d42be80271a0e4bf455b82730a5e1efc01580011f2a001c03e8fba8057001c000853d23cd009e003802324ca01442d18811007211a4a4384d1092650c431a8017018e030409a857d0d5a00040158859109a036c02f816908820f7403c8261042a180cc4a8c5900120f2c01389d901ee36da02fc00717b200e431a92650002237c2288d45056e0c6c19e89d90966025429795eb090a479c02680f71f2a14f458a867d163100ae003802324ca01442d1803908d2521ca18849309a218d400b80c70056017c3c296e310a2211cc6889d9067e12ccc4a844d0246025405a891300c30ad4215405f804600e431a846909a2521c0158493286213f4932801700be1ebc3fb816900f2180c03d893080bf001c01180390c6a11a426894870056499402885a3002e50c406380c11a6221949c688031262276403c84b302d2030c09082b706b201a4aac972e805705fc03a802a80a3001c011803908d2134431a80172862031c27e926502ea073caaa93fb071e3634c9f8077168a0adc6464023800e005c0008023039e55549fd81c325ee3634034801508d2) (q (ReplayFast.packedGroup 6 0x44d489b8761225101262488b8d22ce467c014851b120500360038037007a0004bb5825d002e002c02484d100de038c0068055172e44b42e091808093000400b90dd007a01cc4788fa71f9e09d47f8403d807a4374930403d8002005c01e804900e6017680286db0dca400c8038c0911d1012600080e300aa01f40244055800e038c1e04049a3361b6c8cc403d800e002c000825d2ed60024243803d09a201f40398ffb2662464400b859d039e48c40708e1f11c500f64788469002a00e403e807300d23dac7cb81c713cd002e00380170002135426c847d0932124c369823500161e2c3c28629007a015402e976b00920024536807300fa353c03f8db8809301f403980770092398a03bc7850f1638540428a6c80bb001c6f08df51bf6371cb118df880ab001c01e84d50932002c314801709b2124c11a86d308fa000407180551bc237d46fd95f3009100f600384d50932002c31487870f0a0d541a884d9002e00ec01e88110e4e34a403b83bb00b900f600395fb09aa126400586290f0a0d5c3c5801709b2124c11a86d308fa000401e92171bc237d46f58dfb0e2e17a46fc866701da0af403595392caa01240268a6714e2144c541403d800e57ec26a8499001618a400b84d9092608d4369847d000200f4122807d00e602140248d5500fe36fa042cda1067201fe999932b185501263c580290bd22e2c5c085131c8500f600395fb0076135424c800b0c521e1c3c2873f09b2005c0008e6f0e2e01cc6a793312d1a2f246a980908017135424c801709b2124c23e80010016038c38b9231007a0154024807f002e136400584d508fa126424980e30e2e48c401e805500920004031c073201a307c7ec4055800e1c5c11a86d300020974bb5806300fe0154039900d1fb2081c01485e90a522e2a03fc073200d018e00086d3009601bc000976b00e600047e9878f00523ffa025c0731ff500f6003801709aa136400587172462126490b8049007a4842024c0070016135424c801709b2124c11a81732bf6046c38b80630076012c04885df00ee080c34f804300922f641dd4077800e0222025c007002e136400580850e2e135424c806300762614114804b272a0eecaac805d8d3e012201ec00b000e005c26c84d50932124c38b8027242e1b4c23e80012402001c8f980070f1e4854014cc9b2ddd008601089ec8047148428a8b748043120c4f4401d800e1462005c00709aa1264005825d002e13643938493046a000400e8015006a00e423094a100d234a449e82b529860d040109399109e008cb5d80988047001c4279399056a24f41c783290855008600380d9001205545fa8b1b0c1a2c5a00ec007002e021426a84990016097426c872702e6124c000846b133200741599319063600840218023067e0e3c168806d005200f402b848500ba215cc17864314d201dc28a94f880bb001c000848500ba309c29380c700ee183c0268bcd073e2c3202ec381115a0e9201ec00706360accb5d9399007900a6003831b056605cc21d80292d7600f6427842a8053001c159825d00ae00a40df8381018e309a014c1db2caa0e92011d8d106b22f6401180290f5e2f24a924021800e0acc98c831b002e021426a849308d6266424c825d000201a40358d29045a0d0401098d1016e137c06f860f0052066c0509265182500760038017010a1354249846b13321264005825d09b21c9c00e806900d634a411683410042634405b80df00ba24f415a95c9005100760038017010a135424989990016126426c87270002010c049833f08820b44036803d003a025404d893d056a02643bc85271b9a0b0403f409b800e4cc41e0816d1241025600396bb0ed6026415a83bf1b9900f60038043002e135424c800b010a124c4cc8093067e0b4403684d90e4e110401e847d24ca4c9c19182b5012a213c04cd7530809025600382b5127a0c8c220825d00020e0407480ff090a479c04a833300e201f42c18beb1f3d024e003808504ba1364393817331a20d645ec8023003a4c9c49e82b500524ed40ba81d68053001c000810900ee12140268b1b0a522c4a011cbd9013100760038b2f0ee23732005c007002e135424c84d90e4e05cc01d95fb00460074042802931a2024419380930016010ca27835907ae0f9404cd7d310ce106c03640938bbe137c62f80a08123001c10c953903c500a60038341064254e4694401d800e008cafd803b09aa126400b84d9092608d40b9801d010a00a402e82b701133364a278d28805300a4a50885d2a710216003835280530d640218c0d046e037c3d8401d800e008cafd803b002e135424c84d90e4e124c11a8173068234a400e9539289e2d640148779056e4cc4b348867055a01d625997fd0d71008e00395fb0076005c26a849909b21c9c6968985267e08a49ca826106ea008c0259559056e211400393312bf6005c26a849909b21c9c5e48a3310cd01868ac918d084e467a028d16722c2109c8a6404b800e08a400b8d288047001c99f898509b21c9c1a0837506de0dec694801b2ab2008c003892118be5edca98810b0462203c3b888668047001c2ac81db1bfe0fa40858dde802f001c000801709a6014401184d52aaa4fec26c94871a0a36340b9806104ba4c6c6968629265e4e54130803b2bf64c541ba819b03b6037c39482bf00ea37fc08594810966) (ReplayFast.packedGroup 6 0x82499793a7007a4c647c68f971f3201344d1804b1f2501367cb8f9b14aa3e42025c0071f120a4c60f804f1f361f1423a4025800e0064022800b00864d24233877509aa135c000804b0bc200f4012931911325a34108804d06a236e46cb8dbd1b6235146cf838f048a1d12026c4d509ae0064022800b00864d2402584670eea178401e8025113201642598503000e135c00c80450016010c9a4804b09aa119c3ba85e1007a00949988135263209ccb4688990ba201044cc86d30e4e19dc42d874909fe003c9949581216a0144026806080b3135c00c80450016010c9a4804b09aa119c3ba85e1007a00949988135263209ccb4688990ba201044cc81730da6541485a818b00a24ca428185a3001e018442d804d94aa46248cc814922a9009600080030049012e00c80450016010c9a484670eea135426b80010006011c34784b30abe012c7c68f971f2612245b585e91f361c04385803d1f323e743e28b7080971354005877509ae1a3c259855f09ba038c535854500161dd434784b309ba269200cc00b08ce1dd426a84d700d2006434784b30abe00ac0719331295e0484317402b8002000c7ca401989ae119c00c800b00d658cc034877509aa000400185e1005600f4012cd2f004900f642a856b168900ae98c9331040a33f2012c00b0bc2349c0b9800100063e347cb801b1f3212245b88b6b0bd23e6c4d1870b1bee3e4a00cc00700d25284005877502e60004001862904522a1c104820b1a5a098410085d126320dd426f80df0ea605bc1f987bb0caa3e2a001c07300050016003822912ba1944997879e800700640028027000e4bdc86e800b27f6485c7138def005200942be8581241237c49088d9d0302435402b81450005009600392f721ba002ca4388ff27f64c347139217005255546f785bd004a135426c845f0da6296c024878f196237c48db80fd0cd20a1c1b8905b014e30d2012c0070b32484400384bf1bde009400586e71be2482404080af02ba05648d6814700ae416c2e884ed21a900a60039212800b00640028027800e4512002c0070016001400f85d52425007e003801f1812484a00fc00721ba00740059217242247cc9098d810f1e1b742f08027005100760039214800b001c90a8007097e19e4012800b0b7a199c00290dd003a50542cc94a30582500422f86d300ae0a1c3438965112e016409a81450aea433486b852f2dfd0076003800521ba002c2de801d0b3a13643699209097e0094b2b8057088e13c4003921123e619ec86a401d800e485c008967b12b624540ab4011800e4822002c007001616f424c970500221354a0a92170afa482400387c52cf6258498289191be246b486a8299000a329482d401980e6006200dc007072d005e2878b7c801b001c4f48b7900a6180437082268017002c24c846509ae1c7431a801500d6005c0068007294250cc1198d28801b001c07a93f88017001c00580170002437412d800d007620ecafd84d1007a007462c8d2d130a18a4114939504c20dd4997801f003600ac30085990b3a042c90b80d12c12532415595591a5100ae003801b0016003441d84d1007a005c86e825b007657ec00e8c5904524cbc1308375130a4994025859d242e03443d796091596532200dc0070056002c006883b09a200f400b90dd04b600ecafd801d18b234b4000801b275a007c03d804b800e002c006883b09a200f400b90dd04b600ecafd801d18b234b49d6822904c20dd4314898500be499427e85a3009621943d789310b9e2484bdb828c8097203c3da8074803b5aec99f8090803700ac01e800d2bf6002c41d84d10076005c86e825b0b32167400e8ceb18b208a40038d2d0c5226149ca932f246200041c88d2900da006caac819b0386576c37184b30d561a640f0806280570034afd802b0096003a015c001007a091400695fb00164cc42b680e32d1a2a8400b90dd04b6012c026818b013a00aa026c007001a57ec02593310076005cac080c70476024402189851241012e00593310ada038c00b804c807b003400b95fb00160004024803d01c64cc42b6804b009b4cacb8886ab0dc612ca025c07d232100f6024804b00010076003859d03922f640348c0d07750036003800d2422001c00580650b2e167401e800d04ba005c86e825b00023164b5d885f10a201bca1896a331a206d41a18341067e0074993958101c6015c0d3806d2fae013460787071ad21f34329401d800e002c032859d007a097400b90dd04b63164b5d800d00de00e4a1896a331a20cfc03b834110a2217c882800714a2022c0b48af50562007421540778b5e032404b806880df001c00081030c0206d2032c007007a003412e801721ba096c005800100ca316470f96bb2e124c44c9f931d0f365b6423581b50e6e0054300806900d656ec0e196cd299e0ac42064065801a01260039210807b001c006825d002e437412d800b09a223c42348465007200f4b848625242100f600384d104ba096c000859d10b606c43128064801b001c12e801721ba096c005803d001a1344232862510b65c22006c007001a00dc01e80012ed6097400b90dd04b6002c0248c5900de528403582d106821e8c2ce808e80df001c00b90dd04b631640058015008611acc688593067e0b44593404981c6587cb7a805500921b84375919e80931244bb58b830092))) (q (ReplayFast.packedGroup 6 0x117cb4680e3154217442f1804d000a521c9a488ff2662625403386cf00420b3c01140118032000c0d480090a06002c0029319004e4cc401b800109a21c2c3608e1f0072007c0224009809a00dc00280330092003c0048001007e00649988135263209cc0718037001616f40148025003a0044b7786670d66061448f84a10492015a019c019009a00d401b80052af2003c0048049000200fc0058019263209cc07180370b7a00a4008c0111b0e007200cc03700660062026c00521b9003e00181a9001d00de01b8002806700cc0014007800e12a2025c007074d011e003813e808b001c1fe4043800e072a020c007041900f600390428077001c1df4039800e485a013c00712b9007e003969c802f001c3964015800e1bb2006c0070565002600391f2800b001c001800100e201f47dd93310932002c26a85d90baa5d042b692f70b921c0a001c00500060024b8280548013001c002800326324ccc9a2933101c6002c86e895d11fe005422f8009001a005c2ce84d1039e387c04387f502490036003800d001200140019331026a4cccb8893452656000400f80572412001c25d87cd004a1ee482d4025800e435200fc00d000a000c9988135263209cc9999711268a0004122805b222e015c00dc5330239003600380090016005422f90dd11fe000c98c895d01c6000400680170052091495f400d800e0024005801508be00140019333268a4cac99880e30002167426881cd039e387c04387f503c2101c1624009800e005423e800521ba000c0718001001616f4004801b27ee4fec369801f240a494c95382450019007e001800500364fdc36990dd266204d49999711268a007c90d924d025643b200fc00b0b7a0004002801508fa002400d93fb00064fdc3699333003e4cc409a9711268a003494a922f0256443200fc007004d006e00380050012005400580032632257499893332e224d1407180011c3e021c3fa801b09b21c9caaa9343004a007c013c2452401009671e83bd2551007e5c88b4f1762258c2ca401b800e1fd426881cf03c24aa490b86eb1c7a09145d44015800e001400193332e224cac99880e309aa135cba0859d03861b8ca048726800700040018feb000a005426a859d010e009448092f70016521c47f9555003e135c32494150002000c62280390036009a01cc00704ba082c4ae932f04c2178c5008375168a0c6c04c82672bfa01b43dd96ca804f2dbc5b98b670a1a2d943e18b7110260382012c007003e001400a84d50b3a021c00584d70c92505400080030e4e5c142ec864d0c762d146938feb004a001c7d4823d1f7500967e9848716de2dcc5b888130659007e0038005002a13542ce80870016135c32486d30002000c2de86790bc2148c2ea85ff19ea1a6c01288ff003e00247e7862b1fe1007e0008c4516de2dcc5b88b671026146c1034015800e001400080030016126400a80271f6e3efc00f85cd0bf64bf2013c007001600040018499002a0094002849311fe117c01390030012148c2ee8c090056389c02e4027800e002c0008003093200540128005092623fc22f847d0b7a009c29185dd1812389c07086f500563f3c0068ff08057005c2688038804f000400180151ff900960038001173a1784bf68fbe803738dc00cc0071f750056003800100063eec24c8001000638dc0038679000a124c47f800b08be126400a8019045209744c293a7265e09842f18a5b06ea16642ce84d10319006600a8005092623fc005845f0932000400180170b3a1344986808701c2006401c876f1265006600386ef0dce3ef200ac00100063faa006d0e92ddd0016002849909aa4bdc00585d50bb21724b82802b2e82226437f4005802a124c0008003004e006c0078019001600342f0845f11fe005c0128004804f001c00780190016005422f849300024c644ae88ff002e009c1229190803300542688019000e00340008003002a124c00585e111fe178c22f8025000a464401d803d22921b848cf403d800e00ec37586d5229500ee0038039048a451201ccb791706143c28689f316aa2e9a012c00704e64c641498f98803300040018f95001600342f0931926625a34139813500324c7cac090b5230e14cc8c99187023a015a010c6cf17f60b3c258950d00410066003800b001a4c64108895d2d1a4cc400a8493290e4d2447f84d10bc2178c22f84630206006403386cf17f60b3c01188ef0ade2ca4b4e80d103ce0b12011c5a3051a062c6848021804234c443295d7284500860038d4508a20cf4a114019a90e1e1c043884d108e202440183810316030c6d98358801b001c005801508be124c000804704ba00ac07193192662067453588ff22fa005c268800d077e00c415985a3020605b41ee83e307d2151403c8d310bca1cf43b488650702200c3628d89008201aa006c007002a002c22f8001008e0974249802b01c623fc8be801709a229ac18f8a330032040c006919b00a622d2006c00d232500660718030801b001c12e8001008e040c0d8800d0dd62e0c28789f2802f29b43b48b550042008c00b8b76802b001c00080030016135c00c8015006a00ec01c806b1f0e3e247cb801b150e3d6415e96331a4e3e342448b6b0bd23e6c380814d1f31006600384d702e6135400080030016119c3ba8019008a010c0209349133200943148523150e) (q (ReplayFast.packedGroup 4 0x46dc1a19711268a2d0c57e813500160084a439319006a0024000801104120df4234961f09361b8cb2c86bb0e5d002e00d800b0029004601288e10bda23b4008838501e6278a012c00b0be500760118003003a262c9a297112666020c5a1864f11e60e14c0088b11146218c4b880008047000c10e800e804302740de401f81c600ea009c0130085001e003800e803b00244c1401b80121f8200cc0090f010056004865880230914007c00300290026004801480170a1400d400985120a3c00080730029001600a802d1191000e007804d000a002c00c8009290e4d2498c80272662038c01b80030352000407b801d007600c4006810302da0fa402480790022557c205401d8006000407b804d000a002c00c8009290e4d2447f9319004e4cc401a80e3006e05fc0d4968d0422015c00f85031542008422f801109b200742d18787100221344238c612a7e3424024840b309e008c0d780250e0e0e8457b40258c5a185c58340238956116a00fc003000203dc004801926624c6401b800503524c7c40481030092387c01c801f007a1e3c5254021806e0064b46805700164c6410885e3009a00140049487269223fc013933101c6000c0d485031542117c015801109b2168c00e884d108e318443b804a803b000c0d4801909b2168c00580090a06) (ReplayFast.packedGroup 3 0x60014000800301c60012000c0030046001c02a8019094e00bc00e800f26624c6400f800d0d6a05b425d90b50a9a16a400084790b21000600c84a7005e02340ef845d0002011c01f86a92dce1e72003c023000608fc01180030356000c00e80070046002400c86a90d6a07dc601968d1685002600e8003268a5c4457e802116862a840048811001605cc0204009800e003c00497771c32167c62b8cc717aa005c21095b518e21b8c0e094088017000c57e81352e2200740039345168604bc8db83431542521c408843b0082002c0df81cd06fe4eec036400b8026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40318 : (runProg 6 (evenMask 217) (s40318,get4 s40318 0) p40318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h47 h68 h71 h85 h98 h102 h103 h108 h111
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s40318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3239,(R (R Z7030 u47 47) u111 111),(R u1 Z3 1)⟩,⟨Z913,Z4956,(R (R (R Z7668 u47 47) u108 108) u111 111),Z913⟩,⟨(R u27 Z1570 27),Z5502,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,Z6510,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z372 8),Z3351,(R (R Z7267 u47 47) u111 111),(R u8 Z372 8)⟩,⟨(R u21 Z1102 21),Z5047,(R (R Z7809 u47 47) u111 111),(R u21 Z1102 21)⟩,⟨Z1824,Z5749,Z1824,Z1824⟩,⟨Z2766,(R Z6719 u68 68),Z2766,Z2766⟩⟩,⟨⟨(R Z612 u68 68),Z3602,Z7375,(R Z612 u68 68)⟩,⟨(R Z1250 u72 72),Z5296,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2172,(R Z5986 u68 68),Z2172,Z2172⟩,⟨Z2888,(R (R (R Z6824 u47 47) u68 68) u111 111),Z2888,Z2888⟩⟩,⟨⟨Z715,Z3841,(R Z7471 u108 108),Z715⟩,⟨Z1446,Z5392,Z1446,Z1446⟩,⟨Z2447,Z6261,Z2447,Z2447⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6928,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3272,Z7184,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z941 27),Z4979,Z7701,(R u27 Z941 27)⟩,⟨Z1621,Z5591,Z1621,Z1621⟩,⟨Z2659,Z6594,Z2659,Z2659⟩⟩,⟨⟨Z455,Z3413,(R (R Z7284 u47 47) u111 111),Z455⟩,⟨Z1134,Z5086,(R Z7827 u108 108),Z1134⟩,⟨(R u37 Z1875 37),Z5783,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2797,(R Z6755 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z648,Z3661,Z7394,Z648⟩,⟨Z1344,Z5327,Z1344,Z1344⟩,⟨Z2236,(R Z6022 u68 68),Z2236,Z2236⟩,⟨Z2904,(R Z6855 u68 68),Z2904,Z2904⟩⟩,⟨⟨(R u71 Z758 71),Z3888,Z7488,(R u71 Z758 71)⟩,⟨Z1504,Z5409,Z1504,Z1504⟩,⟨(R (R Z2483 u108 108) u111 111),Z6316,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,⟨(R Z3102 u108 108),Z6948,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3293,Z7203,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,Z5004,Z7727,Z1003⟩,⟨Z1645,Z5644,Z1645,Z1645⟩,⟨Z2678,(R Z6630 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z498,Z3489,Z7311,Z498⟩,⟨(R u21 Z1163 21),Z5125,(R (R Z7844 u47 47) u111 111),(R u21 Z1163 21)⟩,⟨(R u37 Z1959 37),Z5844,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2841,(R (R (R Z6774 u47 47) u68 68) u111 111),Z2841,Z2841⟩⟩,⟨⟨Z677,Z3743,(R Z7427 u108 108),Z677⟩,⟨(R u91 Z1380 91),Z5353,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),Z6072,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2936 121),(R Z6873 u68 68),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z806,Z4917,(R (R Z7534 u47 47) u111 111),Z806⟩,⟨Z1520,Z5442,Z1520,Z1520⟩,⟨Z2554,Z6346,Z2554,Z2554⟩,⟨Z3167,Z6983,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3310,Z7236,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1040 u68 68),Z5027,(R (R Z7787 u47 47) u111 111),(R Z1040 u68 68)⟩,⟨(R u98 Z1753 98),Z5705,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2698,(R (R Z6682 u47 47) u111 111),Z2698,Z2698⟩⟩,⟨⟨(R u91 Z554 91),Z3546,Z7347,(R u91 Z554 91)⟩,⟨Z1219,Z5180,Z1219,Z1219⟩,⟨(R u121 Z2102 121),Z5867,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2866,(R Z6792 u68 68),Z2866,Z2866⟩⟩,⟨⟨Z699,Z3814,Z7455,Z699⟩,⟨(R u27 Z1397 27),Z5371,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2358,Z6192,Z2358,Z2358⟩,⟨(R u57 Z2953 57),Z6908,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4939,(R (R Z7558 u47 47) u111 111),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1542,Z5472,Z1542,Z1542⟩,⟨(R u98 Z2586 98),Z6460,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3198,Z7012,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3259,Z7034,(R u1 Z9 1)⟩,⟨Z922,Z4960,(R (R Z7673 u47 47) u111 111),Z922⟩,⟨(R u91 Z1580 91),Z5507,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2647,Z6518,Z2647,Z2647⟩⟩,⟨⟨Z406,Z3357,Z7271,Z406⟩,⟨Z1106,Z5053,Z7813,Z1106⟩,⟨Z1828,Z5761,Z1828,Z1828⟩,⟨Z2777,(R (R Z6724 u68 68) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3614,(R Z7379 u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5313,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2221 u108 108) u111 111),(R Z6000 u68 68),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨Z2892,(R (R Z6832 u68 68) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z719,Z3860,Z7475,Z719⟩,⟨Z1470,Z5397,Z1470,Z1470⟩,⟨Z2451,Z6270,Z2451,Z2451⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6934,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3276,Z7188,(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z4985,(R (R (R Z7713 u47 47) u108 108) u111 111),(R u91 Z970 91)⟩,⟨Z1628,Z5597,Z1628,Z1628⟩,⟨Z2663,Z6607,Z2663,Z2663⟩⟩,⟨⟨Z480,Z3420,Z7291,Z480⟩,⟨Z1138,Z5090,(R Z7831 u108 108),Z1138⟩,⟨(R u37 Z1882 37),Z5789,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2804 u102 102),(R (R (R Z6759 u47 47) u68 68) u111 111),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z660,Z3668,Z7402,Z660⟩,⟨Z1354,Z5337,Z1354,Z1354⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨Z2908,(R Z6859 u68 68),Z2908,Z2908⟩⟩,⟨⟨Z777,Z4904,(R Z7505 u108 108),Z777⟩,⟨Z1508,Z5413,Z1508,Z1508⟩,⟨(R Z2487 u108 108),Z6320,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R u57 Z3112 57),(R (R Z6954 u47 47) u111 111),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3297,(R Z7208 u108 108),(R u65 Z130 65)⟩,⟨Z1014,Z5008,Z7773,Z1014⟩,⟨Z1649,Z5650,Z1649,Z1649⟩,⟨Z2684,(R Z6646 u108 108),Z2684,Z2684⟩⟩,⟨⟨Z506,Z3496,Z7319,Z506⟩,⟨Z1183,Z5140,(R (R Z7848 u47 47) u111 111),Z1183⟩,⟨(R u8 Z2020 8),Z5849,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2853 u103 103),(R Z6778 u68 68),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z681,Z3749,Z7431,Z681⟩,⟨(R u91 Z1384 91),Z5357,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2330,(R (R Z6082 u47 47) u111 111),Z2330,Z2330⟩,⟨(R u121 Z2940 121),(R (R (R Z6877 u47 47) u68 68) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z813,Z4921,(R (R Z7541 u47 47) u111 111),Z813⟩,⟨Z1529,Z5452,Z1529,Z1529⟩,⟨(R u98 Z2570 98),Z6358,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3174,Z6989,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3314,(R (R Z7243 u47 47) u111 111),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5033,Z7791,(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5721,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6690,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z565,Z3569,Z7351,Z565⟩,⟨Z1228,Z5187,Z1228,Z1228⟩,⟨Z2117,Z5872,Z2117,Z2117⟩,⟨Z2871,(R Z6798 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z703,Z3820,Z7459,Z703⟩,⟨(R u27 Z1401 27),Z5376,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2365,Z6210,Z2365,Z2365⟩,⟨(R u121 Z2974 121),(R (R Z6912 u47 47) u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4943,(R (R Z7638 u47 47) u111 111),(R Z878 u85 85)⟩,⟨Z1546,Z5485,Z1546,Z1546⟩,⟨Z2600,Z6464,Z2600,Z2600⟩,⟨Z3202,(R Z7016 u108 108),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3264,Z7174,(R u1 Z17 1)⟩,⟨Z927,Z4965,(R (R Z7678 u47 47) u111 111),Z927⟩,⟨(R u91 Z1590 91),Z5538,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,Z6570,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z417 1),Z3375,(R Z7275 u108 108),(R u1 Z417 1)⟩,⟨Z1110,Z5075,(R Z7819 u108 108),Z1110⟩,⟨Z1838,Z5770,Z1838,Z1838⟩,⟨Z2781,(R Z6728 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z631,Z3619,Z7384,Z631⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5317,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2228,(R Z6006 u68 68),Z2228,Z2228⟩,⟨Z2896,(R Z6836 u68 68),Z2896,Z2896⟩⟩,⟨⟨Z723,Z3868,(R (R Z7479 u47 47) u111 111),Z723⟩,⟨(R Z1495 u85 85),Z5401,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2455,Z6290,Z2455,Z2455⟩,⟨Z3071,(R Z6939 u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3280,Z7194,(R u65 Z66 65)⟩,⟨(R u91 Z979 91),Z4989,(R (R Z7718 u47 47) u111 111),(R u91 Z979 91)⟩,⟨Z1632,Z5607,Z1632,Z1632⟩,⟨Z2667,Z6614,Z2667,Z2667⟩⟩,⟨⟨Z485,Z3445,(R Z7300 u108 108),Z485⟩,⟨(R Z1142 u85 85),Z5098,(R (R Z7835 u47 47) u111 111),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),Z5799,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2813,(R Z6764 u68 68),Z2813,Z2813⟩⟩,⟨⟨(R Z669 u69 69),Z3691,(R (R Z7406 u47 47) u111 111),(R Z669 u69 69)⟩,⟨Z1358,Z5341,Z1358,Z1358⟩,⟨(R u37 Z2284 37),Z6046,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2916 57),(R (R (R (R Z6864 u47 47) u68 68) u108 108) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4908,Z7513,(R u8 Z786 8)⟩,⟨Z1512,Z5417,Z1512,Z1512⟩,⟨(R u121 Z2519 121),Z6328,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u121 Z3137 121),Z6971,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z161,Z3302,Z7227,Z161⟩,⟨Z1026,Z5013,(R Z7778 u108 108),Z1026⟩,⟨Z1653,Z5667,Z1653,Z1653⟩,⟨Z2688,Z6660,Z2688,Z2688⟩⟩,⟨⟨Z510,Z3519,(R Z7336 u108 108),Z510⟩,⟨(R Z1196 u85 85),Z5146,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2054,Z5853,Z2054,Z2054⟩,⟨(R Z2858 u103 103),(R Z6784 u68 68),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z685,Z3775,Z7438,Z685⟩,⟨(R u91 Z1389 91),Z5362,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨(R u121 Z2944 121),(R Z6881 u68 68),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z822,Z4929,(R Z7546 u108 108),Z822⟩,⟨Z1534,Z5461,Z1534,Z1534⟩,⟨(R u98 Z2577 98),Z6378,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3181,Z7003,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u8 Z364 8),Z3319,Z7257,(R u8 Z364 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5037,(R Z7799 u108 108),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨(R u101 Z2734 101),Z6702,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z578,Z3575,(R (R Z7365 u47 47) u111 111),Z578⟩,⟨Z1234,Z5191,Z1234,Z1234⟩,⟨(R u98 Z2148 98),(R Z5965 u68 68),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2875,(R Z6803 u68 68),Z2875,Z2875⟩⟩,⟨⟨Z707,Z3825,(R (R Z7463 u47 47) u111 111),Z707⟩,⟨(R u91 Z1423 91),Z5380,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,Z6234,Z2374,Z2374⟩,⟨(R u121 Z2978 121),Z6917,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z898,Z4947,Z7654,Z898⟩,⟨Z1550,Z5491,Z1550,Z1550⟩,⟨Z2621,(R (R Z6476 u47 47) u111 111),Z2621,Z2621⟩,⟨Z3206,(R Z7020 u108 108),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3268,Z7180,(R u65 Z22 65)⟩,⟨Z933,Z4970,Z7682,Z933⟩,⟨(R u91 Z1597 91),Z5572,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2655,(R (R Z6582 u47 47) u111 111),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z3394,Z7279,(R u65 Z437 65)⟩,⟨Z1114,Z5082,(R (R (R Z7823 u47 47) u108 108) u111 111),Z1114⟩,⟨(R u98 Z1856 98),Z5776,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2788,(R Z6749 u68 68),Z2788,Z2788⟩⟩,⟨⟨(R Z642 u5 5),Z3645,(R (R Z7389 u47 47) u111 111),(R Z642 u5 5)⟩,⟨Z1324,Z5323,Z1324,Z1324⟩,⟨Z2232,(R Z6014 u68 68),Z2232,Z2232⟩,⟨Z2900,(R (R (R Z6851 u47 47) u68 68) u111 111),Z2900,Z2900⟩⟩,⟨⟨Z751,Z3879,Z7483,Z751⟩,⟨Z1500,Z5405,Z1500,Z1500⟩,⟨Z2476,Z6305,Z2476,Z2476⟩,⟨Z3096,Z6943,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3284,Z7198,(R u98 (R u65 Z70 65) 98)⟩,⟨Z989,Z4998,(R (R Z7723 u47 47) u111 111),Z989⟩,⟨Z1641,Z5638,Z1641,Z1641⟩,⟨Z2673,Z6620,Z2673,Z2673⟩⟩,⟨⟨Z491,Z3460,Z7304,Z491⟩,⟨(R Z1146 u85 85),Z5116,Z7839,(R Z1146 u85 85)⟩,⟨(R u37 Z1909 37),Z5824,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2833,(R Z6770 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z673,Z3727,Z7410,Z673⟩,⟨(R u27 Z1372 27),Z5349,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2299 u47 47),Z6060,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨(R u121 Z2932 121),(R (R (R Z6869 u47 47) u68 68) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4913,Z7519,(R u8 Z795 8)⟩,⟨Z1516,Z5436,Z1516,Z1516⟩,⟨(R u121 Z2532 121),Z6336,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u121 Z3144 121),Z6976,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3306,Z7232,(R Z272 u5 5)⟩,⟨(R Z1036 u68 68),Z5021,(R (R Z7782 u47 47) u111 111),(R Z1036 u68 68)⟩,⟨Z1657,Z5696,Z1657,Z1657⟩,⟨Z2693,(R (R Z6674 u47 47) u111 111),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z544 91),Z3525,Z7340,(R u91 Z544 91)⟩,⟨(R u8 Z1209 8),Z5176,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z5860,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2862,(R (R (R Z6788 u47 47) u68 68) u111 111),Z2862,Z2862⟩⟩,⟨⟨Z689,Z3799,Z7442,Z689⟩,⟨(R u91 Z1393 91),Z5367,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2353,Z6100,Z2353,Z2353⟩,⟨(R u57 Z2948 57),Z6902,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4935,Z7554,(R Z828 u72 72)⟩,⟨Z1538,Z5467,Z1538,Z1538⟩,⟨(R u98 Z2581 98),Z6398,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3193,Z7008,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3326,Z7262,(R u8 Z368 8)⟩,⟨(R u21 Z1098 21),Z5042,Z7805,(R u21 Z1098 21)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5743,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2753,(R Z6714 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z585,Z3593,Z7371,Z585⟩,⟨Z1242,Z5236,Z1242,Z1242⟩,⟨(R u98 Z2161 98),(R Z5974 u68 68),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2879,(R Z6820 u68 68),Z2879,Z2879⟩⟩,⟨⟨Z711,Z3830,Z7467,Z711⟩,⟨(R u91 Z1427 91),Z5386,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2380 u102 102),Z6250,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2982 121),Z6924,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z908,Z4951,(R (R Z7662 u47 47) u111 111),Z908⟩,⟨(R u27 Z1559 27),Z5496,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2630,Z6484,Z2630,Z2630⟩,⟨Z3210,Z7026,Z3210,Z3210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,Z7031,(R u1 Z5 1)⟩,⟨Z914,Z4957,(R Z7669 u108 108),Z914⟩,⟨(R u27 Z1571 27),Z5503,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,Z6512,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z373 8),Z3352,Z7268,(R u8 Z373 8)⟩,⟨(R u21 Z1103 21),Z5048,(R (R Z7810 u47 47) u111 111),(R u21 Z1103 21)⟩,⟨Z1825,Z5750,Z1825,Z1825⟩,⟨Z2774,(R Z6720 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3604,Z7376,(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1251 u72 72),Z5301,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2217 u108 108) u111 111),(R Z5994 u68 68),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨Z2889,(R Z6825 u68 68),Z2889,Z2889⟩⟩,⟨⟨Z716,Z3854,(R Z7472 u108 108),Z716⟩,⟨Z1447,Z5393,Z1447,Z1447⟩,⟨Z2448,Z6262,Z2448,Z2448⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6929,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3273,Z7185,Z35⟩,⟨(R u27 Z945 27),Z4980,Z7702,(R u27 Z945 27)⟩,⟨Z1622,Z5593,Z1622,Z1622⟩,⟨Z2660,Z6598,Z2660,Z2660⟩⟩,⟨⟨Z459,Z3415,(R (R Z7285 u47 47) u111 111),Z459⟩,⟨Z1135,Z5087,(R Z7828 u108 108),Z1135⟩,⟨(R u37 Z1876 37),Z5784,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2800 u102 102),(R Z6756 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z654,Z3663,Z7396,Z654⟩,⟨Z1345,Z5329,Z1345,Z1345⟩,⟨Z2239,(R Z6026 u68 68),Z2239,Z2239⟩,⟨Z2905,(R (R Z6856 u68 68) u108 108),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z761 71),Z4075,Z7501,(R u71 Z761 71)⟩,⟨Z1505,Z5410,Z1505,Z1505⟩,⟨(R (R Z2484 u108 108) u111 111),Z6317,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨(R Z3103 u108 108),Z6950,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3294,Z7204,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1005,Z5005,Z7770,Z1005⟩,⟨Z1646,Z5647,Z1646,Z1646⟩,⟨Z2681,(R (R (R Z6636 u47 47) u108 108) u111 111),Z2681,Z2681⟩⟩,⟨⟨Z499,Z3491,Z7312,Z499⟩,⟨(R Z1173 u7 7),Z5126,(R (R Z7845 u47 47) u111 111),(R Z1173 u7 7)⟩,⟨(R u37 Z1961 37),Z5845,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,(R Z6775 u68 68),Z2845,Z2845⟩⟩,⟨⟨Z678,Z3745,Z7428,Z678⟩,⟨(R u91 Z1381 91),Z5354,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R Z6074 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2937 121),(R (R (R Z6874 u47 47) u68 68) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z807,Z4918,Z7536,Z807⟩,⟨Z1521,Z5443,Z1521,Z1521⟩,⟨Z2559,Z6348,Z2559,Z2559⟩,⟨Z3168,Z6986,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3311,Z7239,(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1041 u68 68),Z5028,(R (R Z7788 u47 47) u111 111),(R Z1041 u68 68)⟩,⟨(R u98 Z1754 98),Z5706,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2699,(R (R Z6684 u47 47) u111 111),Z2699,Z2699⟩⟩,⟨⟨(R u91 Z555 91),Z3564,(R (R Z7348 u47 47) u111 111),(R u91 Z555 91)⟩,⟨(R u8 Z1220 8),Z5182,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2106 121),Z5869,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2867,(R Z6794 u68 68),Z2867,Z2867⟩⟩,⟨⟨Z700,Z3816,(R (R Z7456 u47 47) u111 111),Z700⟩,⟨(R u27 Z1398 27),Z5372,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2359,Z6198,Z2359,Z2359⟩,⟨(R u57 Z2955 57),Z6909,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4940,(R (R Z7560 u47 47) u111 111),(R u65 Z859 65)⟩,⟨Z1543,Z5473,Z1543,Z1543⟩,⟨(R u98 Z2587 98),Z6461,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3199,Z7013,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3260 u111 111),Z7035,(R u1 Z10 1)⟩,⟨Z924,Z4962,Z7674,Z924⟩,⟨(R u91 Z1584 91),Z5508,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2648,Z6520,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z408 1),Z3359,(R Z7272 u108 108),(R u1 Z408 1)⟩,⟨Z1107,Z5054,Z7815,Z1107⟩,⟨Z1835,Z5763,Z1835,Z1835⟩,⟨Z2778,(R Z6725 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3615,(R Z7380 u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5314,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2224,(R (R Z6002 u68 68) u108 108),Z2224,Z2224⟩,⟨Z2893,(R Z6833 u68 68),Z2893,Z2893⟩⟩,⟨⟨Z720,Z3861,Z7476,Z720⟩,⟨Z1476,Z5398,Z1476,Z1476⟩,⟨Z2452,(R (R Z6274 u47 47) u111 111),Z2452,Z2452⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6935,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3277,Z7190,(R u1 Z40 1)⟩,⟨(R u91 Z971 91),Z4986,(R Z7714 u108 108),(R u91 Z971 91)⟩,⟨Z1629,Z5601,Z1629,Z1629⟩,⟨Z2664,Z6608,Z2664,Z2664⟩⟩,⟨⟨Z481,Z3437,Z7293,Z481⟩,⟨Z1139,Z5091,(R Z7832 u108 108),Z1139⟩,⟨(R u37 Z1883 37),Z5790,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2805 u102 102),(R Z6760 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z665 u69 69),Z3670,Z7403,(R Z665 u69 69)⟩,⟨Z1355,Z5338,Z1355,Z1355⟩,⟨Z2243,Z6040,Z2243,Z2243⟩,⟨Z2909,(R Z6860 u68 68),Z2909,Z2909⟩⟩,⟨⟨(R u8 Z782 8),Z4905,Z7506,(R u8 Z782 8)⟩,⟨Z1509,Z5414,Z1509,Z1509⟩,⟨Z2488,(R Z6322 u108 108),Z2488,Z2488⟩,⟨(R u57 Z3118 57),Z6956,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3299,Z7209,(R u8 Z147 8)⟩,⟨Z1016,Z5009,Z7775,Z1016⟩,⟨Z1650,Z5651,Z1650,Z1650⟩,⟨Z2685,(R Z6650 u108 108),Z2685,Z2685⟩⟩,⟨⟨Z507,Z3510,Z7332,Z507⟩,⟨(R u71 Z1184 71),Z5141,Z7850,(R u71 Z1184 71)⟩,⟨(R u8 Z2021 8),Z5850,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R Z2855 u103 103),(R Z6779 u68 68),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z682,Z3756,Z7432,Z682⟩,⟨(R u91 Z1385 91),Z5359,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2333,(R (R Z6084 u47 47) u111 111),Z2333,Z2333⟩,⟨(R u121 Z2941 121),(R Z6878 u68 68),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z815,Z4922,Z7543,Z815⟩,⟨Z1530,Z5454,Z1530,Z1530⟩,⟨Z2571,Z6366,Z2571,Z2571⟩,⟨Z3176,Z6990,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3315,Z7244,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5034,Z7795,(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5728,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6694,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z567,Z3570,Z7362,Z567⟩,⟨Z1229,Z5188,Z1229,Z1229⟩,⟨Z2118,(R Z5954 u68 68),Z2118,Z2118⟩,⟨Z2872,(R (R Z6799 u68 68) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z704,Z3821,Z7460,Z704⟩,⟨(R u27 Z1403 27),Z5377,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,Z6222,Z2367,Z2367⟩,⟨(R u121 Z2975 121),Z6913,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z883,Z4944,Z7640,Z883⟩,⟨Z1547,Z5488,Z1547,Z1547⟩,⟨Z2606,(R Z6468 u108 108),Z2606,Z2606⟩,⟨Z3203,(R (R (R Z7017 u47 47) u108 108) u111 111),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3265,Z7176,(R (R u1 Z18 1) u5 5)⟩,⟨Z930,Z4966,(R (R Z7679 u47 47) u111 111),Z930⟩,⟨(R u91 Z1591 91),Z5540,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2652,Z6572,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z424 1),Z3376,(R Z7276 u108 108),(R u1 Z424 1)⟩,⟨Z1111,Z5076,(R Z7820 u108 108),Z1111⟩,⟨(R u98 Z1845 98),Z5771,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2783,(R Z6729 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z637,Z3620,Z7385,Z637⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5320,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2229,(R Z6007 u68 68),Z2229,Z2229⟩,⟨Z2897,(R Z6848 u68 68),Z2897,Z2897⟩⟩,⟨⟨Z724,Z3873,(R (R Z7480 u47 47) u111 111),Z724⟩,⟨Z1496,Z5402,Z1496,Z1496⟩,⟨(R Z2458 u47 47),Z6292,(R Z2458 u47 47),(R Z2458 u47 47)⟩,⟨Z3074,Z6940,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3281,(R Z7195 u108 108),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z4990,Z7719,(R u91 Z980 91)⟩,⟨Z1634,Z5612,Z1634,Z1634⟩,⟨Z2668,Z6617,Z2668,Z2668⟩⟩,⟨⟨Z486,Z3446,Z7301,Z486⟩,⟨(R Z1143 u85 85),Z5099,(R (R Z7836 u47 47) u111 111),(R Z1143 u85 85)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z5804,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2824,(R Z6765 u68 68),Z2824,Z2824⟩⟩,⟨⟨(R Z670 u69 69),Z3694,Z7407,(R Z670 u69 69)⟩,⟨(R u27 Z1363 27),Z5345,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2285 37),Z6054,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2929 57),(R (R Z6865 u68 68) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z789,Z4909,(R Z7515 u108 108),Z789⟩,⟨Z1513,Z5431,Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R (R Z6330 u47 47) u111 111),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u121 Z3138 121),Z6973,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z165,Z3303,Z7229,Z165⟩,⟨Z1028,Z5014,(R Z7779 u108 108),Z1028⟩,⟨Z1654,Z5670,Z1654,Z1654⟩,⟨Z2689,Z6662,Z2689,Z2689⟩⟩,⟨⟨Z511,Z3521,Z7337,Z511⟩,⟨Z1201,Z5151,Z1201,Z1201⟩,⟨(R (R Z2058 u102 102) u103 103),Z5854,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2859,(R Z6785 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z686,Z3783,(R (R Z7439 u47 47) u111 111),Z686⟩,⟨(R u91 Z1390 91),Z5364,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2350,Z6094,Z2350,Z2350⟩,⟨(R u121 Z2945 121),(R Z6882 u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4932,(R (R (R Z7547 u47 47) u108 108) u111 111),(R Z824 u72 72)⟩,⟨Z1535,Z5462,Z1535,Z1535⟩,⟨Z2578,(R (R Z6382 u47 47) u111 111),Z2578,Z2578⟩,⟨Z3186,(R (R Z7004 u47 47) u111 111),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u8 Z365 8),Z3321,Z7259,(R u8 Z365 8)⟩,⟨Z1095,Z5038,(R Z7800 u108 108),Z1095⟩,⟨Z1788,Z5737,Z1788,Z1788⟩,⟨(R u101 Z2738 101),Z6704,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z580,Z3579,Z7367,Z580⟩,⟨Z1236,Z5192,Z1236,Z1236⟩,⟨Z2150,(R Z5966 u68 68),Z2150,Z2150⟩,⟨Z2876,(R Z6804 u68 68),Z2876,Z2876⟩⟩,⟨⟨Z708,Z3826,Z7464,Z708⟩,⟨(R u91 Z1424 91),Z5381,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2376 u102 102),Z6238,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2979 121),Z6920,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z904,Z4948,(R (R Z7655 u47 47) u111 111),Z904⟩,⟨Z1552,Z5492,Z1552,Z1552⟩,⟨Z2623,Z6478,Z2623,Z2623⟩,⟨Z3207,(R Z7021 u108 108),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3269,(R Z7181 u108 108),(R u65 Z25 65)⟩,⟨Z934,Z4971,(R Z7698 u108 108),Z934⟩,⟨(R u91 Z1598 91),Z5574,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,(R (R Z6584 u47 47) u111 111),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z441 65),Z3397,Z7280,(R u65 Z441 65)⟩,⟨Z1115,Z5083,(R (R (R Z7824 u47 47) u108 108) u111 111),Z1115⟩,⟨(R (R Z1869 u68 68) u108 108),Z5779,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2790,(R Z6750 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R Z643 u5 5),Z3647,(R (R Z7390 u47 47) u111 111),(R Z643 u5 5)⟩,⟨Z1325,Z5324,Z1325,Z1325⟩,⟨Z2233,(R Z6016 u68 68),Z2233,Z2233⟩,⟨Z2901,(R Z6852 u68 68),Z2901,Z2901⟩⟩,⟨⟨(R u71 Z752 71),Z3880,Z7484,(R u71 Z752 71)⟩,⟨Z1501,Z5406,Z1501,Z1501⟩,⟨Z2477,Z6306,Z2477,Z2477⟩,⟨(R Z3099 u108 108),Z6944,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3290,Z7199,(R u98 (R u65 Z71 65) 98)⟩,⟨Z992,Z5000,(R (R Z7724 u47 47) u111 111),Z992⟩,⟨Z1642,Z5639,Z1642,Z1642⟩,⟨Z2674,Z6622,Z2674,Z2674⟩⟩,⟨⟨Z492,Z3469,Z7306,Z492⟩,⟨Z1147,Z5122,Z7840,Z1147⟩,⟨(R u37 Z1913 37),Z5825,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2834,(R Z6771 u68 68),Z2834,Z2834⟩⟩,⟨⟨Z674,Z3729,Z7423,Z674⟩,⟨(R u27 Z1377 27),Z5350,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z6066,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2933 121),(R Z6870 u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4914,Z7520,(R u8 Z797 8)⟩,⟨Z1517,Z5439,Z1517,Z1517⟩,⟨(R Z2537 u97 97),Z6338,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨(R u121 Z3149 121),(R (R Z6977 u47 47) u111 111),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3307,(R (R Z7233 u47 47) u111 111),(R (R Z294 u69 69) u72 72)⟩,⟨Z1037,Z5022,Z7783,Z1037⟩,⟨Z1658,Z5699,Z1658,Z1658⟩,⟨Z2694,(R (R Z6676 u47 47) u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u91 Z546 91),Z3536,Z7341,(R u91 Z546 91)⟩,⟨Z1210,Z5177,Z1210,Z1210⟩,⟨(R u121 Z2093 121),Z5861,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2863,(R Z6789 u68 68),Z2863,Z2863⟩⟩,⟨⟨Z690,Z3810,Z7443,Z690⟩,⟨Z1394,Z5368,Z1394,Z1394⟩,⟨Z2354,Z6174,Z2354,Z2354⟩,⟨(R u57 Z2949 57),Z6903,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4936,Z7555,(R Z829 u72 72)⟩,⟨Z1539,Z5468,Z1539,Z1539⟩,⟨(R u98 Z2583 98),Z6400,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3194,(R Z7009 u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3327,Z7263,(R u8 Z369 8)⟩,⟨(R u21 Z1099 21),Z5043,Z7806,(R u21 Z1099 21)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5744,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2754,(R Z6715 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z588,Z3596,(R (R Z7372 u47 47) u111 111),Z588⟩,⟨Z1245,Z5247,Z1245,Z1245⟩,⟨Z2162,(R Z5976 u68 68),Z2162,Z2162⟩,⟨Z2884,(R Z6821 u68 68),Z2884,Z2884⟩⟩,⟨⟨Z712,Z3832,(R Z7468 u108 108),Z712⟩,⟨(R u91 Z1428 91),Z5387,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2381 u102 102),Z6252,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z2998,(R Z6925 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z909,Z4952,Z7663,Z909⟩,⟨(R u27 Z1560 27),Z5498,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2632,Z6488,Z2632,Z2632⟩,⟨Z3211,(R (R Z7027 u47 47) u111 111),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3252,Z7032,(R u1 Z6 1)⟩,⟨Z916,Z4958,(R Z7670 u108 108),Z916⟩,⟨(R u27 Z1572 27),Z5504,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,(R (R Z6514 u47 47) u111 111),Z2645,Z2645⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z3353,Z7269,(R u8 (R Z374 u7 7) 8)⟩,⟨(R u21 Z1104 21),Z5051,(R (R Z7811 u47 47) u111 111),(R u21 Z1104 21)⟩,⟨Z1826,Z5751,Z1826,Z1826⟩,⟨Z2775,(R Z6722 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R Z614 u108 108),Z3610,(R Z7377 u108 108),(R Z614 u108 108)⟩,⟨(R Z1252 u72 72),Z5303,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z5996 u68 68),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z2890,(R Z6826 u68 68),Z2890,Z2890⟩⟩,⟨⟨Z717,Z3858,(R Z7473 u108 108),Z717⟩,⟨(R u21 Z1455 21),Z5394,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2449,Z6263,Z2449,Z2449⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6931,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3274,Z7186,(R u1 Z36 1)⟩,⟨(R u27 Z954 27),Z4981,(R (R Z7707 u47 47) u111 111),(R u27 Z954 27)⟩,⟨Z1626,Z5594,Z1626,Z1626⟩,⟨Z2661,Z6605,Z2661,Z2661⟩⟩,⟨⟨Z471,Z3417,(R (R Z7286 u47 47) u111 111),Z471⟩,⟨Z1136,Z5088,(R Z7829 u108 108),Z1136⟩,⟨(R u37 Z1879 37),Z5785,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2802 u102 102),(R (R Z6757 u68 68) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z656,Z3665,Z7399,Z656⟩,⟨Z1347,Z5334,Z1347,Z1347⟩,⟨Z2240,(R Z6028 u68 68),Z2240,Z2240⟩,⟨Z2906,(R Z6857 u68 68),Z2906,Z2906⟩⟩,⟨⟨(R u71 Z764 71),Z4267,Z7503,(R u71 Z764 71)⟩,⟨Z1506,Z5411,Z1506,Z1506⟩,⟨(R Z2485 u111 111),Z6318,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨(R u57 Z3106 57),Z6951,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3295,Z7206,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1008,Z5006,(R (R Z7771 u47 47) u111 111),Z1008⟩,⟨Z1647,Z5648,Z1647,Z1647⟩,⟨Z2682,(R Z6642 u108 108),Z2682,Z2682⟩⟩,⟨⟨Z501,Z3493,Z7314,Z501⟩,⟨(R u71 Z1180 71),Z5127,(R (R Z7846 u47 47) u111 111),(R u71 Z1180 71)⟩,⟨(R u37 Z1970 37),Z5847,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,(R Z6776 u68 68),Z2847,Z2847⟩⟩,⟨⟨Z679,Z3746,(R (R Z7429 u47 47) u111 111),Z679⟩,⟨(R u91 Z1382 91),Z5355,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2325 u111 111),Z6078,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨(R u121 Z2938 121),(R (R (R Z6875 u47 47) u68 68) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z809,Z4919,(R Z7539 u108 108),Z809⟩,⟨Z1524,Z5444,Z1524,Z1524⟩,⟨(R Z2565 u34 34),Z6354,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3172,(R (R Z6987 u47 47) u111 111),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3312,(R Z7241 u108 108),(R u71 Z343 71)⟩,⟨(R u21 Z1043 21),Z5029,(R (R Z7789 u47 47) u111 111),(R u21 Z1043 21)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5712,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2700,(R (R Z6686 u47 47) u111 111),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z3566,Z7349,(R u91 Z557 91)⟩,⟨(R u8 Z1221 8),Z5183,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2109 121),Z5870,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2868,(R Z6795 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z701,Z3817,Z7457,Z701⟩,⟨(R u27 Z1399 27),Z5373,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,Z6202,Z2361,Z2361⟩,⟨(R u57 Z2956 57),(R Z6910 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4941,(R Z7636 u108 108),(R u65 Z866 65)⟩,⟨Z1544,Z5474,Z1544,Z1544⟩,⟨Z2589,Z6462,Z2589,Z2589⟩,⟨Z3200,Z7014,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3262 u111 111),Z7036,(R u1 Z15 1)⟩,⟨Z925,Z4963,Z7675,Z925⟩,⟨(R u91 Z1585 91),Z5530,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,Z6522,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z411 1),Z3372,(R (R (R Z7273 u47 47) u108 108) u111 111),(R u1 Z411 1)⟩,⟨Z1108,Z5055,Z7816,Z1108⟩,⟨Z1836,Z5764,Z1836,Z1836⟩,⟨Z2779,(R (R (R Z6726 u47 47) u68 68) u111 111),Z2779,Z2779⟩⟩,⟨⟨Z618,Z3616,(R Z7381 u108 108),Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5315,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2226,(R (R Z6004 u68 68) u108 108),Z2226,Z2226⟩,⟨Z2894,(R (R (R Z6834 u47 47) u68 68) u111 111),Z2894,Z2894⟩⟩,⟨⟨Z721,Z3862,Z7477,Z721⟩,⟨Z1483,Z5399,Z1483,Z1483⟩,⟨Z2453,Z6282,Z2453,Z2453⟩,⟨Z3052,Z6937,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3278,Z7191,(R u1 Z41 1)⟩,⟨(R u91 Z973 91),Z4987,(R Z7715 u108 108),(R u91 Z973 91)⟩,⟨Z1630,Z5603,Z1630,Z1630⟩,⟨Z2665,(R (R Z6610 u47 47) u111 111),Z2665,Z2665⟩⟩,⟨⟨Z482,Z3441,Z7296,Z482⟩,⟨Z1140,Z5092,(R (R Z7833 u47 47) u111 111),Z1140⟩,⟨(R u37 Z1885 37),Z5793,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,(R Z6761 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R Z666 u69 69),Z3689,(R Z7404 u108 108),(R Z666 u69 69)⟩,⟨Z1356,Z5339,Z1356,Z1356⟩,⟨Z2249,Z6042,Z2249,Z2249⟩,⟨Z2910,(R Z6861 u68 68),Z2910,Z2910⟩⟩,⟨⟨Z783,Z4906,(R (R Z7507 u47 47) u111 111),Z783⟩,⟨Z1510,Z5415,Z1510,Z1510⟩,⟨(R u57 Z2490 57),Z6325,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3132 121),Z6957,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3300,(R (R Z7210 u47 47) u111 111),(R u8 Z158 8)⟩,⟨Z1019,Z5010,(R Z7776 u108 108),Z1019⟩,⟨Z1651,Z5656,Z1651,Z1651⟩,⟨Z2686,(R (R Z6654 u47 47) u111 111),Z2686,Z2686⟩⟩,⟨⟨Z508,Z3512,Z7334,Z508⟩,⟨(R u71 Z1193 71),Z5144,Z7852,(R u71 Z1193 71)⟩,⟨(R u8 Z2030 8),Z5851,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R Z2856 u103 103),(R Z6781 u68 68),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z683,Z3758,Z7435,Z683⟩,⟨(R u91 Z1387 91),Z5360,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,Z6086,Z2339,Z2339⟩,⟨(R u121 Z2942 121),(R Z6879 u68 68),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z816,Z4925,Z7544,Z816⟩,⟨Z1531,Z5456,Z1531,Z1531⟩,⟨(R u98 Z2573 98),Z6370,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3178,Z7001,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3316,Z7245,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5035,(R Z7797 u108 108),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1765,Z5734,Z1765,Z1765⟩,⟨(R u101 Z2729 101),Z6698,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z574,Z3572,(R Z7363 u108 108),Z574⟩,⟨Z1231,Z5189,Z1231,Z1231⟩,⟨Z2129,(R Z5956 u68 68),Z2129,Z2129⟩,⟨Z2873,(R Z6800 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z705,Z3823,(R Z7461 u108 108),Z705⟩,⟨(R u91 Z1421 91),Z5378,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z6226,Z2368,Z2368⟩,⟨(R u121 Z2976 121),Z6914,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z885,Z4945,Z7652,Z885⟩,⟨Z1548,Z5489,Z1548,Z1548⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,⟨Z3204,(R Z7018 u108 108),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3266,Z7177,(R u65 Z19 65)⟩,⟨Z931,Z4967,(R (R Z7680 u47 47) u111 111),Z931⟩,⟨(R u91 Z1592 91),Z5569,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2653,(R Z6576 u108 108),Z2653,Z2653⟩⟩,⟨⟨Z429,Z3378,(R Z7277 u108 108),Z429⟩,⟨Z1112,Z5077,(R Z7821 u108 108),Z1112⟩,⟨(R u98 Z1847 98),Z5774,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2784,(R Z6730 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R Z639 u5 5),Z3642,Z7387,(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5321,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2230,(R (R (R Z6010 u47 47) u68 68) u111 111),Z2230,Z2230⟩,⟨Z2898,(R (R Z6849 u68 68) u108 108),Z2898,Z2898⟩⟩,⟨⟨Z727,Z3874,(R (R Z7481 u47 47) u111 111),Z727⟩,⟨(R Z1498 u85 85),Z5403,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2460 u47 47),Z6294,(R Z2460 u47 47),(R Z2460 u47 47)⟩,⟨Z3076,(R (R Z6941 u47 47) u111 111),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3282,Z7196,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z982 91),Z4991,Z7720,(R u91 Z982 91)⟩,⟨Z1635,Z5635,Z1635,Z1635⟩,⟨Z2670,Z6618,Z2670,Z2670⟩⟩,⟨⟨Z488,Z3447,(R (R Z7302 u47 47) u111 111),Z488⟩,⟨(R Z1144 u85 85),Z5100,Z7837,(R Z1144 u85 85)⟩,⟨(R u37 Z1907 37),Z5819,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2827,(R Z6767 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z671,Z3696,Z7408,Z671⟩,⟨(R u27 Z1364 27),Z5346,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2294 37),Z6056,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2930 121),(R (R Z6866 u68 68) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4910,Z7516,(R u8 Z791 8)⟩,⟨Z1514,Z5432,Z1514,Z1514⟩,⟨(R u121 Z2525 121),(R (R Z6332 u47 47) u111 111),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3142 121),Z6974,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z247,Z3304,Z7230,Z247⟩,⟨Z1030,Z5016,(R Z7780 u108 108),Z1030⟩,⟨Z1655,Z5678,Z1655,Z1655⟩,⟨Z2690,Z6666,Z2690,Z2690⟩⟩,⟨⟨(R u27 Z528 27),Z3522,(R (R Z7338 u47 47) u111 111),(R u27 Z528 27)⟩,⟨(R u8 Z1207 8),Z5154,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5857,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2860,(R (R Z6786 u68 68) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z687,Z3784,Z7440,Z687⟩,⟨(R u91 Z1391 91),Z5365,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2351,Z6096,Z2351,Z2351⟩,⟨Z2946,(R Z6883 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z825 u72 72),Z4933,(R Z7549 u108 108),(R Z825 u72 72)⟩,⟨Z1536,Z5463,Z1536,Z1536⟩,⟨(R u98 Z2579 98),Z6390,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3188,Z7005,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u8 Z366 8),Z3323,(R (R Z7260 u47 47) u111 111),(R u8 Z366 8)⟩,⟨(R u21 Z1096 21),Z5039,(R (R Z7803 u47 47) u111 111),(R u21 Z1096 21)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5739,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u101 Z2740 101),Z6706,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z581,Z3589,Z7368,Z581⟩,⟨Z1238,Z5195,Z1238,Z1238⟩,⟨(R u98 Z2152 98),(R Z5968 u68 68),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2877,(R Z6805 u68 68),Z2877,Z2877⟩⟩,⟨⟨Z709,Z3828,Z7465,Z709⟩,⟨(R u91 Z1425 91),Z5382,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2377 u102 102),Z6246,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2980 121),Z6921,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z905,Z4949,Z7656,Z905⟩,⟨(R u27 Z1554 27),Z5494,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2626,Z6480,Z2626,Z2626⟩,⟨Z3208,(R (R Z7022 u47 47) u111 111),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3270,Z7182,(R u65 Z26 65)⟩,⟨Z935,Z4972,Z7699,Z935⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨Z2657,Z6586,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z443 65),Z3410,Z7282,(R u65 Z443 65)⟩,⟨Z1132,Z5084,(R (R (R Z7825 u47 47) u108 108) u111 111),Z1132⟩,⟨(R u37 Z1873 37),Z5780,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2792,(R Z6752 u68 68),Z2792,Z2792⟩⟩,⟨⟨Z645,Z3649,(R (R Z7391 u47 47) u111 111),Z645⟩,⟨Z1329,Z5325,Z1329,Z1329⟩,⟨Z2234,(R Z6018 u68 68),Z2234,Z2234⟩,⟨Z2902,(R Z6853 u68 68),Z2902,Z2902⟩⟩,⟨⟨Z753,Z3881,Z7485,Z753⟩,⟨Z1502,Z5407,Z1502,Z1502⟩,⟨Z2481,Z6307,Z2481,Z2481⟩,⟨Z3100,Z6945,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z88,Z3291,Z7200,Z88⟩,⟨Z1001,Z5001,(R (R Z7725 u47 47) u111 111),Z1001⟩,⟨Z1643,Z5642,Z1643,Z1643⟩,⟨Z2676,Z6624,Z2676,Z2676⟩⟩,⟨⟨Z495,Z3472,Z7308,Z495⟩,⟨Z1148,Z5123,Z7842,Z1148⟩,⟨(R u37 Z1914 37),Z5839,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2836,(R (R Z6772 u68 68) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z675,Z3739,Z7425,Z675⟩,⟨(R u91 Z1378 91),Z5351,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z6068,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2934 121),(R Z6871 u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z800,Z4915,Z7531,Z800⟩,⟨Z1518,Z5440,Z1518,Z1518⟩,⟨Z2541,Z6340,Z2541,Z2541⟩,⟨(R u121 Z3150 121),Z6978,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3308,Z7234,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1038 u68 68),Z5024,Z7784,(R Z1038 u68 68)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5700,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2695,(R (R Z6678 u47 47) u111 111),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z548 91),Z3539,Z7344,(R u91 Z548 91)⟩,⟨(R u8 Z1211 8),Z5178,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2096 121),Z5863,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2864,(R Z6790 u68 68),Z2864,Z2864⟩⟩,⟨⟨Z691,Z3811,Z7453,Z691⟩,⟨(R u27 Z1395 27),Z5369,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2355,Z6186,Z2355,Z2355⟩,⟨(R u57 Z2950 57),Z6905,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z830,Z4937,Z7556,Z830⟩,⟨Z1540,Z5470,Z1540,Z1540⟩,⟨(R u98 Z2584 98),Z6450,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3195,Z7010,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 Z370 8),Z3337,(R Z7265 u108 108),(R u8 Z370 8)⟩,⟨(R u21 Z1100 21),Z5044,Z7807,(R u21 Z1100 21)⟩,⟨Z1818,Z5747,Z1818,Z1818⟩,⟨Z2764,(R Z6716 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z592,Z3598,Z7373,Z592⟩,⟨(R Z1248 u72 72),Z5256,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u98 Z2163 98),(R Z5982 u68 68),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2886,(R (R Z6822 u68 68) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z713,Z3835,(R (R (R Z7469 u47 47) u108 108) u111 111),Z713⟩,⟨(R u91 Z1429 91),Z5390,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z6258,Z2435,Z2435⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6926,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z910,Z4953,Z7664,Z910⟩,⟨(R u27 Z1564 27),Z5499,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2639,Z6498,Z2639,Z2639⟩,⟨Z3233,(R (R Z7028 u47 47) u111 111),Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3258 u111 111),Z7033,(R u1 Z7 1)⟩,⟨Z921,Z4959,(R Z7671 u108 108),Z921⟩,⟨Z1577,Z5506,Z1577,Z1577⟩,⟨Z2646,(R (R Z6516 u47 47) u111 111),Z2646,Z2646⟩⟩,⟨⟨(R u8 (R Z377 u7 7) 8),Z3355,Z7270,(R u8 (R Z377 u7 7) 8)⟩,⟨(R u21 Z1105 21),Z5052,Z7812,(R u21 Z1105 21)⟩,⟨Z1827,Z5752,Z1827,Z1827⟩,⟨Z2776,(R Z6723 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3613,(R (R (R Z7378 u47 47) u108 108) u111 111),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1253 u72 72),Z5304,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2220 u108 108),(R Z5998 u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2891,(R Z6830 u68 68),Z2891,Z2891⟩⟩,⟨⟨Z718,Z3859,(R (R Z7474 u47 47) u111 111),Z718⟩,⟨(R u21 Z1456 21),Z5396,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2450,Z6264,Z2450,Z2450⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6932,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3275,Z7187,(R u1 Z37 1)⟩,⟨(R u91 Z967 91),Z4984,(R Z7712 u108 108),(R u91 Z967 91)⟩,⟨Z1627,Z5596,Z1627,Z1627⟩,⟨Z2662,Z6606,Z2662,Z2662⟩⟩,⟨⟨Z478,Z3418,Z7289,Z478⟩,⟨Z1137,Z5089,(R Z7830 u108 108),Z1137⟩,⟨(R u37 Z1880 37),Z5786,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2803 u102 102),(R Z6758 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z657,Z3666,Z7400,Z657⟩,⟨Z1350,Z5336,Z1350,Z1350⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨Z2907,(R (R (R Z6858 u47 47) u68 68) u111 111),Z2907,Z2907⟩⟩,⟨⟨(R Z773 u111 111),Z4307,Z7504,(R Z773 u111 111)⟩,⟨Z1507,Z5412,Z1507,Z1507⟩,⟨(R (R Z2486 u108 108) u111 111),Z6319,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,⟨(R u57 Z3111 57),(R Z6952 u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3296,Z7207,(R u65 Z129 65)⟩,⟨Z1011,Z5007,Z7772,Z1011⟩,⟨Z1648,Z5649,Z1648,Z1648⟩,⟨Z2683,(R Z6644 u108 108),Z2683,Z2683⟩⟩,⟨⟨Z504,Z3495,(R (R Z7315 u47 47) u111 111),Z504⟩,⟨(R u71 Z1182 71),Z5136,(R (R Z7847 u47 47) u111 111),(R u71 Z1182 71)⟩,⟨Z2011,Z5848,Z2011,Z2011⟩,⟨Z2850,(R Z6777 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z680,Z3747,Z7430,Z680⟩,⟨(R u91 Z1383 91),Z5356,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨(R u121 Z2939 121),(R (R (R Z6876 u47 47) u68 68) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z810,Z4920,Z7540,Z810⟩,⟨Z1526,Z5447,Z1526,Z1526⟩,⟨Z2568,Z6356,Z2568,Z2568⟩,⟨Z3173,Z6988,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3313,Z7242,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u21 Z1053 21),Z5031,(R (R Z7790 u47 47) u111 111),(R u21 Z1053 21)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5715,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u37 Z2703 37),(R (R Z6688 u47 47) u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3568,Z7350,(R u91 Z558 91)⟩,⟨Z1223,Z5184,Z1223,Z1223⟩,⟨(R Z2112 u97 97),Z5871,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2870,(R Z6797 u68 68),Z2870,Z2870⟩⟩,⟨⟨Z702,Z3818,Z7458,Z702⟩,⟨(R u27 Z1400 27),Z5374,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2362,Z6204,Z2362,Z2362⟩,⟨(R u121 Z2973 121),Z6911,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4942,Z7637,(R u65 Z872 65)⟩,⟨Z1545,Z5478,Z1545,Z1545⟩,⟨Z2594,Z6463,Z2594,Z2594⟩,⟨Z3201,Z7015,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3263 u111 111),Z7173,(R u1 Z16 1)⟩,⟨Z926,Z4964,Z7676,Z926⟩,⟨(R u91 Z1586 91),Z5536,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2650,Z6526,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z415 1),Z3373,(R Z7274 u108 108),(R u1 Z415 1)⟩,⟨Z1109,Z5073,(R (R (R Z7818 u47 47) u108 108) u111 111),Z1109⟩,⟨Z1837,Z5765,Z1837,Z1837⟩,⟨Z2780,(R Z6727 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z628,Z3618,(R (R Z7383 u47 47) u111 111),Z628⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5316,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2227,(R Z6005 u68 68),Z2227,Z2227⟩,⟨Z2895,(R Z6835 u68 68),Z2895,Z2895⟩⟩,⟨⟨Z722,Z3866,Z7478,Z722⟩,⟨(R Z1494 u85 85),Z5400,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2454,Z6286,Z2454,Z2454⟩,⟨Z3069,Z6938,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3279,Z7193,(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4988,(R Z7716 u108 108),(R u91 Z977 91)⟩,⟨Z1631,Z5606,Z1631,Z1631⟩,⟨Z2666,(R (R Z6612 u47 47) u111 111),Z2666,Z2666⟩⟩,⟨⟨Z484,Z3443,Z7299,Z484⟩,⟨Z1141,Z5096,(R (R Z7834 u47 47) u111 111),Z1141⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5798,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2811,(R Z6763 u68 68),Z2811,Z2811⟩⟩,⟨⟨(R Z668 u69 69),Z3690,Z7405,(R Z668 u69 69)⟩,⟨Z1357,Z5340,Z1357,Z1357⟩,⟨Z2276,Z6044,Z2276,Z2276⟩,⟨Z2911,(R (R Z6863 u68 68) u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u8 Z785 8),Z4907,Z7509,(R u8 Z785 8)⟩,⟨Z1511,Z5416,Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z6326,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3136 121),Z6958,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3301,Z7213,(R u8 Z159 8)⟩,⟨Z1022,Z5011,(R (R (R Z7777 u47 47) u108 108) u111 111),Z1022⟩,⟨Z1652,Z5661,Z1652,Z1652⟩,⟨Z2687,(R (R Z6656 u47 47) u111 111),Z2687,Z2687⟩⟩,⟨⟨Z509,Z3517,Z7335,Z509⟩,⟨(R u71 Z1194 71),Z5145,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2032,Z5852,Z2032,Z2032⟩,⟨(R Z2857 u103 103),(R Z6782 u68 68),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z684,Z3763,(R Z7437 u108 108),Z684⟩,⟨(R u91 Z1388 91),Z5361,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z6088,Z2345,Z2345⟩,⟨(R u121 Z2943 121),(R Z6880 u68 68),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z819,Z4928,Z7545,Z819⟩,⟨Z1533,Z5460,Z1533,Z1533⟩,⟨Z2574,(R Z6374 u108 108),Z2574,Z2574⟩,⟨Z3180,(R Z7002 u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3317,Z7246,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5036,(R (R (R Z7798 u47 47) u108 108) u111 111),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1785,Z5735,Z1785,Z1785⟩,⟨(R u101 Z2732 101),Z6700,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z576,Z3574,Z7364,Z576⟩,⟨Z1232,Z5190,Z1232,Z1232⟩,⟨Z2130,(R Z5962 u68 68),Z2130,Z2130⟩,⟨Z2874,(R (R (R Z6801 u47 47) u68 68) u111 111),Z2874,Z2874⟩⟩,⟨⟨Z706,Z3824,Z7462,Z706⟩,⟨(R u91 Z1422 91),Z5379,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,Z6230,Z2371,Z2371⟩,⟨(R u121 Z2977 121),Z6916,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z894,Z4946,(R Z7653 u108 108),Z894⟩,⟨Z1549,Z5490,Z1549,Z1549⟩,⟨Z2616,(R (R Z6474 u47 47) u111 111),Z2616,Z2616⟩,⟨Z3205,(R Z7019 u108 108),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3267,Z7179,(R u65 Z21 65)⟩,⟨Z932,Z4968,(R (R Z7681 u47 47) u111 111),Z932⟩,⟨(R u91 Z1596 91),Z5570,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2654,Z6578,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z434 65),Z3380,(R (R Z7278 u47 47) u111 111),(R u65 Z434 65)⟩,⟨Z1113,Z5078,(R Z7822 u108 108),Z1113⟩,⟨Z1850,Z5775,Z1850,Z1850⟩,⟨Z2786,(R Z6748 u68 68),Z2786,Z2786⟩⟩,⟨⟨(R Z640 u5 5),Z3644,(R (R Z7388 u47 47) u111 111),(R Z640 u5 5)⟩,⟨Z1307,Z5322,Z1307,Z1307⟩,⟨Z2231,(R (R (R Z6012 u47 47) u68 68) u111 111),Z2231,Z2231⟩,⟨Z2899,(R Z6850 u68 68),Z2899,Z2899⟩⟩,⟨⟨(R (R Z748 u7 7) u47 47),Z3875,(R (R Z7482 u47 47) u111 111),(R (R Z748 u7 7) u47 47)⟩,⟨(R Z1499 u85 85),Z5404,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2475,Z6304,Z2475,Z2475⟩,⟨Z3091,Z6942,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3283,(R (R Z7197 u47 47) u111 111),(R u65 Z69 65)⟩,⟨Z985,Z4996,Z7721,Z985⟩,⟨Z1640,Z5636,Z1640,Z1640⟩,⟨Z2672,Z6619,Z2672,Z2672⟩⟩,⟨⟨Z489,Z3449,Z7303,Z489⟩,⟨(R Z1145 u85 85),Z5115,Z7838,(R Z1145 u85 85)⟩,⟨(R u37 Z1908 37),Z5820,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2829,(R Z6768 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z672,Z3726,Z7409,Z672⟩,⟨(R u27 Z1365 27),Z5348,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2296 37),Z6058,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2931 121),(R (R Z6868 u68 68) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4912,(R (R Z7517 u47 47) u111 111),(R u8 Z794 8)⟩,⟨Z1515,Z5433,Z1515,Z1515⟩,⟨(R u121 Z2529 121),Z6334,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3143 121),(R Z6975 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3305,(R Z7231 u108 108),(R u8 Z261 8)⟩,⟨Z1033,Z5018,(R Z7781 u108 108),Z1033⟩,⟨Z1656,Z5691,Z1656,Z1656⟩,⟨Z2692,Z6670,Z2692,Z2692⟩⟩,⟨⟨(R u91 Z541 91),Z3524,Z7339,(R u91 Z541 91)⟩,⟨Z1208,Z5175,Z1208,Z1208⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z5858,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2861,(R Z6787 u68 68),Z2861,Z2861⟩⟩,⟨⟨Z688,Z3787,Z7441,Z688⟩,⟨(R u91 Z1392 91),Z5366,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2352,Z6098,Z2352,Z2352⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4934,(R (R Z7552 u47 47) u111 111),(R Z827 u72 72)⟩,⟨Z1537,Z5465,Z1537,Z1537⟩,⟨Z2580,Z6394,Z2580,Z2580⟩,⟨Z3192,Z7006,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3325,Z7261,(R u8 Z367 8)⟩,⟨(R u21 Z1097 21),Z5040,Z7804,(R u21 Z1097 21)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5741,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2748 u85 85),Z6710,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z583,Z3591,(R Z7370 u108 108),Z583⟩,⟨Z1240,Z5196,Z1240,Z1240⟩,⟨(R u98 Z2160 98),(R Z5970 u68 68),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2878,(R Z6818 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z710,Z3829,Z7466,Z710⟩,⟨(R u91 Z1426 91),Z5383,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2379 u102 102),Z6249,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2981 121),Z6923,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z906,Z4950,Z7661,Z906⟩,⟨(R u27 Z1558 27),Z5495,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2627,Z6482,Z2627,Z2627⟩,⟨Z3209,Z7023,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3271,(R (R Z7183 u47 47) u111 111),(R u65 Z31 65)⟩,⟨Z936,Z4976,(R (R Z7700 u47 47) u111 111),Z936⟩,⟨Z1620,Z5587,Z1620,Z1620⟩,⟨Z2658,Z6590,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z450 65),Z3412,(R (R Z7283 u47 47) u111 111),(R u65 Z450 65)⟩,⟨Z1133,Z5085,(R (R (R Z7826 u47 47) u108 108) u111 111),Z1133⟩,⟨(R u37 Z1874 37),Z5781,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2794,(R Z6753 u68 68),Z2794,Z2794⟩⟩,⟨⟨Z647,Z3651,Z7392,Z647⟩,⟨Z1330,Z5326,Z1330,Z1330⟩,⟨Z2235,(R Z6020 u68 68),Z2235,Z2235⟩,⟨Z2903,(R Z6854 u68 68),Z2903,Z2903⟩⟩,⟨⟨(R u71 Z755 71),Z3884,Z7486,(R u71 Z755 71)⟩,⟨Z1503,Z5408,Z1503,Z1503⟩,⟨(R (R Z2482 u108 108) u111 111),Z6308,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨(R Z3101 u108 108),Z6947,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3292,Z7201,(R u1 Z92 1)⟩,⟨Z1002,Z5003,(R (R Z7726 u47 47) u111 111),Z1002⟩,⟨Z1644,Z5643,Z1644,Z1644⟩,⟨Z2677,Z6626,Z2677,Z2677⟩⟩,⟨⟨Z496,Z3488,Z7309,Z496⟩,⟨(R u21 Z1152 21),Z5124,(R (R Z7843 u47 47) u111 111),(R u21 Z1152 21)⟩,⟨(R u37 Z1915 37),Z5840,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2839,(R Z6773 u68 68),Z2839,Z2839⟩⟩,⟨⟨Z676,Z3742,Z7426,Z676⟩,⟨(R u91 Z1379 91),Z5352,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z6070,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2935 121),(R Z6872 u68 68),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z804,Z4916,Z7533,Z804⟩,⟨Z1519,Z5441,Z1519,Z1519⟩,⟨Z2548,Z6344,Z2548,Z2548⟩,⟨Z3158,Z6979,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3309,Z7235,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1039 u68 68),Z5026,Z7786,(R Z1039 u68 68)⟩,⟨(R u98 Z1752 98),Z5703,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2697,(R (R Z6680 u47 47) u111 111),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z550 91),Z3545,(R Z7346 u108 108),(R u91 Z550 91)⟩,⟨(R u8 Z1218 8),Z5179,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u121 Z2100 121),Z5864,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2865,(R Z6791 u68 68),Z2865,Z2865⟩⟩,⟨⟨Z698,Z3813,(R Z7454 u108 108),Z698⟩,⟨(R u27 Z1396 27),Z5370,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2356,Z6190,Z2356,Z2356⟩,⟨(R u57 Z2951 57),Z6906,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4938,(R (R Z7557 u47 47) u111 111),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1541,Z5471,Z1541,Z1541⟩,⟨Z2585,Z6458,Z2585,Z2585⟩,⟨Z3197,(R (R Z7011 u47 47) u111 111),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u8 Z371 8),Z3339,Z7266,(R u8 Z371 8)⟩,⟨(R u21 Z1101 21),Z5045,(R (R Z7808 u47 47) u111 111),(R u21 Z1101 21)⟩,⟨Z1823,Z5748,Z1823,Z1823⟩,⟨Z2765,(R Z6717 u68 68),Z2765,Z2765⟩⟩,⟨⟨Z603,Z3601,Z7374,Z603⟩,⟨Z1249,Z5266,Z1249,Z1249⟩,⟨(R Z2166 u108 108),(R Z5984 u68 68),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2887,(R Z6823 u68 68),Z2887,Z2887⟩⟩,⟨⟨Z714,Z3840,(R Z7470 u108 108),Z714⟩,⟨(R u91 Z1430 91),Z5391,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2446,Z6260,Z2446,Z2446⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6927 u47 47) u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z911,Z4955,Z7665,Z911⟩,⟨(R u27 Z1566 27),Z5500,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,(R Z6506 u108 108),Z2641,Z2641⟩,⟨(R Z3234 u47 47),(R (R Z7029 u47 47) u111 111),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40318 ok40318)
