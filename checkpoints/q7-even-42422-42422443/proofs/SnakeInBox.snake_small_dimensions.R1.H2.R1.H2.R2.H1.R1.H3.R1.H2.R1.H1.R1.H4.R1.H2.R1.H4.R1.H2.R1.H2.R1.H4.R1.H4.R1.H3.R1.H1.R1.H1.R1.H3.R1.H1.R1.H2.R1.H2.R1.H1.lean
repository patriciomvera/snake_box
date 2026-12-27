import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s18776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801408) (lf 57349) (lf 57349)) (node (lf 106113677910169) (lf 1044912086746726412) (lf 106113677910169) (lf 106113677910169)) (lf 56630687899719) (lf 111830139851395718072385586)) (node (node (lf 756688309476966532) (lf 86871887822876) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124849165) (lf 1044916484793237524) (lf 33538124849165) (lf 33538124849165)) (lf 6510223433) (lf 17114816699)) (node (node (lf 14429659287) (lf 12013699092) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 17180917796) (lf 2023609) (lf 2023609)) (lf 139103053717661) (lf 3227913)) (node (node (lf 103914386186381) (lf 7231763262812585050120) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 1153042459476590672) (lf 139100905971885) (lf 139100905971885)) (lf 108203214782563847118798886) (lf 3162443))) (node (node (node (lf 1335431) (lf 1008892084880957468) (lf 1335431) (lf 1335431)) (node (lf 1859747) (lf 7231970431693979353102) (lf 1859747) (lf 1859747)) (lf 44535120437257) (lf 9224480056518695862450)) (node (node (lf 112160656171140) (lf 6641530511643681980440) (lf 112160656171140) (lf 112160656171140)) (node (lf 12819243183) (lf 107762474844186) (lf 12819243183) (lf 12819243183)) (lf 134704470204565) (lf 1153060609606779068)) (node (node (lf 88520954912905) (lf 107764152565796) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639529) (lf 1044931877956026416) (lf 8120639529) (lf 8120639529)) (lf 123710025162911) (lf 3227925)) (node (node (lf 8117414155484147122316) (lf 846751504118808584) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575599) (lf 7047258185) (lf 3178845))) (node (node (node (lf 4630814725) (lf 1116999922052169780) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 5903651739295679725588) (lf 11745419427) (lf 11745419427)) (lf 647179) (lf 16443547861)) (node (node (lf 1812111379) (lf 9298185928430976794668) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544936) (lf 10737713184) (lf 864788446912544936) (lf 864788446912544936)) (lf 9076798001593970114710) (lf 70927023808609)) (node (node (lf 981886983952629915) (lf 999906881429028932) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528627387) (lf 999906875724660804) (lf 138001528627387) (lf 138001528627387)) (lf 12987084341976450695248) (lf 3375401)) (node (node (lf 122606352326807) (lf 5682263784414951669772) (lf 122606352326807) (lf 122606352326807)) (lf 141300197744829) (lf 1117020815994978472) (lf 3244397))) (node (node (node (lf 11208302727) (lf 1026943873429831776) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 81371242725396) (lf 101716705222793) (lf 101716705222793)) (lf 13758931085) (lf 141303956283625)) (node (node (lf 86321931657349) (lf 806229004821676040) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 1044923081863004192) (lf 31339638464533) (lf 31339638464533)) (lf 14698569883) (lf 141304224751841)) (node (node (lf 51129505521685) (lf 12013387856) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311925) (lf 108859033780294) (lf 68723839311925) (lf 68723839311925)) (lf 6778806309) (lf 3440961)) (node (node (lf 18144022470681) (lf 8560136003903971360780) (lf 18144022470681) (lf 18144022470681)) (lf 1630403) (lf 8523735087) (lf 3391869)))) (node (node (node (node (lf 155655) (lf 15033983072) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 8559955861018387841038) (lf 123708011454621) (lf 123708011454621)) (lf 7896134315035445444742) (lf 2007251)) (node (node (lf 900812294652502150) (lf 125354929586206) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12685025453) (lf 720660610156855322) (lf 12685025453) (lf 12685025453)) (lf 14430150867) (lf 8658067549)) (node (node (lf 14429708439) (lf 98416625745946) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 140746079191076) (lf 1564839) (lf 1564839)) (lf 9298167940976811278492) (lf 3244301)) (node (node (lf 103914654638229) (lf 7231790284410349322248) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401697948) (lf 1153049056546455632) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1108013067185963174) (lf 3293515))) (node (node (node (lf 1597603) (lf 878307491728326696) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 8560172033800502018062) (lf 55528894341157) (lf 55528894341157)) (lf 12101532530700077023240) (lf 8121131093)) (node (node (lf 1171471) (lf 8265006121918684200988) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 990876586591518746) (lf 11745419407) (lf 11745419407)) (lf 1098995421161226388) (lf 115457138711704186634747966)) (node (node (lf 720660063086346376) (lf 1466404) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416622745) (lf 120958896275516) (lf 12416622745) (lf 12416622745)) (lf 8265145767599913156766) (lf 3522841)) (node (node (lf 52229017165851) (lf 882780301137838088) (lf 52229017165851) (lf 52229017165851)) (lf 17114325179) (lf 136904835916005) (lf 3293533))) (node (node (node (lf 10000375941) (lf 954870336271843392) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 693635713857699860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695949) (lf 1040503)) (node (node (lf 10403111059) (lf 8412616113201252728878) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961000) (lf 8560136014899087638560) (lf 105564995961000) (lf 105564995961000)) (lf 8255152219) (lf 8658067553)) (node (node (lf 18143888236565) (lf 990900781685899334) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325083) (lf 120959433146436) (lf 12819325083) (lf 12819325083)) (lf 141302345490593) (lf 3457327)) (node (node (lf 87421577519247) (lf 8559955859918876213260) (lf 87421577519247) (lf 87421577519247)) (lf 141300197728433) (lf 1925347) (lf 3482023))) (node (node (node (lf 13355901063) (lf 1117018065000661092) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173576) (lf 7305793440084505690132) (lf 828759099802173576) (lf 828759099802173576)) (lf 7449747535) (lf 1121531563521933496)) (node (node (lf 6641530511650192507012) (lf 891811141637423112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 13153894436) (lf 846777897163571348) (lf 846777897163571348)) (lf 68725718605909) (lf 1157564759124410560)) (node (node (lf 33537050976269) (lf 15570722920) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899919622172) (lf 13288456262) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 7852564517) (lf 3178821)) (node (node (lf 53328528793625) (lf 891789697402585100) (lf 53328528793625) (lf 53328528793625)) (lf 55531042054213) (lf 909417) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 16913031292) (lf 548883) (lf 548883)) (node (lf 8265006124671624773784) (lf 8560009904213916385294) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1646665) (lf 2023635)) (node (node (lf 221195) (lf 125355869110316) (lf 221195) (lf 221195)) (node (lf 103365905588364) (lf 10335059994) (lf 103365905588364) (lf 103365905588364)) (lf 46734814781461) (lf 141304224768221)) (node (node (lf 18143619751945) (lf 10335182874) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361316282518) (lf 11811815472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825498701911) (lf 3162383)) (node (node (lf 121508719763613) (lf 693629116787933192) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592315) (lf 127558247841886) (lf 4362592315) (lf 4362592315)) (lf 1908841) (lf 3244369))) (node (node (node (lf 1409359877) (lf 878300894926897196) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 120955809267726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 128106595131529) (lf 7852433461)) (node (node (lf 81605370723245044522893318) (lf 8412616109902717845544) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416622121) (lf 122056126218266) (lf 35737416622121) (lf 35737416622121)) (lf 12618104422856248672278) (lf 141304358985919)) (node (node (lf 1269787) (lf 12013928496) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 140750105870396) (lf 16711688377) (lf 16711688377)) (lf 9371950412022486253726) (lf 3277083)) (node (node (lf 17044242358287) (lf 990866690986868744) (lf 17044242358287) (lf 17044242358287)) (lf 1581121) (lf 136904835899593) (lf 3440993))) (node (node (node (lf 1105927) (lf 1026927930309902400) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 8117288049742616723476) (lf 26940786647049) (lf 26940786647049)) (lf 1695939) (lf 2089207)) (node (node (lf 46732801155093) (lf 8412616116499787612212) (lf 46732801155093) (lf 46732801155093)) (node (lf 417827) (lf 108862389141536) (lf 417827) (lf 417827)) (lf 104576584825608357357961242) (lf 70926620958785)) (node (node (lf 15944730714125) (lf 655411) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 140750642741316) (lf 1548349) (lf 1548349)) (lf 6913040483) (lf 3506485)) (node (node (lf 122606218043535) (lf 8191048000041778364428) (lf 122606218043535) (lf 122606218043535)) (lf 141300197630113) (lf 1024101) (lf 3408249))) (node (node (node (lf 9740061028098481635332) (lf 1135033563021803622) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550774947) (lf 9932767252) (lf 12550774947) (lf 12550774947)) (lf 5302181903) (lf 8389615707)) (node (node (lf 7822230220957683957892) (lf 135799082172428) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675319574676) (lf 13288128548) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 12839492374438441861204) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 974958) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 14764703824) (lf 139101174472891) (lf 139101174472891)) (lf 1099005867797004484) (lf 3293509)) (node (node (lf 53330676293657) (lf 1044912086343876620) (lf 53330676293657) (lf 53330676293657)) (lf 125908377215173) (lf 7449944145) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 878307490654584856) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 1044913185855143950) (lf 1335331) (lf 1335331)) (lf 57729796874311) (lf 2056371)) (node (node (lf 1206988891270258698) (lf 116561655005256) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 61027123585039) (lf 792718204194914330) (lf 61027123585039) (lf 61027123585039)) (lf 121510330785941) (lf 141304224719037)) (node (node (lf 10330428900450345598996) (lf 98417028759584) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 11812061232) (lf 4362543145) (lf 4362543145)) (lf 69825364418591) (lf 3293455)) (node (node (lf 121508719730829) (lf 999873890375467016) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341883) (lf 999920070938050652) (lf 8523341883) (lf 8523341883)) (lf 8121032807) (lf 3424599))) (node (node (node (lf 2483134469) (lf 1116987273641484332) (lf 2483134469) (lf 2483134469)) (node (lf 6912598055) (lf 990869990729809934) (lf 6912598055) (lf 6912598055)) (lf 127556839325832) (lf 16712114357)) (node (node (lf 113261375897743) (lf 8412526040109193527340) (lf 113261375897743) (lf 113261375897743)) (node (lf 4362477613) (lf 8191345245313766752282) (lf 4362477613) (lf 4362477613)) (lf 1108007568553951430) (lf 1148555360443547838)) (node (node (lf 102815008792731) (lf 990895284127760444) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 8191246189211708604484) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53332689952801) (lf 3178785)) (node (node (lf 86441664369572614550798358) (lf 127552476479496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 96718788228421268288176160) (lf 1117020816129425608) (lf 3424615))) (node (node (node (lf 2617368583) (lf 1144021520621748288) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 882786895388770324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1925315) (lf 13872528070710259515496)) (node (node (lf 83418980840616371656237074) (lf 8486529204579442917448) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466531) (lf 127554087092256) (lf 1466531) (lf 1466531)) (lf 14832853147) (lf 141304359002305)) (node (node (lf 51129237069837) (lf 120958292295760) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 13288210502) (lf 68723839311931) (lf 68723839311931)) (lf 15772475619) (lf 3359035)) (node (node (lf 8191210140627843104918) (lf 8560009903114404757516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602263833815416992) (lf 8523735147) (lf 3506553))) (node (node (node (lf 110511187370119) (lf 86871619387416) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344107682) (lf 81371243085844) (lf 128655344107682) (lf 128655344107682)) (lf 14966972615) (lf 17114833147)) (node (node (lf 5838725143) (lf 806229005626982420) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 7382630436) (lf 1515699) (lf 1515699)) (lf 12839492374438441811996) (lf 3547567)) (node (node (lf 121506840682651) (lf 120954265911388) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472885) (lf 17180917840) (lf 139101174472885) (lf 139101174472885)) (lf 134155788370116) (lf 3227975)) (node (node (lf 10625756967207516225560) (lf 140746884644876) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 8412634141899923931268) (lf 1007733) (lf 13087637548))))) (node (node (node (node (node (lf 155653) (lf 13423370312) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 666610812592488462) (lf 123705863954585) (lf 123705863954585)) (lf 98530627489893313900199942) (lf 2023669)) (node (node (lf 900803497552822404) (lf 94568469331996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094009381) (lf 6936696432321592819738) (lf 4094009381) (lf 4094009381)) (lf 1513262256791076936) (lf 9372081034554964132026)) (node (node (lf 10671546515) (lf 990890334245060628) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 120953661784100) (lf 1564851) (lf 1564851)) (lf 9298167940976811344076) (lf 3326217)) (node (node (lf 121506572230797) (lf 78074452492296) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 1044957166320730192) (lf 139100905971869) (lf 139100905971869)) (lf 128108608643271) (lf 3195211))) (node (node (node (lf 1597575) (lf 1026927927893983260) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 8560136005003482988558) (lf 29139809902627) (lf 29139809902627)) (lf 57729259970569) (lf 2007157)) (node (node (lf 112161729912964) (lf 9371648634557661675544) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879702671) (lf 882790196742488090) (lf 11879702671) (lf 11879702671)) (lf 1098999269653364932) (lf 1139548161054572732)) (node (node (lf 101715094446217) (lf 108863664209956) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639513) (lf 7305793462074738245692) (lf 8120639513) (lf 8120639513)) (lf 140202833862815) (lf 3277077)) (node (node (lf 8117414157133615890572) (lf 7305793433487435923464) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953575583) (lf 7047258153) (lf 3195229))) (node (node (node (lf 9463472261) (lf 1135014320561684532) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 693635711844433940) (lf 15503515811) (lf 15503515811)) (lf 745539) (lf 16443547829)) (node (node (lf 10134659219) (lf 7379508373079091216430) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544936) (lf 96767761055776) (lf 864788446912544936) (lf 864788446912544936)) (lf 1794139) (lf 8658083937)) (node (node (lf 981886983818403986) (lf 107764152909892) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107355) (lf 1044942872669454404) (lf 12685107355) (lf 12685107355)) (lf 12987084341976450695200) (lf 3457321)) (node (node (lf 105014166282383) (lf 5903624713299868942348) (lf 105014166282383) (lf 105014166282383)) (lf 106115691323553) (lf 1925227) (lf 3309933))) (node (node (node (lf 13355786375) (lf 1117015865977405536) (lf 13355786375) (lf 13355786375)) (node (lf 128105521225897) (lf 792714905660030996) (lf 128105521225897) (lf 128105521225897)) (lf 14832738445) (lf 141303956185273)) (node (node (lf 99516339658901) (lf 98415417786376) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661720085) (lf 11811553316) (lf 33538661720085) (lf 33538661720085)) (lf 16846119067) (lf 141304224751809)) (node (node (lf 33537319477261) (lf 16576790608) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 120959567364166) (lf 68723839311917) (lf 68723839311917)) (lf 7047258181) (lf 3473729)) (node (node (lf 35736342749213) (lf 7305793435686459179020) (lf 35736342749213) (lf 35736342749213)) (lf 1728707) (lf 69826438324271) (lf 3416479)))) (node (node (node (node (lf 286727) (lf 15302418532) (lf 286727) (lf 286727)) (node (lf 123708011454617) (lf 6936669404126758780942) (lf 123708011454617) (lf 123708011454617)) (lf 8486430125394151096454) (lf 2007219)) (node (node (lf 900812294652502148) (lf 138549069316126) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686285) (lf 882790193923653658) (lf 11879686285) (lf 11879686285)) (lf 14430134419) (lf 70926889361469)) (node (node (lf 7895918115861830975622) (lf 882803943590625306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 103365904662576) (lf 1564823) (lf 1564823)) (lf 9298154428528259072156) (lf 3260685)) (node (node (lf 121506840682645) (lf 81372987424776) (lf 121506840682645) (lf 121506840682645)) (node (lf 9298023808194401632412) (lf 122060555403356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9076843046387410583718) (lf 3342667))) (node (node (node (lf 873787397950718084) (lf 1026927928699289640) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 882783599672721422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 128106595147973) (lf 8121131061)) (node (node (lf 9961593097067773902854) (lf 8486511165991677591580) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819226767) (lf 1044919782925271066) (lf 12819226767) (lf 12819226767)) (lf 9003002017000365523092) (lf 115457138711704186634616894)) (node (node (lf 828750302635278484) (lf 974884) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 122058407919676) (lf 16711622837) (lf 16711622837)) (lf 9371954918371161194654) (lf 3162395)) (node (node (lf 18144022421519) (lf 891787498379329544) (lf 18144022421519) (lf 18144022421519)) (lf 12819226783) (lf 128108608659625) (lf 3342685))) (node (node (node (lf 13221601413) (lf 963877535526600768) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 6936696429023057936404) (lf 1384489) (lf 1384489)) (lf 1679555) (lf 974951)) (node (node (lf 14161240211) (lf 8486403089496225153070) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944616) (lf 846764698258341920) (lf 105564995944616) (lf 105564995944616)) (lf 6241869851) (lf 8658067521)) (node (node (lf 18143888236557) (lf 999907980940656710) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845889723) (lf 122058944790596) (lf 16845889723) (lf 16845889723)) (lf 141302345474209) (lf 3522863)) (node (node (lf 105014032031887) (lf 5903651734897633214476) (lf 105014032031887) (lf 105014032031887)) (lf 141300197728417) (lf 2056427) (lf 3506547))) (node (node (node (lf 13356032135) (lf 1135032463510175844) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432255142) (lf 882786896194338836) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 5436465167) (lf 1153058410315186360)) (node (node (lf 7822122132367603810436) (lf 12013600776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675520925874) (lf 999906875724562468) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 68725718605853) (lf 1157564759124213952)) (node (node (lf 51129237020685) (lf 16577790056) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 140750776959046) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 6778560549) (lf 3195205)) (node (node (lf 53330676293663) (lf 108861046964236) (lf 53330676293663) (lf 53330676293663)) (lf 11953868501719538221060) (lf 1056879) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 17047249022) (lf 548899) (lf 548899)) (node (lf 1008911880453079196) (lf 882783596853886990) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 44535120453701) (lf 2023603)) (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 84669777608730) (lf 1433647) (lf 1433647)) (lf 51132995510293) (lf 141304224768189)) (node (node (lf 31338296188949) (lf 12013748250) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543157) (lf 96764405874736) (lf 4362543157) (lf 4362543157)) (lf 53332690001951) (lf 3211535)) (node (node (lf 103914386137229) (lf 882780298319003656) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 14899069022) (lf 4362592303) (lf 4362592303)) (lf 7047274597) (lf 3342673))) (node (node (node (lf 2483101701) (lf 878304193461829676) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044227608580) (lf 127552879132686) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 127556839325892) (lf 16980582645)) (node (node (lf 95668115988614) (lf 8486529186987256873000) (lf 95668115988614) (lf 95668115988614)) (node (lf 3288719401) (lf 127553684439066) (lf 3288719401) (lf 3288719401)) (lf 12618104419007622332438) (lf 141304358756543)) (node (node (lf 85231410240267290920763402) (lf 882808893070671932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416524441) (lf 8560280145480326545468) (lf 12416524441) (lf 12416524441)) (lf 1843297) (lf 3326235)) (node (node (lf 34636696870927) (lf 1044909887320621064) (lf 34636696870927) (lf 34636696870927)) (lf 35738222010401) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 1006706695) (lf 1035935129564659776) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 8560009907512451268628) (lf 31338833158153) (lf 31338833158153)) (lf 1794255) (lf 2023655)) (node (node (lf 46732801187861) (lf 9298185932829023305780) (lf 46732801187861) (lf 46732801187861)) (node (lf 417811) (lf 10738073632) (lf 417811) (lf 417811)) (lf 14967087323) (lf 8657838145)) (node (node (lf 33537051025429) (lf 1466448) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 990899677543759940) (lf 35738222026805) (lf 35738222026805)) (lf 15504023779) (lf 3359031)) (node (node (lf 122608365592719) (lf 8559982881516640485388) (lf 122608365592719) (lf 122608365592719)) (lf 7121298999747529801888) (lf 827437) (lf 3424633))) (node (node (node (lf 9740205143286557491204) (lf 1135043458626453624) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102266259734690) (lf 990873288056635412) (lf 102266259734690) (lf 102266259734690)) (lf 7449862223) (lf 8389615675)) (node (node (lf 7822230220957885309060) (lf 806229005224329230) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516153) (lf 655396) (lf 516153) (lf 516153)) (lf 12839366271999406669852) (lf 3195139)) (node (node (lf 88521223397525) (lf 2023534) (lf 88521223397525) (lf 88521223397525)) (node (lf 139100906021045) (lf 14898937936) (lf 139100906021045) (lf 139100906021045)) (lf 134155989721314) (lf 3342661)) (node (node (lf 10625612834976808796184) (lf 120955675049996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 125908377247941) (lf 860241) (lf 10603749406)))) (node (node (node (node (lf 1335429) (lf 1135014318682636312) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 78072707842062) (lf 2617548835) (lf 2617548835)) (lf 44535120453641) (lf 1859795)) (node (node (lf 9887652997285959254020) (lf 125357748158536) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142328850567662002214) (lf 8117414153830718210074) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 117112149942421) (lf 141304224522429)) (node (node (lf 10330428896601853558792) (lf 12013797408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 140749300564016) (lf 4362543129) (lf 4362543129)) (lf 105784551419033653416149022) (lf 3326223)) (node (node (lf 8117288054694580748428) (lf 74774172958728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228243487) (lf 1044956067211837532) (lf 4228243487) (lf 4228243487)) (lf 7047274569) (lf 3490135))) (node (node (node (lf 4630618117) (lf 1116999921515298860) (lf 4630618117) (lf 4630618117)) (node (lf 11342766243) (lf 999877189984567310) (lf 11342766243) (lf 11342766243)) (lf 127556839309448) (lf 16980549861)) (node (node (lf 927837191354310790) (lf 8412580083304722071596) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4362477609) (lf 990876587799576602) (lf 4362477609) (lf 4362477609)) (lf 1108007568553951382) (lf 2105473)) (node (node (lf 102815008776339) (lf 891820490371940420) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 891820485741428804) (lf 1531963) (lf 1531963)) (lf 70925010313297) (lf 3277089)) (node (node (lf 88521357615247) (lf 9127706632) (lf 88521357615247) (lf 88521357615247)) (lf 96718788228421268019740704) (lf 1117020816129425576) (lf 3506535))) (node (node (node (lf 4764852231) (lf 1135017070347386952) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824393) (lf 891794094777729044) (lf 97318121824393) (lf 97318121824393)) (lf 1925339) (lf 113643749955258445950943288)) (node (node (lf 83418980840616371454885892) (lf 9150611991234194735176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 10738319392) (lf 1466515) (lf 1466515)) (lf 14967070931) (lf 141304358969569)) (node (node (lf 51131384569883) (lf 135804450734160) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 990900775847329862) (lf 68723570860085) (lf 68723570860085)) (lf 15504007331) (lf 3309885)) (node (node (lf 8191210140627843104910) (lf 76971182948364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 565315) (lf 8523735143) (lf 3539321))) (node (node (node (lf 110512261111943) (lf 94568200896536) (lf 110512261111943) (lf 110512261111943)) (node (lf 128655344124066) (lf 127553281785876) (lf 128655344124066) (lf 128655344124066)) (lf 13893165199) (lf 16980599019)) (node (node (lf 10268893331) (lf 882803943187972116) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 14764703780) (lf 1564857) (lf 1564857)) (lf 139103322218709) (lf 3383707)) (node (node (lf 86322065875085) (lf 135804450881628) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557073053) (lf 999920069864292432) (lf 106115557073053) (lf 106115557073053)) (lf 134155989721284) (lf 3375433)) (node (node (lf 10625756967207516209176) (lf 8191345237617185357836) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 8412670170696942895236) (lf 958547) (lf 13087653934))))) (node (node (node (node (node (lf 286725) (lf 14228676692) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 7231790287708884205582) (lf 106113677893785) (lf 106113677893785)) (lf 98531217785703672605851654) (lf 2056437)) (node (node (lf 900812293645844612) (lf 98966650126366) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3020201997) (lf 87971265249306) (lf 3020201997) (lf 3020201997)) (lf 5839167571) (lf 2072701)) (node (node (lf 14429642899) (lf 98416223698964) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 122053173428260) (lf 1466535) (lf 1466535)) (lf 8265136760400524181660) (lf 3178765)) (node (node (lf 121508719730843) (lf 639585921259388936) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 122053173428304) (lf 139100905906333) (lf 139100905906333)) (lf 128108608413863) (lf 3244363))) (node (node (node (lf 1335443) (lf 1116999920441557020) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 846754802653691918) (lf 55528894275619) (lf 55528894275619)) (lf 57729796874249) (lf 8389599349)) (node (node (lf 112161730035853) (lf 7379481341585722294300) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318524477583) (lf 108861986488346) (lf 97318524477583) (lf 97318524477583)) (lf 990909030104334484) (lf 1153060609204125884)) (node (node (lf 101715631349897) (lf 12013142052) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526453) (lf 882808888440160316) (lf 12953526453) (lf 12953526453)) (lf 140202699579551) (lf 3326229)) (node (node (lf 1302559) (lf 882780299124572168) (lf 1302559) (lf 1302559)) (lf 17114341567) (lf 8121032777) (lf 3244381))) (node (node (node (lf 10000343173) (lf 1135014320964337722) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 84672327663636) (lf 11745419399) (lf 11745419399)) (lf 876635) (lf 16443416757)) (node (node (lf 10403094675) (lf 7379562416274619760686) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409704) (lf 792721502729797664) (lf 97318457409704) (lf 97318457409704)) (lf 6376104027) (lf 8658083905)) (node (node (lf 981886983952621714) (lf 108863664291910) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845873339) (lf 107759522152516) (lf 16845873339) (lf 16845873339)) (lf 141302345490653) (lf 3359023)) (node (node (lf 122606352326799) (lf 6936642381429482881036) (lf 122606352326799) (lf 122606352326799)) (lf 141300197744817) (lf 909419) (lf 3285391))) (node (node (node (lf 10134610055) (lf 1135030264486920288) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 8117414150532183326740) (lf 128104984289417) (lf 128104984289417)) (lf 5436465223) (lf 9445854497302812360888)) (node (node (lf 117108525703317) (lf 846775145363636232) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 999895880608120868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810525) (lf 141304224555201)) (node (node (lf 51129505521677) (lf 14765416540) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810925) (lf 122059079008326) (lf 68723570810925) (lf 68723570810925)) (lf 7047258149) (lf 3522881)) (node (node (lf 53328528793629) (lf 882782498147827724) (lf 53328528793629) (lf 53328528793629)) (lf 1859779) (lf 69826438291503) (lf 3473789)))) (node (node (node (node (lf 548871) (lf 15436636262) (lf 548871) (lf 548871)) (node (lf 864779649745649816) (lf 84671925010446) (lf 864779649745649816) (lf 864779649745649816)) (lf 8486466154191170060422) (lf 2056439)) (node (node (lf 106507) (lf 98967589650476) (lf 106507) (lf 106507)) (node (lf 12684992653) (lf 891797393312612378) (lf 12684992653) (lf 12684992653)) (lf 8043744303020015894674) (lf 8389369917)) (node (node (lf 1253401) (lf 891811142845382682) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 107763951239216) (lf 2023615) (lf 2023615)) (lf 9298167940976408625308) (lf 3293453)) (node (node (lf 103914654638221) (lf 693629111821877256) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298010295745849426076) (lf 127558113624156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1108013067185733798) (lf 3178833))) (node (node (node (lf 1089541) (lf 1116999921246863400) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 108861181181966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 110514274869385) (lf 8389566565)) (node (node (lf 9961593105863866925062) (lf 6641602572536254922782) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 855780697969049742) (lf 1153006175592775706) (lf 855780697969049742) (lf 855780697969049742)) (lf 1098999269653250196) (lf 115457138711701987074490430)) (node (node (lf 828750302635278472) (lf 120958292295716) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526441) (lf 127555966140476) (lf 12953526441) (lf 12953526441)) (lf 9371954918371161129118) (lf 3195163)) (node (node (lf 34636831121423) (lf 108860778528776) (lf 34636831121423) (lf 34636831121423)) (lf 17114325167) (lf 136904835915977) (lf 3162463))) (node (node (node (lf 13221666949) (lf 1008911876090257472) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 7231844334202947633172) (lf 22542605918217) (lf 22542605918217)) (lf 1794253) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 9371846805035894243374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 882793493264105504) (lf 434227) (lf 434227)) (lf 6376087579) (lf 8658034785)) (node (node (lf 33537319477275) (lf 108863664537670) (lf 33537319477275) (lf 33537319477275)) (node (lf 16845856923) (lf 127556503011396) (lf 16845856923) (lf 16845856923)) (lf 123709958095008) (lf 3375413)) (node (node (lf 122606218076303) (lf 6936669403027247153164) (lf 122606218076303) (lf 122606218076303)) (lf 106115288670369) (lf 876645) (lf 3252619))) (node (node (node (lf 1122313) (lf 1144039662764933220) (lf 1122313) (lf 1122313)) (node (lf 11745468579) (lf 107762072190996) (lf 11745468579) (lf 11745468579)) (lf 6375989319) (lf 2056315)) (node (node (lf 7822230220957885309074) (lf 990890333439754248) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 107759522054180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 68725987057749) (lf 1157564758855778496)) (node (node (lf 51131384569877) (lf 901171) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 999907976310145094) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 128108474425541) (lf 3227973)) (node (node (lf 53328528777241) (lf 8560181039900245147660) (lf 53328528777241) (lf 53328528777241)) (lf 11953940559313576148996) (lf 909393) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645109250031640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079192) (lf 78070694576142) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 57729259987013) (lf 2056419)) (node (node (lf 1206980094170578948) (lf 123156980039726) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026184060943) (lf 6936768489915630878746) (lf 61026184060943) (lf 61026184060943)) (lf 12544308434414017740820) (lf 139105067049149)) (node (node (lf 31337759285257) (lf 10335739930) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 120958090969136) (lf 3825639465) (lf 3825639465)) (lf 69825498701855) (lf 3244303)) (node (node (lf 121506572181645) (lf 74772159692808) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 15570157672) (lf 4362592287) (lf 4362592287)) (lf 66527500755045) (lf 3490133))) (node (node (node (lf 4630585349) (lf 864785690951942188) (lf 4630585349) (lf 4630585349)) (node (lf 3154452519) (lf 9530359822) (lf 3154452519) (lf 3154452519)) (lf 110514207752328) (lf 16712114405)) (node (node (lf 113260302033030) (lf 9150611973642008690728) (lf 113260302033030) (lf 113260302033030)) (node (lf 4362477615) (lf 10335666202) (lf 4362477615) (lf 4362477615)) (lf 122609976631495) (lf 1153061709118619838)) (node (node (lf 85232590831888008332066826) (lf 891816092325429308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 891820483728162884) (lf 16711622825) (lf 16711622825)) (lf 53332690051153) (lf 3490077)) (node (node (lf 52228882915343) (lf 120955406614536) (lf 52228882915343) (lf 52228882915343)) (lf 70922862567457) (lf 128108474212521) (lf 3514795))) (node (node (node (lf 4764803079) (lf 1116999922857476160) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 720657311621971988) (lf 57727112224777) (lf 57727112224777)) (lf 1925327) (lf 2023639)) (node (node (lf 83417800140907063963435012) (lf 8412616123096857378880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 120957017227296) (lf 1482931) (lf 1482931)) (lf 14832853203) (lf 141304359002361)) (node (node (lf 51129237069845) (lf 974928) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026797) (lf 1044942873072304196) (lf 35738222026797) (lf 35738222026797)) (lf 15772459235) (lf 3424567)) (node (node (lf 7010483411371519295630) (lf 6936696424625011425292) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9445602264933595545776) (lf 1024045) (lf 3449251))) (node (node (node (lf 9740205152082650513412) (lf 1144052856904466556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128654538801314) (lf 999880487445594132) (lf 128654538801314) (lf 128654538801314)) (lf 6375989263) (lf 8523833435)) (node (node (lf 2080579607) (lf 98415820800014) (lf 2080579607) (lf 2080579607)) (node (lf 516135) (lf 122052099571748) (lf 516135) (lf 516135)) (lf 12839492374438441861148) (lf 3227907)) (node (node (lf 88521223397517) (lf 999920075568562268) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100906021021) (lf 15570108496) (lf 139100906021021) (lf 139100906021021)) (lf 127558718603460) (lf 3162439)) (node (node (lf 10625756950164884652056) (lf 127552744914956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8412670172896167502018) (lf 1056849) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 878300893853155356) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 96766553096206) (lf 6644080675) (lf 6644080675)) (lf 57729259986953) (lf 1859763)) (node (node (lf 95118293049477) (lf 126457259802696) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 7305793443383040573466) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 134705007206597) (lf 139104664395965)) (node (node (lf 84122774184073) (lf 16577200160) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120705081) (lf 990888682427482160) (lf 8120705081) (lf 8120705081)) (lf 105785658228184424664121374) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 96766150443016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341871) (lf 1044957166723465310) (lf 8523341871) (lf 8523341871)) (lf 7047274537) (lf 3539287))) (node (node (node (lf 2483200005) (lf 878307492533633076) (lf 2483200005) (lf 2483200005)) (node (lf 11745435815) (lf 9445732842930482954254) (lf 11745435815) (lf 11745435815)) (lf 745551) (lf 16980549845)) (node (node (lf 1204243) (lf 8412670155297269645356) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 999883787054333978) (lf 97318524526761) (lf 97318524526761)) (lf 1108003719927611542) (lf 8658083965)) (node (node (lf 837756402579759250) (lf 13154803780) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11585104751533025091634) (lf 13153992772) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 53332555735073) (lf 3227941)) (node (node (lf 122606352326811) (lf 8560280116893024223240) (lf 122606352326811) (lf 122606352326811)) (lf 96718788228420168508112928) (lf 1049465172316979368) (lf 3539303))) (node (node (node (lf 9597689991) (lf 1135023667417153620) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289447) (lf 81369229459476) (lf 128104984289447) (lf 128104984289447)) (lf 1053962173398220994) (lf 13872528070710259515448)) (node (node (lf 83418980840616371656237060) (lf 9150621013826612281444) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 8560280130087163756576) (lf 1482805) (lf 1482805)) (lf 16846151899) (lf 141304358969537)) (node (node (lf 18143888187405) (lf 122057803939920) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221977645) (lf 999907975236288582) (lf 35738221977645) (lf 35738221977645)) (lf 8634112179769926238370) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 9395535884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 581699) (lf 7449927727) (lf 3187075))) (node (node (node (lf 110512261111941) (lf 98966247473176) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 9933013012) (lf 1417261) (lf 1417261)) (lf 14966972559) (lf 16980599003)) (node (node (lf 10671562903) (lf 891811142442729492) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 15570108452) (lf 1515687) (lf 1515687)) (lf 123709890928797) (lf 3178761)) (node (node (lf 103914386186389) (lf 122057804071006) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 1044956066809086032) (lf 139101174472877) (lf 139101174472877)) (lf 1892455) (lf 3424585)) (node (node (lf 88521357631641) (lf 990868891218182156) (lf 88521357631641) (lf 88521357631641)) (lf 8412670172895966150788) (lf 1007715) (lf 13087703092))))) (node (node (node (node (node (lf 548869) (lf 14362894422) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 81373390077966) (lf 123705863938201) (lf 123705863938201)) (lf 8486466157489772093634) (lf 2007267)) (node (node (lf 7379454317793297612932) (lf 102265185058846) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009357) (lf 8117288053041151606810) (lf 4094009357) (lf 4094009357)) (lf 6107619411) (lf 8389615677)) (node (node (lf 10671546503) (lf 135799619043348) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 127550731649060) (lf 1466519) (lf 1466519)) (lf 9298167940976811344028) (lf 3195149)) (node (node (lf 88521223348365) (lf 666607514057605128) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298023808194401697964) (lf 1153043558988234832) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1108013067185963206) (lf 3260747))) (node (node (node (lf 1597587) (lf 878296495940796446) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 107761669537806) (lf 55528894308389) (lf 55528894308389)) (lf 12101532530700077023300) (lf 8121131109)) (node (node (lf 918828892453707908) (lf 8264952078723155656732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015240155279) (lf 10335420442) (lf 105015240155279) (lf 105015240155279)) (lf 1098999269653364884) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 417828) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622761) (lf 12617121852) (lf 12416622761) (lf 12416622761)) (lf 9371954918371161194702) (lf 3375385)) (node (node (lf 18144022454287) (lf 107761266884616) (lf 18144022454287) (lf 18144022454287)) (lf 12819325087) (lf 8121032745) (lf 3277149))) (node (node (node (lf 13221568645) (lf 900827140743299136) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 8117261028144852451348) (lf 15503581351) (lf 15503581351)) (lf 12175328519692063621130) (lf 991351)) (node (node (lf 14161191059) (lf 7896107279136445759534) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 8117414157129253093408) (lf 105564995961004) (lf 105564995961004)) (lf 6241869907) (lf 8658067577)) (node (node (lf 1286173) (lf 13289021510) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 1153029265336959044) (lf 138001394393243) (lf 138001394393243)) (lf 123710025212065) (lf 3440943)) (node (node (lf 122608365609119) (lf 8117234002149041668108) (lf 122608365609119) (lf 122608365609119)) (lf 106115557105825) (lf 876643) (lf 3309935))) (node (node (node (lf 13355835527) (lf 1035953271707844708) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 8560136008302017871892) (lf 128105521160329) (lf 128105521160329)) (lf 6376005711) (lf 1153058410315284664)) (node (node (lf 117110136316053) (lf 882803942382665736) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 107757508788260) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 53332555817045) (lf 141303956119745)) (node (node (lf 51131384602653) (lf 16577708126) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810909) (lf 127556637229126) (lf 68723570810909) (lf 68723570810909)) (lf 57731139018789) (lf 3547567)) (node (node (lf 35736342749209) (lf 107761535320076) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 110621361574202983892762670) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 16644595832) (lf 286739) (lf 286739)) (node (lf 1008894837821505688) (lf 9445426598155821203470) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 8486466157489704943750) (lf 2023651)) (node (node (lf 122891) (lf 123156845821996) (lf 122891) (lf 122891)) (node (lf 103915728511117) (lf 84667764342810) (lf 103915728511117) (lf 103915728511117)) (lf 1744981) (lf 114852675792889672658288700)) (node (node (lf 13745439023113) (lf 98416626106394) (lf 13745439023113) (lf 13745439023113)) (node (lf 2023575) (lf 882802291370393648) (lf 2023575) (lf 2023575)) (lf 1826911) (lf 3326221)) (node (node (lf 121506840682637) (lf 7231817306008113594376) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808193998979228) (lf 14764851292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1108012517094375590) (lf 3211601))) (node (node (node (lf 872488965) (lf 1135014319756378152) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 9530114062) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128106595147913) (lf 8389566517)) (node (node (lf 9961593105864873598986) (lf 7379481342685233922078) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450033) (lf 120956614574106) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 141304358985951)) (node (node (lf 828750302635262088) (lf 12013387812) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526425) (lf 12617367612) (lf 12953526425) (lf 12953526425)) (lf 9371954918370892693662) (lf 3244315)) (node (node (lf 52229017165839) (lf 9127460872) (lf 52229017165839) (lf 52229017165839)) (lf 17114325151) (lf 136904835915945) (lf 3318163))) (node (node (node (lf 882786900221427845) (lf 1008913531800387648) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727112241161) (lf 720657309608706068) (lf 57727112241161) (lf 57727112241161)) (lf 1925325) (lf 2040055)) (node (node (lf 1220629) (lf 8412580087702768582708) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 8560172043696106668064) (lf 483379) (lf 483379)) (lf 8255135771) (lf 8658034753)) (node (node (lf 51129505521691) (lf 135802974486598) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224227824150620029082) (lf 13154238532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140752589668512) (lf 3391797)) (node (node (lf 122608365592731) (lf 8117261023746805940236) (lf 122608365592731) (lf 122608365592731)) (lf 141300197695665) (lf 1024107) (lf 3375481))) (node (node (node (lf 40134926082057) (lf 1117019164512288870) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550791341) (lf 108861583835156) (lf 12550791341) (lf 12550791341)) (lf 7449731143) (lf 8523849851)) (node (node (lf 7822230218758660702340) (lf 12013633548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 108857020432420) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 53332555767837) (lf 1157563659344150720)) (node (node (lf 51131384569869) (lf 1466478) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 1044943972583931974) (lf 106115557187757) (lf 106115557187757)) (lf 134705812644037) (lf 3260741)) (node (node (lf 53330676293661) (lf 9395896332) (lf 53330676293661) (lf 53330676293661)) (lf 11953940565910645915652) (lf 909361) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 878287699444989976) (lf 1106053) (lf 1106053)) (node (lf 1008911880453062808) (lf 9529753614) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 40136939708425) (lf 2056403)) (node (node (lf 1206988890263601156) (lf 138550545711156) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 96767358402586) (lf 61026049777679) (lf 61026049777679)) (lf 121510330785989) (lf 141304224719069)) (node (node (lf 31338296188937) (lf 990890334647713818) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639541) (lf 127555160834096) (lf 8120639541) (lf 8120639541)) (lf 52232909938719) (lf 3260687)) (node (node (lf 121508719730837) (lf 9127100424) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523358271) (lf 17180917870) (lf 8523358271) (lf 8523358271)) (lf 57731273498665) (lf 3359063))) (node (node (node (lf 1409392645) (lf 1026927928967725100) (lf 1409392645) (lf 1409392645)) (node (lf 6912548903) (lf 8560280120191559106574) (lf 6912548903) (lf 6912548903)) (lf 1044945627757707400) (lf 16712114389)) (node (node (lf 113261375774854) (lf 9150620980841263448104) (lf 113261375774854) (lf 113261375774854)) (node (lf 3288703017) (lf 140747824168986) (lf 3288703017) (lf 3288703017)) (lf 122609976533143) (lf 9445881521099733975230)) (node (node (lf 85232590957988797898440714) (lf 12617932860) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 108864805060676) (lf 16711622809) (lf 16711622809)) (lf 53332690051105) (lf 3440927)) (node (node (lf 52231030431771) (lf 122054918258696) (lf 52231030431771) (lf 52231030431771)) (lf 96718788228421268288241712) (lf 136904835670185) (lf 3359079))) (node (node (node (lf 1543626759) (lf 1135014321366990912) (lf 1543626759) (lf 1543626759)) (node (lf 89464347826477860678582308) (lf 792714901499183124) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1794243) (lf 2039929)) (node (node (lf 83418980732527781374738436) (lf 9298185939426093072448) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 122056528871456) (lf 1532083) (lf 1532083)) (lf 16846135515) (lf 141304359002337)) (node (node (lf 33537051025421) (lf 2023504) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 1153029265337204804) (lf 35738222026781) (lf 35738222026781)) (lf 15369789603) (lf 3522871)) (node (node (lf 8191075032088930599054) (lf 8117288045344570212364) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9445602264933595480224) (lf 1639378441198141484) (lf 3473785))) (node (node (node (lf 79791760605869319544422404) (lf 85772107743256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128655344124076) (lf 1044916484390387732) (lf 128655344124076) (lf 128655344124076)) (lf 7449731087) (lf 8523833403)) (node (node (lf 5838675991) (lf 12013649934) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 127550328799268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 12839492372788973043740) (lf 3252619)) (node (node (lf 103914654638235) (lf 1112511168515915868) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138605) (lf 901200) (lf 106115557138605) (lf 106115557138605)) (lf 1099005867797004484) (lf 3211591)) (node (node (lf 10625756967207516225564) (lf 9396142092) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 7822338331541218279556) (lf 663601) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 954870333855924252) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 792711607125147662) (lf 1368227) (lf 1368227)) (lf 57729796874309) (lf 1728691)) (node (node (lf 94568470126724) (lf 126458870415456) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702695) (lf 882790194729222170) (lf 11879702695) (lf 11879702695)) (lf 121510330671253) (lf 1153060609606975676)) (node (node (lf 88520954929289) (lf 1112511164489383968) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 999895881682239536) (lf 3825541145) (lf 3825541145)) (lf 140202833862871) (lf 3195157)) (node (node (lf 8117414157133615939724) (lf 7231970428395444469768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953575611) (lf 8121032805) (lf 3539291))) (node (node (node (lf 4630683653) (lf 1026927929504596020) (lf 4630683653) (lf 4630683653)) (node (lf 15503532199) (lf 1044913186258354190) (lf 15503532199) (lf 15503532199)) (lf 876623) (lf 16980549813)) (node (node (lf 1543675923) (lf 8486511174787770613804) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783081) (lf 87966299226144) (lf 106114751783081) (lf 106114751783081)) (lf 1108007568553853078) (lf 8658083961)) (node (node (lf 981871590655615122) (lf 990899682174271556) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819341499) (lf 990899676335702084) (lf 12819341499) (lf 12819341499)) (lf 70925010313249) (lf 3309861)) (node (node (lf 88521357582479) (lf 990866692194926600) (lf 88521357582479) (lf 88521357582479)) (lf 106115691421873) (lf 1117020816129196200) (lf 3195245))) (node (node (node (lf 10134560903) (lf 1135024766928781398) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 9932406804) (lf 128104447402121) (lf 128104447402121)) (lf 14832738501) (lf 13872496543863466164280)) (node (node (lf 86321931657363) (lf 806225706286743560) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538930286629) (lf 990879886334459936) (lf 33538930286629) (lf 33538930286629)) (lf 14967070875) (lf 141304358772929)) (node (node (lf 33537319477269) (lf 127555362160720) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 1044943972181082182) (lf 35738221977629) (lf 35738221977629)) (lf 1876069) (lf 3375425)) (node (node (lf 1318945) (lf 8117414146134136815628) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 8523735119) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702989) (lf 990873289264693268) (lf 3288702989) (lf 3288702989)) (lf 122059683840142) (lf 16980598971)) (node (node (lf 10268893319) (lf 98416223453204) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 901156) (lf 1515671) (lf 1515671)) (lf 139103322218653) (lf 3211529)) (node (node (lf 121506572230805) (lf 135804585099358) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 120953661784144) (lf 139101174472861) (lf 139101174472861)) (lf 61029942616135) (lf 3457353)) (node (node (lf 123705863954589) (lf 8560289126291302236172) (lf 123705863954589) (lf 123705863954589)) (lf 1630279) (lf 811091) (lf 13087752250))))))
set_option maxRecDepth 524288 in
private def p18776 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfee1ef83fa87f30f7c1fc44b98caa12e2260c655098112ee32a84ba897f195425f46138c26312a61dc3df18752f862d98be0975b0f7c5d64cb3891e1412658c06708f62f2a610c08d02a20304610809a84e300941388142995f1dac37f4c6d89ae31b2652c1211916098412d8c37194a0832656c44908a61412655c2a506211f1e3d787c6995315b42b78620994f088c06a4ca5986e0f0c15f831100ca02ca651c3d104ca10c41648089010a04941508c989943118c64d4c9f80760a142b586f69933017c64c4c9d88c6063c64dc28b014932660308310978b3124039831f1789325e17b87550faa1d1c14d4c9588c6063c649c04301411c0e3ae870297e7117c5f946a582f21a92045c2650113022400b808a99231a3427a4c8f864e03a2646c1c9062131b626a862098cf31b4236846f1709319613383108eaf0bdc3b38756975f1bac63286ec8e5b1f7c3964ab98b92319a54dc5c10b7e154c2c74a838cc21bba4e6ca8313aa27340a789de95072a0c0a5816515352a0e5638159150527ee37f87078fbe1c1a3e2c2d7175d1e9e3d387c50edd274655c89fb02b6274255cc15702de2ae2155c2ab0621322e02e804501010d3e16b83a7069d272e4e58163029a059c4e749cb991605bc0ad89ca9917275c0ab8a868a7f14fc27a4c8985ae0d3a25ec6550979321e2e586208f731f543dc4c8589121882641c10d01a93206331831098ff0f7c2188c3a98eb31d43104c7d81fa0cca38fc7df0e3d2fae07e8bea98f71c2c39d81fa98f31ec43bec7d50ef91c863e6872098ef1f4c3d8472b8e561f743b447998faa1e6263ac3e50b921172639c5cb0b921882638c05d016d31be02e80430109307632a8c1c98db2db45b0847316b92db6234846716d931ae0de8c5098d3030406a414189be0502633c22104f5319631986a298c70f94310444182ea11040504c27865e0f4a220c44d027d10f6220843d184d3186090808298bf00640a14c5d88b609ea62dc4df02891c3e3ae870e8e771f1439d47a38fbe1e8a62ccbd909e9315e0b384f498ab03143524c5380ba02d2628c4df027d313e231818f0141313601780968a4f1954328852698970c1430e8588989300bc03a4c4786860502398c7c50e61311602380868d271a4c34c86209887018c216840a98830b6c16c802a987f1e4c3d58483087a13ca5b5c41316d508ee1f08bb10622102c206823b08f200ac24584ba987b099c09180869877013422f849f07ed30e6046803702ba0252199c08501060ccc0954c37837e070c18847c3846e1542297c7af0f8514ae29784530a5530d608284ba8d6f194435b466f8cde192435e85e10d51038e16a80e306520bb23c5c78b088d30ce3b5878e9863025c617c483185b1c3c3ae8792895b193c2564c11812e1c2403a87018f9a1c023f3cc110fcd1efe3ef87be979b193c5e64c2b8fd21f9a614c4cd036a04d2613c0c10269309660d809698471c4c3b5c7df0ed5308609a8c1f97761c12256c5b70959307624484bc98371c3c3ae87728eb31fa43ac4c19847e162a60bc1db05c9301e3278335180d199632785b30cc9305607385048cbf191c3148bb30cbe1e5e6088796978b095c17b8bc50e810b9616682e498270b541bc83250c7e0bb2608c7e90f9d1d0e3e48742981f1d843e9c7d50fa50bc616a82f0981b1d0c3e487d683b71d343e841d783ae0c2c0ed476582aa272a37cc6f90ec91d3e32786350e9e0bf43324c0b8e4e04623a9cbfd0e4d1d3e2a9858a8e9b1f8c3a7424f862a0b3412a824f0e9a0b9a37dc6fb0ea60bda3dbc7e90f6d302608c82f7178a1c9a603c6330cc929060b28a40980b190c1774c0382b2052c5284c0185ae1944340862085d70b5417542ef85aa0bba5ffc673067b0b3c19e4bfd8fd21e5a5fdc6790d691c8e06b876f0f8a1c8a352c4d9027d0ba616a82e88d431a9430286a097f31954080848909752f86327863517c115ee3278bf88aeb18f4351455b87260eec17b8bc50ebd0f6632982430ab61622097c5750c0e15ea094c12f05fe04a21ebc3d905f60f5a5fcc3350c6e19a25fbc1bd17eb031409f4bf3831e2fc602580a097df1b7c1d286b697db01240504beb865e08040964be9879e0f1418847c18f821db63e6876c97cf118c0248195014119ae198866a975b012c5d6440b87c2102a5f2c04b08c2028a256c3350cd51296252860909592f8e302861709451d263e487488b1b08fc2c64be1866a19a25efc0b5016e0214041810907560ccc5d84bdd883a2f3a37bc0970e121bdc3b683ec97b71c2c5ecc7c50f4d2f5e1ed856b00820fb25eac12101d12f4e3b8873f8f5e1cfa14ac29501592ed601c8bb5012d2f4634685d6812f023404b4bcf80aa01d25e6c6330ccd02b604780ac97970a8c05b4bc98042006c5e3c26501091dd63ee87748e9b0bdc3a68bc58fd21d4a5e1c11103e92f0602d80ac81c30ebc33c80e0977f1c14388c7dd0e212ef608f831097771f743954bb98e5a1f7c3894bb78f861ebc3864bb5845e1cf638487cd0e791ece3da87b29767121425840e18ca2148c36b86b681bf037c070802a9763194c11f8310975f0ea4340834e975b11841fc4bab872a07ac1dd4ba98ca22e9e123858e974b177411c829a916f164c2d188b6974708fc2c44ba184c609741884b9f86260d4c1db45518aa2160232cc6470cb1) (ReplayFast.packedGroup 6 0x366e0bd8bf4985b36646168d889b3300bc6cbc165012936566c384829b27339c37e4d91888e2f642784bf782e62fda6c7c3d105951e4e29e81a708d63634241471b8e361e4a6c6c78d0e222eca6c5c1a70155362629e84829b0f1c0c3c94bdd97ba0b9a688c055005e34423bcc7790f213616265878097bb165c5ee4c359a4618822abc3e10aae154c015840d081611e461a4d8388ea06bc0574d818b0a0c426bfc479081535f63888d6e9af7007c0434d7989be07726bbc03508e2105c5d98c2398460fb26bac64305d5322633f8c8897a72f4c11742c584960b122e5c28b0b9535ce65581d183a202d22e5c2a3014602dc227802104e9137626e85ca8eab14bc3aa4d71808215ac1f74d6f80b611c40554439887230ea3dac47b00c6102c3da84089adb010c6ac429588ee0a526b5c463030602826b4c3170cb5359e06b800900e51a060608d4287531a041d486b49acb0e9c0a14d09807e34226b1cbd9088d172e2e5845c887b014c21e4d618062014c69486ff0dfa1cb4388843c98fb31f40414d5f834e2eca6aec1831ab70a2c0534d598516028a6abc42d1875352e02e8cab0fba352a6aac045093e308407580f10c86048c1754d538e1e026a6a8c0b31a9f07240e587dd1a9b0c446a5c12319152f2e02e8bca98cb097c6324d4988e61bca655c0b5195602da155c32905d90aa615482aa9a8f07440e9831099570eac6554cf78a6e33da6a2c17f018a050a696c0f1039234b2063c0c7091b12d42464d43835235062668134994f329c3784d1182ba34446944c3d88de30f2646c1cb191934fe3ab879d0962197426384f299cb132c0d38ce5026934f637d874104b1045e08b87570f3934ee0d280aa8e2f34d40fa873b0e2d1f8e0bf87e280d701ac1884d3588ea34d269cc12910ed10f60d3843d015534de06080d69a6b06bc0554d3380b611c40d3814b1a6302ac5df80949a5f09545ee4d2d865204b2695c05300e534a608880729a4f306c65e4d2584421572112c22501b503ce31c80f29a4703a432280ea869f19fc1a74d21838a11f46294d1f843e00aa68ec7130e0e025a68dc0e901d61914175479b818205443cd4d198e1e1e2a679c46f19e5345e271834d0285343e23a8d0e81e70cac33340ed81e600640764c49989a27ec6244d1589c21882689c1bb199134464fd80949a1f06d40554567882a159a677c04719dd343602e81fd038606fc685c7dd0101159e2b383ec9a13124c1f54d078e261c1c04c4d058e0a026a681c6ef0dda340633c86b899ff0ea434086b899fb154c2c44cfb816a01941884ccf88ee333a67cc731088d33de26284f2977b04945de4cf58e1e0252679c567082a0fb42bf87690eea0b9a678c7750df91cae3958cec99df10b4031808299db03040aa813499d7040c083802a99d306943b48ce78e2202aa672c7310e2e02aa671c0c10269338612582c899bf1a142eb472b8e5632f266ec01f0105336e3b484cb0de53366320857299af018c015472f97f2102209bc27504ee086419d86f50e5e04da657ccaf07d9335622480a099a70a2c04f4bf188c22fc2668c28b17c9333e0298294999b0f441064ccb8b42168c03a4cc982e62fd2663c2650591331624d8620998705ac01b809a9983111427a4cbf803609d265ec49307dd32ee08a8070997318d42d485530ae532de08f87dc996b011c031842d0109327e5dd84cb026a00443794c678996030409b4c3d8afe0b9a614c02f0129308622f804d093e0ff2601c32906212f7e2158c3a8f5f13343d74bc585460b225d9c0530155089611286f0973f014c0564b6d88aa09d23f4c47b00ce02ea3f1c0c501d51f860da879b0fbf002405547dd84b6098418847d588f6019c05a47cd80a61c1438880ac8f97117c62547c9854602ea3e1c02f17891ed602e8bde8def00ec37b47af806e30823d6c3db193d1e7e0228c3c8f37024461446ad8c961f0a355c1511805154632585508b03192c2c043eb87b60faa1f7c3db07dd0fb61ed83ec89631934258465d8c9a2eca323c6470cb9196e323865a8967193425946498c921aaa354c6490d59101632486a8826702440994137812204da173c3dd080904d60488134815f023c05742cd859a0b9a058c08f016102ae04780aa88070f74201476787222e7a04ac08d0129026604680988137023404d475d98ce11945b6474b8ece1d2a394c7670e510bde3ea82f68e671d7439947258eba1c9238dc75d0e351e063ef8780802b1f7c00a47958f6a1e6a3c4c7b50f291cd63da87348eff1f243bf47878fc61f823a2c7e90e891d6e3d7875a8deb1f3437a47798f9a1de2379c7dd0de51bc63ee86f08f0b1f743d646018f961802268c79f09a1111e3c384468f071e1422347818f06111a3aac789088d1bce3c0844685ef1d5417b40158de6005237ac6f500291bc63788014978311c40478bc09897011c1fc466f873a19ba60cc653183130d62458c3497f719445fd4665866a19923a7c5a90e9d2fbe3288bee8cd7193c335458d8ca61632207c3e1081d101e1f084068d73194435c46b58ca21ad2246c3e3091919a6327866887ef0f7c1fb40cd85b60332333c64f0ccd0bb616a82ec8b17194c2c54ba78ca62e9a2c7c6530b1d161e32985869747194c5d145898ca61622206c3e1081910261f084088abb0f942ae43f587be0fd21fec3df07f9)) (q (ReplayFast.packedGroup 6 0x17462087b51c8a103c32983d91bdd3a0e21980849d0311bc6de4e7f88ce39f626686f29cf72dd421189ae9cf30444662800901a935ce23e805d1ae52f1e02e8045178d39de16d82d7028539d626c8db69a2b138c68a4e53804a04f20e2c47d038a02e2726c0c5028933ee61b8cfa9c8b195408483109bdf01743ee807d1bdd38f631d85769c4304746454bd380822f4a6f5c3191bd5155e307855699cb053c672472b807e1caa64fc091193d367e15d8d9e9b8711946e14de588423792679c04119e5383e2a48e3c9beb1b1c726443d806210f26efc2871bbd159e0208566997b00fc65e4dd18b26394a286c0451c4111c6238850c87330e647224db38a9637d2633c4631ba104060808db28d5b055463345978b2e1ab2694c4631a51342e1bc8d0a9a4b012c70743fd88c20ff22e4c5c91a491d2e194874a81c718fc0714c1d82023072332c6350cc939ce14f82a117791f963a187e4986730cc1f64e7187420ab22f1c5e30a3916ae2a985ab174539be2a385049a4f00ec6938dbe9cdb044406a4c5582fe3152625c42d189533d6232841b19e939ae26c81850a1532de7358083196e0212735c06100be2ef43ee8088867f0a2419f82a104e531860228c609987306c6614337866e199a734c04708622f1a629c5cd0de5041e0838c529ccf104c5eb4e658086334a731c13f08a602d2730c4670a6a120a72cc4671cb1359e0298d3498c7131427a4c3f87c6318a340c1490d011c9629e8421006a124c0888161187e1c0c3928d669a6f052469b42c585260b1272fc3dd098a11b43794e5d8abe0fd25fbc4df17ed396e023842d07ed36362358d8d1b112f4e5e983ec9cb314e42414e5788d6362272ac475015535262628d48939b107461e4717835e1c5a4e5c0c5027919ce339868e8557272c4e640e78c8a039c1554e53847217742a84e518642196a727c0f702312ffe3ac8bfe9b3f0c642d3862b0d9e367a726c6250b4e196a685c325179b18fc17541c78dc60cc45e6406b8c5601aa0e0c1c1038e342a725c46b19cf339c6144e499856101239ec73d0461391e34d85089c8b19dc3244e439c862a140ac8ad49c87052c0b28aae8f071db43c14e41901200aa71fc6d5179911060dd81750882028400f84490169041e1d58083010a041c63e8123047a0c4271ec6b3038e14b271dc165013138e626c8db48d3b1a743104c4789b206146234db782fa36da5f6c17b17d937fe23a8dfe978705845e14e3786520ba271ac0630109335602e8cd503fa02ca441c28b110538ce15180b28b970a2c2e5405780ae06ac0554d939b2601ca718c1a5021a0842717c02107b2102a697c0331a5d38b62378cf499e333c403b4e2b84e600940a14e298892028a713c145004a09ca712c05d04c2096c61b80b29c470634147809e9c43030c08e80ee97b72f6c04c4e1f808e0fea70ec1ad17652f7601a878f0f1a1e443b587750e022f741f64cbf868609da2e5c2a30b96028c00b801b16da02da2e5c2a30892113c65f85ca9c37132c0a781349c33059c29b84c51921385e01a842107d538562188c4a99eb0154173427f84fe025a659c3eb028e32ca3d5c4f519ea1eaa60fcc1f0129384e07c865c80d70c5c323406980d201aa31cc6391c230cac1754e0f88c20fda706c7e10e09382e0ab87e087fb012c1fe4e0980a611ac6cacd9500e5381e02a841700e530be61780949c0b0b8c4504e03829636ea166c4210905076e0ed82cc880711c42014e0188d6120a6ffc1b5176537f6140809a9bf7117c1fa4df9832e03b2514c6290c8d28665148a130ac62862514c56b0aca28a20ccc4630332029a6bfc4bd1afe12ea6fbc0531b2601d26f9c2d705aa37ca541c697150537b63b18b5908422cda3b1c41708362cf23a4c7490ec5379601a8caf13491d2e0738dec81ff1d2c3de40fb81fe03ec01549a5884200d403949a3934637944d24df583221a6c2834df383220f2c34d83888fc32eec38884750fc137c660d809a9bdf040c0154ded8c8a0bba6f5c2b1046a156a6f4c46b015d379e02d847101613796211841d1669268e20f8419084a268a6b4c62b1ad1309601d8c2507d5378e02980749bc3116c22680a7003609e26efc15701311bde1ed86f69bbb251c209893c9bb732640434dd98b9e1bca673c05319ce1c126ebc55f07f537566e184130f1e1dac684450d80b60b9a283c507089a14326b0c1491ac1041e08380fd0105374e5ec84f89ba3066414780a48807016c2014dcf89be06f42944dcd808e10b43da4dcb977a342a6e4c68d09ed33b62658cec9b8f1e9c27b4dc58e661eaa1e6c121008a0f0c1e383cd1a3632640618d0a9b87104c6c447198e1a1c6404b800101553706227844d0686050c01282789b7f00dc0b580949b7b01542014dbb8076025221ec1110292030406b871d0e222eec21e4db98106021407e87dc99ab010c66a8c709b6f03146dac34302852fbe2098417135d19f633c851f17dd09060158c4104820c4222ec67b0cfa11726d9c337025936c61ce84049b5f16542a84dad8826120a6d5c3df08be11722bdcbe10af60fea1c1c06708f602da071c38301c51ade33c86b69b5300e46d3c285012d36961d786b88f331ee43cc8da38b0217fc2584d659aca2fd26d0c1c50429367e32d8c0f076d34a60248195014d33160188d28894312846624d9d89be) (ReplayFast.packedGroup 6 0x26da20bc5eb0bea2dda20ac417160e10544d64b079372105e211841716cd158e2b58563160d333623a86f298a70a241614059999a2ddc666805918a52e262f485eb1711333602c8caf8bda17d45cb4c87984a2bca629c5eb16f12f4e031840c8b93160c2e44b7f99b634225b0c0531b252cc62b5856315f92c262fa8b308cbb19743dd49b18f5a2c22273c03b132a26c42738bd695f32f5c57949fb8242022a1c7cc4d13f634aa02cc38f00b2285420f85e916ed293e527895a942b2dd44b1c5ed1729256e5ba841516b11f9632786510dd90e3e02c838f050a1a3c57b85e915f11a3e14286718be617b4583438f871e39f228bc1691aa50e3e2f987ad15f901661e883e7071e28541328cc70596321c6578af300b2104404481210a2e152c54182a10f8a193c14f89531779145e2b5827d00760f6c5bb85c508ee0d9c3b984eb0e1e33a453943679ae202c65b8849314e10166579856b07a20994165827d198e0a4c2c886bb055e00ec04683db17ae1dc43b487730e7e1c44387809b028e145c272854b0542085c10981a512b6171423b87c10de602c4338800b00b22f4c11883150c5e0d9c12c87e50d1d256e4b0896318a5145e01d83d104ca0b2c13e87730e1e026c0a387690eea1c446638293011a0f6c4ad8b611bce100c0d28ccd042604842a48b7f1d2e3a2c28b8b7a92b7099401d83db085e018c0448c6116fe171423b84eb12b2256c7394b7f96fe1ed453c4b6196c22d6c2e2847709d533a604d816905122c9a657ca2f190f0f4450a8265059609f466382930076308c23580970e1a1c14384873f0e221db4056800b00a230942b587ad1ae208c4208848f18c217b46438a7d1b660b8c5974c53853e2ef2612c5ed15fd308e2f68a34942b0e3c50a89ae89d702343b887690ee614bc379870f0bae13ac04d4a15871e24ae2f689ba924f34540a24507945e104c51644e9885e38d2273c16f1be10e3e1c784e70842141c27486f7850a2bca274c421189a1c3438287090a5e1db404683db15e62ddc5b8856b1ae2171423b85d709d21bca283c4e7084228ba273c38f07a23ae43d684e7124e2bca273c7ad07b6313437b8c250e0a1c1c3c78af30bda380428384e716051f0e14482c68a0f02342358c52871f141c142838f08422bca1c7c507050e0a1413e83d100761f0c029838f124f014c13e803b124e0a4c161824b00ea174c657438f8a960f445938af903221a6c6d9838f08ee123c3a583eb19d20842493c03b08d62e7c2e98c228f87141c1428eb71429141e3e18421145e00ec04b87090eda1c14386873f0a5e0f4428347c58b8216fc2a985788a0f1084388854b007602341ed8b7715e6171423b856b1ae22e7c37985d7091e0a4c26186851b661bac2838ea90a062c9c0bc8a71089e0b8c3e28231043209ea3e1c03b012e0abc3d68eb900761c24380805300ea01cc38287110b222bcc23580ab173e03d41cd82351256249c3e14eb98f5a285a75bc5ed14353ad62b585d6996700ec383876b1966026a745c03b0ee61c3c04d8769011a0f6c2e28e9709d61f02344c067081114fe344853e983700ec2818509091e051c60d4c8794fa32f45c74b1182fe3a2a286c27b1572321a09dce951621030e09d84b90c121224061850d03120baa6e0c5f71b813abe0a88ea51a09146e239851a995b1124229847d195a3abc2854eb3829607d2758c7ad15e5318e29b8c629d5f1a6c2a74a4394ea3a945214dc9892613146e44ea98316141a73ecead0ded11b62368e7c983f052c60f8ea881df0b540774ead8ad6158c57b4eab89b20512754c14b1a853a9e6ec84f49cc71f9c202472b89961caa220ce6308813a962398e7c9b8b3a846e28cec9d47123c70b4e63802e00640dd81751cc53a86265849302aa13ca74fc4bd0a613a766328bbd0111056e346815b09e93a6e36c8bfa8d4b06ec3524c6987420f520a6c14d02220b8c63447c187da1f042eb4e99822229c274bc5c508de1bca74ac5ed1631374e684849302c2374c3b74e93832a1412748c6a30dd137867478de097a715ac5e94e8f8bda17dc58c4e898326027a061c045023a030c075479582fa050a32ec7950cb9360607e831082770474061810a820702dc228845508fa00ac13d80b3020604ea590c5f30bda2c823cfc42f0f3e3604205440f88f6103a671c14919c52afe2b5880a81b7003c06d4a8f95f22bd45478abf1d122972064c0c902893a360c18e8b89b2142a744c5c5051937865888dc18bde2dda62fc52f0bad146e0d484cd0a350a3604884cd19f21a02053c28d068606046e08de118be029a73ec0911cf9393626f8e4c9a8b17dc4ce4a87883e293e2098b6682770e9c09d81d883ef058c0fb4a4789b23512520c16302d2293a355c6ab148205740b58a8694831aac5208a469957068c726819e83a301940e84ac78996056427a4a5187c210dc401438f878e0e3a3eac0670faa06fc655440f8ca61954033840e949729440b7816b14952946563816914a1306e04d8c1b07d53a1e15381c301653a1603e80889bdf0f1c1e88b309987259424989009917048464547b599863422091c07d07060a9c15287d508f60f8402e80451c42322c62081231a963914309c653081d01f61c182a70faa11ec02e826504c21ed403e840b0812184c0848bb08f6b09841328383054e0a943ea847b07c2))) (q (q (ReplayFast.packedGroup 6 0x31410fc02b00ba0a8c10f8d5083b314e444f411d83b225ea05bc05d018a011408e80b70166114468f8d4e84032eec3ba825b1a85076603e805d054602cc0228103043e353c5e5847d08aa0e0c0ec83a704ee09f459e85f107062ba401c8383167a08041248265059109261468ace84030e0c2088bc71699076602e811d016e11f40598045024636e40ec843304ca388208ec0450246017415282a7119a09943ee8433023901f602e807d1d0e0804021824913620202124c05d1d0e0af43ee420180fa34844b5838300ba080465882a3037e10cc59c80b31c4a29a44f1869d034a06ec3d78a9c840301f44b583ff054606fc7128433040202220dfcdcd008e0f7c02e8e87054602cc71281bf037602045de821f00560924066861b0b0d01f62e5807c851b025c383878f1cb22e4212dc009187901f64b589b31b9a01f412d85ed04fa276c577828707ba11bc5e582a3164e115423e8cbf151d096e13e8dcd050a0a0c2f4825a8257020409582c084b717144e489f113da278423483dd17960a8c22a847d197e0a3203ec96b12d217a42f6896b13660cbc1308d7300fa096c2e2805d13e22d7c53b8b8300720f747578aab191a38ca197c04700ba0cbc04049b3870625ac2f685e9168526c65de82a519a9268601e815f05c603524cac5eb168d25ee1c189e692d717b402e8e6907062cf2100c05d1d0e2ef4152820092b70b8c118473d82d20b8c39e809a91ab0a3c74442bd84b60984021805d1d0e0c1c1878e2519f60af4714428d93fe276414689d28707172c46a838313ed241e23e8bca91ab0e0c2f689ee91a31db41f748c7950e256a164c05d054e231c05940fd81fa346a100c05d0166080416448cd9c423532465c14b02ca2aa2463c3a305911a7613e805d010a006c5e582a316d9047608e808287070494151869d083e16441c1895a8d3b231c6588a4e8d2b1a5434e48c982ba05945394275851209d2463c41104ca02245e38017065f0a8c02e80b3059204ae07e832f025523160298cc4918735e40a147df834e1f7c70d48a788ca36b2122c179114d09061208245062122c61a18e2a915f0d0c0a247c1863e014c5cf80ab046a1f02452c4d3031639ba3eac46914751f0607a839b18111a2e34584f882e705cc0744221844203f461a47b5834e386a1b9c37301e11eb6217840883db137c6db41e583ca07b45b044eb8e2213aa162cde3058a2e7a3a4c0531bc611ac16280ac8e8b06bc6b7460f8d221baa2dfca41164d03be16d80ee8b73065c656458d82ba026a2b1c17d17e90cfe03082650ac60a2419f82cb153632641e4860b0ccd158e329864f0b7d145e1e482ca89d70a4c05744e78bda298225fc5ed160510de0c28e38882f06146da43ed9782177423842c78512098a14ec0970e0e1e3c382871108d60e3c5d981e91c0104960928eb084c736dc22d8cbe84bb0a8c3f442038cc6351a0ffc15d1cf104962f687ad15fd02e61e482c280cb11ac3c7878d0f221c1c388870118522ecc0f08d2a80b30f24163401780b2005c3ea838300ca01643ea80b900ba02cc00b84110116080466340b980b21f541c189ad002d0196092895a802f016400b805d0faa02cc0df8c7108aa3a1c05c83d105920b1c1e881ff05121f7432787e50a9601920e1c3d1198d02e620b807796f217b45cb40658c0618343288e90802f01941f380590faa0e0c21b8017082e02a40ef82af025e158c4d888c907a223541c980771162163446c8239053a1d143af83bb07720c4c18e835111a218e446d4077872608d418c829d0e920eea032c0590faa0f9c1c18417002e26c403b83d10592097413181c3016601940288021003e02e422a845304960b1c5b3828904f6080c1a48d130d4a2e8448387b512f5080e01d8c110076266c4d0899117ae055c6f841c3886a070a03bc7ad125d005e00b80590faa0e0c1f38437007617a40978a4311920fb42f6876913662d7c2ee87751c59005e3ea8b6700b20e0c0e2875d15ee0f44164826304ba092c1638289097e005c03b85ed164e139c57985c500760f6c2b58bd70ed213ac2ee87751c5a2d6a0e1c1c3037e30dc5d886030c1e193c2bc85b883ff0b5c16c827a80ef114c22485c50076152c65987e518361bfc34287c10ad625ac61b80b3042a014408680771329005e0e285c500760f6c05b80b9003e005c0dd88a5040607fc68d85ed164e145c57c48a58b8a00ec3f28c370c32369437586850f8215ac4b544bf8faa01645b38383038a2bdc1e882c705120b24131825d07ce230c224845308aa231446584350bda2c9c45280b3115e0084032827b097e33fc46388cd0a322bd45ae8b7b0ad63a2c5eb48a5837607fc452816f02ae2aa2465c3d1058e0a24164826304ba07143f288cb01660084032827b05ae33fc5d0834b175d231612581c50b8a00ec2a58cb31196306c37f80b3042a1a14028810d0f8201dc2b58994918707141c180b70172007c00b88cb040607fc21a8d1b114a231417485ed11860d7c59348cb83861f946818c370b6e16bc30c88cb0d72176c4664af7882e17b45bc4a438bda3ab228bc7690ee6145c52149958bda26524b5c5ed124925a62f485ed15ed1f561518058824b104420f8421149e25ac4b489b908f63a1409287d497df15ac3e04b67850a321a583c41316d126b65f783e71bda26b24dbcb730842) (ReplayFast.packedGroup 6 0x1882146c06708f6013c0ae8c390e161cec387808d02220f9c2e285eb051a08ac0888073067201f40948b7107062a9c0cd84cb102a1e2a1c1c1cd01690ce6287859109ca0e0a0e9c1a5039a074c0f9890f1c8a0ec4331833887532ab40e68145075214b21c1c42718f21502146cb7318721c2c39d870517760574340828c86cf14dc5b8428d80ce11ec115847b0856019c20585850a66254c5bc8aa704c207243e4426180ce11ec2078be90176198c68186ed054e0ebc3f4404f8bda013a101c2030dd9013e4f7804f04872cf40ffc07d1cf60492027c07300fa013c14689aa809f01f44d7804f13dd053615181238512048a027c07d009e053459e802f11920254384876d06ce2bca0a6c14d03fe2cf2115c1f5034a1f220ffca7100ce11ec03e81250822102c2c1868907b60f84620840f0b8a04440ae8c390e1a1c14297812915e60a142b585d70bd61a145bc83c903fe2a9c7528b73096a15143758a8304c107fe0c28876829b00bc1f08067188211ec2078b270b7e0a1c04a870d0e121cfc3808721070629ac57389950222053417189a1153e07fc05e800f082200ac39e822b0816090c2af824b054617043f4866319190e0e593802f0b7e0254384872115e629c40178111050e15ac4d0800f0e790a366f6828c8177323418882a701750a364f48125166901ce2f6807315a5098e0628c5502fe34b43f140738bda01ca10fc75709a101ce03e8073135d04ae20989a680e7172c03940b785460b1a039c5ed00e601f44f7812b043e0a341c182a30512098c465802f011a0f7404a87050eea3a5c05b8aab09962df21c1c3ff08710a36039828d011a0f741c18e97098636dc5b884cb154d0a36039807d1876127c610845f082216d414682a305120b0c05c83bf032e02341ee83d90eea3a5c74084c3095e142c2828d0b17f6153c6fc8beb0a610f6601787050dee025a10fc9ef164e01cc095821f07b2058c017808d00aa033c1ee85c5050e025438687050e121c2c297875b1d2e1c045ec8af316e225544a8868d0996397c26384c90bae2a9c5b985690ac207343008e4d0f120cec24a836b06d213e411381f100e10f66593849f1842117c2af8163005e02341ee85c5050e025438687050a5e3a5c2f585d709862de43428b110a062a9c2a28ea516e50e0e3828d9916e10cbe02488d48593123c69240738b9601ca12dc8d10e1101ce039821f87ce17b4095407380e62bcc03e899713ba106c5608d1114bd01ce2f6807283a3117431040b780aa2732039cad304b601cc4f780331d32074403e8129016e232474c8a71011a00cc02a83dd16e236642e287050e123a5c6a487010e42130c2658b7300e22a9c0e68ca7017a22ba05bc8c91d320ffc59381a314e22dd417180b7114101ce12d821f00e627ba152cc6d08be151428186eb092e09863578620816f0bc4321826080e701cc0468e99006601541ee8a71050a025c0ae87050e123a5c3808721098601c465380bd0182105c55340739d3200cc02a8b270b7e0a0404d87090e0201cc20880b714e1098631c82f105d20c9c2dd860705fa163a12dc5ed04a90166144805884ab01f44d740b7850a02dc384872102ba00e417189a101ba003c247873d0abe37ea10fc21f0bda2b3210fc07d043e269a124c41b1a21087e3b1821f0bda29aa10fcd110bda2792100c88d1c6e21ea095cb3d07fe01f44d68125025507661448cbe83a3107402a825519e230f20dfccf919d906a61908256833f1a3427c412b8b9627ba091c4d9030a22c2081c63f05e102de01b858c80fb01f44b985ed12ae01f61c1805d00fa02dc08e8942816f02dc03e81031b9a2da2081c38319622cea05bc07d016e048a061c17b17e102de08181d100fa2e4c03e8aff0256067c02e80b702060ffc0e8875d018639a403e803915b62ad45ca853902961064617419f80fa2dda095c0b7033e040e081807d0247172c4fb4103816e017473481bf00fa2bfc05b807d0206048c02e8e69179611f42f98b9c8247241c5c241038072017405b8e6900fa040c5408a7914aa106472c878f0e0e369a081c28500fa02dc091807d00ba39a45708039008e0a8c0598103034a08643d78a89039607243ee812b0512159439e8aca824701747348b7718721c1c3c78e5908322e5205bc07d07062d3a03ec07d00ba02dc08ec3df008e310205bc383127901f62e5807d018604740e8812316ca01f4061811d024602dc4f5419f80ba0f7c12440b780fa030c08e8123016e06a40cf8ad082af055c15e419f82462a9429c819f00722bc20d4c07d018604740918b58833f13340d4814b011a11cc60f809500221c143c28e7f0bb2147205bc07d008a017406280b707be087a061c1d1008a048c02e8e87191632943ee82611a1a030a08ec07d03a2017408e8e69033e2e442f8807d03a22dcc0cfc11d033e07642f889ee83b3017473489f483a311f40e88d7305f6352a0cfc25b023a0174734807d033e2b642f88ad2833f143c02e82a31cd2011408183d9004a2f2c152857f040215340ec8af316e2390c29b88ab033e0a2414288be840330ec14684111aaa051c2f88b2704021c1457982bd807237f2100c201154d0a9628782a50a9a2dd429c81d90bba2252152cc3b051a10446aa814716ea39643c78707012a00e457e428d893e16e212dc11d00ba0f7c03e8249808a)) (q (ReplayFast.packedGroup 6 0x24f449b82870002002c4808937125215ac39e41018bda2532077c71108d60b5c16d80ef015634d40d281d300c6047404e820300760402077c09d01de0004028811d013a04042f68942820304042b5892882030724080825d028e0254384876d19860fba080c9171a4e23e2077c051023a24ec6ee8124813b187430580ef11de0a3404e804303960404028805b023a31044918579157e24ea0e9c90d18b6252a080c46b0e2202ac0d2891305ae0b6c0a2844d1ad9027607788ef020208ac146846b05b20b6c166817b03020b74028805b00a623a446f88e507c200ac025809d11ce074c47142dd8e220b6416b82db015602b40d2829318ba0512166c0ef122508ae12e891711c22fc44858725084208aa146c10111de03bc37e871d0e721e343d0828d059a097448942cd828e0b3448b88ed02f6060402989031272331408880310822108449f8d25091e24b417180dc859b244c72b84110c16187c0bd8181059a129c69242cd8a7a11ac16e88fb059a237a16ec53d05ba080c5e188e685bb14f4392849300ce2392146c78d0ed2040447780ef0c32182c02181cb122609740a3817b03021a8c668828d05ba23f46e188fa85bb14f43d0873908d60b5416e8203126607d4346806701a2225a16ec53d1baa124c0338934851b0b744a44261807a256a0cec28f0339040647780ef0202244a093c4631ad903be09388ef06060c1c09881d5034e11ac04780ef02920304146853d0996339470d800d0e622eec22387a104c10a360d3846b051a1c446af8d6f11da252402181ca851b052406781a702621bf43b4828d11da010c0e58881129206741478be505bb24fc733892c851b014c0888d61087a2694208848f1a4a24fa077c1a708d6186430582d905ae0b5416d80ef00861fd43f98887110a00ac02880ab0e260b1448188d50d460a3449c42c58f4611ac047853d029e132c3c082618b9e13d2077c0ef12060a9c46f40ef834e11ac02482c511da14f40a784cb04c21ce43d081f509e6043424780ee858b2594153c46b034e2ecc38987a300a6023c29e814f0996339427a80110b9e1e02146c35b1115049e181830702620754477846318ce049c1458d290bda2412093c1a71ada033c17c830705aa049c43c811111ca238c14582e3050622b2131c49f01dd09863888bbb0fbd0976181830705ae0b6c09e8d791ced09566be870484870694726422b8a7a00d447988f91cae3824024878f021a1dac75180ee84070b5c16d81a5034e06bc4858c5b128107fe16b82db122e316c4ba41d38c3a182c16a82e3050615ac2bc88b883a300bc23587050e121c4438082c4839b246c49881cd009e25ba0e6c5cb1261072e16c82db07c2335a080c183020107261f082d905b6011466b419f80ba04720a6c063023904b631786728203136473b40eb81d60ca4078404f8bda013a06bc421024902f62af8cdf0a05013e027807316b1013e02782548177157c24783fa816f03141a38794809f013c4f7406782ce067a027c04f017602dc06b802f025a11ec21586890b8a17ac033852104b9019e01781c911960254386852f00ce11ec215840b0b06161434484b5096e0f840268c41081e02f45bc83c90d26040205ecb27050e2de4033847b0856102c2c28689096e0f84620840f17d2040434285d70abe0fec1fc8575089a1abc101852c816f035c027802f017604b40e9854d08f610ac34484af016e232c04a87050f0a2dcc28d8aa6816f02dc5938163012a02dc593870b17b217ac14683e100ce013423d842b081616143448c41017a0982096c3e100ce0134620847b081e01f461d849f1842117c2158263025a134c6d58555018e2e2426985450a061a5c0e8412d987610ac2e285e9011a2aac5c1814b099a307c23980950022346205dc04f0b8a01f405d814d167a019c23d840f024a07fc2088b7112a61a242058d9902ca12dc25a85850b061c34385852f17b2072455384cb0a7e2de45f4812d0202148428f87e90dd20a9c640412d8d0a1a4c27b8b2707d204b20e4c1cd04b9053604685c50a9a074c0a68b41167e36640b287050e1608ac6a48bd9104238640be8b26829b02342e283db024a26dc5b88d991a921c1205dc243017610440928b3c825b0a1c2eb41018dde1bac33186b3062102ee05d806708f6103c344840b096e12d42c285830bd6254c5bc80ed97d2151454186210d5e183a05dc02f00fa02ec553814b012a1c142e280ed16820b7454f40ed8b8a04944db82dd154d02ee033847b00fa05fc62a81c9017610ec344840b0976182430d84990b120bf409680ed029a0baa05dcb3d024a104462a81c9148e0b5c0e5840f174205fc033847b00fa1a2420584bb0b0a182424c80bb0f8a040419580ec84572eec11582dd1a922aa216ecbbb04563a92146cb811c322e1a115c3db0022350c54f404f8bda013a0e9c36716e5066e2ac8588809f013c06bc5e916e902f6084825c809f01f44d78a7113de01cc5ac804f0222057461c870b0e760a34239806708f617ac2ef822b00fa04a4033847b0856102c2c185850d12103c61c870b0e761c24390870102ba04445b984b5017a1f2429281cd0336228a05ec53309a60ce4018811101ba035c16e80bd0012030403883a90496074c3e4428d809e10ac088807d051a04a443f43398a66123c22f8dfb1b56140c2b7867b12a6) (q (ReplayFast.packedGroup 6 0x121406884b30ea6046a04dc4891afd02261ba8c8880c30994274405f8112018402f8e9c8113020c042825f177901ee2e284770f1501e60e889250c1e01ec03e807912b2011c04680390112243c0ac84cb039625844a282850ce5022647a807912b2011c16b8173039608ec4a28d970e0a1c4408e8d6f0486257203cc04707be0b6416a82db1876127c13180f100f2037a03dc1d10112257c30582f90cd21874182814d0b16026c03d85730a15026e30e860b0ae61562044c60f03a223fc01b804708620994492828501120cfc0868b2705c605a404d87090e42035406e800f091e375c39e433f88620be416c8e69029a0cfa08ec711023a34d2339c3ef1a09198e26285350f5518ae5df81d48c3f07444a9461b80de001230cc11105c621f221ec3d117890b266b082c90879183e66888ee8c131f34626446d88da1c1208ec0510239072616a82db0391091e029846b012e0a741238c488c0f014c6f2460187be0f942bc44eb8d5618044e789c70292275a20ac4eb082a268a300c6010eca270a300c161029e27022f8c043013d17860da8dc48bbf1fec15987f68bb31f4c32345bf8bee2c522ddcc770a8516e602e80b28b4717846d843998d820e622d0cb27133e106c591459b804a09ea1ccc6590fce0e622c6c5ed15691626224844d0a5915fe4e88b2a8aeb112c22b85048ad3146470945658892102a2b0cb09164d146e2af859f0a3515662ac85610b36169446e456191b6166446c45598b26168444e413d918604f228dc82d0b4621a2285c50b116e146c46e452182ce0a0c3468520871f00bc1c745578bda2e6a278c2870d1a08aa24ac4ef1651105e190865e8593104416442478e121c043828711005e091a1c1c0890706323c20b440f898a14d42498d090ed21dbc72f8bd90b9e13c2194c3290929073e25b81cf081d15562e78c628a9f2efc69a454d8076347469a453f893e3a4a298cd9902ca31ea162c46b034e33940558011058a1c4a292c0430145144e2f68b2e890711ac3b4876d0e221dd43c88d6f0806144c24144ff8c4e167c32d439d8bc21afc1ce865b0fce1aa212dc56b04b50ab611e82ac86ff130c1f7423389fe0dfc350422d806601c2002c233000a08b2101c7a30f7e080a290cbd70a3a1dbc2228c588a3b01045f7451b8b3a22d2285c5a70b32167c45944f58b5e3062275c41516990ce623583391cad138e6b7871b114d13460a587e10e0a380a266c79b177237fa1d7c055075d096e142825a8993138c2708ca8898f02540ac8e0c877b0c9c5e643b9875a3402179c3bd05e60ee225dc34d0a1912be3158c171ad112661db8c0f1ad11256031842d008e33bc0428bf90b562f4a245ce590e3634d2166c047059909460198251179d0c1e22f830688f7011c2168063010d11ce0b2815d14c904b61ad812c88db0f74236446f8bee2c8222ec0c51ac9031e26d80c6888f067c6e6443b864237d211dc02d123104de0488136844b00f4112406980d208ea211c42317b910e624d8ca8884f061c0248cd2883b11d404787110de6003469a44178706346a207c0630f3d0fbe1ee8e968693056423b81a7193e1c146cb8001000633920e7c1cf069239321ecca9500fa282a1dfcc4b1c3e112439743398f1e0ce43c6429d805e0a721d7c465083636521d4c61b0c0e129a1c1c01919b90dce0b782bc86cb2e342498a7a84b700ec12d436386c6235c1ae88d286c70d8c1b288ce84b7096c04d42478f8234aa0cdc247033502de27180b6859b312c21680630aae0b320cbc1971cd50d9e0b68dc8828332ac0a043398e5a1c443ef432988f20c46031840b0b560212175c03b07b6023426582ea860f127c45242eb8de61c1404a42dd976e38ea166cc4b19b2396a146c1a71add08ae04c870d0e1614bc5ec82039982175a0cbc197018a0dcc523417185ca05c439a875083ff0cc431a86e70ccd07962fb8b0a812b056404a4065805e106c032827d0539041620d8465185903362458105019907560298e5483a718dc33341d18bda25ba0b9c04505aa0b6c0908172839b11ac5cf41c9808a2f52080c07d1bc103be2308175192501ee03d811c813b11946ea402d8bee24c40e6891b11ee11ac04e802d034e052c08081c901de09f416c82d703a2018c0e98273023a0a4c49080af177e36ea0e9c27d05b20b5c01c80950e0a13ac13941d1850a248a0e4c09d005a34cc01c8928820300b404e814b034e026438287111ade03bc0808125127a05344a34101813a00b40a5809901de11ac0d387050e2202ac000805100161c2c39d87090eda1c6439f8303060e04c40ea8101008e040402281c9120224f4494856b1ae2034411841c9890207d2080c7f5188103be01681a7013a052c72588ea805b027401680ef00b60f74489846b011e0b5c16d825d028e0264382870b0e222f640558d35034a074c0a281c903fd03be04e82850bda24ba032c46b005e106c03281d109060794614402d922600b404e825d028e03bc3828711020223aa0e4c4c30a7a3a9a080c2d705b6014c7258d35034a051426f85ed12f903be0a38c391852026446f817d050e2392016c09d01de1c14080825d028e025401680390396248a080cda9121103be235871101de04040e480ab034a080a0e4c09d0392080e48981d385ae0b6c75541c980c60c0c18382d703aa0974523811d030a) (ReplayFast.packedGroup 6 0x189403786bb19fe1ffc1ac85d1076e202c3b085ab0fa620342cc865a82170f7c400861f00de19441f2801d07c6008c28786af0c4210ec36d85230a3e203c3fa880702160c5418e81e301f2020c40187f10b36169432f8804877709643fd8801056a187c408806f0ca20f941f183bb0d5e188421d8549158510ee40082b500de096422b844b0052007401180270dde39040748637101a140c40285dd09da2c721ddc7fb10020ad41c9806f0046096422b844b00520074013843b07761bbc72080e9101a33fc2ee87ff16262c7c1ac85351616095c58e43bb80de1aec36d880f0c4a0c741dd85d90ec110ee12c8ac2821719441ef8023004e0f8421984350876319403f85230a3e042a21dc3df07c21bbc2db84328213115c1f1845107c212e425e81090a59076e18b81db00d510561f183e102121302200c62f0c4a21021c8c44b003a02842b984e883e300a400e8023004e200472081f10fdd04e640787ff063a196c1c883590271096612c837d04ca0c521bec37d10210f362ea87f886fb0f7c097833684b30abc3fb881106fa08d640785a7046a09640368314846b0f941f08235046e1fec5d3880c86fb10541be831587be0f8421a88031bda0c521bec01d004602142d883378ba2202a195c3e507be188c31686250af221a212cc32104b10c66330862084b30964606843a862b26b44d3414d807a05320e4c1c90799098e01a8e0684af064422941bb863206ea0d4c5a7035104761d2811c82370cac08d42338dca08ca0e9c3a51d3501be342806e829b0a0439e40f3806239b2027c1df009d03a61f283e109e901be30e806f0662074c074855d0b62199c30280f3074a098a079c5d110d903a612b858d01d21a7406fc80b10060fa4402406f829a153c1be8673029a03cc41e806f108e15742d885d110a101be0a681d310b21a2442580e9109216341f488510cca18d42008829066e0c5440c806f01bd03ce079867286fb1b2442742cf829a200212bc54f04ae1a7436485d110c1095e40786c70a9d07fe11c87fa83a7153c0e986bf0d7a21ca0e9c58d0a9e074c12b80e906fa03cc256866b03fe21ac1f482cf10b512b635e854e859f12b42d682ce86fb1af442e42cf8a9e1af44358843105e21c411385db15fd095e35e86c310c9074e0a6854f0d7a215a0a6c54f029a1a9c33d414d8762153c33486a510ea153c1f283e307c2053433286350e9e20bc60088710d560c6415d8237108a192c2ce8689066e0b3c1c8885f103603dc37d874104b20df42d8855c829b1a942c6854f10d61aac074885d07d2216c2ae84ad0b2216b441780f310e20c6415d82371086089c12b85970e8103a61ef801d07c6009c0a6863703a61a7c19580e88d3f0f7c1f184fd0d3d1aae36586aa8dcf18f435ac3df07c6128a355c6d310c91a261f183e10d111a96365854e8b2f1edc2f585968d3f18dc251469d87ca0f7c31a857889530e1413c40e981d212a2345c45900520dc22c6c54f07be17d42f58b448a37146c2c6441587be007401183e11d061052339c6690a9d100642b854f07c60f84334874f0d921af4429884f10b21004344884a86fb19cc42d437186e20df413c439f88b200a463483d5073e09ea344c51f0971167e437859f10cd1a063288679187d163e1f283df0b1d19ee36286cb10e919ce037881a8cd319a442b86c710a919a636786cb10e5191e36788628c3b153c40786c71021108e02a84228c1f06bc69845fb8c8220121f6c7110eea0fb22c7c6350aed08fe11f858e8bcb20342ed88128b3713f407284a48b1b20ac2d388688b170d541a988308ae7112c00e80a306f602822b4c7fd06a61ffa2a7c5731636112c00e8d5916f215a41ef854e8ae717dc5bc456987be0f845b58b508abb0f841ef8432882b10545284559808a05ec04f454f96a204944fc453b80c61eb215ec1690579122626983df093a125c24444af8a761a2a239c4af08e6058c0b3815f138d142e6e38cbc816302c459e45098b36050a059c2a30165141e2a78c3889ff19e431986d50d3d12be5258473138605b44eb42ff8cfe1a8a17ec2fb05fa0be418082ff1b9511ce27f8473095e277a27fca4b13a90ef658b8a3300fa26e21d3c0f5072a1bea12fc2bf04bd04e65ff87ce811304e41d3808887030e041de4383808a0e0a274c205184d135e18e83bb181e13fa191c3230d8203dc72787270e522ff43ed84b10bf6191a26acaa1154a104c55344b38a0e289a257c16102ce2712244c4dd18e912161c98235063234f2229c54b1c8d0d061a08388880f117c02384311c2a0fdc2b6856f092e31b434a850882a3114c0a88aa6852b1954329840684ff09fc5df829488a705442c6402188be135426b8ca907ea1274229845b18da160c2ae8021081510be71880aa82e30bfc17d81dc81a7034c2778170832f013422f849f032d0eae18b84ae85db18fc17642b388ca106c6c441a9846a0acc0d44379847217942a841bb846a0ac412b40b38d4a06ec00f80b286eb11ac055871b1cad0cfe3b987030ed21c443a441d1898a0742194cb2f0bda2c9a182c48f1cb90b6e031842f010d0b3622f82cc85b3011c19442638dba1ad212fc32d047a09a20cecbe5033a2fc2121c285189907460478ccc839718a42b487970c8d05ce1d58d80829b18dc19b411d8db20de41ea411b86f21b8c1ea40df81ee))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c17280cf0952068a069c06f0c66034c40788090a9e02d4368880081a70344069806f0c7e1ff2069c06f0d32068c319880f019e01bc34c86bb0c76188c05a806b03b60c5c3e8874d05220b94069883706ba2142069c2290ff1034605a806f07be007401380d303e2085c09686bb01be188c31e86990c7618cc31f8d2308e6205c40f8823104a20740688a4d0ad6076a06fc12d016a034c0f88217047601bc22b84510d0220243f888130286037c293891e82870f941f1869302861882096c80901d2153a08ec0b51001046e05a8647109d039e31385950cb5034e069861f0052009c00e80231c82039c074854f00de115c1f283e308a21a4c34085271026037c4b340e9816a1b4c40040e7816a200403786990c66153c368880e81a702d4037845700520074011802701d204c473b8d1710021fc472081ef01ce1ff4189835f0212188c31e80d3100904260148027003a008c720806f08ae0f941f184510d021884409852701be2caa073c029004e00740118e4100de115c1f283e308a2039c31f88050d02188427788130a4e037c4bb40e981d202d40378029003a008c0138213069e1ffc40087f11c820d5c3738495100903a615587f0816b03a405a806f005200740118027100a04b40ef81c703c6039c6098325023a1fbc0678813046a046c1ea880f0dca390406f83230212201a11ac0e900de078c192811d1026304c0e380b5100a039c09682350fe2112c00e80a108ae0f8c22883e106160e8c22e8e9f041e1fd426084fb059e201a0f1c1c700de02d4402863d01d200740148023004e1ad427d8e4103c6096417d839e83c700a4013801d004601bc05a88050c7a04b435a84fb1c8213943fe81df0d761b6440980df0b76078a12cc1c700de02d4402863d01d2153c1ea82f906621a0440786c11025071e345806e825b01bc05a88050c7a08d43f880e908960074050845900520dc41f283e307ae050c0e3862105f204b20e3c301061a0f4a074c44b003a08d405080b500de115c1f2802907c6008c2288027038e1b6437283d10792187c4028e4110261fc431e80df02861884329852701d1050e22b80270cfe1a440a182aa838f01bc30f82590c7a1a040e341d38c9e203a072c0e503a5096605a880483a718f40e9423580de02d41ef83e3100a18f428084a283c701bc2a7806b0dc6203a0e9c3df07c6140425540e187ca0f842c340b580de0f94014801d07c6008c01381d30a9e078c3288679016a390430f86cd0c4218cc40740b580de078c07087f50cfa201c07c83a503a61adc28786790ca202d412583e507c6187c310863b0c66146c20b880e83c7074c0e3c54f00de204c35f81c7101d074e05a806f07ca00a400e83e30046009c36c86e50dc6204c720880f0b4e0c8431480df073a0e643fd87ff05ae19fc13787f903a6188431d85d31015074e4098029004e00740118e4101be115c228852707ca0f845d380e98bca25fa06fc0e903c502d6247806f07ca0f7c014801d0046009c3fb81d30216204c40685e501be1aec37286e31c82203c31485990cb21f3c3db8c2b016a202c31d82350b6a15c211ac06f0052009c00e80230dca39040e985e5100612045bb40b58216203403781d31026008c22883791b5e1fec17a82bf07420ab435480e90169037e037854f0b1a1afc4078c070b6e16cc06f412d86060f4a083c101142d03a62878511082a201a037c107046a03a43fb881100de03a409c8325056e1fe41bb8d75066d01be12c881100de1aec083840101d204e41be859108ae009c3fb880f0ffa394415b87d10ff21e1c12f83ab019e09ac2b983cb06f60dbc3f881430ffe13ac272812c84d7096412f82698bee2c9a12fc25901d21fdc15b87f90bbe1ff4408835b04de1ffa12cc107046b03a43fb8235102108f63fb87fd044e202a0f1c5150fe904e63fb82bb1001041e07483df003a008c1f08315010a10cc2d8845281d3204403780e9047a096422583e5003a0f8409c825f04d20cd419586e91752041c21d80a2820f204412c810703c504e6083881104b204e40f1c291079904e640880e904b2112c1ef801d0046028c137845303c604bc2da832b0b22020c09c83a10721041e40883e507be041c3058579066d041e1dd80e904be204403783cb047a0964196826b07ca0f7c00e802308a2114c2bc85b50c06041c7384453866e20421ddc8110776078c19b43bb88a60f84408806f01d21ba41f28ba906560eea229c0e9102209bc1e6443b84de0eee407880d0b3204e603786bb027220021c9c59f0b26166443443599cc635a2167c5190afd03a6074810b1022204c3fd880d0d7a19bc3f587b90fa6374440581e3101e16646b487fd047f190c30041e38b66163a074c0e9074a0b3c359823f0db620440f18800847f1944074830307ca0f8c1d282cf0d621884408843b0ff503a612c881100de03a436f86dd00de1aec32880230052007401387fb1c82203c312810b047e203428786af0bba166432c87cf0fb21edc3d98dd110160d6424088030b6a11ba1acc06f0d760f941f189610a82188427685fa847f189403786bb07ca0f7c35c8605021620342cc86590f9e1edc6e885791015042e1f283e1047d03a6408806f04b200a400e8023004e20043fd82b50776042c0f180e90db6203472085dd162614e458f41e38ff60ad41c9880f063a) (ReplayFast.packedGroup 6 0x84e0078260822f040451840d39662071a061c11d022e077406980c3125507862f689a88187016c20d82b31b1a1e4c2458791034a1c0466281e1042617b40f0805b08360acc3c88701198a1e4c54980c314c1084e52c8a8b1b3a2baa0f0c2b30f1a1c445e0877519ea08e4325841b08ca36f43c887010f1e1e8c6c681ab035a016c245808f0a7a0f740198de31a56042412981e11a7d034e08e81dd01a617dc4c185cb133907c63468c5683c7029c4cf40d383c6034c2f681f083ff172c50341f18b9628d2069c0d31d2907be2f68b0e83c7078c2fb8ae283bb17b45c741d38836016c2458033011e11941ee878d0f221c443ba81090e022f0402b8e1d19ea36f46f1864b0472094c3ab87bd0f3a12c42ff848707de160208bc465023a104c0e9853d013a370c3c7878d0ed61c443ba81ef011e016c245833906ea2f0402b8471080606940d682390c96045c73381dc83df04740e98de103b6078e2e58eb683a704746f081e315f6074c453856b0bda26fc6bb81e90c0d078e2e58a3083bb261c4cc8d9d1319045e1ee8035075e385c08481171c25076e6e181d38f1e1dac73341cb803235ea0e3c4131b86010461941a982220eba069c2b31b0e034a0ccc0911b0906561a28276803b007426e402b803a00aa0c5c49d0ade0ff20bbc5f315b1050e24984f281f7007402e8083066631f407d826d0b7104e61478198825b118c29f411d8bda2b6a08dc1951ab5042e0b78c9082130b4416986f081fb191419382ee81d3269c03e8a2681b71c8406d40e7836a11d40ac8d3081cb190464240dd891e387a06cc01d018a012409f845d03ba09c4675400381ba000c06c40e382e203f40ee40e1803a0eb412040df86360e9c60540d388360942068c14b1a0e0a3205ac34302ee394c13d40a182c60a1c04c408982ca183a037c5ed169d01ae2fb8b0c80531194453877905cd009e58a85f716e1008e2f68b06803b00742a780b500de200401186cf101e18cc34082f91c7d008e00e854f016a20043628812803b007403783e507c61aec37086d7023a008c2be8027063a01ac16a863f0052028440985e5072e02241db835101a2188433684050fd61f4c073814281a30c045e640a18afa0f941ef85910aee0e4a044c75f18561d843e9811d072e009c18e80230d76196c2fc85db080900a6035811d00de02d4014406b803a01bc36b8813004e008c2be811d003a01bc36b86bb072e01ac09680d30cee1ff42f2859906b101ae01380230d7601ac3fe80890fd61f4c2cc8d68811304741cb8027063a008c2be801d00de1b5c35d85e50ffe16642028d69093217f43e7835d0f6e1fe42c0826f03fd01ae08e8397004e008c2be801d00de1b8435d87fd063a0f941ef83530932164471e8392804f007403786e1101d008e00e806f0dc2203c011880d0ca6009c085811d003a01bc36b86bb07ca0f8c40987fd0fee0e5c6b48d9f0fae0d742b487430ff20b5c33f826f0c421fec31d823d035100a609c83810259009e00e806f0dae194c31f83e507c60b54310866d0d760f8401387cf1856204c2d18ba70ff5009e03786530c7e0f941f182d50c421a4408e831d0d760f7c32d862917c62012011c59101c2203200ec0b5100200a400e8023004e3904074806b00de037c280880507ca0f8c2a786970d2202843fe831301a20d4c3ff82d70112300431087f51026195432788070396203a068c06f00d61a4434b869b01a1037e035806f08ae112c3f885050c7a037c2a7869b0d2202843fe835f01a3187c08440a180de01ac34886970d3602d41f283e305aa188418082ed014207c40688501042e2472068c57503162472050c4570896038c60a406b81a203940148027003a008c72080b51002112c05180a100de1b4c2a787e500d61ff4071838101020c52035c0b5100201bc00e844b014602841c281c700d618cc08d41c780de007422580a301420e14069835304d1046e05a880100de0f941f1861f161618841a9867f0ffd039605a880100de007422580d1014602841c282af023618e435084ff0c661ff435d881305fe1a8c1cb87ff0cda0392068c0b500de0f941f180d1055e200408d864f0c66037c2a786d51026187c1cb86210d2619b433f87ff01ca38443fe4143847e202a08dc029004e00740118e41016a2004157806f101e1b442a7806b0ffa0b5431f811a80d702d4400880f063a1b44037806b0fb61be45d587670fea1ffc04487f103de0d7c17940e586a61d9c593875f0bda3922068c0b501a22002069c7ff04de0ad43fd40d180de034406983850521034e05a80df0a9e1f9403783e507c604b430f869301a618fc17f80e481a704b41f180b501be153c3f2806f07ca187c3498b0b01a6077c068858b028618cc34e82ff03a620ca0a1c12d07c602d42a787e500de0f9430f86931616162c37686810c76050c0e98837038e0e5426b41d386ba174c41f41c790660224413414390820d7441d40d381a6037e074880881a702d403783e507c6153c06987e50c3e1a4a069c0df01a601bc1f283e302860b5c33f81d30c41050e148811d01ca04b615c87f881cb2c2c3fc83550ffd037e06980b500de195c072854f01be08ec08dc6810dd9039632b86cd0235037e03780d1016a07c407280e31012200435d806f08b200a418e81eb100a1ff451487f50c521f44044874d0ffe)) (q (ReplayFast.packedGroup 6 0x1ccc35640758836104c711804306a2078a035c419082610440e9806b15d229b4194828305c62d34045810d05160802035c4130836074c1ff89931312168417182830d1a0a2c081405d80ba00c4209806a80bb02740498031083200a403a841b03a617dc1de805d1439027602d803101261064014807508ca0f7412885f708c2324c0c68b0b0d1a2f94047827d028e03bc2088d25091e2eb42af8a97099613dc24087a90f42364439f87111776170c05686ad05260cec13d821904c22b8a03ac203006317cc03a8031007a024c01484410bda28e203ac031007a119407f8075013a04542c880f7023a14f46c4878f0f221dac38085671a5e172c4c080411432041c51040f7813a01d407f803101ee00f208ac09d00ea03fc018803d012600a407bc1751cca00f40ba844101ee399c2f687730eda17d43818791114e39842998115021a098c4c24115841e085c0de83d1147903de01e844102ea06040e98a05050605b4441409d80ea03fc018803d03a6024c2328115023a00a46c4878f0ed603dc03e809c822b110475b40758be601d207bca131a12280a04ec11501ee02744c94115930e108c52c4075806200f40498075005103fe2f98093005200f40ba8bf080eb11040ed4031812608a42f9803d02ea3a3c07f80310bda39944df4031807a03fc0ef8131097e01d40e98e8f007a0464018813681ff00f474781df026203fc08a80750bda00f40ba8bf11cca26a208ace8f007a05d45f880ff03a60ffc08a84a51cca090207fc03d02ea2fc40ef813103a603fc0a980758bda01d20a9c033007a04de232817517e20a2c052809f089a006409f81a51bee092c2f685f51b1e2d5a07fc08f026e17b407f8a60826f17b457640759cce1da42418074822b05d45f88ae881ff342420780750ed103a66848a5e80eb1c443ba81b8807b00f40ef823e807b00f4231811d031e326c6f0403d80ea334401e85be80eb00f403a85ed16a500f601e8cd11d1d00f6049822900ea07c47478075026e01b407480ff15d200f4145805b022904de07f81e100aa00c414585cb03de04561ee84cb01fe03040aa81d3022a388c0c6801b014a113c09b827905260cec5e08bb90d5904562f68b2515da0a0c34682e302072234081889281ff074c53640f7806214f40d440838a7a047202ec05d033e012c2308e15086215bc6928c6f0106129c133811f19aa18441544075812608a407b80750bda2aea03ac0f701fe17b40e98de1023206cc58185f500aa119401f85f3018202440ef83dd0ad6399c3b487730eda2eec3ba87030f22229c2998de51b7a33d403a81090de2043408a810f0c9a08dc10e85810f761ef43d987570a8606dc6a0814702a637bc10b41ff946e01f44de41b3937e01f451c40ff8bda074c07b8de1023200fc06082af15f6016c2f9809107ba399c3b487110eea1bc46b78bc108e2087410d81b301fd04662f68a7e81ef077c23283dd03fe01542f980f71a121da43b9876d0e221dd438187910bea17b42fb825f134a229c730810d0a662a640dc8ab707a228346d08abc81ef07fc0e980f70bda292207bc465006a17cc02a81df03a617b46f0825904d21bfc3bb878f134a01d46de8cf51cc20c7c11b80f702321c9c3db8bfd1b4509a63b58e670b96280a12cc5ed0bee132c12c41ff83be11941ee81ff1a1217cc3b4876d0e221dd43c885ed0bee398412f8a990372283403e8990837335bc5e0847108060e6c11c80f903721e6439b425f892602442658b7f02aa173c2e6850a83ff074c6f08a4504be074c0ff425f8bda132c15781d304b3139c048846507ba399c2f987690e221dd43798d6f178211c42e381b3047203fe5d280ff0b0109462f681d30bee298a120c3e7086a2264249898a847f024c114423d82ea31aa11dc283112108d6145855883a717cc04981d28467061c73242298be600a2101c41b1a89076e2fb8a1c83a700a40c3804919a63a3a0e3c41308362602096c413169100a601480c281f7123c0014029805217b408e81c701f62bfc09689bb08c617dc6b68b18825b016c20d81d3091638045a78b930a66012c269812d14fa0b246b58ab481f7047457f81c703b626ec5a78be70086118c51a852501f610c45ca41db838e01b42fb8b4f172a2c640c58be5051e2f9c28982f114fa04a430c41c78bda071c1148afe838f2bfc2b585f7163228d40808be7137601546f2811114fa01cc5034117937601cc4c140298052030a083c2830d1a059c10140d385120d0c71340c38bda27da014c0c3005211842fb8d6d1d2900a608b811d00522bf406985ed16a900a608e81170186041c2fb81c7005208cc053823505061a3429e8b0d04ca076a11ac5ed164908ce08e8107023a016c16281f18bda2a8a0e3cae900b60b1429e8413013a370c271848b0f1e06943d18a91038e010419481f10986366c52f41c794ae367457241078bee071c08341db9cca0a2c449888f04660b2a0e3c1db038e076c0f7c5ed1455071e03e81ee8303029c5104041851e06042f8402980b614f420981c70082370c271802909161e3c3c681ab0ed61c443ba83eb1782100c32e8dd0822f030c08e8235022d08a62fb8228846b08d42308d6d004d08d62fb84bf0bda2d4c114c5ed00b611942098e6709161da438887751ade2f0402b8471080606b411c8ba50f321d1a08bc1170185) (ReplayFast.packedGroup 6 0x6de26984790a8e149c07c418993e6187c2f688f10be603e4500410388f210ac14a80f98856117c23c80f9003a0fdc6fd8019020632a2010c02102c3009c052c5ed16d1008602a8c230186077405280210bda014c2f98b9517be29f42838ada804317b40b085f50be62e540108b9682c306a42fa85f3172a2f7c5cb85f3172a152c1e88a8305e20624240832915fe29f40b082e302d2091455a418987a2152c017832915fe05841218ab502f206220d0c425172900862a58020831b19540c641898e121c04382871100a610bc695405580aa3a520c0c46b0385015602a892a829f17543d540ff8aaa074a02ac5ed00a9039e2b78ca9099231cc1a68508818f126c0634089878e0a8c3e1405581120152055c5f313e9022665881b280ab01bc6688089146a25b44fb802f004e014c235808f03be139430f85f315fe2e545b4897112e636a414287050e121c2c2fa87110e021c845ec8b97173e02ac1e881a501ce152402a80cf02d603fc55a81b10182053c0c0851303420b8c641821083032e5c14983d115fe0a142408c490496314a0a7c4cb1b521c2c5ec870d0e7e1c141428ac70ba2173c3798013109a37ac11740ff8a9211e421584df1b9e383c29684b7096a2e843578ca90b8206dc2de4055805e17d45cb8549034a25c40298a7d01fe2fdc55a81590362053c0c48b2f090201520a7c1df042204340388deb090222a2073c46b00a636a43828711015606945cf8293005e0a145c980e703022ad405a8b2e82170a1450d40bb850e042a044ccd1146a2b6c153853d00a611ac4fb802f029e02246168d9902ca10443858d3117b2069455a8a7d1726013426f8563165e1a341438067017608aa0e9c4c5083902d6069845b016907362f98b4c829f14f40888531076236fc38487010e0a1c4401b8053039a01c41498ce0807f030401f84cb029e025c65e872b03d21c8a0e7c68d0ad635c40e78771088a317a0e7cdc71ae1050e23c81cf0a75050626f814080bf1d2c02f409b885a018c6218bd30136050a0e4c4790039071e01b8074838711a450f41a988ce06a20dec2e302d203520c8c68d1662230202fc191008e117c1fb84970f9615b42038ca90d2a082c1a0805e81fb011c07e41b9969e107c5ca402b881238bc01541b78b060c6207ec0fd0af506ce0138b68835311ac3ea409984aa02620cfc18702420e0a0c7cccb0bad045e6778063085a011c08a8449022e10220c6c6530819060626285350215058670587051bbd057e20f8b8c812305b4048415b88ea0226017808882ab009c5b141178622045a0a9c02714dd050e2248e5a821705bc5ed810a826f057c70241319d3226ba03ac16900e904b621880fd08f604ac5fc853b17a611242d48e148257011c72d83fb089232e462140fd80c610c45f085af0aca3852043c74b01fa021a08cc5f31721045e5fc8e1e8043117c6f9825707961f9401041159c2a037c72d410988ee357a077c927004a03ba082c62b189903be30b80ee81cb1954072410389b6123207fc02f048d03e622f848881ef0ac424240ef8c1a12ea010c42b0041037e1f882d880f7023c03d402b819a00aa06ec6550c25036e1c6838b064a301205cc161012d02860f380de8113014c0444097997a1e9c0a140918926142a03ac2e3057a053406d870880e70d1c1c4406b83920832032c5f30aad017605087070f1e1c2c5ec82870a7a3624208805c80ab132c0ad40278be6009a018c99b00fa286a013c031004e030a018c03108260492018c031184900f603e8a168063258c018803d00de0a1402a8e8f03ba00e46cb87070f1e395c20887050e222f0414980650a7a17b42fa89bb0072365c3858bd904ca0174194828901722e5a02ec1650d1a019c014822a80ab3a3c142811d055e015401c80970e0a1c445e082930bda17d44dd81c3172d015620d8090807b00c4747803d18460774082811d08360152018c963050a00c4747811d005a01bc02e8039012e1c143888d6f034a1d14032806f07fe24ac03a80a5195e10c43e5804708be0fdc24b8ca90ada15bc13285450d221abc152852b079e0f1460e8dda80bb117c01c811d012e1c1c3c7870d0a5e1194035805d022e106c1248c310a6602942698c2300e611f453e8dab093e30842e180bc814b17b45c9406b823a396420d811700bb01f4611403192c600c4747805d050a3a3c1578039012e01ac048870507da26ea04ec2e302d2000a048c05b007202341ee8097071e312438283ed04a60934388877502122f046b78471073603d43258c9680d73a3c02d8039011a0abc1ee80970e1a1c141f6873f0e221dd40848bc11ade11c420182930736192c11c80f90386331c1e3856105361d1c3dc82f70aa2160416f821d0461017614284110836017401c80970e0a1c445e082931256117c70a804707ee125c03580758bda25ca035c56f008e2f2430f805f19520d2c286405d883604ac6d487050e222f0414981c30bea2d42018c05d1d1e308c018805580aa0a142f685f518922e5c125843c80bb106c747803d984600c603e892a8053157c06e40278062009c049818f030600a420c803c80633a3c650802780ba009c0968030804f3344013805d812600c420c802900ba3344209841b03a60f740358e23051e063400d8043014a26242278075131e024426585cb04f2071c4d4833b00f6))) (q (q (ReplayFast.packedGroup 6 0x48c21b8c47053e072c0b88172800304942f680010371008e000806e803b2ed419480f703ed001e6f080c3000e17b40108027008601845b44007800e00f40558de10be6008c0108101000204bc5988119003a00b4018804100560cbc01a8a2303ae06bc444402b80420104504802b14cd0106564832f14a500c601885390082131405c4041804201b40ff8b33005706bc015403180422b745648a110a6a17840208a84805b00040978030804704642f980210086388c64a8001025e2cc40168b33098a14d4011823314cd008e0118096805b0084119802c807f0a0c249816d039d00b657e82831662008464a828b000212941b288bc8057222402081d68047051c732401d824e0082003cde10042030c021802b00c20994016807d003a0004011811d00be020c003856b007e104420984b3010a11ac02882c509aa0104194828302ce041c0e787130926007c0bd8a6e807f148401f832f065100fe2908bd70eda1e4472b876f17b2008403e805d007e0104194405d9d42281a01fc02104ca01f415783d9051e17d428b8a0e800f01a4010803f0652010402e8006807f008403e868d1ba600fc11a805d142d017e010804300c20552011c0210186010c015802d1c46017c19480650042010c030802304660a0c346856b0bda1474222809114f90196010804300c20194034c41315e10196010823300d60a2c03287a50eda03a2032c0210086388c1948265013e363c0a384af1601017e01080c3008600ac030801d02a9017619c8027151900fe0138a5a80570004097802d166200840618043003a00ac032803100ba027c0bb85f3007e064c194403f80422cb453d8041092600fc559405d851e0ca2018cb31051608ec338402b805a00840618043003a388c02f8329000200c401080431c4604bc598828b013e028c0ba8449089a017403180dd05fa01a4174802b0a9208243508363032101765988001118e0172035c49314bd00c601080431c4600040cf80310865017e01080c30086388c016801d00be2ca4010804300c60bf4711803105d211e406e8001025e2cc4145809f014605d422680690056152410486a106c622e445d8361118100ae23c806300d601fc015406b88f2018c06e861f0382085429483c3096e1f72034c44d05fa187c040811f040e08140fe82c10b1214a406680e0806311e403180dd0086187c018405f805a00740af8001025e2cc402ec433113500b6061803d0042010c030802c807b00040e640318242061c0e0806a803b0074747402d804e000459b401d8042049c0614013834e3aca003c03d00410006747805d00020084023845f0bda00b401880270026007421883f7092e123c63f8e1504ca01e4052806308f60634043810d19522b6c57f8a7d1b5200e438487211a6e17d455a8007172d01760008021008e17b4016813913ed00c6016802100f217b400080270026117c023801d086204541fb808b129e017a016c0210002117c6b680130bda009c010800108be00742188e1518fe157c4fb83290042011c000845f07ee123c2f68a7d0bda00dc03a8afe803b0b345b74013800200842f68591059a06ca003c6910792061403940018bda06cc0008021085a018c0c680471bc239a403c8cb718c232d41858309013633f45d183a91c3d00066f080010bda2c0c000801d0bda2e6456f80d9147206bc29c89790042037c4fe896d0352018c216806d1b520a14382870b0e221cec2f9806500ae34d46f4826500163114086806903f2157c07b8bb48003036400e85ed005a039456d80010d1e059471d87050e1617cc5ec8b9d01fe28fa000c53d02ca0084031842d04ca31140868007050a042c5828717098a00040a74007804210b40318265188a0434034855f0352017429e8165011a06340368e3b04561c34382870b0e1e1a142e7873f0e222eec39d8bd903ea07ec0d283b1072a03f426281af19ee1e2c5128031091e004c003828902562ed41188d9f107103f651d8b2b0fbe0a2455e82c309920d0c150829f0192300c1c340e58042037c07285f31401037e2168bad01be3492072c117004101a6031842d077d00762f68b8f0bda0084216806308f2102425a84b7188600b406c85f7031a011c00e80e503022b1402e8cb50bea11bc0f2826701fa01a458d858307821a4c35986e881cb17b42f98b950042018c734401d8bda0084016801d13ed038e1f981c901c903662238020803b10b40318479081212d4621818d08c22eb469285530c82007431040219b82008206bc03b011a0f6c0b28d97098a198c6ec8704803f007c0288d3b18a10086010892a80ab0124062817b1ab611346cd845d01c500d6024817b17da027c22680d880433a5402a85cb1846008402a85ed15fe00d42108bd705160cfa02ac02101ae030a010c0211bc1012e2368156804324ac01085cb00420154081806f02aa009c516804b08c235745f9811d0236054c01382c91549040e010805500de077408881028237012c230811a8223012c09c8c4f03162f7c178812902f217b40258139065204fc57f8a7d0306044409b41798096313c08e413f956a29f41648a3481cf13640bc813f0032032c07383f8804301bc0b08cb10041040e2f681c28043058402a80211846062430f81dd036e17b408181a103b60a1457f41db8be60a7457041b78bda06dc0e1c5f31729) (ReplayFast.packedGroup 6 0xc021401f8006010c082801f065202ac00e84d11cea01ba00fc281190d002e6cb87050f0a1c4423b8046800b17141438bd08007007c0198037003a010402f815d08ee0f6c61c870d0e0a1c24387873f0f8e1d6c38887210eda015c2f7807b02760494025829305320a5c00580250a0e34c403781a5010a0ca414385e9000602346434003865200d401e8c87050e057412d803f0006001424881130d0e087a005c0410066007400f805f18721c343e387050e220f6c387807b024a012c14b829908ee015c39f800b00a6016c2f48035007a00dc032877b190e1bec142856b05c208c2025c4110082171423b8b9f015a02bc5e08d8300a206b4018806308f2102c2be85e70bd617a433a864900ca1dfc3f640478a6e13140d781d30bc6360a012c15d006e001a00fc041008e05ac2728033019e024c23b85c5003a30e41a485ef0e1a1c14384806f027614bc38881d30e42018c02580250652068c14385e90d1a007c50a85d7086209942af8c87188a387c171810d01f5009626f806b0c3e11dc144834300e60a4c0578bc1034a00c40a280c9013600940658279012e31cc227856f1c2901ce1a1861f010a076455c81a508aa113c6b785e90062285472d8c4b01c614ea025c033003a30e4382871102d613940678093005a01cc6738b9f1a72069414980850345011e01980cf003a01040108c390bde117c384813b0e02321c1428047005a04a403988c510f6104414480750651011e0638033003a30e402085ef0276321c142870d0a5e008422f85c500d6187c06780a9008e10c470a83f70abe15b42b7848f092e175c63681c7195231cc2f5868506520d143418dab013e01dc14480db0d5e0f2427e808308fd00ce02084770096014c0ef8037007a00d4051802102d636fc67387050e121c3c0d287110e02333c5cf813b05260a5c64382850bd601dc1e8803306520a2405a806f0362132c05e883500f500ce1428dbf0e121c84380870d0eb605ac01b868d05c60db405e80bf021e00ca05ec55b1bd632ea051c0410096014c01b80a304fe04ea051c0cd018e028c208842b0062010406183ed0e09028e035861f019a010423b80c70096014c0478c8701860a1438687050e121824297871105262ecc0d280d302a201bc26680c100c6151c05180f90061028e39082850b8a117c01b83dd07de130c37a8219014602f41fa40a3891e127424b822518e6071c05140d388be039a066c0d3019a04ea069c0410096014c01b827e819b005c02f40c7809e0102061c04b0486321a059c6050c2a0d34077408d85c62f5c2b5861b0005022600b8b4a80b32ecc0ea84771725012e02580411bc2187c02f802d00d6011c2f580770bd2328c50a404f8bd22852025c0171bc1008e01180411bc20164025804f0039012e02580890651012e643804b193a003a025ccb10062171415180b3038a01bc0258062809f172c0274059990e37842e58de100420104007804f003a171404682a31962071401880631cbe1c142f5837300b201da04ec9b515f6027405dcb8b1ace2b5205cc04309962fdc037402982ca139404982870d1a38ec04c870d0e1606943ad8bd902820cec1b481eb005102de19d81eb06d102866cc870b17b21c2438087050e221c343ad852f02ca00bc02982870d1a028421f844519ce387402b80bb09ee07ac0f4836d00e218c412740b182c6339a02ac01b00a902ae00b813a800b15ac171836d01ee0012052c08f0996069c0df40878002021a051c27506510286017868d031d019e22f804d093e05fc0628197162203c40758bcc805313c4014806680370a241a18db702fa116c12e827900360a240628db7058e02dc0be834308b61384150813d139609e41878220813f0a240ca409d977e36a204bc279033609ca048c1990e26362a041c12d0105022e07a80a0810f0a0c0e7408583b2116c069407d87b611dc04785c500f9020e37683b90ddd016602c832880c30114030407f899201fa040c0c70a9202042c486af195201fa040c42b009a0fdc1fc81c9087101fe215804d0b9212841fd407d8f0635c203cc43113f501d614082bd0e1a1c2439f8721013a0c141098033807206f200ac079001e01d4643801500de2f9c64381df025201cc02180a703060ca403e8136802b00b4029808f034e042438987150e022f9c396871f005a00cc0398043045a03040a480f319c6088c221801480eb118c6b6807480fb118c178863f0c8a3a3203cc021003a003c64e80758bde04ea000c001016101ce000813080df0004553406b8002255a034c0010a810196000842880c700045b9405f80022cf202ec00114e9010e0008a70808300045bb403d8002254201ac00112a900c60008b58805b00044d7402b80022bd2013c00114b9008e0008a2e804300045b8401d80022b4a007c00113dd000e0b48002800f069c698400385c600ec00180d507d2003c0a64001804200040808c22800317dc74a802102c2018c30f800708d6008c0928411031a0004132802b184a17b46d4856b0e0a1c445dd85f5005a0084036846b0be615ac6d487050e22015c385873b015217b44b68285024a104400b861f12e22e4c26881af0a72035c2a68ab51bd22e3c0058027003900b6031818d08f22e5c204840b096a12dc2c2858301da2e3c3ef8d27156a050c53e402b800e008c00b811c804f)) (q (ReplayFast.packedGroup 5 0x17146f084770152031402a8c51034a2ecc38987bf0092356c230805f000a321a008cde11cca00b2006c17b001301bc02080078012003423b80070013132c2e28477012201ec00487330f69002e6b18366800f0044672400585063ad2001c0251b82000c0208477001602a4016813b00a6001450a801300be005c00e800700de006c62a8329034a02c2003c14b000d004e005802d005e007c033830717be01bc00e8d33006100162f480408007010423b800b003e000c01a803d004200b402185c500a600bc014801d02ca36641a48ce70e1a1c14384806f034a06ac0d6875b0e221c040f68e4d173e0ca419d8297000a1a3414380a1002500a6020800b005a00bc2f7813b0006010c035861f08ee007c0478bf7002e01bc02f8159099602546738705034a0fbc01885e90bd62854040807680270da41b583b301161bec0388741044e06ea002c28705ba0012005c0411bc2000c021801300be002c03c804e80172d9c00e801300be01ac00180430c3e171401480311aae00846438349007217a4037800b142a050c0314029803a004c02f80030086378405480d100de006c1948163013206940d78c5500c6008401485e908622852003c03b000d004e019803b08ee3784036800300860114027859104ca049420889fb003a34cc0a584d11c06069c01880651a621c1438582db0ef61df4004871117761cec08687590f6204d405787df0266004c0f984cf05320cf41da8068806700dc02d8033142a33cc643403380de000c021805b007611dc6f080a9024a10444fd801d00360ca40b18dbb1a621c340d2852f18aa00840198c86806f00c40278003008601846f040338ad6001200fc02d0082007c0128b67006600dc0318c3b0822127c0268477005e014c0018c4d071e1c14384810d0e221c043f18d0f1a6a378c48a89110f8100de0298b4b189a1c1438880591a1e069462a8aa08067007c02f8b6700820094029808f189a1c143888059034a018c6878033006e2abc05d8b6306fe332201bc5c5011e397c0184033989a1c14388806308ee182414980531a6a01640d2861f006601ac00e80b3199201fc027401f804a00bc029804104fe007c09d4033805e0084263806e803f007c02084770066011c2e280171c8600da023c0170082007c01984770b8a00dc023815b0139011e0548ad502de006c194403787b636ec6738705035e074456a4033815204941f383db08ee023c5c580890b8a2b5c1758d9902ca2ac438687050e16339c062801b0a5e1d6c3798bd9034a2cac2618005050e1a340a283e9016e13e200fc0630082007c017805304fd007e00f81a5036a009462a806e804b) (q (ReplayFast.packedGroup 3 0x321c0058de1000a0ca4197800707ce010427280630002131403e4007800e378400283291c460064197800b07ce0104272823d190e000403784cb00f9001600580410b8a001c23b808f0d1a0024643803f01720012004c00b008217140038de108ee023c00484270d1a017401384c50009002e6f08cd100bd001e00e800b000e00346f0804108ee13940ce85c500220294037401187b6017a006c0070085002601f80090055002e00e80a70652001c005816709ca017c0438c86801733446f04009898a0f6c2e2800a800f001c194801d014e0022003c007003900161ed87550009001e020800700de0034008868d0082) (ReplayFast.packedGroup 0 0x2300020084020800100060052000c003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18776 : (runProg 6 (evenMask 217) (s18776,get4 s18776 0) p18776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h54 h56 h72 h82 h85 h104 h108 h118 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4008 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z809,(R Z7032 u119 119),Z809,Z809⟩,Z1773,(R u57 Z2929 57)⟩,⟨⟨(R Z188 u72 72),(R (R Z4751 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1112,(R Z7288 u119 119),Z1112,Z1112⟩,(R u56 Z2028 56),(R u121 Z3144 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z6206 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),(R (R (R Z7551 u44 44) u82 82) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2374,Z3353⟩,⟨⟨Z705,Z6738,Z705,Z705⟩,⟨Z1544,(R Z7807 u104 104),Z1544,Z1544⟩,Z2616,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z7118,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1831,(R u121 Z2945 121)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4908,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1176 85),(R (R Z7355 u44 44) u108 108),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2163,(R Z3208 u118 118)⟩,⟨⟨Z602,(R Z6362 u82 82),Z602,Z602⟩,⟨(R u27 Z1403 27),(R Z7683 u119 119),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2415,Z3415⟩,⟨⟨Z722,(R Z6837 u119 119),Z722,Z722⟩,(R u91 Z1584 91),(R u56 Z2659 56),Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z973 91),Z7173,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1881 37),(R u121 Z2980 121)⟩,⟨⟨(R u1 Z411 1),Z5497,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1248 u72 72),(R (R (R Z7404 u44 44) u82 82) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2222,Z3270⟩,⟨⟨(R Z668 u69 69),Z6550,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1477,(R Z7743 u104 104),Z1477,Z1477⟩,(R Z2456 u44 44),Z3508⟩,⟨⟨Z757,Z6901,Z757,Z757⟩,Z1636,(R Z2699 u120 120),Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,(R (R Z7213 u82 82) u119 119),Z1032,Z1032⟩,(R u101 Z1938 101),Z3089⟩,⟨⟨Z496,Z5966,Z496,Z496⟩,⟨Z1321,(R Z7484 u119 119),Z1321,Z1321⟩,(R u101 Z2320 101),Z3302⟩,⟨⟨Z684,(R (R Z6622 u104 104) u119 119),Z684,Z684⟩,⟨Z1513,(R (R Z7774 u104 104) u119 119),Z1513,Z1513⟩,(R u54 Z2548 54),Z3616⟩,⟨⟨Z778,Z6988,Z778,Z778⟩,(R u101 (R u65 Z1698 65) 101),(R u56 Z2815 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4024 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z819,Z7049,Z819,Z819⟩,Z1813,(R u121 Z2933 121)⟩,⟨⟨(R Z192 u72 72),(R (R Z4778 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1123 85),(R Z7305 u119 119),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u121 Z2093 121),(R u54 Z3172 54)⟩,⟨⟨(R u91 Z557 91),(R Z6238 u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),(R (R Z7566 u82 82) u119 119),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2379,Z3375⟩,⟨⟨Z709,Z6754,Z709,Z709⟩,⟨Z1549,(R Z7814 u104 104),Z1549,Z1549⟩,(R Z2642 u119 119),Z3668⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,Z7133,Z901,Z901⟩,(R Z1843 u44 44),(R u57 Z2949 57)⟩,⟨⟨Z300,Z5141,Z300,Z300⟩,⟨(R u85 Z1186 85),(R Z7371 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2167 u108 108),Z3233⟩,⟨⟨(R Z613 u108 108),(R (R (R Z6374 u44 44) u82 82) u108 108),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1423 91),(R (R Z7712 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2430,Z3439⟩,⟨⟨Z728,(R Z6846 u119 119),Z728,Z728⟩,(R u91 Z1592 91),Z2675,Z3747⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4520,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,(R Z7186 u119 119),Z985,Z985⟩,(R u101 Z1889 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z443 65),Z5545,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7440,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u37 Z2284 37),(R u56 Z3278 56)⟩,⟨⟨Z672,Z6578,Z672,Z672⟩,⟨(R u85 Z1487 85),(R (R Z7748 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2471,Z3540⟩,⟨⟨Z761,Z6913,Z761,Z761⟩,Z1647,(R u101 (R u85 Z2745 85) 101),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1036 u82 82),Z7248,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u37 Z1961 37),(R Z3102 u108 108)⟩,⟨⟨Z506,Z5994,Z506,Z506⟩,⟨(R Z1354 u82 82),(R (R (R Z7524 u44 44) u82 82) u108 108),(R Z1354 u82 82),(R Z1354 u82 82)⟩,Z2335,(R Z3312 u120 120)⟩,⟨⟨Z688,(R (R Z6638 u44 44) u108 108),Z688,Z688⟩,⟨Z1524,(R (R (R Z7780 u44 44) u108 108) u119 119),Z1524,Z1524⟩,(R u54 Z2559 54),Z3632⟩,⟨⟨Z784,(R Z7001 u104 104),Z784,Z784⟩,Z1726,(R u56 (R u54 Z2860 54) 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4044 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z826,Z7078,Z826,Z826⟩,Z1818,(R u121 Z2937 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4807 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R (R Z7313 u44 44) u82 82) u108 108),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2126,Z3187⟩,⟨⟨Z576,(R (R Z6265 u44 44) u108 108),Z576,Z576⟩,⟨(R u91 Z1393 91),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2388,Z3382⟩,⟨⟨Z713,(R Z6777 u119 119),Z713,Z713⟩,⟨(R u27 Z1554 27),(R (R Z7823 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2647,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R (R Z7152 u44 44) u108 108),Z908,Z908⟩,Z1860,(R u57 Z2956 57)⟩,⟨⟨Z326,Z5376,Z326,Z326⟩,⟨Z1206,(R (R Z7378 u44 44) u108 108),Z1206,Z1206⟩,(R Z2193 u44 44),Z3241⟩,⟨⟨Z618,(R (R Z6466 u44 44) u108 108),Z618,Z618⟩,⟨(R u91 Z1427 91),(R (R Z7717 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2434,Z3446⟩,⟨⟨Z735,(R Z6857 u104 104),Z735,Z735⟩,Z1606,Z2687,Z3760⟩⟩,⟨⟨⟨Z88,Z4532,Z88,Z88⟩,⟨Z1001,Z7196,Z1001,Z1001⟩,(R u101 Z1894 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z475,Z5611,Z475,Z475⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7454 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2299,Z3283⟩,⟨⟨Z676,(R (R (R Z6601 u44 44) u104 104) u108 108),Z676,Z676⟩,⟨Z1500,(R (R Z7753 u44 44) u108 108),Z1500,Z1500⟩,(R u57 Z2490 57),Z3569⟩,⟨⟨Z768,Z6927,Z768,Z768⟩,Z1652,(R u56 (R u54 Z2764 54) 56),Z3859⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4704,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1073 85),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1971 37),(R u57 Z3111 57)⟩,⟨⟨Z510,(R Z6096 u119 119),Z510,Z510⟩,⟨(R Z1358 u82 82),(R (R (R Z7532 u44 44) u82 82) u108 108),(R Z1358 u82 82),(R Z1358 u82 82)⟩,(R Z2350 u38 38),Z3317⟩,⟨⟨Z694,(R (R (R Z6647 u44 44) u108 108) u119 119),Z694,Z694⟩,⟨Z1530,(R (R (R Z7797 u44 44) u104 104) u108 108),Z1530,Z1530⟩,(R Z2588 u118 118),Z3639⟩,⟨⟨Z796,(R Z7012 u104 104),Z796,Z796⟩,Z1752,(R u56 Z2865 56),(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,(R Z7091 u82 82),Z830,Z830⟩,Z1824,(R u121 Z2941 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4859 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1168,(R Z7341 u119 119),Z1168,Z1168⟩,Z2150,Z3197⟩,⟨⟨(R Z588 u44 44),(R Z6318 u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),(R (R (R Z7671 u44 44) u108 108) u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2401,Z3388⟩,⟨⟨Z717,(R Z6801 u82 82),Z717,Z717⟩,⟨(R u27 Z1566 27),(R Z7835 u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 Z2652 56),Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4359,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z954 27),(R Z7161 u119 119),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z1869 u104 104) u108 108),(R u121 Z2976 121)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5437,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u56 Z1216 56),Z7383,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R Z2217 u108 108),(R Z3263 u119 119)⟩,⟨⟨Z647,Z6510,Z647,Z647⟩,⟨Z1446,Z7736,Z1446,Z1446⟩,Z2444,Z3469⟩,⟨⟨Z747,(R (R Z6865 u44 44) u108 108),Z747,Z747⟩,Z1630,(R Z2694 u120 120),Z3787⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4552,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1014,(R Z7205 u82 82),Z1014,Z1014⟩,(R u101 Z1899 101),(R Z3073 u44 44)⟩,⟨⟨Z482,Z5774,Z482,Z482⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7470 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2311 101),Z3294⟩,⟨⟨Z680,(R Z6606 u104 104),Z680,Z680⟩,⟨Z1504,(R (R (R Z7769 u44 44) u104 104) u108 108),Z1504,Z1504⟩,(R u121 Z2525 121),Z3589⟩,⟨⟨Z773,Z6942,Z773,Z773⟩,Z1658,(R u56 Z2808 56),Z3863⟩⟩,⟨⟨⟨Z176,(R (R Z4734 u8 8) u72 72),Z176,Z176⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7270 u104 104) u119 119),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨⟨(R u27 Z531 27),Z6170,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),(R (R (R Z7544 u82 82) u104 104) u119 119),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2355 u38 38),Z3339⟩,⟨⟨Z701,(R Z6667 u119 119),Z701,Z701⟩,⟨Z1539,(R (R (R Z7802 u44 44) u104 104) u108 108),Z1539,Z1539⟩,(R (R Z2592 u82 82) u118 118),Z3645⟩,⟨⟨(R Z802 u8 8),(R (R Z7021 u44 44) u108 108),(R Z802 u8 8),(R Z802 u8 8)⟩,Z1761,(R u57 Z2915 57),(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4012 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z810,(R Z7039 u82 82),Z810,Z810⟩,Z1787,(R u121 Z2930 121)⟩,⟨⟨(R Z189 u72 72),(R (R Z4753 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u54 Z1113 54),Z7296,(R u54 Z1113 54),(R u54 Z1113 54)⟩,(R (R Z2033 u8 8) u38 38),Z3155⟩,⟨⟨(R u91 Z550 91),Z6210,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R (R Z7555 u82 82) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2376,Z3359⟩,⟨⟨Z706,(R (R Z6741 u44 44) u108 108),Z706,Z706⟩,⟨Z1545,(R Z7808 u104 104),Z1545,Z1545⟩,Z2623,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,Z7124,Z885,Z885⟩,Z1834,Z2946⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4920,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),(R Z7360 u119 119),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R Z2164 u108 108),(R Z3209 u118 118)⟩,⟨⟨Z605,(R Z6366 u82 82),Z605,Z605⟩,⟨(R u27 Z1404 27),Z7688,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2418,Z3417⟩,⟨⟨Z723,Z6839,Z723,Z723⟩,(R u91 Z1585 91),(R u56 Z2660 56),Z3743⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z977 91),(R Z7180 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1882 37),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z434 65),Z5511,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1249 u120 120),(R (R Z7427 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2276,(R u56 Z3272 56)⟩,⟨⟨(R Z669 u69 69),(R Z6562 u119 119),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1481 85),(R Z7744 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R Z2458 u44 44),Z3512⟩,⟨⟨Z758,Z6902,Z758,Z758⟩,Z1640,Z2700,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4664,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1033,(R Z7236 u119 119),Z1033,Z1033⟩,(R u101 Z1940 101),Z3096⟩,⟨⟨Z497,(R Z5974 u82 82),Z497,Z497⟩,⟨Z1324,(R (R (R Z7505 u44 44) u82 82) u108 108),Z1324,Z1324⟩,(R u101 Z2322 101),Z3303⟩,⟨⟨Z685,(R (R Z6624 u104 104) u119 119),Z685,Z685⟩,⟨Z1515,(R (R Z7776 u44 44) u108 108),Z1515,Z1515⟩,(R u54 Z2553 54),Z3617⟩,⟨⟨Z780,Z6992,Z780,Z780⟩,(R u101 (R u65 Z1703 65) 101),Z2821,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4028 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z822,Z7057,Z822,Z822⟩,Z1814,(R u121 Z2934 121)⟩,⟨⟨(R Z193 u72 72),(R (R Z4782 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1124 85),(R Z7310 u82 82),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u121 Z2106 121),Z3174⟩,⟨⟨Z560,Z6254,Z560,Z560⟩,⟨(R u91 Z1388 91),(R (R Z7636 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2380,Z3376⟩,⟨⟨Z710,(R (R Z6757 u44 44) u108 108),Z710,Z710⟩,⟨Z1550,(R (R Z7818 u44 44) u108 108),Z1550,Z1550⟩,Z2644,Z3670⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4292,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z904,(R Z7135 u119 119),Z904,Z904⟩,Z1847,(R u57 Z2950 57)⟩,⟨⟨(R Z322 u8 8),Z5173,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1188 85),(R Z7373 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2168,Z3234⟩,⟨⟨(R Z614 u108 108),(R (R (R Z6375 u44 44) u82 82) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1424 91),(R (R Z7713 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2431,Z3441⟩,⟨⟨Z729,(R Z6848 u104 104),Z729,Z729⟩,(R u91 Z1596 91),Z2677,Z3749⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z7191,Z989,Z989⟩,(R u101 Z1890 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z450 65),Z5546,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7442 u119 119),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u37 Z2285 37),(R u56 Z3279 56)⟩,⟨⟨Z673,Z6582,Z673,Z673⟩,⟨(R u85 Z1488 85),(R (R Z7749 u44 44) u108 108),(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2477,Z3543⟩,⟨⟨Z764,Z6917,Z764,Z764⟩,Z1648,(R u101 (R u85 Z2746 85) 101),Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4688,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u82 82),(R Z7249 u104 104),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u37 Z1962 37),(R Z3103 u108 108)⟩,⟨⟨Z507,(R (R Z6002 u44 44) u108 108),Z507,Z507⟩,⟨(R Z1355 u82 82),(R Z7526 u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2339,(R Z3314 u120 120)⟩,⟨⟨Z689,(R (R Z6640 u44 44) u108 108),Z689,Z689⟩,⟨Z1525,(R (R Z7781 u44 44) u108 108),Z1525,Z1525⟩,(R u54 Z2560 54),Z3633⟩,⟨⟨Z787,(R (R Z7002 u44 44) u108 108),Z787,Z787⟩,(R Z1734 u38 38),(R u56 (R u54 Z2861 54) 56),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4048 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z827 u72 72),(R Z7085 u82 82),(R Z827 u72 72),(R Z827 u72 72)⟩,Z1819,(R u121 Z2938 121)⟩,⟨⟨Z247,(R (R Z4811 u8 8) u72 72),Z247,Z247⟩,⟨Z1148,(R (R Z7318 u82 82) u119 119),Z1148,Z1148⟩,Z2135,Z3188⟩,⟨⟨Z577,(R (R Z6266 u44 44) u108 108),Z577,Z577⟩,⟨(R u27 Z1395 27),(R (R Z7665 u104 104) u119 119),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2389,Z3384⟩,⟨⟨Z714,(R Z6796 u82 82),Z714,Z714⟩,⟨(R u27 Z1558 27),(R (R (R Z7825 u44 44) u108 108) u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u56 Z2648 56),Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4324,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R Z7154 u44 44) u108 108),Z909,Z909⟩,(R (R Z1865 u104 104) u108 108),(R u121 Z2973 121)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5403,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u56 Z1208 56),(R (R Z7379 u44 44) u108 108),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R Z2194 u44 44),Z3247⟩,⟨⟨Z639,Z6494,Z639,Z639⟩,⟨(R u91 Z1428 91),Z7719,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2435,Z3449⟩,⟨⟨Z738,(R Z6859 u104 104),Z738,Z738⟩,Z1618,Z2688,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,Z7198,Z1003,Z1003⟩,(R u101 Z1895 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z478,Z5641,Z478,Z478⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u101 Z2304 101),(R u56 Z3284 56)⟩,⟨⟨Z677,(R (R (R Z6602 u44 44) u104 104) u108 108),Z677,Z677⟩,⟨Z1501,(R Z7757 u119 119),Z1501,Z1501⟩,(R u121 Z2516 121),Z3572⟩,⟨⟨Z770,Z6928,Z770,Z770⟩,Z1653,(R u56 (R u54 Z2766 54) 56),Z3860⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4724,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z7266 u104 104),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨⟨Z511,Z6106,Z511,Z511⟩,⟨(R u27 Z1363 27),(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2351 u38 38),Z3319⟩,⟨⟨Z698,(R (R (R Z6648 u44 44) u108 108) u119 119),Z698,Z698⟩,⟨Z1533,(R (R (R Z7798 u44 44) u104 104) u108 108),Z1533,Z1533⟩,(R (R Z2589 u82 82) u118 118),Z3641⟩,⟨⟨(R Z798 u8 8),(R (R Z7016 u44 44) u108 108),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1755,(R u56 (R u54 Z2871 54) 56),(R (R Z3983 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z833 1),(R (R Z7093 u82 82) u119 119),(R u1 Z833 1),(R u1 Z833 1)⟩,Z1825,(R u121 Z2942 121)⟩,⟨⟨(R Z272 u38 38),(R (R Z4862 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1170 u21 21),Z7347,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2152,Z3200⟩,⟨⟨(R Z589 u44 44),(R (R Z6322 u44 44) u108 108),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),(R (R Z7672 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2404,Z3390⟩,⟨⟨Z719,(R (R Z6804 u82 82) u119 119),Z719,Z719⟩,⟨(R u27 Z1570 27),(R Z7838 u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 Z2653 56),Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z964 91),(R Z7165 u119 119),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z1870 u104 104) u108 108),(R u121 Z2977 121)⟩,⟨⟨(R Z352 u69 69),Z5458,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u56 Z1219 56),(R Z7386 u119 119),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R Z2219 u108 108),Z3264⟩,⟨⟨Z656,Z6534,Z656,Z656⟩,⟨Z1447,(R Z7739 u119 119),Z1447,Z1447⟩,Z2449,Z3472⟩,⟨⟨Z752,(R (R (R Z6867 u44 44) u108 108) u119 119),Z752,Z752⟩,Z1631,(R Z2695 u120 120),Z3791⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4584,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1021,(R Z7206 u82 82),Z1021,Z1021⟩,(R u101 Z1901 101),Z3074⟩,⟨⟨Z484,Z5776,Z484,Z484⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z7472 u44 44) u108 108) u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2313 101),Z3296⟩,⟨⟨Z681,(R Z6608 u104 104),Z681,Z681⟩,⟨Z1507,(R Z7770 u104 104),Z1507,Z1507⟩,(R u121 Z2529 121),Z3603⟩,⟨⟨Z774,(R (R Z6951 u82 82) u104 104),Z774,Z774⟩,(R u37 (R u1 Z1666 1) 37),(R u56 Z2811 56),Z3864⟩⟩,⟨⟨⟨Z177,(R (R Z4736 u8 8) u72 72),Z177,Z177⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7274 u44 44) u108 108),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z1997 101),(R u121 Z3136 121)⟩,⟨⟨(R u91 Z541 91),Z6194,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),(R (R (R Z7546 u44 44) u82 82) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2367,Z3341⟩,⟨⟨Z702,(R Z6668 u119 119),Z702,Z702⟩,⟨Z1540,(R Z7803 u104 104),Z1540,Z1540⟩,(R (R Z2593 u82 82) u118 118),Z3652⟩,⟨⟨(R Z803 u8 8),Z7022,(R Z803 u8 8),(R Z803 u8 8)⟩,Z1762,(R u57 Z2917 57),(R (R Z3996 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4016 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z815,Z7043,Z815,Z815⟩,Z1788,(R u121 Z2931 121)⟩,⟨⟨(R Z190 u72 72),(R (R Z4771 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u54 Z1114 54),(R (R Z7300 u44 44) u108 108),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u57 Z2067 57),Z3158⟩,⟨⟨(R u91 Z554 91),(R Z6226 u119 119),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),(R (R Z7559 u82 82) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2377,Z3372⟩,⟨⟨Z707,(R Z6746 u119 119),Z707,Z707⟩,⟨Z1546,(R (R Z7810 u104 104) u119 119),Z1546,Z1546⟩,Z2630,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4180,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,(R Z7126 u119 119),Z892,Z892⟩,Z1837,(R u57 Z2947 57)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5105,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1180,(R (R Z7363 u44 44) u108 108),Z1180,Z1180⟩,(R Z2165 u108 108),(R Z3210 u118 118)⟩,⟨⟨Z608,(R (R Z6370 u82 82) u104 104),Z608,Z608⟩,⟨(R u91 Z1421 91),(R Z7695 u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2427,Z3420⟩,⟨⟨Z724,(R Z6840 u104 104),Z724,Z724⟩,(R u91 Z1586 91),(R u56 Z2664 56),Z3745⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4508,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z979 91),(R (R Z7181 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1885 37),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z437 65),Z5532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z7432 u119 119),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u37 Z2278 37),(R u56 Z3273 56)⟩,⟨⟨(R Z670 u69 69),(R Z6570 u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1482 85),(R (R Z7746 u104 104) u119 119),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2464,Z3536⟩,⟨⟨Z759,Z6906,Z759,Z759⟩,Z1641,(R u54 (R u37 Z2703 37) 54),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4668,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,Z7242,Z1034,Z1034⟩,(R u37 Z1959 37),Z3100⟩,⟨⟨Z498,Z5986,Z498,Z498⟩,⟨Z1330,(R Z7507 u82 82),Z1330,Z1330⟩,Z2329,Z3306⟩,⟨⟨Z686,(R (R Z6630 u44 44) u108 108),Z686,Z686⟩,⟨Z1518,(R (R Z7777 u44 44) u108 108),Z1518,Z1518⟩,(R u54 Z2554 54),Z3619⟩,⟨⟨Z781,(R Z6993 u104 104),Z781,Z781⟩,(R u101 (R u65 Z1704 65) 101),Z2824,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4032 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z824 u72 72),(R (R Z7061 u44 44) u108 108),(R Z824 u72 72),(R Z824 u72 72)⟩,Z1815,(R u121 Z2935 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4800 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1129 85),(R Z7311 u82 82),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2112,(R u54 Z3178 54)⟩,⟨⟨Z565,Z6258,Z565,Z565⟩,⟨(R u91 Z1389 91),(R (R Z7645 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2381,Z3378⟩,⟨⟨Z711,(R Z6765 u82 82),Z711,Z711⟩,⟨Z1551,(R (R Z7819 u44 44) u108 108),Z1551,Z1551⟩,(R Z2645 u119 119),Z3689⟩⟩,⟨⟨⟨Z35,Z4304,Z35,Z35⟩,⟨Z905,(R (R Z7138 u44 44) u108 108),Z905,Z905⟩,Z1848,(R u57 Z2951 57)⟩,⟨⟨(R Z323 u8 8),Z5209,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1199 u119 119),(R Z7376 u104 104),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R Z2169 u108 108),Z3236⟩,⟨⟨(R Z616 u108 108),(R Z6378 u82 82),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1425 91),(R (R Z7714 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2432,Z3443⟩,⟨⟨Z732,(R (R Z6849 u44 44) u108 108),Z732,Z732⟩,(R u91 Z1597 91),Z2681,Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,Z7192,Z992,Z992⟩,(R u101 Z1891 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z455,Z5550,Z455,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7445 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u37 Z2291 37),(R u56 Z3281 56)⟩,⟨⟨Z674,(R Z6594 u119 119),Z674,Z674⟩,⟨(R u85 Z1493 85),(R (R Z7750 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2483 u104 104) u108 108),Z3563⟩,⟨⟨Z765,Z6921,Z765,Z765⟩,Z1649,(R u56 (R u54 Z2754 54) 56),Z3854⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨(R u85 Z1069 85),(R (R Z7250 u44 44) u108 108),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1969 37),Z3105⟩,⟨⟨Z508,Z6006,Z508,Z508⟩,⟨Z1356,(R (R Z7529 u82 82) u119 119),Z1356,Z1356⟩,Z2341,(R Z3315 u120 120)⟩,⟨⟨Z690,(R (R (R Z6645 u44 44) u108 108) u119 119),Z690,Z690⟩,⟨Z1526,(R Z7789 u119 119),Z1526,Z1526⟩,Z2570,Z3635⟩,⟨⟨Z790,Z7005,Z790,Z790⟩,(R Z1735 u38 38),(R u56 (R u54 Z2862 54) 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4051,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z828 u72 72),(R (R Z7087 u82 82) u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1821,(R u121 Z2939 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4819 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1158,Z7332,Z1158,Z1158⟩,(R Z2141 u44 44),Z3194⟩,⟨⟨Z579,(R (R Z6267 u44 44) u108 108),Z579,Z579⟩,⟨(R u27 Z1396 27),(R (R Z7667 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2392,Z3385⟩,⟨⟨Z715,(R (R Z6798 u82 82) u104 104),Z715,Z715⟩,⟨(R u27 Z1559 27),(R (R (R Z7828 u44 44) u108 108) u119 119),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2649,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4327,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z941 27),(R (R (R Z7156 u44 44) u108 108) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z1866 u104 104) u108 108),(R u121 Z2974 121)⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5405,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u56 Z1210 56),(R (R (R Z7381 u44 44) u108 108) u119 119),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2207,(R Z3259 u119 119)⟩,⟨⟨Z640,Z6498,Z640,Z640⟩,⟨(R u91 Z1429 91),(R Z7733 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2437,Z3456⟩,⟨⟨Z739,(R (R Z6863 u44 44) u108 108),Z739,Z739⟩,Z1622,Z2689,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4544,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,(R Z7200 u119 119),Z1005,Z1005⟩,(R u101 Z1896 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z480,Z5711,Z480,Z480⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7468 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2307 101),Z3291⟩,⟨⟨Z678,(R (R (R Z6603 u44 44) u104 104) u108 108),Z678,Z678⟩,⟨Z1502,(R Z7764 u119 119),Z1502,Z1502⟩,(R u121 Z2519 121),Z3575⟩,⟨⟨Z771,Z6935,Z771,Z771⟩,Z1654,(R u56 (R u54 Z2768 54) 56),Z3861⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4732,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z7267 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u37 Z1973 37),(R u57 Z3117 57)⟩,⟨⟨(R u27 Z518 27),(R Z6138 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1371 27),(R (R Z7541 u82 82) u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2353 u38 38),Z3321⟩,⟨⟨Z699,Z6654,Z699,Z699⟩,⟨Z1536,(R (R (R Z7799 u44 44) u104 104) u108 108),Z1536,Z1536⟩,(R (R Z2590 u82 82) u118 118),Z3642⟩,⟨⟨(R Z799 u8 8),(R (R Z7018 u44 44) u108 108),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1759,(R u56 (R u54 Z2873 54) 56),(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z840 1),(R (R Z7111 u44 44) u108 108),(R u1 Z840 1),(R u1 Z840 1)⟩,Z1828,(R u121 Z2943 121)⟩,⟨⟨Z290,(R (R Z4863 u8 8) u72 72),Z290,Z290⟩,⟨Z1173,Z7353,Z1173,Z1173⟩,Z2160,Z3203⟩,⟨⟨Z593,(R (R Z6324 u44 44) u108 108),Z593,Z593⟩,⟨(R u27 Z1401 27),(R Z7676 u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2406,Z3412⟩,⟨⟨Z720,(R (R Z6822 u44 44) u108 108),Z720,Z720⟩,⟨(R u27 Z1571 27),(R Z7844 u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 Z2654 56),Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4428,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),Z7166,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1879 37),(R u121 Z2978 121)⟩,⟨⟨Z406,Z5475,Z406,Z406⟩,⟨Z1228,(R Z7390 u119 119),Z1228,Z1228⟩,(R Z2220 u108 108),(R u56 Z3266 56)⟩,⟨⟨(R Z665 u69 69),(R (R Z6542 u44 44) u108 108),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1469 u21 21),(R (R (R Z7741 u44 44) u104 104) u108 108),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2450,Z3491⟩,⟨⟨Z754,Z6870,Z754,Z754⟩,Z1632,(R Z2696 u120 120),Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1022,(R (R Z7207 u82 82) u104 104),Z1022,Z1022⟩,(R u101 (R Z1904 u69 69) 101),(R Z3075 u44 44)⟩,⟨⟨Z485,Z5854,Z485,Z485⟩,⟨Z1307,Z7475,Z1307,Z1307⟩,(R u101 Z2316 101),Z3297⟩,⟨⟨Z682,(R Z6610 u104 104),Z682,Z682⟩,⟨Z1511,(R Z7771 u104 104),Z1511,Z1511⟩,Z2537,Z3613⟩,⟨⟨Z775,(R (R (R Z6952 u44 44) u82 82) u108 108),Z775,Z775⟩,(R u37 (R u1 Z1672 1) 37),(R u56 Z2813 56),Z3866⟩⟩,⟨⟨⟨Z183,(R (R Z4738 u8 8) u72 72),Z183,Z183⟩,⟨Z1095,(R (R (R Z7276 u44 44) u108 108) u119 119),Z1095,Z1095⟩,(R u101 Z1999 101),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z544 91),Z6198,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R (R (R Z7548 u44 44) u82 82) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2368,Z3351⟩,⟨⟨Z703,(R Z6682 u119 119),Z703,Z703⟩,⟨Z1541,(R Z7804 u104 104),Z1541,Z1541⟩,Z2594,Z3654⟩,⟨⟨Z804,(R Z7025 u119 119),Z804,Z804⟩,Z1763,(R u57 Z2923 57),(R (R Z4000 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4020 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z816,(R (R Z7046 u44 44) u108 108),Z816,Z816⟩,Z1812,(R u121 Z2932 121)⟩,⟨⟨Z191,(R (R Z4772 u8 8) u72 72),Z191,Z191⟩,⟨(R u54 Z1115 54),Z7301,(R u54 Z1115 54),(R u54 Z1115 54)⟩,(R u57 Z2076 57),(R u54 Z3167 54)⟩,⟨⟨(R u91 Z555 91),(R Z6228 u119 119),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),(R (R Z7562 u82 82) u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2378,Z3373⟩,⟨⟨Z708,(R Z6750 u82 82),Z708,Z708⟩,⟨Z1548,(R Z7811 u104 104),Z1548,Z1548⟩,(R Z2641 u119 119),Z3666⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R (R Z7130 u44 44) u108 108),Z898,Z898⟩,(R Z1839 u44 44),(R u57 Z2948 57)⟩,⟨⟨(R Z298 u69 69),Z5120,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,(R (R (R Z7370 u44 44) u104 104) u108 108),Z1182,Z1182⟩,(R Z2166 u108 108),Z3211⟩,⟨⟨Z612,(R (R (R Z6373 u44 44) u82 82) u108 108),Z612,Z612⟩,⟨(R u91 Z1422 91),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2429,Z3432⟩,⟨⟨Z726,(R (R Z6841 u44 44) u108 108),Z726,Z726⟩,(R u91 Z1591 91),(R u56 Z2665 56),Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4516,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z7182,(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R u37 Z1888 37) u38 38),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z441 65),Z5543,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7438,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u37 Z2281 37),(R u56 Z3275 56)⟩,⟨⟨Z671,(R (R Z6574 u44 44) u108 108),Z671,Z671⟩,⟨Z1483,(R Z7747 u104 104),Z1483,Z1483⟩,Z2465,Z3539⟩,⟨⟨Z760,Z6911,Z760,Z760⟩,Z1646,(R u54 (R u37 Z2706 37) 54),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4676,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,Z7244,Z1035,Z1035⟩,(R u37 Z1960 37),(R Z3101 u108 108)⟩,⟨⟨Z501,Z5990,Z501,Z501⟩,⟨Z1331,(R (R Z7523 u82 82) u104 104),Z1331,Z1331⟩,Z2330,Z3309⟩,⟨⟨Z687,(R (R Z6636 u44 44) u108 108),Z687,Z687⟩,⟨Z1519,(R (R Z7778 u44 44) u108 108),Z1519,Z1519⟩,Z2557,Z3620⟩,⟨⟨Z783,(R (R Z6994 u44 44) u108 108),Z783,Z783⟩,Z1712,Z2832,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4040 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z825 u72 72),Z7067,(R Z825 u72 72),(R Z825 u72 72)⟩,Z1817,(R u121 Z2936 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4806 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1135,(R (R Z7312 u82 82) u104 104),Z1135,Z1135⟩,Z2117,Z3181⟩,⟨⟨Z567,(R Z6262 u104 104),Z567,Z567⟩,⟨(R u91 Z1392 91),(R Z7650 u119 119),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2382,Z3380⟩,⟨⟨Z712,Z6769,Z712,Z712⟩,⟨Z1552,(R (R (R Z7821 u44 44) u108 108) u119 119),Z1552,Z1552⟩,(R Z2646 u119 119),Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4308,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,(R (R (R Z7145 u44 44) u104 104) u108 108),Z906,Z906⟩,Z1854,(R u57 Z2953 57)⟩,⟨⟨(R Z324 u8 8),Z5225,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1201,(R (R Z7377 u44 44) u108 108),Z1201,Z1201⟩,Z2170,Z3240⟩,⟨⟨(R Z617 u108 108),(R (R Z6394 u82 82) u119 119),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1426 91),(R (R (R Z7716 u44 44) u108 108) u119 119),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2433,Z3445⟩,⟨⟨Z733,(R (R (R Z6856 u44 44) u104 104) u108 108),Z733,Z733⟩,(R u91 Z1598 91),Z2682,Z3756⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4528,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z999,(R Z7194 u104 104),Z999,Z999⟩,(R u101 Z1892 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z459,Z5602,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7449,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2296 37),(R u56 Z3282 56)⟩,⟨⟨Z675,(R Z6596 u119 119),Z675,Z675⟩,⟨Z1496,(R (R (R Z7752 u44 44) u108 108) u119 119),Z1496,Z1496⟩,(R (R Z2486 u104 104) u108 108),Z3564⟩,⟨⟨Z766,Z6926,Z766,Z766⟩,Z1650,(R u56 (R u54 Z2755 54) 56),Z3858⟩⟩,⟨⟨⟨Z161,Z4700,Z161,Z161⟩,⟨(R u85 Z1070 85),(R (R Z7258 u44 44) u108 108),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u37 Z1970 37),(R u57 Z3106 57)⟩,⟨⟨Z509,(R (R Z6074 u44 44) u108 108),Z509,Z509⟩,⟨(R Z1357 u82 82),(R (R Z7531 u82 82) u104 104),(R Z1357 u82 82),(R Z1357 u82 82)⟩,Z2342,(R Z3316 u120 120)⟩,⟨⟨Z691,(R (R (R Z6646 u44 44) u108 108) u119 119),Z691,Z691⟩,⟨Z1528,(R Z7792 u119 119),Z1528,Z1528⟩,Z2581,Z3637⟩,⟨⟨Z793,(R (R (R Z7009 u44 44) u104 104) u108 108),Z793,Z793⟩,(R Z1737 u38 38),(R u56 (R u54 Z2863 54) 56),(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z829 u72 72),(R (R (R Z7088 u44 44) u82 82) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,Z1822,(R u121 Z2940 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4836 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1167,(R (R Z7336 u44 44) u108 108),Z1167,Z1167⟩,Z2148,Z3196⟩,⟨⟨Z582,Z6270,Z582,Z582⟩,⟨(R u27 Z1398 27),(R (R Z7669 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2395,Z3386⟩,⟨⟨Z716,(R (R (R Z6799 u44 44) u82 82) u108 108),Z716,Z716⟩,⟨(R u27 Z1560 27),(R (R (R Z7832 u44 44) u108 108) u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2651,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4348,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z945 27),Z7159,(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z1867 u104 104),(R u121 Z2975 121)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5409,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u56 Z1214 56),(R (R Z7382 u44 44) u108 108),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2214,Z3260⟩,⟨⟨Z643,(R (R Z6506 u44 44) u108 108),Z643,Z643⟩,⟨(R u91 Z1430 91),(R (R Z7734 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2439,Z3463⟩,⟨⟨Z740,(R (R Z6864 u44 44) u108 108),Z740,Z740⟩,Z1628,Z2693,Z3784⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4548,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1011,(R Z7203 u82 82),Z1011,Z1011⟩,(R u101 Z1898 101),Z3052⟩,⟨⟨Z481,Z5741,Z481,Z481⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7469 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2310 101),Z3293⟩,⟨⟨Z679,(R (R (R Z6604 u44 44) u104 104) u108 108),Z679,Z679⟩,⟨Z1503,(R Z7768 u119 119),Z1503,Z1503⟩,(R u121 Z2523 121),Z3579⟩,⟨⟨Z772,Z6940,Z772,Z772⟩,Z1656,(R u54 (R Z2778 u38 38) 54),Z3862⟩⟩,⟨⟨⟨Z165,(R (R Z4733 u8 8) u72 72),Z165,Z165⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z7268 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u37 Z1974 37),(R u57 Z3118 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z6142 u44 44) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R (R Z7542 u82 82) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2354 u38 38),Z3322⟩,⟨⟨Z700,Z6656,Z700,Z700⟩,⟨Z1537,(R (R (R (R Z7801 u44 44) u104 104) u108 108) u119 119),Z1537,Z1537⟩,(R Z2591 u82 82),Z3644⟩,⟨⟨(R Z801 u8 8),(R (R (R Z7020 u44 44) u108 108) u119 119),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1760,(R u56 (R u54 Z2875 54) 56),(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z7116 u119 119),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1830,(R u121 Z2944 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4884 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1175 85),(R Z7354 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2161,(R Z3206 u118 118)⟩,⟨⟨Z596,Z6332,Z596,Z596⟩,⟨(R u27 Z1402 27),(R Z7680 u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2414,Z3413⟩,⟨⟨Z721,Z6829,Z721,Z721⟩,(R u91 Z1580 91),(R u56 Z2658 56),Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4448,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z971 91),(R Z7168 u119 119),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1880 37),(R u121 Z2979 121)⟩,⟨⟨(R u1 Z408 1),Z5489,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1232,(R (R Z7403 u82 82) u104 104),Z1232,Z1232⟩,(R Z2221 u108 108),(R u56 Z3269 56)⟩,⟨⟨(R Z666 u69 69),Z6546,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1475 85),(R Z7742 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2451,Z3495⟩,⟨⟨Z755,(R Z6872 u119 119),Z755,Z755⟩,Z1634,(R Z2698 u120 120),Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,(R (R (R Z7208 u44 44) u82 82) u108 108),Z1025,Z1025⟩,(R u101 Z1936 101),(R Z3076 u44 44)⟩,⟨⟨Z486,Z5962,Z486,Z486⟩,⟨Z1318,(R Z7477 u119 119),Z1318,Z1318⟩,(R u101 Z2317 101),Z3300⟩,⟨⟨Z683,(R Z6614 u104 104),Z683,Z683⟩,⟨Z1512,(R Z7772 u104 104),Z1512,Z1512⟩,Z2541,Z3614⟩,⟨⟨Z777,Z6986,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),(R u56 Z2814 56),Z3868⟩⟩,⟨⟨⟨Z187,(R (R Z4741 u8 8) u72 72),Z187,Z187⟩,⟨(R u54 Z1111 54),(R Z7281 u119 119),(R u54 Z1111 54),(R u54 Z1111 54)⟩,(R (R Z2009 u104 104) u119 119),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z546 91),(R Z6202 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),(R (R (R (R Z7550 u44 44) u82 82) u108 108) u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2371,Z3352⟩,⟨⟨Z704,(R Z6684 u119 119),Z704,Z704⟩,⟨Z1542,(R (R Z7806 u104 104) u119 119),Z1542,Z1542⟩,Z2600,Z3656⟩,⟨⟨Z807,Z7027,Z807,Z807⟩,Z1765,(R u57 Z2926 57),(R (R Z4004 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18776 ok18776)
