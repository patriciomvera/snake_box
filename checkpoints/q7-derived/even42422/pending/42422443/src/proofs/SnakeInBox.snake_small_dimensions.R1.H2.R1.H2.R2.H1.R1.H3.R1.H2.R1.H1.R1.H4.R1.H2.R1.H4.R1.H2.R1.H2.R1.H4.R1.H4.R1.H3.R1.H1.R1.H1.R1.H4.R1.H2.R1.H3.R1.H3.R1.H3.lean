import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s17302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7305550241306580729868) (lf 57349) (lf 57349)) (lf 12684992653) (lf 15504007331) (lf 10469572636)) (node (node (lf 1206988891270258698) (lf 8781316789903305113614) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 16711622809) (lf 110621361578709332567638062) (lf 1116985074618269736)) (node (node (lf 18143888236565) (lf 7305757411287486660628) (lf 18143888236565) (lf 18143888236565)) (lf 4899528713) (lf 139105067180221) (lf 1112519959240359948)) (node (node (lf 10625756967207516225564) (lf 9445795903220870905888) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 123159665344664) (lf 3211553) (lf 7305550239107557474312))) (node (node (node (lf 89070240841860) (lf 6051225687487578062860) (lf 89070240841860) (lf 89070240841860)) (lf 16174817453) (lf 1108016365720617126) (lf 16107044936)) (node (node (lf 1812111379) (lf 8117306060842591354894) (lf 1812111379) (lf 1812111379)) (lf 68723839311925) (lf 17248952559) (lf 9298023803242437673012)) (node (node (lf 33537050976269) (lf 9445732846229017837588) (lf 33537050976269) (lf 33537050976269)) (lf 1695943) (lf 9445881518900173848766) (lf 1071938083161489428)) (node (node (lf 88255274414894044026257412) (lf 9445624781828193304636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9224371956933029675162) (lf 3162443) (lf 5903651732698609958920))) (node (node (node (lf 1351813) (lf 8117306059743079727116) (lf 1351813) (lf 1351813)) (lf 103916265447589) (lf 8120770601) (lf 7084261378811794538524)) (node (node (lf 2080579607) (lf 8191345238716696985614) (lf 2080579607) (lf 2080579607)) (lf 17114341567) (lf 1859795) (lf 9150666047623862812768)) (node (node (lf 103914386137229) (lf 8117459189826991996954) (lf 103914386137229) (lf 103914386137229)) (lf 14698586323) (lf 9482770504547611443392) (lf 999902483382517820)) (node (node (lf 15503515783) (lf 8781713137456840015942) (lf 15503515783) (lf 15503515783)) (lf 1135030266232471708) (lf 3318163) (lf 7305649318299359805448))) (node (node (node (lf 40134926082057) (lf 8707854071681992327180) (lf 40134926082057) (lf 40134926082057)) (lf 1564839) (lf 13429734148749317144620) (lf 1035913683047874588)) (node (node (lf 12416393365) (lf 8707556838504631844884) (lf 12416393365) (lf 12416393365)) (lf 141300197695649) (lf 17249018041) (lf 990890333439754248)) (node (node (lf 105014166282395) (lf 8191201133424225517600) (lf 105014166282395) (lf 105014166282395)) (lf 14832803989) (lf 3162383) (lf 5460866824533992112136)) (node (lf 33538124849165) (lf 70925010329633) (lf 3187075) (lf 9445624753240890982408)))) (node (node (node (node (lf 155655) (lf 8781289767206029213708) (lf 155655) (lf 155655)) (lf 1360121175480778766) (lf 15369789605) (lf 138548935098396)) (node (node (lf 11543879812) (lf 8191048001141289992206) (lf 11543879812) (lf 11543879812)) (lf 105016045559963) (lf 9372026984762366017710) (lf 9150620980841263448104)) (node (node (lf 15944730714125) (lf 8781496937186935144468) (lf 15944730714125) (lf 15944730714125)) (lf 12175328519692063621130) (lf 139104664527037) (lf 990869991333789710)) (node (node (lf 1008911880453079192) (lf 8707709969688055742500) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6376104027) (lf 3309861) (lf 8781289765007005958152))) (node (node (node (lf 1409392645) (lf 8191048000041778364428) (lf 1409392645) (lf 1409392645)) (lf 131954281660588) (lf 8121098343) (lf 131956831289446)) (node (node (lf 7748434236364146507923) (lf 9445471634152094990350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810909) (lf 1974509) (lf 9150593972437638709312)) (node (node (lf 88521223397525) (lf 7305631313796454940698) (lf 88521223397525) (lf 88521223397525)) (lf 14966972615) (lf 70927023841345) (lf 1112511164086730778)) (node (node (lf 8412526040113757855906) (lf 9445723861019995635772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12839366271999406669852) (lf 3293515) (lf 8707556831907562078216))) (node (node (node (lf 4764852231) (lf 9445471633052583362572) (lf 4764852231) (lf 4764852231)) (lf 9002857885867424759972) (lf 7449976939) (lf 8486258964412544385052)) (node (node (lf 14429642899) (lf 8707863079980758712334) (lf 14429642899) (lf 14429642899)) (lf 12819226783) (lf 16712114389) (lf 9150621013826612281444)) (node (node (lf 8117414157133615939724) (lf 8781641055673546145818) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 981902380739747986) (lf 3350935) (lf 1153057306910392380)) (node (node (lf 12416524453) (lf 8781650099156684619868) (lf 12416524453) (lf 12416524453)) (lf 69825364451359) (lf 3195245) (lf 8781388844198808289288))) (node (node (node (lf 79791760605869319544422404) (lf 8781650055176219508748) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 2023575) (lf 139104127639781) (lf 8486511165991677591580)) (node (node (lf 1269787) (lf 7305631310497920057364) (lf 1269787) (lf 1269787)) (lf 1736836) (lf 16980599003) (lf 1071931485487259656)) (node (node (lf 105014032031887) (lf 8117459193125526880288) (lf 105014032031887) (lf 105014032031887)) (lf 14967038151) (lf 3293455) (lf 6936606350433440595976)) (node (lf 1417381) (lf 15101321377) (lf 1008905279020490804) (lf 9445723832432693313544)))) (node (node (node (node (lf 548883) (lf 6051198665889813790732) (lf 548883) (lf 548883)) (lf 1958063) (lf 16443547813) (lf 126455112319016)) (node (node (lf 9961593097067773902854) (lf 7305631307199385174030) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12819325083) (lf 9372022478413690945710) (lf 810742495758942252)) (node (node (lf 51129237069837) (lf 8707754996888236507156) (lf 51129237069837) (lf 51129237069837)) (lf 15705260238) (lf 9445872513900345000124) (lf 1062947927880466446)) (node (node (lf 1351843) (lf 8191345250811324891172) (lf 1351843) (lf 1351843)) (lf 14832853203) (lf 3309885) (lf 6051198663690790535176))) (node (node (node (lf 10000343173) (lf 6936696424625011425292) (lf 10000343173) (lf 10000343173)) (lf 483379) (lf 8121016361) (lf 136355548954736)) (node (node (lf 83418980732527781374738436) (lf 8707709957593427836942) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139100906021021) (lf 2007267) (lf 1035953265466703944)) (node (node (lf 103914386186389) (lf 8781370839695903424538) (lf 103914386186389) (lf 103914386186389)) (lf 16040714383) (lf 70926889525345) (lf 1112511164489383968)) (node (node (lf 3154452519) (lf 8781713131959281877052) (lf 3154452519) (lf 3154452519)) (lf 139103322218715) (lf 3244381) (lf 6936696422425988169736))) (node (node (node (lf 13355786375) (lf 8781496932788888633356) (lf 13355786375) (lf 13355786375)) (lf 93696104730989123072213014) (lf 1941739) (lf 8486276978811053899804)) (node (node (lf 18143619751945) (lf 9445795893325266255886) (lf 18143619751945) (lf 18143619751945)) (lf 70922862534689) (lf 16980549813) (lf 806221308240166920)) (node (node (lf 18144022454287) (lf 6936714450018637217824) (lf 18144022454287) (lf 18144022454287)) (lf 14832804051) (lf 3260681) (lf 1071977664975962163)) (node (node (lf 828755251310133384) (lf 9445804944504986124382) (lf 828755251310133384) (lf 828755251310133384)) (lf 105785658228184424395685918) (lf 3162479) (lf 8191201120230085984264))) (node (node (node (lf 92369178402950) (lf 9445804899425009385484) (lf 92369178402950) (lf 92369178402950)) (lf 12416622761) (lf 1080994218402152620) (lf 9298239962830412316700)) (node (node (lf 102815008792731) (lf 8781370836397368541204) (lf 102815008792731) (lf 102815008792731)) (lf 1630279) (lf 17114816699) (lf 1112477078286237708)) (node (node (lf 8191075032088930599054) (lf 9445624766435030515744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16711868629) (lf 3277077) (lf 8707493781512778776584)) (node (lf 12684992677) (lf 17248821469) (lf 1144040757645852683) (lf 8781713103371979554824)))) (node (node (node (node (lf 1335429) (lf 8191020978444014092300) (lf 1335429) (lf 1335429)) (lf 16040452239) (lf 131407143526599) (lf 138551351017536)) (node (node (lf 113260302033030) (lf 8781370833098833657870) (lf 113260302033030) (lf 113260302033030)) (lf 35738222026797) (lf 8657969263) (lf 8855446056262632734764)) (node (node (lf 51129505521685) (lf 8781641052375011262484) (lf 51129505521685) (lf 51129505521685)) (lf 5302181903) (lf 70927023726687) (lf 1112492471986126868)) (node (node (lf 1351717) (lf 8781650068370359042084) (lf 1351717) (lf 1351717)) (lf 16846151899) (lf 3211591) (lf 8191020976244990836744))) (node (node (node (lf 11074117765) (lf 8707583855704349605900) (lf 11074117765) (lf 11074117765)) (lf 1532083) (lf 6778593321) (lf 6198808653873847435288)) (node (node (lf 6641530511650192507012) (lf 8191246159524894654478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362592303) (lf 2023603) (lf 1117024657037197384)) (node (node (lf 121508719730843) (lf 8117414153830718210074) (lf 121508719730843) (lf 121508719730843)) (lf 1966286) (lf 141304359002353) (lf 1153057305031344160)) (node (node (lf 11745419427) (lf 8707854103567829532742) (lf 11745419427) (lf 11745419427)) (lf 1135030266232520916) (lf 3162463) (lf 8707583853505326350344))) (node (node (node (lf 13355901063) (lf 8707754992490189996044) (lf 13355901063) (lf 13355901063)) (lf 1515671) (lf 1925347) (lf 7896017197248293535772)) (node (node (lf 88520954912905) (lf 6936669407425293664276) (lf 88520954912905) (lf 88520954912905)) (lf 12953559225) (lf 2040055) (lf 806225706286743560)) (node (node (lf 52228882915343) (lf 8707601881097975398432) (lf 52228882915343) (lf 52228882915343)) (lf 14832803989) (lf 3244301) (lf 1071978765091717214)) (node (lf 128655344124076) (lf 9371954918371161194702) (lf 3309935) (lf 8117459179931387346952))) (node (node (node (lf 221195) (lf 7305577264003856629774) (lf 221195) (lf 221195)) (lf 12953526425) (lf 69826438324271) (lf 9372026940224896368670)) (node (node (lf 981886983952629915) (lf 8117306064141126238228) (lf 981886983952629915) (lf 981886983952629915)) (lf 126458200178887) (lf 70926889492541) (lf 1112511163147206668)) (node (node (lf 8191210140077751713934) (lf 9445723845626832846880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15101239449) (lf 3277083) (lf 5682236760618164142088)) (node (lf 15906349229) (lf 17248821409) (lf 86871887822876) (lf 5682236762817187397644))))) (node (node (node (node (node (lf 155653) (lf 8117206980551277395980) (lf 155653) (lf 155653)) (lf 15906349229) (lf 1876069) (lf 123155772080156)) (node (node (lf 9887652997285959254020) (lf 9445399576558056931342) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 9150449853405299277976) (lf 110621361578709332299202606) (lf 8486529186987256873000)) (node (node (lf 18143888236557) (lf 8117414150532183326740) (lf 18143888236557) (lf 18143888236557)) (lf 745551) (lf 141304224653533) (lf 1153057303689166860)) (node (node (lf 10625756967207516209176) (lf 9445804910420125663264) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 136354475983000) (lf 3277089) (lf 8117206978352254140424))) (node (node (node (lf 872488965) (lf 6936669403027247153164) (lf 872488965) (lf 872488965)) (lf 16174817449) (lf 8121016421) (lf 16643981384)) (node (node (lf 10134659219) (lf 8191093037137563779086) (lf 10134659219) (lf 10134659219)) (lf 35738221912093) (lf 1974511) (lf 9371954894725486215220)) (node (node (lf 51129237020685) (lf 8781713109969049321492) (lf 51129237020685) (lf 51129237020685)) (lf 1827023) (lf 9408965512754617893054) (lf 1153057304226037780)) (node (node (lf 88255274414894044227608580) (lf 8191345264005464424508) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1810525) (lf 3195211) (lf 7305604282303086018568))) (node (node (node (lf 1105927) (lf 8191093036038052151308) (lf 1105927) (lf 1105927)) (lf 103916265447573) (lf 13282196226605658701896) (lf 8486213928416270598172)) (node (node (lf 10671562903) (lf 8707854072781503954958) (lf 10671562903) (lf 10671562903)) (lf 12819325103) (lf 1859763) (lf 9298240000213807661152)) (node (node (lf 6936696433977169445004) (lf 8191246166121964421146) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 14295916691) (lf 9482761497348356702400) (lf 1112511166368432188)) (node (node (lf 1384489) (lf 9445795924111591833670) (lf 1384489) (lf 1384489)) (lf 1826911) (lf 3342687) (lf 8117306057544056471560))) (node (node (node (lf 9740061028098481635332) (lf 8781641047976964751372) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1564823) (lf 13429788193594314407980) (lf 1116978477548503068)) (node (node (lf 10805780617) (lf 8781343814799604269076) (lf 10805780617) (lf 10805780617)) (lf 9445602264933595545760) (lf 1153058410315284664) (lf 1112510063367127048)) (node (node (lf 88521357582479) (lf 8707709967489032486944) (lf 88521357582479) (lf 88521357582479)) (lf 16443416725) (lf 3211535) (lf 5682227753418909384712)) (node (lf 59927477723173) (lf 70925010313249) (lf 3219847) (lf 8191345235418162102280)))) (node (node (node (node (lf 286727) (lf 9445372553860781031436) (lf 286727) (lf 286727)) (lf 1433767) (lf 16443613413) (lf 139648446742556)) (node (node (lf 11544002701) (lf 8781343811501069385742) (lf 11544002701) (lf 11544002701)) (lf 12685107355) (lf 8855513644349823500462) (lf 9150666016837537234984)) (node (node (lf 33537051025429) (lf 9445579723841686962196) (lf 33537051025429) (lf 33537051025429)) (lf 1794255) (lf 139104127525053) (lf 1112510063769780238)) (node (node (lf 1008911880453062808) (lf 9445579732637779984420) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 6241869851) (lf 3440943) (lf 9445372551661757775880))) (node (node (node (lf 2483134469) (lf 8781343810401557757964) (lf 2483134469) (lf 2483134469)) (lf 131954281660584) (lf 7584145481) (lf 136354877866086)) (node (node (lf 1220629) (lf 7305757407988951777294) (lf 1220629) (lf 1220629)) (lf 68723570745373) (lf 2105585) (lf 9298167925027583557696)) (node (node (lf 88521223397517) (lf 8117288053041151606810) (lf 88521223397517) (lf 88521223397517)) (lf 13893165199) (lf 70927023808577) (lf 1071941381091909658)) (node (node (lf 8412490009117514285188) (lf 8707863105269526151228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12839492374438441861148) (lf 3342667) (lf 8781343808202534502408))) (node (node (node (lf 9597689991) (lf 8117414146134136815628) (lf 9597689991) (lf 9597689991)) (lf 9002857885867424759956) (lf 16040960235) (lf 9150341751067296202780)) (node (node (lf 14429708439) (lf 8781650056275731136526) (lf 14429708439) (lf 14429708439)) (lf 17114325167) (lf 16712114357) (lf 9150666050922397696102)) (node (node (lf 8117414155484147122316) (lf 8707863086577828479002) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1744981) (lf 3178761) (lf 1112511167039520838)) (node (node (lf 11342749833) (lf 8781713149551467921500) (lf 11342749833) (lf 11342749833)) (lf 105785658228184424664186958) (lf 3260781) (lf 9445471630853560107016))) (node (node (node (lf 83572078723204) (lf 9445732841830971326476) (lf 83572078723204) (lf 83572078723204)) (lf 9076653869361316282518) (lf 139104396091621) (lf 8855446047466539712540)) (node (node (lf 85232590831888008332066826) (lf 8117288049742616723476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1867908) (lf 16980598971) (lf 1112519958971924488)) (node (node (lf 122606218076303) (lf 8191246169420499304480) (lf 122606218076303) (lf 122606218076303)) (lf 14430036119) (lf 3326223) (lf 7305541231908302716936)) (node (lf 1548461) (lf 1843421) (lf 1080987063388209219) (lf 8707863076682223829000)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6936642381429482881036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11745419407) (lf 1099008066820260004) (lf 136350717116456)) (node (node (lf 9961593105863866925062) (lf 8117288046444081840142) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 16845856923) (lf 1974385) (lf 8486313016404165951532)) (node (node (lf 51131384569883) (lf 8781541973183208931348) (lf 51131384569883) (lf 51131384569883)) (lf 1695823) (lf 9445872513899808129212) (lf 1112518859862933518)) (node (node (lf 15235063971) (lf 8707854084876131860516) (lf 15235063971) (lf 15235063971)) (lf 16846135515) (lf 3326269) (lf 6936642379230459625480))) (node (node (node (lf 11074084997) (lf 7305631306099873546252) (lf 11074084997) (lf 11074084997)) (lf 417827) (lf 6912811049) (lf 138555109113976)) (node (node (lf 83418980840616371656237074) (lf 8781496933888400261134) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 139100905906333) (lf 2007251) (lf 1117018059967332424)) (node (node (lf 121506572230805) (lf 9445453626350655242266) (lf 121506572230805) (lf 121506572230805)) (lf 16175079631) (lf 70926889525313) (lf 1071944679626792992)) (node (node (lf 6912598055) (lf 9445795918614033694780) (lf 6912598055) (lf 6912598055)) (lf 139103322218709) (lf 3277149) (lf 7305631303900850290696))) (node (node (node (lf 10134610055) (lf 9445579719443640451084) (lf 10134610055) (lf 10134610055)) (lf 1515699) (lf 16040943843) (lf 9297933718055750565916)) (node (node (lf 10330428900450345598996) (lf 9445804900524521013262) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12953575613) (lf 16443547861) (lf 1112466082901360648)) (node (node (lf 52229017165851) (lf 7305649331493499338784) (lf 52229017165851) (lf 52229017165851)) (lf 14295916693) (lf 3326217) (lf 1153057309057876060)) (node (lf 15772115117) (lf 105785658223678075989245982) (lf 3211631) (lf 8707709954294892953608))) (node (node (node (lf 92369178402948) (lf 5903624714399380570126) (lf 92369178402948) (lf 92369178402948)) (lf 12416622745) (lf 1135039063399415980) (lf 9372080982320913285148)) (node (node (lf 120409073901723) (lf 9445453623052120358932) (lf 120409073901723) (lf 120409073901723)) (lf 56630687899719) (lf 16846119099) (lf 990890333708189708)) (node (node (lf 8191210140627843104918) (lf 8191345248612301635616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14430150809) (lf 3375385) (lf 8781280757807751200776)) (node (lf 11611185293) (lf 15101304993) (lf 85772107743256) (lf 9445795890026731372552)))) (node (node (node (node (lf 1204359) (lf 8707529812508821061644) (lf 1204359) (lf 1204359)) (lf 16174669993) (lf 1108016365720846534) (lf 139650862661696)) (node (node (lf 113261375774854) (lf 9445453619753585475598) (lf 113261375774854) (lf 113261375774854)) (lf 33539064504365) (lf 8657969261) (lf 8855473077860397006892)) (node (node (lf 33537319477261) (lf 9445723839029763080212) (lf 33537319477261) (lf 33537319477261)) (lf 7449862223) (lf 9445881521099734106334) (lf 1112510064172433428)) (node (node (lf 88253503491431971867082756) (lf 8117459208518689669180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14967070875) (lf 3227975) (lf 8707529810309797806088))) (node (node (node (lf 1155205) (lf 8781370831999322030092) (lf 1155205) (lf 1155205)) (lf 1466531) (lf 8121098313) (lf 702645109585575960)) (node (node (lf 7822122132367603810436) (lf 8707754993589701623822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243487) (lf 2056419) (lf 1144046255204073544)) (node (node (lf 103914654638221) (lf 8191201130125690634266) (lf 103914654638221) (lf 103914654638221)) (lf 16107962574) (lf 141303956250817) (lf 1112511164757819428)) (node (node (lf 15503515811) (lf 8781641079862801956934) (lf 15503515811) (lf 15503515811)) (lf 1008927827197329564) (lf 3211615) (lf 8781370829800298774536))) (node (node (node (lf 13356032135) (lf 8781541968785162420236) (lf 13356032135) (lf 13356032135)) (lf 2023609) (lf 2056427) (lf 8486313007608072929308)) (node (node (lf 101715631349909) (lf 7305604288900155785236) (lf 101715631349909) (lf 101715631349909)) (lf 12953559201) (lf 2089207) (lf 1112470480947937288)) (node (node (lf 86441664369572614550798358) (lf 8781388857392947822624) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 2007253) (lf 3260685) (lf 1112519964743286878)) (node (lf 128655344107682) (lf 1843297) (lf 3342703) (lf 8191246156226359771144))) (node (node (node (lf 1155085) (lf 8117234003248553295886) (lf 1155085) (lf 1155085)) (lf 16711688377) (lf 69826438291503) (lf 1026913080728682536)) (node (node (lf 981886983818403986) (lf 8191093040436098662420) (lf 981886983818403986) (lf 981886983818403986)) (lf 117661570228358) (lf 70926889361469) (lf 1112518859728715788)) (node (node (lf 1318945) (lf 8707863089876363362336) (lf 1318945) (lf 1318945)) (lf 16711852185) (lf 3326235) (lf 5903597689503081414664)) (node (lf 15906218125) (lf 15504023779) (lf 92369446043676) (lf 5903597691702104670220))))) (node (node (node (node (node (lf 286725) (lf 8190993956846249820172) (lf 286725) (lf 286725)) (lf 15906218125) (lf 7315693605) (lf 126454307012636)) (node (node (lf 94568470126724) (lf 5903651735997144842254) (lf 94568470126724) (lf 94568470126724)) (lf 1531963) (lf 132507192058031) (lf 9150611973642008690728)) (node (node (lf 33537319477275) (lf 8191201126827155750932) (lf 33537319477275) (lf 33537319477275)) (lf 647179) (lf 141304224653501) (lf 1112477078420455438)) (node (node (lf 864779649745649816) (lf 8117414159328276348964) (lf 864779649745649816) (lf 864779649745649816)) (lf 136354475966616) (lf 3326241) (lf 8190993954647226564616))) (node (node (node (lf 1409359877) (lf 7305604284502109274124) (lf 1409359877) (lf 1409359877)) (lf 105564794618024) (lf 6913040457) (lf 126458870415456)) (node (node (lf 10403094675) (lf 8707601871202370748430) (lf 10403094675) (lf 10403094675)) (lf 68723839311901) (lf 17248952557) (lf 9372026952319524274228)) (node (node (lf 51131384569877) (lf 6051252716781923729434) (lf 51131384569877) (lf 51131384569877)) (lf 1958095) (lf 2105473) (lf 806232304564568090)) (node (node (lf 125906229469349) (lf 8707854098070271393852) (lf 125906229469349) (lf 125906229469349)) (lf 53332555816989) (lf 3244363) (lf 8117261021547782684680))) (node (node (node (lf 1006706695) (lf 8707601870102859120652) (lf 1006706695) (lf 1006706695)) (lf 103915996881045) (lf 13282160192310947151912) (lf 9297870667660967264284)) (node (node (lf 10268893319) (lf 8781641049076476379150) (lf 10268893319) (lf 10268893319)) (lf 12819325087) (lf 9224480056518695862450) (lf 9372026976508780085344)) (node (node (lf 8117288054694580748428) (lf 8191345245313766752282) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14698602707) (lf 3227907) (lf 1071960072789655603)) (node (node (lf 2751766537) (lf 9445804931310846591046) (lf 2751766537) (lf 2751766537)) (lf 69825498701915) (lf 3309929) (lf 8191093033839028895752))) (node (node (node (lf 9740205143286557491204) (lf 9445723834631716569100) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1368215) (lf 13429788191944845590572) (lf 1134992876326420508)) (node (node (lf 12416393353) (lf 6051252713483388846100) (lf 12416393353) (lf 12416393353)) (lf 581699) (lf 17114833147) (lf 999897532694511624)) (node (node (lf 105014166282383) (lf 8781496943784004911136) (lf 105014166282383) (lf 105014166282383)) (lf 1761367) (lf 3244303) (lf 5903588682303826657288)) (node (lf 59926403915789) (lf 15101321437) (lf 3383707) (lf 8707854069482969071624)))) (node (node (node (node (lf 548871) (lf 5682263784414951669772) (lf 548871) (lf 548871)) (lf 1564847) (lf 134706081079461) (lf 123155906297886)) (node (node (lf 94568470126724) (lf 6051252710184853962766) (lf 94568470126724) (lf 94568470126724)) (lf 16845873339) (lf 9372026984762365821102) (lf 9372026945722454507560)) (node (node (lf 51129237069845) (lf 8117459186528457113620) (lf 51129237069845) (lf 51129237069845)) (lf 1925327) (lf 9445872513900345131228) (lf 999897533097164814)) (node (node (lf 1335331) (lf 8117459195324550135844) (lf 1335331) (lf 1335331)) (lf 6376087579) (lf 3359031) (lf 5682263782215928414216))) (node (node (node (lf 2483200005) (lf 9445426597056309575692) (lf 2483200005) (lf 2483200005)) (lf 131954281644200) (lf 7584145449) (lf 138553901154406)) (node (node (lf 46732801155093) (lf 8117414147233648443406) (lf 46732801155093) (lf 46732801155093)) (lf 95509714830349899516968988) (lf 2023669) (lf 1035951066443415624)) (node (node (lf 103914654638235) (lf 8191075029336124031002) (lf 103914654638235) (lf 103914654638235)) (lf 16040845519) (lf 70926889590897) (lf 1112497970349654048)) (node (node (lf 8412526040113556504708) (lf 8781650081564498575420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12839492372788973043740) (lf 3178845) (lf 9445426594857286320136))) (node (node (node (lf 10134560903) (lf 8191201122429109239820) (lf 10134560903) (lf 10134560903)) (lf 9002839869819446395028) (lf 15906726115) (lf 6641602571436743295004)) (node (node (lf 1253401) (lf 9445732842930482954254) (lf 1253401) (lf 1253401)) (lf 17114325151) (lf 16980549861) (lf 9372026979807314968678)) (node (node (lf 8117414157133615890572) (lf 8781650062872800903194) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14832804051) (lf 3211529) (lf 1153057307581481030)) (node (node (lf 101716168319113) (lf 9445795936206219739228) (lf 101716168319113) (lf 101716168319113)) (lf 105784551419033653416149022) (lf 3309933) (lf 7305757404690416893960))) (node (node (node (lf 92368171745412) (lf 8781713105571002810380) (lf 92368171745412) (lf 92368171745412)) (lf 3825541145) (lf 139104127590573) (lf 8855473069064303984668)) (node (node (lf 85232590957989897477251082) (lf 8191075026037589147668) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 15302557828) (lf 17114816747) (lf 806222408020246540)) (node (node (lf 122606218043535) (lf 8707755003485306273824) (lf 122606218043535) (lf 122606218043535)) (lf 9076798001593970114710) (lf 3178773) (lf 8117197971152999383048)) (node (lf 1417357) (lf 17248821469) (lf 1135030259721961539) (lf 8781650052977196253192)))) (node (node (node (node (lf 1106053) (lf 7305577262904345001996) (lf 1106053) (lf 1106053)) (lf 12819226767) (lf 1892455) (lf 98967589650476)) (node (node (lf 9961593105864873598986) (lf 8191075022739054264334) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 9224227824150620029082) (lf 7584211053) (lf 9297969755648862617644)) (node (node (lf 18143888187405) (lf 8191345242015231868948) (lf 18143888187405) (lf 18143888187405)) (lf 6375989319) (lf 9335178535360133824700) (lf 1071955127135223822)) (node (node (lf 1368227) (lf 9445723847825856102436) (lf 1368227) (lf 1368227)) (lf 14832853147) (lf 3350935) (lf 7305577260705321746440))) (node (node (node (lf 1122437) (lf 8117288045344570212364) (lf 1122437) (lf 1122437)) (lf 417811) (lf 8121000009) (lf 139654620758136)) (node (node (lf 83418980840616371454885892) (lf 9445579720543152078862) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7084401006900703232156) (lf 2007219) (lf 1080990361923141704)) (node (node (lf 103914386186381) (lf 8191093043734633545754) (lf 103914386186381) (lf 103914386186381)) (lf 16107962574) (lf 70926621089857) (lf 1071955128343183392)) (node (node (lf 11745435815) (lf 9445804925813288452156) (lf 11745435815) (lf 11745435815)) (lf 123709890928797) (lf 3293533) (lf 8117288043145546956808))) (node (node (node (lf 11208351879) (lf 8117459182130410602508) (lf 11208351879) (lf 11208351879)) (lf 1564857) (lf 16846282987) (lf 7084360458003596869660)) (node (node (lf 88520954929301) (lf 5903651739295679725588) (lf 88520954929301) (lf 88520954929301)) (lf 17248559295) (lf 16443547829) (lf 806222407751811080)) (node (node (lf 52229017165847) (lf 8117306070738196004896) (lf 52229017165847) (lf 52229017165847)) (lf 1810645) (lf 3178765) (lf 1112518865231642718)) (node (lf 102266259734690) (lf 123710025162911) (lf 3260783) (lf 8781496930589865377800))) (node (node (node (lf 106507) (lf 6051198666989325418510) (lf 106507) (lf 106507)) (lf 16711622837) (lf 1135039063399366828) (lf 9371954882630858309662)) (node (node (lf 837756402579759250) (lf 6936714443421567451156) (lf 837756402579759250) (lf 837756402579759250)) (lf 98530627489893313900199942) (lf 2072701) (lf 1112510063635562508)) (node (node (lf 8191210140627843104910) (lf 8707854082677108604960) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 15101255833) (lf 3162395) (lf 9445363544462503018504)) (node (lf 15906218149) (lf 2105569) (lf 94568200896536) (lf 9445804897225986129928)))) (node (node (node (node (lf 1335431) (lf 8781316788803793485836) (lf 1335431) (lf 1335431)) (lf 12953428137) (lf 1108016365720846502) (lf 15033172040)) (node (node (lf 113261375897743) (lf 6936714440123032567822) (lf 113261375897743) (lf 113261375897743)) (lf 68723570860077) (lf 16175194349) (lf 9298194935630231552044)) (node (node (lf 51129505521677) (lf 8707863083279293595668) (lf 51129505521677) (lf 51129505521677)) (lf 6375989263) (lf 9445881521099734106302) (lf 1071938082557026324)) (node (node (lf 88255274414894044227608610) (lf 8191246184813662093372) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 14698569883) (lf 3293511) (lf 8781316786604770230280))) (node (node (node (lf 11074183301) (lf 9445453618654073847820) (lf 11074183301) (lf 11074183301)) (lf 1466515) (lf 8121098281) (lf 9150287705672744402968)) (node (node (lf 7822230218758660702340) (lf 8781541969884674048014) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575611) (lf 2056403) (lf 9298194964217533874272)) (node (node (lf 121506840682637) (lf 8707709964190497603610) (lf 121506840682637) (lf 121506840682637)) (lf 1966304) (lf 9482770506747171700960) (lf 1071946878650048548)) (node (node (lf 11745419399) (lf 8707863110767084290118) (lf 11745419399) (lf 11745419399)) (lf 1135030266232520860) (lf 3277151) (lf 9445453616455050592264))) (node (node (node (lf 7305658333200028598407) (lf 9445624755439914237964) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466535) (lf 1941613) (lf 9371810766343270563868)) (node (node (lf 10805780629) (lf 8117261028144852451348) (lf 10805780629) (lf 10805780629)) (lf 17248559293) (lf 2023655) (lf 806232303356608520)) (node (node (lf 88521357615255) (lf 7305757417884556427296) (lf 88521357615255) (lf 88521357615255)) (lf 1745045) (lf 3293453) (lf 1071986461069115443)) (node (lf 128655344124066) (lf 70925010329693) (lf 3252619) (lf 8707754990291166740488))) (node (node (node (lf 1206980094170578948) (lf 8191020979543525720078) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 12416524441) (lf 110621361578709332567834702) (lf 1035920280117641256)) (node (node (lf 981886983952621714) (lf 8707601874500905631764) (lf 981886983952621714) (lf 981886983952621714)) (lf 126457663250566) (lf 68726792364093) (lf 1071933684510515212)) (node (node (lf 35736342749209) (lf 8781650066171335786528) (lf 35736342749209) (lf 35736342749209)) (lf 16711950489) (lf 3440927) (lf 6051171642093026263048)) (node (lf 12684992677) (lf 15772459235) (lf 95667980976156) (lf 6051171644292049518604))))) (node (node (node (node (node (lf 548869) (lf 8707502790911056789516) (lf 548869) (lf 548869)) (lf 1433647) (lf 15906676963) (lf 131951865233436)) (node (node (lf 10470137988) (lf 8117261024846317568014) (lf 10470137988) (lf 10470137988)) (lf 12819341499) (lf 9372026984762366017742) (lf 8855473075661373751336)) (node (node (lf 51129505521691) (lf 8707709960891962720276) (lf 51129505521691) (lf 51129505521691)) (lf 876635) (lf 141304224522429) (lf 990869989521514510)) (node (node (lf 1008911880453079196) (lf 8191201135623248773156) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1794139) (lf 3227941) (lf 8707502788712033533960))) (node (node (node (lf 2483101701) (lf 8117261023746805940236) (lf 2483101701) (lf 2483101701)) (lf 131953073684648) (lf 6913040425) (lf 139653010145376)) (node (node (lf 14161240211) (lf 8781388847497343172622) (lf 14161240211) (lf 14161240211)) (lf 33538661785629) (lf 17248952557) (lf 8855446067257749012544)) (node (node (lf 51131384569869) (lf 6936696432321592819738) (lf 51131384569869) (lf 51131384569869)) (lf 1695887) (lf 70927023841401) (lf 1112477079225761818)) (node (node (lf 6641602578041397330052) (lf 8781641074365243818044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12839492374438441861204) (lf 3260747) (lf 8191047997842755108872))) (node (node (node (lf 4764803079) (lf 8781388846397831544844) (lf 4764803079) (lf 4764803079)) (lf 6936804533563976614036) (lf 1925227) (lf 756690504137375772)) (node (node (lf 10671546515) (lf 9445723835731228196878) (lf 10671546515) (lf 10671546515)) (lf 17114325179) (lf 16712114405) (lf 9298276029010826690656)) (node (node (lf 8117414157133615939732) (lf 8707854079378573721626) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14430134419) (lf 3318163) (lf 1153024870713393212)) (node (node (lf 11342766245) (lf 8707863122861712195676) (lf 11342766245) (lf 11342766245)) (lf 53332690001951) (lf 3178861) (lf 8707601867903835865096))) (node (node (node (lf 9740205152082650513412) (lf 8707863078881247084556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 2023591) (lf 13429788193594314358828) (lf 1144000075715379228)) (node (node (lf 6789122479188201341064) (lf 6936696429023057936404) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1867988) (lf 16980599019) (lf 1112511162878771208)) (node (node (lf 87421577519247) (lf 9445579730438756728864) (lf 87421577519247) (lf 87421577519247)) (lf 14430134471) (lf 3260687) (lf 6051162634893771505672)) (node (lf 59927477723149) (lf 1843423) (lf 3309953) (lf 8781641045777941495816)))) (node (node (node (node (lf 286739) (lf 5903624713299868942348) (lf 286739) (lf 286739)) (lf 1433743) (lf 15906676901) (lf 126454441230366)) (node (node (lf 1171471) (lf 6936696425724523053070) (lf 1171471) (lf 1171471)) (lf 138001394393243) (lf 9372026984762097385646) (lf 7084360466799689891884)) (node (node (lf 33537051025421) (lf 8191246162823429537812) (lf 33537051025421) (lf 33537051025421)) (lf 1925339) (lf 9445872513900345131196) (lf 1112511163281424398)) (node (node (lf 11208532131) (lf 8191246171619522560036) (lf 11208532131) (lf 11208532131)) (lf 14967087323) (lf 3424567) (lf 5903624711100845686792))) (node (node (node (lf 9463472261) (lf 6051252709085342334988) (lf 9463472261) (lf 9463472261)) (lf 434227) (lf 8121016393) (lf 139653412798566)) (node (node (lf 83417800140907063963435012) (lf 8191201123528620867598) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100906021045) (lf 2056437) (lf 1135030259721961544)) (node (node (lf 121506840682651) (lf 8707583863400931000346) (lf 121506840682651) (lf 121506840682651)) (lf 14966972559) (lf 70926889590849) (lf 1112510064977739808)) (node (node (lf 8412526040113757855876) (lf 9445732868219250393148) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12839492374438441811996) (lf 3195229) (lf 6051252706886319079432))) (node (node (node (lf 11208302727) (lf 8707709956493916209164) (lf 11208302727) (lf 11208302727)) (lf 9002857884217955877012) (lf 16846266603) (lf 7084324429206577840156)) (node (node (lf 13745439023113) (lf 8781713106670514438158) (lf 13745439023113) (lf 13745439023113)) (lf 70922862567457) (lf 16980549845) (lf 9372063014101892137072)) (node (node (lf 1302559) (lf 8781713113267584204826) (lf 1302559) (lf 1302559)) (lf 1745107) (lf 3227913) (lf 1112511168515915868)) (node (node (lf 12416524425) (lf 8781713150650979549278) (lf 12416524425) (lf 12416524425)) (lf 105785658228184424664121374) (lf 3342701) (lf 8117414143935113560072))) (node (node (node (lf 756688309476966532) (lf 9445795892225754628108) (lf 756688309476966532) (lf 756688309476966532)) (lf 12953526453) (lf 1135039063399416036) (lf 9150620974244193681436)) (node (node (lf 85232590957988797898440714) (lf 8707583860102396117012) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 15302557828) (lf 17114816731) (lf 1112467182681440268)) (node (node (lf 122608365592719) (lf 8781541979780278698016) (lf 122608365592719) (lf 122608365592719)) (lf 15101255893) (lf 3227925) (lf 8190984947447971807240)) (node (lf 1941677) (lf 15101304993) (lf 1144037459110920259) (lf 9445732839631948070920)))) (node (node (node (node (lf 1204357) (lf 8117234002149041668108) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 7449927751) (lf 136352327729216)) (node (node (lf 81605370723245044522893318) (lf 8707583856803861233678) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1548349) (lf 70926084202605) (lf 9298023798844391161900)) (node (node (lf 33537319477269) (lf 8707854076080038838292) (lf 33537319477269) (lf 33537319477269)) (lf 7449731143) (lf 9445872510601273245884) (lf 1112519959374577678)) (node (node (lf 1859747) (lf 8707863092075386617892) (lf 1859747) (lf 1859747)) (lf 14967070931) (lf 3162439) (lf 8117233999950018412552))) (node (node (node (lf 10000375941) (lf 8191075021639542636556) (lf 10000375941) (lf 10000375941)) (lf 1482931) (lf 8120999977) (lf 139654889193596)) (node (node (lf 83418980840616371656237060) (lf 8117459183229922230286) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 9298023808194401632412) (lf 2056439) (lf 1117019159478976584)) (node (node (lf 121506572230797) (lf 8781388854094412939290) (lf 121506572230797) (lf 121506572230797)) (lf 1835214) (lf 116061638510497148122693696) (lf 1112519960582537248)) (node (node (lf 15503532199) (lf 8191345269503022563398) (lf 15503532199) (lf 15503532199)) (lf 139103053717661) (lf 3342685) (lf 8191075019440519381000))) (node (node (node (lf 13355835527) (lf 8191246158425383026700) (lf 13355835527) (lf 13355835527)) (lf 1515687) (lf 1958123) (lf 810733699665920028)) (node (node (lf 10268893321) (lf 6051225691885624573972) (lf 10268893321) (lf 10268893321)) (lf 141300197744801) (lf 16443416757) (lf 1112467182413004808)) (node (node (lf 52229017165839) (lf 8191093047033168429088) (lf 52229017165839) (lf 52229017165839)) (lf 16443482325) (lf 3195149) (lf 1071978764487606323)) (node (lf 128654538801314) (lf 140202833862815) (lf 3285391) (lf 9445579717244617195528))) (node (node (node (lf 122891) (lf 6936642382528994508814) (lf 122891) (lf 122891)) (lf 12953526441) (lf 1957999) (lf 8855473070163815612446)) (node (node (lf 981871590655615122) (lf 7305649324896429572116) (lf 981871590655615122) (lf 981871590655615122)) (lf 98531217785703672605851654) (lf 70926889492573) (lf 999897532962947084)) (node (node (lf 8191210140627843072142) (lf 8781641058972081029152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16711950549) (lf 3195163) (lf 5460875831733246869512)) (node (lf 12684992653) (lf 1843361) (lf 136349643374616) (lf 5460875833932270125068)))) (node (node (node (node (lf 1335443) (lf 5903651734897633214476) (lf 1335443) (lf 1335443)) (lf 16174653609) (lf 1108012517094375590) (lf 15435874376)) (node (node (lf 927837191354310790) (lf 7305649321597894688782) (lf 927837191354310790) (lf 927837191354310790)) (lf 35738221977629) (lf 16175194349) (lf 8486367063997741006900)) (node (node (lf 51131384602653) (lf 8781650059574266019860) (lf 51131384602653) (lf 51131384602653)) (lf 7449731087) (lf 9445881521099733975230) (lf 1071955127537877012)) (node (node (lf 88255274414891845003001860) (lf 8707755018878469062716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 16846119067) (lf 3342663) (lf 9445399573259522048008))) (node (node (node (lf 1220741) (lf 7305649320498383061004) (lf 1220741) (lf 1220741)) (lf 33538661720085) (lf 7583899689) (lf 6641539521041959993372)) (node (node (lf 7822230220957683957892) (lf 9445624756539425865742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953575583) (lf 2056371) (lf 9371981940512506298464)) (node (node (lf 121508719763613) (lf 9445579727140221845530) (lf 121508719763613) (lf 121508719763613)) (lf 14430150867) (lf 9482770506747171569856) (lf 1112510066856788028)) (node (node (lf 15503581351) (lf 8781650087062056714310) (lf 15503581351) (lf 15503581351)) (lf 1135028616763703452) (lf 3293535) (lf 6936714436824497684488))) (node (node (node (lf 1122313) (lf 8191345237617185357836) (lf 1122313) (lf 1122313)) (lf 1466519) (lf 13429788193594314408036) (lf 1008892084880998428)) (node (node (lf 10268876937) (lf 8191048004439824875540) (lf 10268876937) (lf 10268876937)) (lf 17248559289) (lf 2023639) (lf 1112477078017802248)) (node (node (lf 88521357615247) (lf 8117414157129253093408) (lf 88521357615247) (lf 88521357615247)) (lf 16443482325) (lf 3326221) (lf 5239505895649074839560)) (node (lf 1417261) (lf 53332690051105) (lf 3449251) (lf 8781541966586139164680))) (node (node (node (lf 1206988890263601156) (lf 8707529813608332689422) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 16711622825) (lf 110620845065368920025317422) (lf 1080956277062434856)) (node (node (lf 1286173) (lf 8781388850795878055956) (lf 1286173) (lf 1286173)) (lf 1035945575865442438) (lf 139105067180253) (lf 1071955127001006092)) (node (node (lf 10625756950164884652056) (lf 8781713116566119088160) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136354475983060) (lf 3178785) (lf 6936615357632695353352)) (node (lf 15906218149) (lf 15772475619) (lf 98966515908636) (lf 6936615359831718608908))))))
set_option maxRecDepth 524288 in
private def p17302 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b7e2cc855700f92b76066834b01612b6e2cb854a95b301440354ad781420434075429589e60a5256ac56101212b4e2bc8567012127de19689f695a30d741744acf89a6104a566c36905f1299e0c68a669597038c0384ac983da282a563c129141d2b16106826a9587083c04e418f831e00821a9c35309892b060918029010528c60948a30957f102420884c4957b131c1fd84129577176423f4ab993c20e2c07580110a892ade1c580a101dd2ad620b82f6956711fc557c5d90b392a06011807c8a730e3429c40db808a024206ac0d501b609aa522c045012528f618681d6946b0cac02b8a349463029405d4a2f82b217140048090945b007c05c4a178656015c04c45e7808a15542b080928bc712dc54045e180f228f22e6c0750b9914e60148a2c84a314e412845dd83d22aba2e8c325145d171603c8a308b83042450b459586521712077c07901dd03b603c80ec85ef0b9417b40eb80f203aa04ac0770129025e03b8096812301dc04842f585ca0bd203ec07500f9020e03a80828b2716542c9457b8b2a15ea2b5c5950ad5168e2f185a28b7317042f345918b821642009c5dd0025166e2ee859a8a8b17842a245a98bc217422d3c5e10b710c262d383088b4b169418445a38b460c222d0c5a9061115162d083088027151400949e9863201dc4f44a2789ba289a50ec4dd1439281e26e8a0694131374504451b89b6146a291c4db0a45147626d851c8a43136c29040a9847a02a2125c2370495107e26e841e8837137420d49d389ba274a20ec4dd0839108626e842086db137c1b644b989722912558c327149928560fa8a14955f083c0af809d061a15c2556c057065617922ebc481079e17562ea85bd8bae16f2516c075021202845168082955707a42b84aa980820d7c20882ee87df0fbc52a458587261612553c1e9034d2a9618583ba8427084c13545d98b821762551c1e9041e06440ea8571061a116c14a809c954314642404a9f866228d254ec03515370d541744a9989d6076a54bc04d009e09aa54ac4490901154e017808680e716542a9407180e200540394a93899a143a548c35500820ba2547c4570422075a546c3f10675290e27e83aa835f011c52141a9835e00640d4434186820e82545c16704d516161c884c48aef178c2bb45498a921612530c45914c12a2654488311046041c4254a899512040c08e89389513257c0888926950f15342abc5e30aad2a1602082ea93ab08e44ea4a8389de147a14ac239058a0a52082ca830236041408f882695072a0c0938113103d2a0e41a810f12552a0625d8455083e124253fc3e3075529f611c829494f7116c2624a7981c6062253bc19103b529d622b81d894e729bc2624a71816a15be2ee856e94df11641884a6d88b6116426245758aea17842bf4a6b8096026a534c45508a61312533c28503b9299601a82ea94c70fcc19b4a61832e0772258c4b10976145252fc19103a929760c881a694b704ac0434a5987ba0eaa517c3f909410c161828303145d07ce00b80fa807307cc01c4a57809627622afc5950abd29561aa83ba94a7007404d45838bae160a2d7c5e30b5d294622b848c949f115c1884a4d80960262525c0a501ed292622b81dc948f008c03f43d989be136c1ec4a4584ba130c20e4a438046019a520c28b01f128fe20281a0947b040c0b280a1145915e62eb8578947728dc03f408189fa079c093846313ba0202170c5c90b690b5e16b82e104d528e611e823b004128de4ee8462946b086404d4a33807e0d84174416580ea00a408a807c82c7058c0b2826a8b9b00a404189dd08c117262e085cc85db0104176457389b60b1c2b9451f89b6147a250c4a1067516ae2d583088a9f17742a744e38bc61722264c4c904ff136413f84e294630e340ac80ea945f02840754a2d81d628ae4f085549453166c2ee856484a313941288a22944f06dc20f458f89b2138a2bec34d0989127e165848a82eb13340ba4251893e14320adc15b04a2163c2be4a25824a209a511c4db09ca146a2c6c4dd0b192886266851084c71344131424f846e093a131c23704de092a0bac46b0a1d05c60b8826302e9287e086881e91b3236408889028b1b0fec20f457389e2147a069c0d304a216342b94a1d837e12142104a1b823a235250cc4bf04d5285e088810311d5092611b8248849b08dc1264a1588a215c60c881d68a2f175c2b840f7872a03da123c237048d144e28b84af0a25284e25d8412942313740dd84010839283e05280f6827b04f4506c03b010d0b5616f82d504d517161b482fa8a8f151c2e24039807202222efc03b05d5162e128858b0b1f177c2c74a0b80760222504c1b70841281e0df83fb083927ce18089f28a9315242cf4a058422122a501c3ab1403156c2d9c5d70b6527fe01381c500cd27f622883108b1312a419d42898b8216220b0c28902c203d24fdc49d089611c24fcc327067127de1cd831093eb13f4232407f80ea01fa4f9c04700cd07ee0fd8088812701dc04949f1864e17924f7c1ed01111796107809a8b2f17842cb458d8bca16324f6c1cb00d927ae068817e93d3012404949e7893a2796192833893c715542b0c5e10ac127862f0857493bf15dc2f1856293bb17342e0855c93b715642c3c5dd0b0d2766193809a93af0c3419b49d5858e13c414a49d3836e107217fc05905fd) (q (ReplayFast.packedGroup 6 0x33453ec157164d178e2f18a7c87d30c8c1f44ab180962ac40da8a56891f0dd44d04489891e0c342444a89814a03d20c7c05b031d19ee108867a820b0414544435986b20ee25f2c3f706752b56165852093b72b5454044d593b60682138c27109aa06941264be3857e0b8a21bc4a3086d2f86282847297bf142c23941b5859206d25eec52105820b3453c4483890617541e54bc997920f325edc56b0b852f660198241039a069a5abc39516ad29061ca813914812f5e1f58b7a96e304c45b84b8f863a2e3a4f5c11913d50fa61f48336848f09cc123449188ae1242566c32915992f560248ab4947b07b451e40df81be01c21d3c3a700c915a618f81570a3215a405d4bd3803a284417e4bd1804e2c7217bc31705ed2ace18b8ab305ed2f3e190805105f92f361fd841a97970fdc19b4bc98b8615ac0484bc786420cda56dcadb00d12f160ea8bc3803e03ea5e0c02f011115a62b485670bb216f41e783d1060e2efe1b2847d082a0be25dec0fd003e07525a0c04706022d044f94bbb801203aa5dcc271048d2ede12281a68baf026404d814f040e175a5dac4fd089228da033c15700cd2ece14581d894f30fdc53c4bb183ea29da51ec20f0112005400c8a3d01352e461f38b9086eb00bc1908375066d2ebe1c5810701d52eb601781f701112eae08d808296a30e242d3856107be02ec0ab804316a12ea61f58334974f064414581da974b0c841f5833685ef011c17b4b9f87ca0cda591c313173e244c18a8b23123d2e861fa833c973f2e7c48f831d1102015c1898ba105f62e8e1b7833697432e7c48f831d1102015c18982fd0136281c1734ae587562b942db4b9f86262c8e1f38336945728ac03e405980b22c8a5cec6b70aa92e6e190832306d92e6628c847c972f048408a8962972b043c35b4b9380ae0cac17d4b9186460cda2e2c0a10b892e3e0ac80da971b07840414a2f87ae1a0616685208cfb2afc176442d885a1a04214867c80cf01141d380668d6f27842b0831d145d10fe26e84db092110f616482c5149110ee0248319012d10b621e842d0d6d10ae215843b087e1a225c5c4dd09b6121a5c4c04500cd2e1e187808d0032076a5c2c05905f9128619284a095ab011456a85549707015c2ca4b81824615b450083a896ff012417b4b7d861e03cc0ee41b580d601b40da80d683f700bc0fd4b7b864e0cda5bcc519079d2dde13e81d0946f28dc0414ad787162b5a5bac45103b52dce12180b89673007c0ed456d8052048c03e42f5808e0bd2058c0d102020284058856d0ac2278459c4b71814a2d5e14580fa89d306fc20e41b9804228e40dc826a89cf139c27483108d67005400e81ac8d6300ac2028b568cf7115c555443787e60cea213c0570656026a1bac05105f60dd40354423884e1a0433e84230cf5109e213843708621ac2213c6b7084e1aca5b7c44b08e529661c48a58967b01dc0ac838d167a02425b6c38f065b0cb418844ff8b0a13fc1dc4b6b8056079403f4aa3800201f22d2c2e50b49111622285470b3917762ee8aa296d30b342914b5d87da2d725b3c4f507712d3622384f508e5283e5a68a0e96330c3c1dd4363804a2c621a6c34d06ae2c321a9c36306a52d960118475823a01f21d3cad50a950c2618485b3074d113623a847109ce11325b1c20701392d860a880908b4b2ad422485a496bf011c543c023150d2d7628183b896b7103c0ff82ef161211c25acc02316af11844ee807e96ab0e2c2d14095863a055c04a4b3d8ad616aa583c457160d2aee55d85a0960b2c141e6439987322cf21cbc399072e2d1a5a9c049063202422d2c59b0b492d461e6836505f52d3e01789ee8ccf1464333451d89ee0f8c1d744cf877a0eec26784e70989074e0e980fa89e3028459642c789e20b1c28e4b4d858a03ea5a5c45b15d12d260ab83df164d0e761cf839d168f101c20584c49687011c012830116852d162d9830896872c645a0c54b0b2e2ad259fcae7017615ac2db4b3d88b60c4259dc5d90ad12ce60228304966f054406d40e58096179206bc0e501ae09aa59ac55702c92cce266841284270c6c2a2416f8132084c04d40f181e207720b6c16d02de09aa109c2c904252b9e1ef8ae6966304cc05280fa965f09540b94b2d82a60e340754a87822a2a1c58c4b2b80a601541354a8b82d22a2a594c38b02a22b4c0754b2781762c960bf85830acd2c8e02d826a81770c7405d430582a20c1404840bb82ae0242018c0a500620d6406f80ba9643012418c815102062c7e04889e300f927de22589f6963b07144f94b1b808a019258cc0d100c92c5e17b8a2901212c5622b89f696270f741d34b118416075a587c31d02b20252124c27104912c36227844d889a1312585c4d5049d103605081090b89092e0d381ab081a092a584c44f089a2ba2583c21903b92c162d185ba96070e7c14980fa960307bc2384ae3863e2b8c0494aff881e2a1257ec45103de075a57dc1df00fd11a6234831095f30e742624ac782be2b1a543ca8700f92bde17582e906220e642038ae8840b08145054af58aaa020a579c9e3010513962a1854109ca148a578c2c709e2148a55ac31715692bbe1fd841c95db0c342384aeb8132014c13545878b0e156404145798af20c22574c34f06b61312573c38907512b962af807c95c7081c50a42c3858629f2570c03515a1) (ReplayFast.packedGroup 6 0x8dc1374b7384222922528c21114a12dc627c82cf05592cf61988b3c96df08e411d81dc967b128c5f249d389f2274a0d4c1fd03512cc62238b2d841e2aaa594c5dd05b6083c1124b05863a1512580c4f713a52a3e0f58a8e95f7007400c806a95f301d41c685790819082e0e3820b04492bae224849708bd10de224849508bd0e9e02283a6877f0c9421b42af8322075415783be95c70c2c19c4ad983d60892569c1e903b52aee24b8449157313e455bc121146d274e24b89d28e570484041454189b2136c2a043f989560fe207ec75101f90fe61fc833c8afb049c395435786ae15f2550c3f1094129fe08e8a7b89ee29fa1dec39502720ef21acc3eb06b129c60ee8a6114f5262e1ef898a94d7043c08189629457040c5158a6a8327064c0104a6b82062cb2531c45b03ad09be137826a949b040c08488ee830b0b8423340b98132006c05c826f0309178e4ea85e2949713641c140a381460082109c449042528fe22483170a89286e22483170b4527b6160852093a7112423144918662136c26e82190921050655d83c90d9902160a08084826304c407d45cf832207c43a3459381e607720fbc5930b9d07ce00780b4826b064414581f103a902360fb828b026a2e1c0f9808c936b0e241ef8b04856f0a2c15b4181823606024d9c39516610afe16781808453085404e82bf045117062e089b3022a048c49549b38b82286c46e49af871604441d549a9861e11ca0b7c05502dd26864d081270246239a4d0c95f024223aa4b3c451160124fe1018bde9217047457348b588de0c3c1dc48538436026a0d4c1c903511f5e2d383ca8ebb0fdc5bd4757894a0fd419a40bf814a04c401e8245017d1d461cf8af88587076c16181d6835309040d4416382c62baa3a4c4df019609aa3a2c227045209dc0e8473d86362a82399c4170932146436640e5864e0392395c1e717691c7618e8b3c860b040418246fd820e2ca2374c0791571019e18e80668d630794358408180ea0202216c023175502c601280b0885710ac216463586322dfa30dc1f1174d161e0868ab68aa711445d8451780760ba2269c30d08e511c62548470893f18d430d852f0c6d123e028837488f30c8c2c44243808a2b8a0dcc49d16dd057623c83ce826f029409b82db02522dc414581eb061e2a240ed82b503b2057400e8019048606e2124c3dd16f108d628f848c81c303845b9423384222eca118c49f090d08be1908a62833f0fec4e940ef81de1ba412484d30df903be12486fd046a08cc117802301de1d44568871d0ada048c2ae8559051215bc05a834b05ce0ba420180410e7a07140cf40ef81de28cc38e40ef808a092437e82350462123c3998553070e0e541c7872b0eae0424077831d02b22b4a247c023022a123c28b855b02c9154e12486fd00460fbc07f813f0e8a0d5454882e70e7a100c0f085870aa51d1e01e8bb68aa708cc117802b0341134e54e80350ea20ba411a822f06960d7438e856d0052048c538855884930924505448f846a08bc06880ae889b04cc5254249849207a439e4249849207b437e802b03be08cc117844d0aba0a2451f444d83da1bf40158afa849307bc3ae416187262d1a09bc12d02c103660f58287041a0752017cb91089a1f5c0178ae1121500be0178853026e26a44d7844d0fae00d4174834b01b2259c0d2c3df07122e0206cc44d0fae038c0d2890b089a1f5c09b89a901b226bc1c48a65006a0ba4269834b15b201ac038804d04fe09241d483db07060d3c1b64249805e214c09b89a90b6e157c2b641a5889a2b843eb40d9889a1f5c532803505d2134c017885301fe0474091811112ce242c49f80d9014a01c405c81a5049111860f2808286eb00cc4f64137889a2a743eb404b86420bea017c04b089a1f5c017855305d22fac570835b069e051c07183f700e201ac19b827f009a2e6c1c1404b809622d422687d70e8e04ac1ba89a11782077c09b89a90e9226cc4b38077172226bc2478325136a112424a83d70b8e11842018a648e9311340fd87d68e8f11345f6404b889a1f5c1938a4d005e012c3a38749036a29aa1d8c3b106212d2e02280ba93170e241d544f1820213c2226cac908991226190833888ab0c445378b4a889b214c4f2844d131601041748a85081211542448b2786420cdc245c36f05f112261908337083a016c1b782fa88ab26d44d083010836105c30f444d889a2c9c4d943d785ca0e2418a8544859b122c24482cd08aa0f5c28f4bf98602169258ec40305cd04be1ca812f07dd1136226820510a511365fd89a900462fd44d087490e8e2ff44d78bf90b3e01cc58e898b081e2aa417684a903fe0d442264bf997ea268418a8bf905ea0d941f5835506fe0b9c1c084c70502163a5fecbfb13520e3c19189fc97f72fec4858ad1807e2b425fdc56d17ea26842ac854f15fe262c0118b1c97f32fd418089a097ef11440eb4bf586422fc25f9c31d16a12fc6254833897df0c844fe4295806a0ba2079c0f305292fb62a987d697d700ec54d4bc982ae0c741ef838917912fa61fb833c84270e241094be786022ad2593c40503ca00ac03f855d0b9227944da8ab18892125423049e589462792247c7470e9200bc2a98ab1116a03fc19b83db164e01ac0668a7d0092123a593c33707b60ce43a38749005e154c55888b501fe2f04021821f00e2))) (q (q (ReplayFast.packedGroup 6 0x1f4c01d899f13ca26c4180841715d6187c4c48bcd150900ee022832113ca2f1c19c89b107b60fdc1fa849312c615a4017403191620c7401d884f0062034c4cf832100a22f1c5d282fb07ee26941b2854512c5034e01d884f0062279457082ba806303fc0188acb07ee038c0698be8857726c445882bb07d60fdc1fa8963029a00bc0ab85f90a3228bc30542bb85e226c41e1833d095600bc28c841714ca2a745e689a507ba19a435f8bdd029900ee4588467133e0aec5c8817515a2241c5f589a5007601242ea893d14b6258c068860c88cf177c28b846706b60fec01c841288cf2c9c28b4027804e119a2a2cb5117921554551435d8696000206ecb65109d00fe01f80dd06ba28c215dcb4f0fa509b64f18b6483630c7403b85610a8a003405d415b85ca28fa067c2bb04da06c4067815a88cb130420943ad94ca00d420182e908ca0d2c1d6446f861a11ba2e6ca8507830ba42048ae8835f0d3c174417582ea268c0d78961078226ac102884d023a12a4568814d13ce0cf44d683f5005e126430343c18782261c0208a8513ca0ba42018409135a112424a8175134606bc4b08039109a04743a1874115a22ba448280290b9a077c0c8845b03b6075c2798293041e0c4449d88af06422c844ce43c197420f040ba89a3005e06bc4b0811d03ca00ac041855d0ab617242d98b0114f626b41c383fd864a293a0d7c1af07832b24426439383ca125c2248a3a835f06bc5688904835f2f2c1928321133a26b401481751346048c1fb833d07f2124c254802f1356144c20b84f70892286451b898703be01040d5862c82eb05d454e87d082eb05d44b0839314662414012817512c20ff449d813d109a042411781af133903ce1938a9f08ae086400e8311013a03cc5244393877e26b20baca3307fa05ec1f58beb02860d541738a55154a0f041c98ba9095605d2242c485140d0ff61fe899d153a2a443e8898708d60c9457589ac88d70fac1ca835507720b9c2668a9117520c442358be687fb0e54190831107d62e9c1aa8a9105ce0ee41fe846b166508ce0f5823283e307c453b4a038246280c5604b49824e2e32557cbd5155e11fe24a841708920c5c23f4b35803a0064036433f867e2b5e5cd83368d03038c03883f704360cf2306c119169117560ac8ad713be2d4a1e8cb350ac506f61f085190c1a1a0431340d587a2175423e40b98132027400a81bd01aa02e40b14c17872a04cc1dd40019216047459f85b7000230562af847482630e7c0984af7802a2bda609c05105fa067c0364c118b2a2b34601c01500b62bbc1754bff88a22f9e22c8412973f0c8c5cf4bc589462dfa5bac4a30911208e5328acf0529100624e833a837706ec200841e818b103c53240c38186031404c410d9096204c08688228c33149c30c4a3b89ee28ea1a3c32715190b2604d82c901310326088807c81530d1c06480a885db0d2c1764b73847608e40f481d496db015c19582fc847b15dc07540f5847208f40af812901e92c1e2258b6c945b07fc5164515847608e458343ad860e0eb216ec2dd0a29068601681a096cf08040a34b5d847608e45b94a2d847608dc20781ac941308ec11c81ef16e9274e4ee8464851f028437e4131814a0a3c09848b583ce274a177c5c905dd10761ff841c8e8f07ac5e2428384820b64141453789f60b3c29b41ab94122f3450881aa894f078c27e884087db2ffc2ce41af97ce01f201ec023048a00f402381af00ca070c0668a2d0e8d021601b808485bf0b7c2a143918696145a177caa900820bbc201840908be16145b3416186aa0fb4253850316ba22d41c8816097cf15542cb8bb3808e2f9a529c20f03d60a2c0ea461582a613c41c68c0283ef045c11f81e309f207da2fac28b176607541868a52848f185412385f4981f0e2c0838a7a97f3011c18b8bf896e3009c6074aeb804e07145a04ac382d62b0a56dc4f715d511160f58bb285ef105c24a8301038a101422282f688cf0c0402381c515b62ad20fbcb7103ee119a607c1e500fe15642a78bd08af315e456b4bc5872a04e45e24c0d8b5a262a605c4d1049d2ca60f48b289813157c2e14b8d80562e32603c57b0b8528662028a18834308fc0d044d5824208fc26a8082810b08040424c05841e2bf2601c5770b760f3a5fdc24700e124e608489389293040c4a44ad9841e2b625f6cbed02462fea46cc8d9021e049c46e4c01822a047408d890297ff176423e4b9780322bf2535c1150b9928660f28449092a17321dec50707791ae60f581d68ca712dc50c42a18542194a33fc42b0d721ad4218867e806303fc5cb8bff006229ac49e811b125d0d8e0228362972f2e5c477811b120d071e0e481c704d52ffe5ff811b024e25d25ffc963023a269206fc1cb01bd012e028804a97fb0fdc2c44bc585162f125fdc12113492fb64838127122d2f961f5833c95332a6416140c184da01145228091036203025e1c1ef08e52f0616d818a976f13ec52c40d38446062a060c0c10576034a4b3c4a912cd2ed627d83ae97630c741d34baf82a22eba5d5c451127d2de618f838d02b22de2169c2d3152d2e862558ba0940b115c5024b5782722d5a546c4ab15192e9e1908ba88b9f047408a87968147064406c85cf038e064401e85cf039209ac02c80a2970f0a2c5d981d5061e2f0a070c0e115152dfe1f3833c84df) (ReplayFast.packedGroup 6 0x38c19f427f81960fdc071807104fe0cfe19f8384858b0e042648382857b0af41628a7887db137c525435188ae292435c85e2855f0424568878c82171b04361852f0d4d04261578115021200f409180ab00f603fc1a8810b0f4a038c1fb8bc08383108450e81c113b10ed628c831b0767105c1f68bb2855f0abc1a8c115021200f407f8350872f2d1c173435187e60fbc1a1c30b066d0cb626f84dd05f10abe091810900f602ac0858115007a00a407f82db07ee2f2c0c58187178e2dec18980cd029e25044438301074d090e2c2835114d20c42120c397065908f61908c1284730e2427b8b1284030f845bc41f18b5e168c5a683aa83570e2426541a987ce11e20c2c4f7030a1a3a0d1c34b163901562248054831f04cc1ca844d0ad205da0b6ca9908e505265c78159071a028411e8562828f075c0ec8197051a2ba20a0c45b051a07c2062c2c902e501665058b67141900f656880c5125e01643d089e5126200d4174803d124a050440f88d514320d542e0414180b22d3c3d0410583ca291a02cc059125200f449280c5125e0bdc4f2893080b30c8402c881f006e0cdc28b8a0b141a08041da814680e729941fd882280b303144978489094624c4224803d0472249202ac4950d6100f601e867b126100f6062892f089211dc01c881f0e4e1c9424a803d1252123c19087a100822a141748bd308062d6402a82fd170a01640f3892680b307f406c8059038e090452e40558082281c57784370686063a01ec0c5125e125422484770e4e1c941788317082e04140f4803d110a03943d08bb306022acc2cc859d040e010427185d90a8e276404e8227035611f402a84ab028224cc49381a30a32100c49681a902d900f608281e9082e0bc4062892f092a11dc01c881f00ea1c9c3928049008206ac0a089270292064406c8243156a2abc233859f040e0e1c039843707661e8401185df168200f407f81c306a20abc52e43b386ea2f6454b42438e4e1c9418087a10396035a0a4c0c5008207a420b892f092a1c9c392869b095624cc5488a8505d224ac2048ae909ee139c34e41418072207c062892f052e079c34d84ab126613e434e851309ce143a082c1e9018a00e440f832700820c8c0b8892d061a105c18b82e505e224bc24a847703560414255833305d224cc1aa8ad1125617040a283dd0cd10416496844908ee01d433b84cf15562bc41038140818b090c3d08105018a2492082c2430f4207ec5f8832112520c8c4f389310952105c5328035067a102c5e682e903de207c49684d308560ecc4998505124e04140a481e10ca1090e5f883211252279c498824315d62492121cbf1064224a4193888513ce24c41218a29176508a6602820f003a2762051c4fd15c900f607f81df00f617043938105007a028c49442278136014c1138229038d132e03b8b0485830b0454144c385c62f8c15e80f8849b132c13a824c896b13b45118472885711dc29284990a32288c35d86cd085e10cc367827f0d19104e27a8ae484bf2fcc2aa425388920c7c2d5405d80ba00d40ea84c3096a299419e82e906f201c40e58a090825017629e8253008228e412f81d504ba122402e425383aa0cf40ea825d04a6074426184b507ea163c2158489083d14f60ea89f88723146430a40b1872202c211dc20f16e508e624986b0846f179c52341d5894612ac12984b50b1e12a425c84c3047608dc0ea84230a7a104a0eac23b0472086c10f81d48a7b0104553413b8a320f8433a406d82762832027c04f00d9136e5ff81d8886317042188827102e040441a44318862287c40744318232041c4064267863a2be20b7c26702dd044e218811286770e541dc410d89560cea085c10b021a23640918938821b042c086443589b2136c29e442b886a19fc215842f08821a1a218c431085e110432444318c8e10c433044358cfe10ac36584330d15044e331864b086619ba085c4350216203408988168217042c512443582422362211c4230d06109421c84350d111a0e341842f08661a12341c68308821b22350c32117951a5e60a85b68d2b046459f468f89ee296233ec045179118d60ab8bb08c5b278c05d450f9552143a2c5c3950181149e1088a7489db13b428d44f3894a0cf220ec3290b2a2bdc02d841d1599110e1ee8b80886f01040c88aab03d2298c22c81ad957e19f426284d7035908262c582088347125421b85270885067622881d8800b068c002819c858713cc161460787ea2f1a01bc03713dd17e62578a128983130425d83a081830c841884065818201922efc02315be18d2196c44b0659151618e811d0a890aae20689df171d0aa600a82e8854f0c045af40d780e201b402780d6854b03240888b9c854715cc524429f853e0a8c15582a70d410a8e14f869705521a3a14fc2a3054a0a7c34a45d7852629c2037c25704ca2b440734051806a014403745d5823a045448145a5808228b2200c3250801082e0f4820a8ad3029450744cf83222b4a119c4570465128618d85d688cf0c5c2d240dd861e133a018c031064e0ce4250896300622f5c4d280e50fa6124c25184ab136200bc233899f17662bac2cc89890aae00e406e44a18eba00c2241c68114ad119e5c18b9316da109c0ba8365082a081c18d83890a320f7424142bb89da0c42069c3f5094100c6018803b972205d2018c8b10062)) (q (ReplayFast.packedGroup 6 0x2d2059c47701651886273850c8c3f239c0d0c445061e068230cc45112ce07bc1f2461780aa1ee22f3c7dd0fc2179c3ed460d85c22b6a304c7910f8a1f1c3e087cb02460e24347815b0b59179e2f38ada8be71dbc42b82f710cd179e170823883e715844f0809703e603b21d3c45103de2fdc5888ac4815f2bac02a896c801f03340a78023074d000e0f083510aba1564144856f0006068c00780ae8a7b07bc29e45e392ba0c845e98afc815f00ac05744d189a21f1a245c1e701050bf619082fd09160aa21dec3f1077917860ab8151105117762548baa8387070c220843300e20dec31545d794ca2f3430f410b8a32042a2eaca6d01810b4e0a88b1e845b0b4c11645af8d1e00ba123c23f048d036606c88ac8a4f16bc53d428783d60a1c29342d385b20b4a1f2ca1116222bba148cabd0709018603085f282532cec04940b982be0f94563812905220c2c05c42c5887a0b122e0cb3b152914b633d8772855f05cc0658b92822f045c157416382c61772122c1e7048903ae050815901d6301c5bc44ff80aa1eba268c1e70f7d040e0818a8085e729045ab820d018d05de203840b06aa0bcc27f8b46818f031c0bb436186c2305a1cbc44f16120e5a239c3a30b9e048c3c742b784c214b215ac12d05b607ac14582b7056a1344286845b08e506f60a881bc8b2b13d42c6c4511785140620585008aeb081c1ea4543839a053430441d7832e075a15bc12d056d14be27b852e8a6f111c0a34501961a0722194c20f03d617d2120c329065a0902195c32b00ae0dac1b480c483630e240d8419d83de06720cdc029033502be11f8121015d11ce59c8b02871f0e3c58742fb8a0211ca010c2fb17a6008229ac57513d514ce2d6890a8a6312542be42f586020bd2296c77b02a61de2048c2610121148618e828580460a12285c405114112ce202877c88cb12c42a141b789661192027c58d036e013a279c04904e5066e090819a89db056c2aa8ac085db100c17644db861a186a0d7c1af168e2992085c5250215127e1bb82e6891b0c7c59b434d8a16080c49f89a9069910de276851b09de0c4212ac0fd003e0992085c6c513da288c12a810a885713ac510435f89f60d7a1d9caf115aa067203fc07f1402151a1c7cbdb16f107d622881f508e50956290851b04aa12bc2c74231861e08c218bc3e30a6d03761c780dc85870c5c1d94265897a099212ec30f0585027e28a809e82df09740b7442987ea13ca0d6c0410359051e5b78146883b0f0c215424184821072132c4b70bad027e248809e84a701dc129407380e62f3a0b7c26502dd102652f84da87ab2dcc21b435f824e2b92054c6210c4610a430f402181520082085c10b06be1b1c29a86aa86bf14cc298852d0d5102de24f80b70c32185a1a9c0d1008a1832160c15702360aba12fc25f08e904960928bb68483165400a8240857f070c0314285808a0e0a062c0c50131090e1af824283e7081c14240b5847e048405a41af806a06ba0cdc23f06a2121c0f98558816b066c05a42af87c20afa130c15707a90916014872a84630c2c160848c841700a408a8af3017507261ce8310832709842c68230817f029402e804103fa091405f819308121aca088c111055d058e16d8191041e0364594820b0d72072418681628263047408a8918817f04c41a980be8b570f1c30e45a5953a200a2cec7c901ca229a01fc8ff007e24da2c2c01905d115ce45080e50f85000e11f8121000515a60f281e10061151e0938bb6848f07b4123453d88a22f7c0b64285850a067229dc67b0f1114be27e802e8a570e54527434d869a0ee20d0c1eb05162ef2007c00f034114a614581748a1f034431a40f1823e03c2282c07916a90a36289867083b30a340ec43a189ce0e8226fc111007913760c6848689af2ee45fd44d583e2158a161c2c303b503ce54f801d151e03ca0b6c45102d9132e0938a4287cb04a454441b7836e16320f9c56f03e50dce0ac831d02222c7a028c04b179e299414a819f06e601420dec38b0bc102de294852b0c6502ce1e181570379000e05b800301650f6602483190dfa000c59042c7858e2c542b9439b95060aec28f417986460e6c0bc40dd86460f941888a6f07b2037217cc32105f6300c17c4467808e0c041c48466870704741c142f389be0bca264c83509fa20c2243c02d090d120e0f3848288f3169423c427f823a09fa253c32702190fee01483fa891f0c8417e448783c21352241c029157111e60208b5a889b079c25343fb83ce2aea1f7c2e514350f560ac803c87330f540b9438382ae2c7a1bfc4d7049d066e007819a85431934150864e86a304845c6434986aa0b9a162c21106a107360e682c50236047c08b8816837f06fc2c68486867f005400b836706920c2c17d42f389b20dfa120c24105d5087610e8070813f0cc410c809e84e718b40b241cd93420b1440781251069069e0e6803300e22cd413981a6858b0b142ea827f10950b164d08830857b196c1798658813f2cac04f41bf890e06fc246427f8232047c409407f8056078403f4179873229ca078c3e31769038e07183f700e203c419e8223031103c6071807107ee03c41fc82c481e30fdc06580f109662b5a078c3f704fe0cfc19e83e90a76032c07183f70316275c57d868101e20fdc4eb80e315f61a042418179057a077219fc3f70196) (ReplayFast.packedGroup 6 0x454024831f163e053c1c18b21001e2d0c122822d00aa068449a422d834208b2122c029015601ec0a681750a62265c3f5823f09ae17fa07bc02916420124078831f00ba045427989450e9e03dc4e38165163e15540a7856113d2081c04082ed1432264207bc4f30e9e03c423b805d022a003c055807b095211444b38bcd082e2d0c3f181af0c0a0bec0a640f181ee2e44122804913ca03c413989c881e300a4024831900ba045423a83830ab61d6c2d982a70fda0a545d0834b13a2147407889cf02ea12a40d78b0905f509165c880f713ca091207bcb9f153a04544f280f7137e1f7c18e825582ae276a07bc9e5022a00a4055831900922c841aa8a9105d2005c1398b1f129a1fb40a780d101ee04e42b440eb81d60512122c9bf0c26184431141d9852a0eb457484fd0a5229820d8ca9113310656266841c82bb125c39e412d863e0f44522412587be0e240ab81b102ba0252090c11500520b4a075c1a10299033e10381a0814315642b7855d051207140f08004810312bc25d829304a9001611f8004801f0fa413383f713ca03ac022817b005201dc04080ef13ae003c4e487590ada15542ac856113c2153c5e58bc7062626fc52282e50602081c00980ce801f0fdc040826713ca03ac014831d01422f1c4dd83010c3a049407f8121001e0b6c4d34125863a276c03e83c7077e1552050c0eb13ca02041fc843f05560c741fb81230ada276c2aa855b0b2e16cc0508bc7138a0bd418085aa81430f7434781250c06253c0968030810302040504109895e0992040c0eb063e15b42aa8561148a081c2ad85b30246276c0a783e907ee017c1fc833d13ae124c0848449010206542d78174832b2aac16d81eb031208940ca8b7682130fdc4eb843f07f203ac18f856d0aaa158452282070ab616cc2cb83e913ca07640848bb30d42270a0eccbb3178e26f2084c12507ba1464018862703b2146a050c31f04ce0fdc07580a1148a081c21f89d7178e04244dc8aab15d6264a084c3f701d6099c10389d7067a2f1c24983f907d2112402a8aab132a26341da8990814315942cd85630aae099c1fb80eb00520fe421f8bc70aa6091403e8109056a2ecc4cd40138142161c533801285db01042e64267887e04fa05ac449092a0ed2054c0a90c6210bc3144005816a068c00240eb887e03aa0a3c1f908a22fdc0a3858484a3100c1f28b0b000a1a4c219869081d7038c07541dd828210aa075c0eb027f0fcc548835505ce0fe45e583430bf22a941dc813f152503ae1fc80eb0fca1fa44f283f717221f9c5e387e308920fec3ec87cf05ca099c15a87a481d7115c09183f9005203ac12189e50fea1a3c1ee849b0b5a07744f087d5081a0ad43d5424393ca1fc2075c45707120fa409183f908ee090c3f983f717d214641ee8bc701d61f743d4841704a21f1c03f82b5006109465428bcd082219a435f812d04a200c427d86bc8487115c1f483f907ee275c22480290246090c29880ab00ee2f1c3048a850082100c174834b0bce0b941768267005e186c3d6445787d2048c02e83f9005202ac03b87eb0dce1fbc4f283f70fda2f1c1fd824302ea18241e0ca85008205041e0443f89522fa21b6c02b0487079420284d1010508ce1c38413135106ee11883fd064a128c52884ef151e08cc00c81ba84630c942518a5108ae084421f8b5d0a5608c44ea8a611492090c2c2423189460c9422b8aa104610b1e1fb82c686130ba41738385070200540db84c70b1e2af412c848f06d90afe06682be85db0f7427b8389063a01dc0d582ed0611127602e849d040627ea293c03d063a098435b89db0aaa15b43c744df8f3206f43d344cb88060e6a24ec44b1716072221cc6e308710e9e06889eb074e1604181852689171dc41a9881a887314043f243bf8b2e0bd21cdca7b060e18ca1b1c31900922c5a143c11d09bd08c65288211050e076428f41ab835608c2142c31d121a0a14474418782320344012804514f616d42d885c90a9e061a1a0c0d1004a01142e3854b030f18cc1b1843900c5003e0078186858f128c19e40cf96a627a458d80cf171108c62e38632845701dc1c581510af106fe2518ba883270c9424e844b037e064c1cd41dd89fa079c2458a370ab60c1c2d984ca83170efc0c541bb86820ba20c5c5d10315061624d818483172dd4251832508ae08440c58a0514a206ec16381dc83172dd4251832507fa084450284c10462289c115400f801e062a319c4f70936117a241c49b0905052652688ef029225ea316cb9515e918ae192831087630ec42c643a187420c42311c31d0fbe0a144dd4613937e00044dd461186960a521ecc3d9020e047441543d99292218a098c1310232218a116c94b07b226f20fec1fd0459175642b823910b914ae192852a8ad3247c4cc800302e903760a781a0814f04e45ab82f3014e0372179c2f30e8d154e5d989b88a0b0c8419687510ba907660f581d889a3277455844bf8ea20302234c96708d2163217dc20305f50dee2b484d08387070c038861106f610bc309442b957e2a121d3cb2501b507ce4f08bbb03e50e4e282856316c10af615e865683eb12a42a98967085607d205ac1e1016902ce29280b2854300ac1c940f594120e9a048c31d012102e607a80b8853f0a7c15041638476058a132c4bf04c906560ca8b1082df095c0b740b58052)))) (q (q (q (ReplayFast.packedGroup 6 0x29fc0bf81830606053c167806b1489024e4f2804504e6004a040c9e50101020e2548ba680d7081c0d08174801f002c19082f91746002c17c836900a20d9c1b28321065a004c08a800f015601ec17482e7002a010424784b915de067c12b806f0106024c03580d1014e102c280858f028a18ec31c84410c79029e06880450016024c1748015091e0104173811506122af41ed8a7d014e264402a89c6814f0114068802908ea2a1c2ac854f00c611042fb408388520fd4148406b80160ba402082e706420cb4055809301061f8c035850109bd020e18f800b064215143f4808301430f841c8409385d201045d383eb09520c22041c7a50f86015421c406b8fd61f8c3e282a10fdd0136255833c8027004c026800b001e02846088956809b004c02e800b001e2fd4026809312b10136009806b0102020c18f800f005202ac24a80a10f5e255402281230a4e15b42be8b1f0aaa25440a7856100990286005805d012707a41908bd3065a0be402082ed06ce0ba425784bb02821154282825c81072e94005408180a2002a035c00f0026256c005800f0e6e1cd417c82ed06d20d9c25784bb00a225f43dd82ab0a0a00f2009c00b001e004c03580510f7501ae0058013001e01445fa86168027004c02a800f00160c8405582f917a601ac01e808106d20522040c32113fa0d141b48451095214f41d0858c80d7004c02e8055063e01ac0058321065a0be41b3850112cd01ae0058321001e11ac4ba80450052048c2b68b1f0aaa02840a78561006201360678a448027002c00782f906d20d9c4be82ab007a0134009897e809b1cdc39a832108520e5c28089830b1603041738977070e0d2c2214013801e002c17c836912fa0aac01e831d020a07942aa80a1046e15844b2820701ba036a005c00f0016004c026806b13ca02044bf808316e2256a041c00f001601344f2801300d61cdc39a831915220bb44bb84bd0ada15542b0857514890206007800b009a279403580130602011439b873515fe256c4ff854d0aae15b41a8897712ca01c61f584a9069901ae4f2896e809b004c0358bb30602167c18f856b148a081c20b836315d6002c007804d00ee01c40408a9100821cbc174834f07a902064aa8959173e11245fc849512ae0f24161407180e22bfc4aa407186aa2e5c174406b8016003c009805d009a1cb44b483eb010212a41a6895d00d6158c2ab835100e101ae007800b002601344b4808100ba0c7c522820700d5020605780719522254a035c3eb0e5a12a44b38afd069a2854201818d12ba121c4a9404d801e002c009856d0aaa0c7c2b08a45040e01742b685550b2e11dc5d9872d009a259c50a8afd0806254c0c68487028e178a026c72d015e254c555845b05d9005e0a6828c8027002c007801713ca1eec009804d09fe1ee2026c0170016003c00987b913ca1eec36f86dd00522a4417687b50a6205043d840138016005c00787b30952003c36f86dd00261ed41f5834d0f6201342b1855706a22bfc3d7404d801e004c3da83eb0dba12a436f834d0f6227a41038a1515fa259c11687ae8027003c02482e5005201dc2b685550ab215844f089e9040e285457e896708a21ebc0c684030026121c01e84450f61010e22481aa802f29944f280170016003c5d08295006a2a745c8834b009e010c254833d07b60de41bb8afb00e201ac0e7804d010225e44bb8499015102060078b8107121cc407a4043852a0d3c5c88a9d00ba2e844f2800f0086048c2b6855b0b6602044c1897d0d1e25fa040c56d0aaa15844f482070052012418c8123163e053c00780ab00f6105c07586048087003c397897912ee25d41fd805512be07744aa4017801e002c00b8b9112d5005e007800b153a25a414a834b07122e041ee8ba112e1002e0408083009200240058b91008600a41aa8a91153a0ba417387c10fb6005c20184870f9a2d5c51587a2810702045c8804301e2024c05383eb06aa2a4454e846b06760c34041827302ea07843e2408395222a741aa82e7080613d40908477022a00a40558083041615740ba87eb0f8a0a24236823f04a1048622e844906f6274c0b240a78086024c047805d001e029a07bc3eb14a9024e078831f024202045c8804304e62a743d3408180860d541748019152203c418f8045024203445c88115001e023c5a1812d040e09cc02e898f1286000c50c80a715fa00c2021cb9101e20c7c02e8115005203dc1698475037a15742aa85590ab617242b0856f0b6604943a5894305ea053c0218093040e02040d082ed02ea263c0f082ad02fa07644de404380860024022824485eb03c418f811500522c7c4ed80430012091612287da824b169c2b0831f02490b4e07b89b702ae03c418f81150052059413989db0ab2010c00487d90ade091614a803515ba01aa116c40309b903de0148b21009203c418f811501ee11d41c18b1f0aaa053c2b089e9040e08b41228175055b2bfc254805d12ce163457e819d0806101c0c6801909d6121c174873b15d109160a381a10e5108b601480f708ea15542b089e9040e03c42ae85c9022a012418f8b1f029e0e0c590822d00822a141748403069e0ab4122817503421ca41ea42ad8eaa0f52122c44903ce27d20bec02908ea15742c8811503c2000c11f80d102fa1fac27e82ac845b00a407b84750aaa15844f4820701e2) (ReplayFast.packedGroup 6 0x28240f7858d087e2dfc43588370df213342288477074618645fa849910ae105c05580af0812076c00f801d0032065c07e86b5060206d43b740af89d60a2c28840ab8002023c0b885e10ced0046224815c80130c7c008838b08920c7c1c98253001215ec5d7401180221bf2006c22b001a0a3a04ac56b012902a625d80af0bf1029e53681d70989025e024831f025211fa049c38b17f1004e18f85c1012d003e03b8bf8800300045c8800e801729b45554001953a2e8407189e5001600d45688a65052a2e4411e834b179a004c00088f311d623b4474849907ba146420b86290c4a18bc1998436800327940718ad117220a541a58013006a299411e8bcd1742002c04981570002243448d8417016614643078a2f0c5d024e01a8a65047a2f3414a890f1242105c24c85d70c52070c25481cb123a015447d4013801623c448c8001123d003e56880a70126004c007800b01560fdc05488e1027e2f1c48b891107460c0420b85df17da0fe415a40a981560fdc05480a70126004c007800b00ee2f1c06380c113ae032403b8bf90602105c30e83a50bbd032647b861b11b5031e09f83f9121a245405a891a8183008c5f484930afa05d42338900815f07a40c884cf052606b2055c0a9014e004c00580ab123a23bc47e85211522245a055c0a90126004c00580ab015e235c01e852115222372057c0ab0026003c0548045063e002c0608a47046e15742aa82070b92158405d80af11ca22d40f4857111e60c341fa810c818302ac009800f0152008c18f800b011e077c0f380af0ac6155c03e80ff00ba030410680c911ca239c30d828b018d032600580a903be079c0098023001e0c7c05580af0ac6155c03e805d0182083407f808f0a42032414582f311f2186c063c30f01f2031c07d40c991ea2a4460040c181fe2e1c47a88e70e3230040c8857107d6042422c8357163102be022800b148a036c05d8207029e187a055c013001e02a4049831f0016023c46f88ed11f602ac0f38175026a0bcc103891504da2912055c00b0026003c05488fb0126237c18f8a47046e157410385c9026a05d445a8ba1124102a6053800f001602a402a891c8153003c0098093014e02a40058aeb00aa244447088ef0642148423589168153002c57580550d422442053caff00ba2b44009800f001610fc05380ab015e02a4472852111f502a6007801315d62fd4055843f15fe2b44009800f00160a1405440af80161c6c47c8967073a2fbc575890c8157029c21f84a915fe2b44009800f063e002c1f58395174e295407f80a904aa23a457588e4815323ec575890e814f10fc2548ad10126004c00588df007a148446e85dd03de05b41aa858481272b4404980e90026003c18f800b011e029c0b880a902ea23b4087815113b502a6074807b0286008c0058b8f054a159c2de80a911ce240c10083eb005e0d545528a8c81532e3c2b18577071a0564011810f0c5a03b414e829b0532191431f82630c81029e04980130046003c18f800b014e2e3c0ac82a50aca166c054810f13b502a64818bb3174a2402053c0930026003c0058175021e008c03e83f7014e013449040a78aba15542e48597116a2ecc48e8bf5121d024e0098023008a003c18f800b012615542ac85610a9e29145c780db091a081c0a78ad111da07ac1fb82db044a0afc0c440938126099c56880930026002c05380a915222392054c00b020a177447740a78206004a049cad10026008c064800f063e002c48a8b8f02b20e342b285670b3616f423b8bb3121a0be41b283d3079a14641ed804d123502061c4824880d72fbc032c1ef0465004e56880650026003c00587990f2a0c840358bcb0f1d01ae00580550f22010454882e906ba1e5a032c013001e002c568879b0f321e5457f8791005610fc3c7808300d61e5a009c00b00260194568879a80cb2b44007844900920b9418f800b00ee1e64032878f01021e5c1c485a30ba62fa41fc84930f3e105c5cc4081801604bc38e878c80cb012400580770176158c2ab83ef16d60e243c88a910f2d00fe3da87bd0a8e1ec2009c049001e0c7c0058ad10f32002c5688aff0f2200ac36d86d9087e12a43c7838301761e5c2b383eb02c20d342c1879f05821e4a007c00f13ca008c022800b002600fc1b98ad1123d00fe00789e515a2004c005891f0e3e24645c783eb15220d542b1856511fe0ba417385570a9e2dac4918177067e2f444894013801600fc0098ad1123e246409783eb15220d541ca88f111fe0eec5a581390ac624242ab81e1085900fe56888e28027008c022800b15a22c8c48f838311e22f2c005804500462b44591891f070623c439080ef0642244c009854d0ac60c0403289f28027002c0118557148e01f4093890909b600fc0f2843f1245003e4f2800b15a21e72005c00b174a002c4f28c1113ca003c009406b88ea04942aa401380d6002c4f2801301020c8401487e704be1fb2035c06b0352002c03580830126279400980d1008a00a400789c908ea15642a7806315fe07144cc406b8126279403580a7001e273a053c00b13ca3042035cb9113ca003c4f28013012605942aa8561008a2784182800b129a01ac4e4858b174e111c24986b1036101ae4f28093001601ac30389d080d72794009809302ca15542b0804513c20c144a6855b0b66160c068811507c6)) (q (ReplayFast.packedGroup 6 0x2a742f9884280772e7c00440258012004c00089e500162e7c434401397d6002600589e50012004c5c889c88027004c004800100162e4442f4013801600240098b91169e1f8a009c013001600ec0128013001601dc0048b91007200dc4c8891503c6034412340258016002402280e30049011601c800b00ee00245c889730fc6264435082f7136d004e009800b001201b4012cb9112e5004e5d6808d001600240098b911289004e005800900262e443f14013810a002c00480b117222452005cad1159201dc4f280090002019c431800b0eda004c42a80b517422192009c00b00ee2794004800100ce218c0458495001200043b6832100920244009800900021db4012804501a2143c5a585650a9e10cc031409180ee2794004800110c6112418e847d0a32181c4324049801200042ed856b1696004e5e58834801701dc4f280090002019c4318449063a038c5d0883510ca055c1f084970a32002c42a8bcf009610541b280d480170004033800900ee2794431808b1742219418e80e3106a02844138519092e055c22486f50de601240098207082e11f42e98a65052a138c201835b069e29b4005844510822ac40f1884a80cf2e8404589e500022a740488773004a01dc4f280010ee60fac1e1845d15220d5442382e705d20c2409f81c5002a01bc41d806715de0c04247885a8123024454e807708ba0004056813f0ec902b654e80ad07d60f0c03b89e508ba0004548835505ce0ba4184813f002a01bc57780b5091e20ca056c07708ba000409f883c8123022c54e800101221dd4022802501a22d2c2b2854f00c60714548884881230fac059408b801200040458ac9102d022e5f5800100ee279440e8a91153a20443b082f700022e9440a40778116081403b408b9722279403b80370012024407186a1015a272c48b89c70fca154c2cc857703da022c07f812b0b8a251a056c077027a024603b800901222fac4e3409180ee00dc00480ad12ea245c0ab80910fca2d2c2b18567174215dc2c189cd09e2045c4a3808d006102b65f5807681232d3c03bc0910002002443083eb00ee2f1c42c4077812200044f2886d0012218403b8a9d15d61dc2048c9e5001200040488863095206a4244885f17422fc443281ef15da134c5e68194812f09a412d80e707d901de03b803900022bfc0048a9110c101de004800100ee2114420809189522f9203bc009040a2fac4c9401f8c1a1472006c449092a0b0a004cac9000200244f2800d00a2216c18f80e31066007c5d08b9110ba215c0ab800e8013012400680e313ca000456882950696002441d881d00ee1a544344077800227945688009103a0034071883b0e021bfc14a835b069e012418c828f02f220aa004c01f092a11240068a650806012407183a3000201dc04b820700120e241eb83ef0b8e158c22f80bb16a6024406e84c88013007c04b820700ba105c006829506b60d3c4f282f114ca2f34568804901c60e8c0008b91106e1be440c800914da04644148605088a053200fc01f000202b4057cb9110cd02b6000801f13ca21b418f800d01c620e40ab8ba110de126428c80810b7e170c2ec85b90ad60c5c01881eb015a014442c40ad80022794436831f0df6105c21d847d040e14dc14a400f8086169c040400d9722007c000800d0ee22b44433848b10720fdc00f8001178e21641fc800f10dd003600689e500021dcc568881d172221a41a9883b07ee21a45e583f9064221c442d800f87ba0c0430e400d9722112418f8001001a02b41c4800f0642181c5e5883d092e14641ee80430b4e16a45df83ca801f0004056800d089201dc00787650ed60fe41eb8775008716b42e38adb034608e2007c38900ee003c5fc89e5000220cc41f83f707f2101442e84f70a320f7402185ef144617b2007c001150a010420182e90696003c41983f910ba18342ea400f8712003a056c00d003e000403b86f70df21dbc41b83f70d42215c4eb85f317f2210c1c582ed150a20a425e80a8801b112418f8ad113ca000405686f70df21dbc40c8119001a2d0c24a882910ae0c8417c83670c0e21ac1f1818706820e9c1c38561029e2914103845503420f5417381751086100c0fb40ad95a227940008077071202b43b0867d17f20d9417c8814815b04942d6857f02ae0f7c224831f15a2000403b811906a61a3c573817f0eea0d2c06680ad07ea0ba41c28381008209341b285e9136902ae1c58b45181d0256252808f88a207e45f0401f803e00044f287010dfe12a41d18ad116fe2fa457f881d10d220ec423813106a61dcc5fa81af14ca0a5419e885b089e0bec5e6836f10a2135c0a6823f0579007e214843f0952163427a81ef08a2259c2668a09063e00040558389011e06740ed8207003e065c05780950de220f425f80fd0a320f74419814f079e2f6c21d4095803e0e2418f83df02ae030404a80808183000403b8703097e1d4442e80fb05ca10ec07f84d4815f0e2418f800104c202bc04a8081105a041c0f98c0c812b02542e140af800220f401e83dd071d023e055847703de12a44b3858d087e2dfc1d984cd0746000404780af04c205c406380c11079031e254858d12ce13341d184eb0a220ac4057808f087e07bc5bf81710156098423b83b300021864060882d17ea041c42e84170c85030628c84990cf102ae00084a912ce) (ReplayFast.packedGroup 6 0x43e1f58b7b0251043608187bb021a1d9401f8b9f0f69043651e8128820704a410c81030f6e0c9c04e816b03dd040e09483270786293c10c8a9f013a0074029843d16fa05ca01fc1030f722e4401f4103845204a201fc7b707120e8c224807502520c9c08187bd092e14641ee84a1003a015c3d983d70b5a1a3c01f8a53050d040e094810187ea129a063c327086d01ce1c4815b0085016e02583db066d012e02d843f00960c9c192832100b6031c03940fd81c6050a063c0c707f203e2063c38907f2033c04880e31592023400b807517f101ce02d83270646012c1fc80d680b70c9c191805b00962e8406b406995d602ca02dc32707be012c5d0812480970c9c025804d9592005a025c32307ba0c9c1f180df01c6037419280fb0a4a0e8c011804b0716056421f80d9092e15f415a817480970c9c19080e9064a03ec025843f01b1012e03a80e317f20372024c0c102b602b2000c40314ca0002016cb690a460b2c04e402780661f9a010c14715d604aa00bc0170292009c0908ba1021e105c5c8802101f9005e013801705f100860258103005a06740138121092e112418d851908fa16a40214017804e04840258103005a06741b2836901fa0e2418d8021002e043c28c87d70085005e00b804105d20dbc0264021802e0104174836f067a0dc41ad8321004e2f4c568810d00920bb4542802d033a0da407e836b07ba0f7c08781b500d2016c247848504ca0082034c32105ae139c29f84ef0575013e266862080972bfc00b402d9522005a013c67b002f2b440de801701fe009c0da8119020206740b6839501ed009e0278117009605241f483f9087e03f44f2810f020602d40904017805a040c00b81b500e627940904017805a013c08b8ad1037a03440258149009e045c0638ad1004e04840698bc50462005a016c04b0292013c08b8047018e2b440de802d087e12a40da81a901a203f418081c5004e01a4090854d0aa20c9406984010aee160c08783db09e2060c0b682cf093a055a027cad1037a012c0a48049021a076c54e80e3052a299401a81b506960d3c201811913ca04845d0804f021e126400f8417020606bc1cb84a905f6053433640738096052406380e305ee045a025cba5018e0674568804b020601cc06980178206043c24d819d09ee2f140c584a3037606d413f801680e72b440de8321182203f41c480730b9616cc5e58607036a043c08c8a7a80e704842028adb0c0e043a025c04b022e0c840248241085203f4087838907ba01cc09082f9063614641b28367079616ec2bb858915a206f4024810d07ee0dbc0da82e709e214040b6407381fa2b440de832100920434200844b05fa0fdc20c81b503da05b40e484bf06b60b9a025c04b052a01cc028836f080107de27082de83e71a5c48541ef8662083c0b78aad0bca027400e82c483db0f7c27881530a69078e02b84a08003000425941db800216920ecc0010b39075e000853a839f000410441cb80021c420e1c0010e2506f600087f6836b00043fd41b180021c320d6c0010f0d06ae0008788834f000446141a38002221a0d0c0011175067e0008896833b0004401419780021c220cac00111050646000887e831b000443d4189800221f20c3c00110e505f6000887682f3000445e4177800222ca0b6c0010ff10586000888a82bb00043bc4159800222220abc0010ffd054600088ac829300044004147800221e20a1c0010f01050600088b6827b00043c1413580021dfa098c0010dad04be000889c825b00043be412b800221d2094c0010ef50496000889a82430004404411780021d7a087c0011015043600086ee82170004463410580022202081c001100d03f6000880481f7000446540f98002234a07ac001113103c600088c481df000445540ed8002223a075c001112503a600088b881bf000444a40dd80021e1206dc0011181036600088c881af000446640d580022242067c001117d033600088ce819300043bb40c780021ff2060c001114d02ee00088a48167000444640b1800222a2056c001113d027e00088a081230004468408d80021e2a045c0011145021600086d480ef0004385406f80021c5a036c0010e1d019e000870480c70004383404980021bb201dc0010e2900e628c831b07c2185201bc4910a2a2a2c04f40338002004c02e80e50e16038c5d08037118612a40fd8bf103522b8c18988c1006615cc01d8ad100020394463889310f600e405088868077000400980e5006e230c0d488c109522fc45fa8ba1118e11dc1018aed09a62f34284841c807300040728803112621ec08a88c7115a053426b82cf047e078432a864d043a09e426140338952037c1ba81cb006607fc00e81fd034e092a01bc001002603945d088c70e1601742248497006e00e406f8375039600cc401887b003a035c1fd80d8806f00040728ba1118e038c44985730076200c01b8bad10f622b428581f680770004071889303ca2994568840314d621ea009c0010f062dec00087830076000400987e507ea1fa4568879707ee1ed437086e30b9e0fec1b687cf078215ca01dca3d0ed9004e00087830026009600e8c04802700044f8878280170734089400988ee0f0c1f0810a8003004c004800b000200ec0128ba510ad0116184801500de2bbc247402585e2002c000803b0012009403b845d1522))) (q (q (ReplayFast.packedGroup 6 0x67c23a85550b2e2ecc60881a0807f005c0e181cb07460bb45688043097a12ec54281910342106c0918417060219840ee845b0152052a01dcac9000e000401f80d90076010e00b831b0712008c190860705f22f2c0488365033e0f8c28c847518120f2a01fc001000e304401dcaeb0341001e003804c8013001c5f58016800f0004011806f0076001c07d8009019a12a423c8ad117d2030408280f5022a0344001817700e203c41c483df0195002607d800915a20414303832101f22f2c07a811502ca15542ad89e10b6613c4347816108d603c2004cad1020a11740118179008e0c0454380f507ee2f2c1fc813f061a03e407884f707ba0e240918a590d5e197c09485130562133a003c00107d203d4568810518220a9c0bc4001801200040d6800717ae1f9201cc327037d001e0008009000e2e443f540078012000412180090002001c3ee82e506360e245648771035a0c9c03a820f013a053c01384470b4616ec04081010fe5009e19385e5003a083c04e81570d72164a003c00900022ab40d6400180022ab4003400f8912109c17c810f16d9001e0008007001e03cc013400f8072003c0008043007e016403981d903ca10140c281010fe901ce079800080b3003c021803f00720004193816f15921dcc3b384a3042e10143a281df030a1dd40808000807f0004193816f159203fc01f86d30da21dcc10b8a9f013a006c00a8059010e047c08c81070ed21d84070876280b32cf4000403f8002002408e8111024600fc59e86eb01721e72021c00f0002002402c8043023a049c0888123007e2cf437587d5017e1e7202cc00f159214b2021c0390712003c000832700ea083c596867b03d208ec22386eb0fbe089c0b183d70956021c2d68a7b0fe900e60078001172203cc3f6400f8002001c5c88ac90066003c3b786e50dce1d74568847306da1f14176845b1659003e000832702de11dc2108ac9001e1dac5648417000e00cc23b8001172227e425580c70eea14642f88072801f001c18d8033089200041938039092a27e425587e10a32010c00785a9029e2d8c240403980ea001c019838907de174c0ad85ad0002002423f820713b20054174834b12160522003cbd70003000402d813d0072034c56480170356112424a8a910d6204b2000c007000204f427e813503d600e42558b9103760fd40d584951592005c04281310d3207940474001811a00e42558ac9002e01d45c880dd07e208c40d58449063612542f585a10b92016409a81e715621a640f4800080b300e41de8058811b001c27a8039172203741c4838d027a05741f883550675001e01c8b9101ba2b2400b8007060e0e1c1c4838d07fa04f40ae81ab07e20ef41b08495026a03240f38029156d001e564801702620024003808d027a04740938111024600fc09a81370191023601c84ab1592005c03a8b9101ba0fc411881ab08920c6c24a86c30bd6141c2d081350b92079c2314007807212ac564801700ea2e4406e80850262001c09e83f1046206ac224831b092a0db4361866b0bd604b41db82ef0b41001e564801700ea2e4406e83ab0b5a0234003802b0426075c096408d95922b9400b4039811a2e4406e8039027a0f7427b83891592005c042813115a2032401481231406028c0f28135011f0f040964039807201660ae8ac9002e2e4406e800915a22a4409f80c9025a0adc0f285388073023401c8a33019100e61ca8ac9002e03dc09c813509060fec223862b0355004e03c80aa80132bfc00482290259002600984a5001208a4047813480272b240ac8229011a00e400980dd08ee002409a84a9040612d430c87330912050a009c0390452023400481350236004c01583e90646043408e83e30952080c1198468807300e4015811b001208a409a813d011a06ac10181b909ea1a5c1f1811d14b226bc06e89f700b1046e11480090bba04d2004c00901a600242528b7f04520024252816d01ba10fc043811b0266009c5a4855b0b6616544c54133894a0fc4281833506160d541dc411786420cd2004c009007310fc043400980120c940b68229011a0c8c06e807f004e045c185829702f6046c16780390276063c4d9813304b22bc4261865c827708a40468009064603741f082cf064a05b403f802703560c840a184170932045c18582970332032411f813b02e20dfc5858c0b07720ccc23741718d460ccc352413b8a3627b425784bb049e106c34f403982f603740d5808d00b205c415b803906b20fac511813a801308a4046816d00122ff40438173027a2c1c1184173969201fc1f184fb0ab603742d989f7135e0162004c229011a06ac24c816d09522dfc06e807f004e2ff4043800908a20ec2012c0250bc905b656481598452005a0abc327062105263ae803e825301d42d685b70092157c23041219336269c17b8984822f023406e85190355043e5e3848506de0b9a081c4a905f5032e209858c807302340d580dd00720322044c057142e2e4c16480cb073101660ae832702f6016402b8a1705922e0c15740598f46040c3d480890f5a05740bd8ad1172227945eb80590f4e1eac3d2876300ea01ca081c22902b90226080815c810f04a4114803f82061eec08687b908921edc0948327021e1ed41c4803f0eca0ce45bd849307b60fd43de84370a3213dc2508637002a144c04482b3010d) (ReplayFast.packedGroup 6 0x6c0a6830f03a500b60018ad104b600bc1fb83a300ba0c9c0068009038e010401682e9039a0de41414033888e009a018c0150bc900b6001825b005e0f6c1d18019003a0174193800d0012071c02082ed150a0ba41cf840306960de40ab8447005a0a0c297402d875e0b8422f402b8652000a010c01f0006083c00183a3003200bc1fb8327001a05bc02e800904d62b44072800100421d343818739054e1c8a010c003001200bc1d1801907ee008411085f505c50086001832700120e8c00c8005000e00340b7865300ba09ac256850d09b2147c05b40198006001402e8327001a001c004816f09560fd401080190055008625684b70a820b7421a401d800600840038009064e03940008a3d041e1794556809d003a053c0b5815f14a600c401783db07d60fd44308975139a00a416789cb030215242a9401980060c9c2f2801d14a6083c04e816b155a001c004816f0946281401b80390032107c25881f68043000c02e8327001a001c004816f0746083c2f28aad013a00740b58a530042128c2488a05006e006416a841f09c20fd423240218006083c19385e5003a0424529809d16fa057c0b58a3d001a001c004802d005e0fd4019886f00422602019c00307ea2ab4193816f0842083c04e83a300ba00cc135803504de09dc13d801f00060c9c2f280150442108c5378a5d159e0ba201ac00307ea144c19385e5002a02dc1bb82e88067144c12d84d917c602da017cb7b000500ae13582d509c21392010c00307ce03940008b650aaa165c01189d9084e005401081f306960ba2014c003064e05bc2518a35042e0274166841f0976114c11a4021939e2ecc4de401f93f2000a00bc5f310d100465568858801b000c0298167013100260018327042a05a404e40078452000a002c003065e2b0a001cad117220174004800301b601b40c489e5000a03ec14a8a6501c62b241a5840301be005c08c8ba101ae007c06c8aff035e2c240458103033605d2001c05d0012001c0068021031a27940a0832101d601dc01980f11592181c068831b002e042c05081a30022069c57f809f05f2000c1b381510a020e5c1018470802303ac1f08519022a0c6c03181970892125c0b2855d0ab617642c1801108fa060c0bf81b305720b440aa81ce8043003400389e5000a014402680d5028e001414a834b0349006610882a314a10036003800d058e001402f805101f9003600380090d420502003c9e500320174026800900520fdc0718001000a001c010807505e22bfc54281a7179a105c1808bf9001a0f14356402986960024017802b033200a401a818d00662d0c078403585ca0e241ef80351702041201ac90b0b5a0f7c1c4807504262e040c84029801203ac0c380f5033e00a42988042805701d41728009007600ac075818701ea067c1c481e509d900ae004803500120b9401d802b03e500ee03a809f018202ec05982130a6500be01782eb069600242078035007604ac0d280b280770d2c015838903e6061c5c0804b07ba1d5c092403580660084078402f801200d40208001000a0084003401980120a5400c8001000a03c4174804100432bac04f401980320b1c01040198012063406981950a2e0ba400b8019008204ac03f8a8f02f9008614a800901a60b9c28b82e90082005c201800105e2064c15380eb024a067c059812303ca0612004c009064a06fa004cb910012008402883eb15220d543038a9b0692020c0224021805e002454e800100420354548806880432a74000802f001201741f58a9117d6025c00b80211686034408a80ad000628640778071034100be54e80068013038c0048001087e08bc0bd8b91005d00ce01980f0805f2e8409f812501be067c05a80d4800b00bc00280011592005c0118007008e14c401d806d0362022c1e081748077011c0008ac9002e00140178007004614c4024805d00760fa401f4049800e00040238ac9002e008c23a85550b2e2ecc2ad85b30aba172408e800516fe304425580ad019e132c54240479592005c0028055000d00ee0ba83e901d900be00080071592005c002802f16ca0e2403a856d0075010e076803f8166019c1e0403b95a2061c1fb8bc717f2051a017c55b0b66005c03a83890aaa056c568802f028e0c843038bcb032a29fc0c3402f802e15542ad85b30712048c347802f06960ba4020836d002e01d40248607016100be00b81230712016c1d440058076001410184a90002001c5648017007e0c6c1c48075012a18644b3858d099a10745fa843f019e04941728bb3023a0f7c0f88598800b000456480170046001c002802f008e04bc0e28043168203ba021c03b1592005c5688043024605f2023cac9002e049c000803b000a00bc252803f0712011c025806500b2156c2d985950755019621f803a808f2b2401d8005094a27f400b8127008d01665b28b490165011e000801700460cd41ed80648087129400080170046045c1ed806a805f2bfc01d400580762b2400b83a30002010c017800503ea02c2002c1c5169207842ae8559051215bc56880050329010e0008ac9002e00ec01f804315a205f45fa80ef06022d7c21f80ec80870f741c4802306bd00fe01d804317ea00fa021c0011592005c00381a917661664254855716ca2fa406f403f835203a201dc0011592005c0118007007602ec01f80d907d2)) (q (ReplayFast.packedGroup 5 0x86c00d80c306f20aa4062400b80060394000800b06022702005c00301ca0004003800500f610c4011807d0ab616cc2ae85c900160c04212839b13890026001800700f62f5c0028ad1028a10c400789e5003e0704254810116f60c9c0728001001a25fc4b7897713060c0400484f7009e1992006c003000e01ec5eb800515a20514218801f095227940808b91064e10dc00780e500020034008896d13020c0433340118006001c002803d001e2e445eb801f095200341c6807b15a2051421889e502020c9c21b805d00ea0394000836d17f2254c396896912e20bb427b851909ce19ca006c003000a00f4003807501ca00044bd8973012625aa003c003000a07bc0018327004a2b24003800d015d001e0018a3d0006003400980070021004e001800d064e004c012886c80272e84001832700260034012886e8027000c07280010a32126401982c2801b000c1938bcb0019003e001832b1725003600f800317ae2e4400184a309562b2400280e50002005c598800f001a0084009882d10e201e41c68bf88027000c18a82e5159200140728001016a20ac41d801310c5003600184a303aa0c9c0b7800500ae285c21382c9018a00343a4801505fd003e00184a3000a0394000882910d2217c03c838b17f2003c42b4017802e000c25184ab09262b24193800501ca00044218847104220bc42488410032112428c838d07be078a00bc003004e128c2558ac908ba0c9c00280e5003a00bc0448021002d009e001832702de0014072821b03a2003404e4021904a20cc42a885b02a6041c224831b0dd216b4347885c803b000c0728001038a128c564800505ee0c0441d83d915a2051432340199086211c42480b5107d005600184e907fe13040ab400d84b22cba002c003000a0d1c00c400580560012005c86312ee26ec15389188013000c24f82eb084600544294005800600740058ac917ae0024193800d000a001c289800317ae0c9c072800116f61d74568801f005207340a6802105d60b9c00a83790136086c00d40218006007c00781c10eba2f5c568814d039a017407280010042150c00d821f044609c401381c70ea613e439f4027829a0484226829e8043000c568875d01ce0a0413e81128017000c51e8003155a00ac005401b8c0201842fd400b800600840058275005e0df41bb83a300320fdc00e8007064e14bc2898543014a00c405e400b8006008412d805d000e007c249802d0016086c10f89d9002a0bac17485f9036e0d6c053400b80062b44017832702de00241d18019000a00a4210802107ee006c16c814d0015006e00183a3064e00bc56883f7041e179456c8027044a) (ReplayFast.packedGroup 1 0x3064e2f2c001800700f600140728001064e003c5c8801f16f604045eb8ad113ca10dc25481c10862051400486010c0a182c005847b0bfa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17302 : (runProg 6 (evenMask 217) (s17302,get4 s17302 0) p17302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h72 h85 h88 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u108 (R u104 (R u98 Z1855 98) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s17302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6892,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u88 Z1135 88),(R u121 Z2529 121),(R (R (R Z4758 u8 8) u72 72) u100 100)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z7051,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1430 91),Z2830,(R Z5379 u100 100)⟩,⟨⟨Z672,Z7239,Z672,Z672⟩,(R u52 Z1828 52),Z3193,Z6096⟩,⟨⟨(R Z801 u8 8),Z7487,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u108 (R Z2271 u100 100) 108),Z3470,Z6739⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6918,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u88 Z1242 88),(R Z2645 u116 116),(R (R (R Z4864 u8 8) u72 72) u100 100)⟩,⟨⟨(R u1 Z411 1),Z7089,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1513,(R u104 Z2893 104),Z5606⟩,⟨⟨Z688,Z7286,Z688,Z688⟩,(R u104 (R u101 Z1985 101) 104),Z3262,Z6227⟩,⟨⟨Z908,Z7704,Z908,Z908⟩,Z2325,Z3661,Z6764⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6953,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1344,(R u52 Z2667 52),Z5062⟩,⟨⟨(R u27 Z518 27),Z7158,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1586 91),(R u121 Z2942 121),Z5847⟩,⟨⟨Z714,Z7364,Z714,Z714⟩,(R u121 Z2096 121),Z3315,Z6514⟩,⟨⟨(R u91 Z982 91),Z7794,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2381 u102 102),Z3756,Z6797⟩⟩,⟨⟨⟨Z161,Z7024,Z161,Z161⟩,(R u91 Z1387 91),(R Z2776 u38 38),(R Z5152 u100 100)⟩,⟨⟨(R u108 Z607 108),Z7185,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1651,(R u108 Z3097 108),Z6006⟩,⟨⟨Z753,Z7439,Z753,Z753⟩,(R u98 Z2161 98),Z3382,Z6714⟩,⟨Z1112,Z2445,Z3866,Z6855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6899,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1169 u21 21) u24 24),(R u98 Z2577 98),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z7063,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1476,Z2854,Z5409⟩,⟨⟨Z676,Z7246,Z676,Z676⟩,(R (R u37 Z1888 37) u38 38),Z3202,Z6147⟩,⟨⟨(R Z828 u72 72),Z7519,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z2278 37),Z3495,Z6746⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6927,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u88 (R Z1251 u72 72) 88),(R u52 Z2652 52),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z455,Z7094,Z455,Z455⟩,Z1519,(R u104 (R u88 Z2901 88) 104),Z5735⟩,⟨⟨Z698,Z7298,Z698,Z698⟩,(R u101 Z1995 101),Z3268,Z6276⟩,⟨⟨Z931,Z7722,Z931,Z931⟩,(R Z2351 u38 38),Z3668,Z6776⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6958,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1355,(R u37 Z2703 37),Z5083⟩,⟨⟨(R u91 Z554 91),Z7164,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1596 91),(R u121 Z2975 121),Z5854⟩,⟨⟨Z721,Z7386,Z721,Z721⟩,(R Z2112 u97 97),Z3328,Z6532⟩,⟨⟨(R u88 Z1026 88),Z7835,(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2398,Z3811,Z6804⟩⟩,⟨⟨⟨Z165,Z7029,Z165,Z165⟩,(R u91 Z1392 91),Z2784,Z5173⟩,⟨⟨Z618,Z7193,Z618,Z618⟩,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R u121 Z3137 121),Z6021⟩,⟨⟨Z764,Z7455,Z764,Z764⟩,(R u108 Z2201 108),Z3388,Z6720⟩,⟨(R u88 (R u85 Z1122 85) 88),(R u104 Z2470 104),Z4443,Z6873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6903,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u88 (R u85 Z1178 85) 88),(R u98 Z2587 98),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R Z322 u8 8),Z7073,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u85 Z1487 85),Z2858,(R Z5433 u100 100)⟩,⟨⟨Z680,Z7262,Z680,Z680⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3207,Z6158⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z7552,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z2307 101),Z3603,Z6750⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6935,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 (R u27 Z1267 27) 57),(R u52 Z2656 52),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z481,Z7125,Z481,Z481⟩,Z1536,(R u121 Z2932 121),(R Z5774 u100 100)⟩,⟨⟨Z703,Z7305,Z703,Z703⟩,(R u101 Z2000 101),Z3278,Z6332⟩,⟨⟨(R u27 Z941 27),Z7730,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2358,Z3745,Z6782⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6990,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1377 27),(R u101 (R u85 Z2736 85) 101),Z5097⟩,⟨⟨Z576,Z7171,Z576,Z576⟩,Z1625,(R u121 Z2979 121),Z5954⟩,⟨⟨Z726,Z7400,Z726,Z726⟩,(R u98 Z2148 98),Z3355,Z6665⟩,⟨⟨(R Z1039 u116 116),Z7848,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2407,Z3818,Z6834⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z7036,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,(R u91 Z1422 91),(R Z2802 u102 102),Z5188⟩,⟨⟨Z647,Z7200,Z647,Z647⟩,Z1765,(R u121 Z3144 121),Z6044⟩,⟨⟨Z772,Z7460,Z772,Z772⟩,(R u108 Z2252 108),Z3417,Z6728⟩,⟨(R u85 Z1126 85),(R u104 Z2475 104),Z4705,Z6881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6912,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1190 85),Z2632,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z7080,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,Z1502,(R u52 Z2864 52),Z5490⟩,⟨⟨Z684,Z7281,Z684,Z684⟩,(R u37 Z1971 37),Z3219,Z6192⟩,⟨⟨Z883,Z7559,Z883,Z883⟩,(R u101 Z2316 101),Z3644,Z6759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6943,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u91 Z1293 91) 121),(R u52 Z2663 52),Z4905⟩,⟨⟨Z506,Z7140,Z506,Z506⟩,(R u27 Z1558 27),(R u121 Z2938 121),(R Z5783 u100 100)⟩,⟨⟨Z707,Z7347,Z707,Z707⟩,(R u104 (R (R (R Z2060 u72 72) u100 100) u102 102) 104),Z3292,Z6348⟩,⟨⟨(R u91 Z973 91),Z7784,(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z2376 u102 102),Z3750,Z6790⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7006,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1381 91),(R u101 (R u85 Z2745 85) 101),Z5119⟩,⟨⟨Z602,Z7177,Z602,Z602⟩,(R u88 Z1643 88),(R u121 (R u91 Z3029 91) 121),Z5962⟩,⟨⟨Z739,Z7408,Z739,Z739⟩,(R u108 Z2156 108),Z3375,Z6683⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2429,Z3824,Z6850⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7044,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1426 91),Z2821,Z5309⟩,⟨⟨(R Z668 u69 69),Z7209,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1812 u97 97) u100 100),Z3173,Z6084⟩,⟨⟨Z776,Z7478,Z776,Z776⟩,(R u108 Z2262 108),Z3446,Z6732⟩,⟨(R u85 Z1130 85),(R u104 Z2481 104),(R (R Z4751 u8 8) u72 72),Z6885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6895,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u88 Z1136 88),Z2541,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R Z272 u38 38),Z7052,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1446,Z2831,Z5403⟩,⟨⟨Z673,Z7242,Z673,Z673⟩,(R u37 Z1879 37),Z3198,Z6100⟩,⟨⟨(R Z803 u8 8),Z7488,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u108 (R Z2274 u100 100) 108),Z3472,Z6742⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6921,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u88 Z1245 88),(R u52 Z2649 52),(R (R (R Z4865 u8 8) u72 72) u100 100)⟩,⟨⟨(R u65 Z434 65),Z7090,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1514,(R u104 (R u88 Z2895 88) 104),Z5637⟩,⟨⟨Z689,Z7290,Z689,Z689⟩,(R u104 (R u101 Z1986 101) 104),Z3263,Z6232⟩,⟨⟨Z909,Z7718,Z909,Z909⟩,Z2329,Z3663,Z6770⟩⟩,⟨⟨⟨Z88,Z6954,Z88,Z88⟩,Z1345,(R u52 Z2668 52),Z5068⟩,⟨⟨(R u91 Z544 91),Z7160,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1590 91),(R u121 Z2943 121),Z5848⟩,⟨⟨Z718,Z7365,Z718,Z718⟩,(R u121 Z2100 121),Z3316,Z6516⟩,⟨⟨Z989,Z7795,Z989,Z989⟩,Z2382,Z3757,Z6800⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7025,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1388 91),(R Z2777 u38 38),(R Z5154 u100 100)⟩,⟨⟨(R u108 Z609 108),Z7186,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1655,(R Z3100 u116 116),Z6008⟩,⟨⟨Z755,Z7441,Z755,Z755⟩,(R u98 Z2163 98),Z3384,Z6715⟩,⟨Z1113,Z2451,Z3868,Z6869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6900,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u88 (R u85 Z1175 85) 88),(R u98 Z2584 98),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7066,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u85 Z1481 85),Z2855,Z5412⟩,⟨⟨Z677,Z7247,Z677,Z677⟩,(R u101 Z1895 101),Z3204,Z6148⟩,⟨⟨(R Z829 u72 72),Z7521,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z2285 37),Z3539,Z6747⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6930,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u88 (R Z1252 u72 72) 88),(R u52 Z2653 52),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z459,Z7119,Z459,Z459⟩,Z1520,(R u104 (R u88 Z2905 88) 104),Z5736⟩,⟨⟨Z699,Z7301,Z699,Z699⟩,(R u101 Z1997 101),Z3271,Z6285⟩,⟨⟨Z932,Z7724,Z932,Z932⟩,(R Z2353 u38 38),Z3670,Z6777⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6986,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1356,(R u101 Z2729 101),Z5085⟩,⟨⟨(R u91 Z557 91),Z7165,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1597 91),(R u121 Z2976 121),Z5863⟩,⟨⟨Z722,Z7389,Z722,Z722⟩,Z2117,Z3351,Z6584⟩,⟨⟨(R u88 Z1027 88),Z7840,(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z2403,Z3814,Z6805⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z7030,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,(R u91 Z1393 91),Z2790,Z5174⟩,⟨⟨Z640,Z7196,Z640,Z640⟩,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R u121 Z3138 121),Z6024⟩,⟨⟨Z765,Z7456,Z765,Z765⟩,(R u108 Z2205 108),Z3390,Z6722⟩,⟨(R u88 (R u85 Z1123 85) 88),(R u108 (R u104 Z2472 104) 108),Z4659,Z6875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6906,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u88 Z1180 88),(R Z2589 u116 116),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R Z323 u8 8),Z7076,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u85 Z1493 85),Z2859,Z5438⟩,⟨⟨Z681,Z7263,Z681,Z681⟩,Z1958,Z3208,Z6160⟩,⟨⟨(R u65 Z866 65),Z7554,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z2310 101),Z3604,Z6753⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6937,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 (R u27 Z1269 27) 57),(R u52 Z2657 52),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z482,Z7126,Z482,Z482⟩,Z1546,(R u121 Z2933 121),(R Z5776 u100 100)⟩,⟨⟨Z704,Z7306,Z704,Z704⟩,(R u104 Z2045 104),Z3279,Z6341⟩,⟨⟨(R u27 Z954 27),Z7731,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2367,Z3746,Z6784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6991,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1378 91),(R u101 Z2738 101),Z5100⟩,⟨⟨(R Z588 u44 44),Z7172,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u88 Z1634 88),(R u121 Z2980 121),Z5956⟩,⟨⟨Z728,Z7402,Z728,Z728⟩,(R u98 Z2152 98),Z3359,Z6672⟩,⟨(R u85 Z1077 85),Z2408,Z3820,Z6836⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z7038,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,(R u91 Z1423 91),(R Z2803 u102 102),Z5192⟩,⟨⟨Z660,Z7201,Z660,Z660⟩,Z1773,(R u121 Z3150 121),Z6078⟩,⟨⟨Z773,Z7474,Z773,Z773⟩,(R u108 Z2253 108),Z3432,Z6729⟩,⟨(R u85 Z1127 85),(R u104 Z2476 104),(R (R Z4733 u8 8) u72 72),Z6882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1234 88),(R Z2641 u116 116),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z7081,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,Z1505,(R u52 Z2870 52),Z5499⟩,⟨⟨Z685,Z7282,Z685,Z685⟩,(R u37 Z1972 37),Z3258,Z6212⟩,⟨⟨Z904,Z7699,Z904,Z904⟩,(R u101 Z2317 101),Z3645,Z6761⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6944,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u121 (R u91 Z1295 91) 121),(R u52 Z2664 52),(R Z4911 u100 100)⟩,⟨⟨Z507,Z7142,Z507,Z507⟩,(R u27 Z1570 27),(R u121 Z2939 121),(R Z5785 u100 100)⟩,⟨⟨Z711,Z7348,Z711,Z711⟩,(R u104 (R (R Z2061 u72 72) u102 102) 104),Z3308,Z6384⟩,⟨⟨(R u91 Z977 91),Z7785,(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2377 u102 102),Z3752,Z6791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7007,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1382 91),(R u101 (R u85 Z2746 85) 101),Z5122⟩,⟨⟨Z603,Z7179,Z603,Z603⟩,(R u88 Z1646 88),(R u121 (R u91 Z3038 91) 121),Z5964⟩,⟨⟨Z747,Z7409,Z747,Z747⟩,(R u108 (R u98 Z2157 98) 108),Z3376,Z6684⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2435,Z3825,Z6851⟩⟩,⟨⟨⟨Z247,Z7047,Z247,Z247⟩,(R u91 Z1427 91),Z2824,(R Z5376 u100 100)⟩,⟨⟨(R Z669 u69 69),Z7210,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1813 u97 97) u100 100),Z3174,Z6092⟩,⟨⟨Z777,Z7480,Z777,Z777⟩,(R u108 Z2265 108),Z3449,Z6733⟩,⟨(R u85 Z1131 85),(R u121 Z2516 121),(R (R Z4752 u8 8) u72 72),Z6886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6896,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u88 Z1137 88),(R u52 Z2554 52),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z7053,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1447,Z2839,Z5405⟩,⟨⟨Z674,Z7243,Z674,Z674⟩,(R u37 Z1881 37),Z3199,Z6112⟩,⟨⟨(R Z824 u72 72),Z7516,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u108 (R Z2275 u100 100) 108),Z3475,Z6743⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6923,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u88 (R Z1248 u72 72) 88),(R u52 Z2650 52),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R u65 Z437 65),Z7092,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1516,(R u104 Z2899 104),Z5649⟩,⟨⟨Z690,Z7293,Z690,Z690⟩,(R u104 (R u101 Z1987 101) 104),Z3264,Z6234⟩,⟨⟨Z924,Z7720,Z924,Z924⟩,Z2333,Z3665,Z6773⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6956,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1350,(R u52 Z2670 52),Z5071⟩,⟨⟨(R u91 Z546 91),Z7161,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1591 91),(R u121 Z2945 121),Z5849⟩,⟨⟨Z719,Z7383,Z719,Z719⟩,(R u121 Z2102 121),Z3321,Z6525⟩,⟨⟨(R u52 Z1005 52),Z7796,(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2385,Z3799,Z6801⟩⟩,⟨⟨⟨(R Z163 u8 8),Z7026,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u91 Z1390 91),(R Z2778 u38 38),(R Z5155 u100 100)⟩,⟨⟨(R u108 Z611 108),Z7188,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),Z6010⟩,⟨⟨Z758,Z7442,Z758,Z758⟩,Z2170,Z3385,Z6716⟩,⟨Z1114,(R u104 Z2463 104),Z3881,Z6871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6901,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u88 (R u85 Z1176 85) 88),Z2585,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z7068,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u85 Z1482 85),Z2856,Z5414⟩,⟨⟨Z678,Z7259,Z678,Z678⟩,(R u101 Z1896 101),Z3205,Z6150⟩,⟨⟨Z830,Z7533,Z830,Z830⟩,(R u37 Z2291 37),Z3572,Z6748⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6931,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u88 (R Z1253 u72 72) 88),(R u52 Z2654 52),(R (R Z4896 u8 8) u72 72)⟩,⟨⟨Z475,Z7122,Z475,Z475⟩,Z1526,(R u121 Z2930 121),(R Z5769 u100 100)⟩,⟨⟨Z700,Z7302,Z700,Z700⟩,(R u101 Z1998 101),Z3275,Z6316⟩,⟨⟨Z934,Z7725,Z934,Z934⟩,(R Z2354 u38 38),Z3742,Z6778⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6987,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1357,(R u101 Z2732 101),Z5089⟩,⟨⟨Z565,Z7166,Z565,Z565⟩,(R u91 Z1598 91),(R u121 Z2977 121),Z5865⟩,⟨⟨Z723,Z7390,Z723,Z723⟩,(R u108 Z2144 108),Z3352,Z6600⟩,⟨⟨Z1029,Z7841,Z1029,Z1029⟩,Z2404,Z3816,Z6830⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z7034,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,(R u27 Z1402 27),Z2797,Z5183⟩,⟨⟨Z642,Z7197,Z642,Z642⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R u121 Z3142 121),Z6030⟩,⟨⟨Z768,Z7458,Z768,Z768⟩,Z2222,Z3412,Z6725⟩,⟨(R u88 (R u85 Z1124 85) 88),(R u108 Z2473 108),Z4667,Z6876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6908,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u88 Z1182 88),Z2594,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R Z324 u8 8),Z7077,(R Z324 u8 8),(R Z324 u8 8)⟩,Z1496,(R u52 Z2860 52),Z5441⟩,⟨⟨Z682,Z7278,Z682,Z682⟩,(R u37 Z1969 37),Z3209,Z6162⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z7556,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z2311 101),Z3613,Z6755⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6940,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u57 (R u27 Z1270 27) 57),(R u52 Z2661 52),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z484,Z7127,Z484,Z484⟩,Z1547,(R u121 Z2934 121),(R Z5779 u100 100)⟩,⟨⟨Z705,Z7315,Z705,Z705⟩,(R u104 (R (R Z2058 u100 100) u102 102) 104),Z3282,Z6342⟩,⟨⟨(R u91 Z967 91),Z7732,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2368,Z3747,Z6787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7003,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1379 91),(R u101 Z2740 101),Z5116⟩,⟨⟨Z592,Z7173,Z592,Z592⟩,(R u88 Z1641 88),(R u121 Z2981 121),Z5958⟩,⟨⟨Z731,Z7405,Z731,Z731⟩,(R u108 (R u98 Z2154 98) 108),Z3372,Z6680⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2415,Z3822,Z6837⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z7039,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1424 91),(R Z2805 u102 102),Z5297⟩,⟨⟨(R Z665 u69 69),Z7204,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1787,Z3158,Z6080⟩,⟨⟨Z774,Z7476,Z774,Z774⟩,(R u108 Z2256 108),Z3441,Z6730⟩,⟨(R u85 Z1128 85),(R u108 (R u104 Z2478 104) 108),(R (R Z4736 u8 8) u72 72),Z6883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6915,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 Z1238 88),(R Z2642 u116 116),(R (R (R Z4861 u8 8) u72 72) u100 100)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z7084,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,Z1509,(R u104 Z2888 104),Z5501⟩,⟨⟨Z686,Z7284,Z686,Z686⟩,(R u37 Z1973 37),Z3259,Z6225⟩,⟨⟨Z905,Z7700,Z905,Z905⟩,(R u101 Z2320 101),Z3649,Z6762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6945,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 (R u91 Z1296 91) 121),(R u52 Z2665 52),Z4918⟩,⟨⟨Z509,Z7143,Z509,Z509⟩,(R u91 Z1580 91),(R u121 Z2940 121),Z5845⟩,⟨⟨Z712,Z7350,Z712,Z712⟩,(R u104 (R (R (R Z2063 u72 72) u100 100) u102 102) 104),Z3311,Z6393⟩,⟨⟨(R u91 Z979 91),Z7788,(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2379 u102 102),Z3754,Z6792⟩⟩,⟨⟨⟨Z139,Z7008,Z139,Z139⟩,(R u91 Z1384 91),Z2753,Z5147⟩,⟨⟨(R u108 Z604 108),Z7182,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u88 Z1647 88),(R u121 (R u91 Z3040 91) 121),Z5970⟩,⟨⟨Z751,Z7435,Z751,Z751⟩,(R u108 (R u98 Z2158 98) 108),Z3378,Z6701⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2438,Z3854,Z6853⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z7048,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1428 91),Z2827,(R Z5377 u100 100)⟩,⟨⟨(R Z670 u69 69),Z7212,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1814 u97 97) u100 100),Z3178,Z6093⟩,⟨⟨Z783,Z7481,Z783,Z783⟩,(R u108 Z2268 108),Z3463,Z6734⟩,⟨(R u88 Z1132 88),(R u121 Z2519 121),(R (R Z4754 u8 8) u72 72),Z6887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6898,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1148,(R u98 Z2573 98),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z7062,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u85 Z1475 85),Z2853,Z5408⟩,⟨⟨Z675,Z7245,Z675,Z675⟩,(R u37 Z1885 37),Z3200,Z6145⟩,⟨⟨(R Z827 u72 72),Z7517,(R Z827 u72 72),(R Z827 u72 72)⟩,Z2276,Z3491,Z6745⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6926,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u88 (R Z1250 u72 72) 88),(R u52 Z2651 52),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),Z7093,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1517,(R u88 Z2900 88),Z5734⟩,⟨⟨Z691,Z7296,Z691,Z691⟩,(R u104 (R u101 Z1988 101) 104),Z3265,Z6236⟩,⟨⟨Z930,Z7721,Z930,Z930⟩,(R Z2350 u38 38),Z3666,Z6774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6957,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1354,Z2700,(R Z5078 u100 100)⟩,⟨⟨(R u91 Z550 91),Z7162,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1592 91),(R u121 Z2974 121),Z5850⟩,⟨⟨Z720,Z7385,Z720,Z720⟩,(R u121 Z2106 121),Z3326,Z6530⟩,⟨⟨(R u88 Z1016 88),Z7834,(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2389,Z3810,Z6803⟩⟩,⟨⟨⟨(R Z164 u8 8),Z7028,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u91 Z1391 91),(R Z2779 u38 38),(R Z5156 u100 100)⟩,⟨⟨Z612,Z7191,Z612,Z612⟩,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R u121 Z3136 121),Z6012⟩,⟨⟨Z761,Z7443,Z761,Z761⟩,(R u108 Z2198 108),Z3386,Z6717⟩,⟨Z1115,(R u108 (R u104 Z2466 104) 108),Z3891,Z6872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6902,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u88 (R u85 Z1177 85) 88),(R u98 Z2586 98),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨Z300,Z7071,Z300,Z300⟩,Z1483,Z2857,Z5432⟩,⟨⟨Z679,Z7260,Z679,Z679⟩,(R u101 Z1901 101),Z3206,Z6152⟩,⟨⟨(R u65 Z859 65),Z7534,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z2304 101),Z3575,Z6749⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6932,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 (R u27 Z1258 27) 57),(R u52 Z2655 52),(R (R Z4897 u8 8) u72 72)⟩,⟨⟨Z480,Z7123,Z480,Z480⟩,Z1533,(R u121 Z2931 121),(R Z5772 u100 100)⟩,⟨⟨Z701,Z7304,Z701,Z701⟩,(R u101 Z1999 101),Z3277,Z6328⟩,⟨⟨Z935,Z7726,Z935,Z935⟩,(R Z2355 u38 38),Z3743,Z6779⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6989,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1358,(R u101 Z2734 101),Z5091⟩,⟨⟨Z567,Z7170,Z567,Z567⟩,Z1622,(R u121 Z2978 121),Z5870⟩,⟨⟨Z724,Z7395,Z724,Z724⟩,(R u108 (R u98 Z2145 98) 108),Z3353,Z6656⟩,⟨⟨(R u88 Z1032 88),Z7846,(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z2406,Z3817,Z6833⟩⟩,⟨⟨⟨(R Z191 u100 100),Z7035,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u91 Z1421 91),(R Z2800 u102 102),Z5184⟩,⟨⟨Z643,Z7199,Z643,Z643⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u121 Z3143 121),Z6032⟩,⟨⟨Z770,Z7459,Z770,Z770⟩,(R u108 Z2250 108),Z3415,Z6726⟩,⟨(R u88 (R u85 Z1125 85) 88),(R u108 Z2474 108),Z4671,Z6877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6911,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u88 Z1184 88),(R u52 Z2600 52),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z326,Z7079,Z326,Z326⟩,Z1500,Z2861,Z5462⟩,⟨⟨Z683,Z7280,Z683,Z683⟩,(R u37 Z1970 37),Z3210,Z6164⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z7558,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z2313 101),Z3642,Z6758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6941,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 (R u91 Z1284 91) 121),(R u52 Z2662 52),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z485,Z7139,Z485,Z485⟩,Z1550,(R u121 Z2935 121),(R Z5780 u100 100)⟩,⟨⟨Z706,Z7318,Z706,Z706⟩,(R u104 (R (R (R Z2059 u72 72) u100 100) u102 102) 104),Z3288,Z6344⟩,⟨⟨(R u91 Z971 91),Z7782,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2374,Z3749,Z6788⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7004,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1380 91),(R u101 (R u85 Z2742 85) 101),(R Z5117 u100 100)⟩,⟨⟨(R u108 Z600 108),Z7174,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1642,(R u121 Z2982 121),Z5960⟩,⟨⟨Z733,Z7406,Z733,Z733⟩,(R u108 Z2155 108),Z3373,Z6681⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2418,Z3823,Z6838⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7042,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1425 91),Z2806,Z5303⟩,⟨⟨(R Z666 u69 69),Z7206,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1788,Z3172,Z6082⟩,⟨⟨Z775,Z7477,Z775,Z775⟩,(R u108 Z2261 108),Z3443,Z6731⟩,⟨(R u85 Z1129 85),(R u108 (R u104 Z2479 104) 108),(R (R Z4748 u8 8) u72 72),Z6884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6917,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 Z1240 88),(R Z2644 u116 116),(R (R (R Z4863 u8 8) u72 72) u100 100)⟩,⟨⟨(R Z352 u69 69),Z7086,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1512,(R u88 Z2889 88),Z5603⟩,⟨⟨Z687,Z7285,Z687,Z687⟩,(R u37 Z1974 37),Z3260,Z6226⟩,⟨⟨Z907,Z7702,Z907,Z907⟩,(R u101 Z2322 101),Z3651,Z6763⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z6950,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1324,(R u52 Z2666 52),Z5060⟩,⟨⟨Z510,Z7144,Z510,Z510⟩,(R u91 Z1585 91),(R u121 Z2941 121),Z5846⟩,⟨⟨Z713,Z7352,Z713,Z713⟩,(R u121 Z2093 121),Z3313,Z6512⟩,⟨⟨(R u91 Z980 91),Z7789,(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2380 u102 102),Z3755,Z6795⟩⟩,⟨⟨⟨Z141,Z7022,Z141,Z141⟩,(R u91 Z1385 91),(R Z2774 u38 38),(R Z5150 u100 100)⟩,⟨⟨(R u108 Z606 108),Z7183,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u88 Z1650 88),(R u121 (R u91 Z3041 91) 121),Z5972⟩,⟨⟨Z752,Z7438,Z752,Z752⟩,(R u98 Z2160 98),Z3380,Z6713⟩,⟨Z1095,Z2439,Z3861,Z6854⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z7050,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1429 91),Z2829,(R Z5378 u100 100)⟩,⟨⟨Z671,Z7213,Z671,Z671⟩,(R Z1817 u97 97),Z3192,Z6094⟩,⟨⟨(R Z799 u8 8),Z7486,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u108 (R Z2270 u100 100) 108),Z3469,Z6737⟩,⟨(R u88 Z1134 88),(R u121 Z2525 121),(R (R Z4755 u8 8) u72 72),Z6890⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17302 ok17302)
