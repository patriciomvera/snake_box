import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s41180 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389615709) (lf 8117261028144852451348) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1080971123422527516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 7084387480700872769566) (lf 17114341567) (lf 17114341567)) (node (lf 15772475619) (lf 1071934784022142990) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288457229) (lf 141304359002353) (lf 792721499911225376) (lf 3288457229)) (node (lf 128654538801314) (lf 963877534721294388) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695939) (lf 9150395803058917769260) (lf 1695939) (lf 1695939)) (node (lf 136904835916005) (lf 1044933531652653104) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805780629) (lf 3375401) (lf 8117459201921619902512) (lf 10805780629)) (node (lf 4362477609) (lf 1144050657881211000) (lf 4362477609) (lf 4362477609)) (node (lf 1761367) (lf 9298239976024551850036) (lf 1761367) (lf 1761367)) (node (lf 110620845065368920025317422) (lf 639588118269378572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 52231030431771) (lf 3178861) (lf 1071978764487606352) (lf 52231030431771)) (node (lf 3825639449) (lf 8855220867485170778140) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 9298276029010826690656) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 5682263785514463297550) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 1153060609606910172) (lf 990873288056537108) (lf 2483134469)) (node (lf 810742502202319010) (lf 1080971123556745246) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 106115288670369) (lf 8264916056523206393896) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681061) (lf 792718200235491354) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14161191059) (lf 141303956119745) (lf 891800692518862880) (lf 14161191059)) (node (lf 11879686285) (lf 1116999922454822970) (lf 11879686285) (lf 11879686285)) (node (lf 7315496973) (lf 9298113870836938735660) (lf 7315496973) (lf 7315496973)) (node (lf 7449976939) (lf 135805256138820) (lf 7449976939) (lf 7449976939))) (node (node (lf 102815008776339) (lf 3408183) (lf 8707908134668730171440) (lf 102815008776339)) (node (lf 8855301943827497320616) (lf 8412670144302153367576) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967255) (lf 9150593969139103825978) (lf 8120967255) (lf 8120967255)) (node (lf 1974385) (lf 7305604284502109274124) (lf 1974385) (lf 1974385))) (node (node (lf 122608365592731) (lf 3375481) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 1112467182681440268) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389566565) (lf 720654010268516366) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13356032135) (lf 140203773386943) (lf 7305631313796454940698) (lf 13356032135)) (node (lf 15503581351) (lf 1135014319756378152) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115943859833552900) (lf 9150422822457658785832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407277777095) (lf 87966299349024) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 99516339658901) (lf 3244301) (lf 8781650066171335786528) (lf 99516339658901)) (node (lf 11142328850567662002214) (lf 1080980466318344259) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714439) (lf 9372026947921477763116) (lf 16040714439) (lf 16040714439)) (node (lf 62129722662957) (lf 1112519963132674118) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51129237069837) (lf 3178821) (lf 1044956066809086020) (lf 51129237069837)) (node (lf 3825639445) (lf 9371657643955939688476) (lf 3825639445) (lf 3825639445)) (node (lf 6376104027) (lf 9298167925027583557696) (lf 6376104027) (lf 6376104027)) (node (lf 62129722499121) (lf 8707601870102859120652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 4362346521) (lf 3211649) (lf 4362346521) (lf 4362346521)) (node (lf 3959791645) (lf 9371900838335818137628) (lf 3959791645) (lf 3959791645)) (node (lf 53332690051153) (lf 1112510063635562508) (lf 53332690051153) (lf 53332690051153)) (node (lf 991351) (lf 8117360104038119899150) (lf 991351) (lf 991351)))) (node (node (node (lf 13691617421) (lf 70927023611969) (lf 8191246166121964421146) (lf 13691617421)) (node (lf 101716705222821) (lf 1144021519279570988) (lf 101716705222821) (lf 101716705222821)) (node (lf 663621) (lf 9150666016837537234984) (lf 663621) (lf 663621)) (node (lf 66528037642343) (lf 135800692539428) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14429659287) (lf 3162395) (lf 8781541981979301953572) (lf 14429659287)) (node (lf 16040452239) (lf 1135030264486920288) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 8264979113515059462196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057627309) (lf 140746078945331) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 121506572230797) (lf 3293533) (lf 8707854103567829532742) (lf 121506572230797)) (node (lf 1515699) (lf 6862963500321660567580) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 8855464092651374805076) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303419347121) (lf 1152998479011282956) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1008911880453079196) (lf 1080971123154092056) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11658900732827557789724) (lf 9150620974244193681436) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6510223393) (lf 98415820701710) (lf 6510223393) (lf 6510223393)) (node (lf 1153058410315186360) (lf 8560181040999756775438) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 286731) (lf 8389501021) (lf 720657309608706068) (lf 286731)) (node (lf 88255274414894044026257412) (lf 1135014318951071772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 8265096195010743402526) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520101) (lf 792714901700608020) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 5436219407) (lf 141304358969537) (lf 8191147090228696973344) (lf 5436219407)) (node (lf 1417261) (lf 1080971125033140276) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 9150422824656682041388) (lf 1925315) (lf 1925315)) (node (lf 136904835915945) (lf 1071955129416925232) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 828750302635278484) (lf 3522857) (lf 990888681219424304) (lf 828750302635278484)) (node (lf 91882494649641645491191848) (lf 8855139800492854706200) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 118211661586583) (lf 8855301948771138011194) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192090799) (lf 8707502790911056789516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88521357615247) (lf 3309933) (lf 1153049056546455632) (lf 88521357615247)) (node (lf 8120705081) (lf 6862999529118679597084) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811278492) (lf 9150621013826612281444) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056419) (lf 7305577264003856629774) (lf 2056419) (lf 2056419)))) (node (node (node (lf 4630814725) (lf 70927023726687) (lf 891794095449096212) (lf 4630814725)) (node (lf 1026919682631073957) (lf 878296496611885096) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1153027620231119024) (lf 9297933724652820332584) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134706081079461) (lf 98416626106394) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1220629) (lf 9482770506747171569856) (lf 8707755003485306273824) (lf 1220629)) (node (lf 15906218125) (lf 963877535526600768) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 8412724198492798189612) (lf 1695823) (lf 1695823)) (node (lf 15906726115) (lf 130853897093188) (lf 15906726115) (lf 15906726115))) (node (node (lf 981886983952629915) (lf 3391803) (lf 990900775847247940) (lf 981886983952629915)) (node (lf 1080969475564863656) (lf 9150548914451132366872) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120885273) (lf 9150611983537613340730) (lf 8120885273) (lf 8120885273)) (node (lf 62129856946225) (lf 8559982881516640485388) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191075032088930599054) (lf 3473785) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11585104751532957909018) (lf 8265006121918684200988) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 806232303625043980) (lf 140202833862815) (lf 140202833862815)) (node (lf 7852433461) (lf 8191075022739054264334) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1376390) (lf 9445881518900173848766) (lf 738675006653104154) (lf 1376390)) (node (lf 26940786663461) (lf 878304193461829676) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768159698950) (lf 8412580081105698816040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1112510064977739808) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 810733705035423890) (lf 3162383) (lf 792723698934480932) (lf 810733705035423890)) (node (lf 12819243183) (lf 1144030866671910996) (lf 12819243183) (lf 12819243183)) (node (lf 16040714383) (lf 7822230230848925761582) (lf 16040714383) (lf 16040714383)) (node (lf 110016824881924623630630956) (lf 122052099571763) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 51129505521685) (lf 3342661) (lf 1062977062656868420) (lf 51129505521685)) (node (lf 134702322458773) (lf 6862945485923151052828) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967087323) (lf 9150666030031676768320) (lf 14967087323) (lf 14967087323)) (node (lf 70926083956785) (lf 8117360102938608271372) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88521357631641) (lf 878288798956634136) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362510365) (lf 9371909845535072895004) (lf 4362510365) (lf 4362510365)) (node (lf 8657838175) (lf 1062947927746248716) (lf 8657838175) (lf 8657838175)) (node (lf 2089207) (lf 8781442890692871716878) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2080497671) (lf 70926889525345) (lf 1062934181703188506) (lf 2080497671)) (node (lf 15637749925) (lf 954870335063883822) (lf 15637749925) (lf 15637749925)) (node (lf 1477237857751449668) (lf 7084333445201925619756) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 66527500754985) (lf 98418102403120) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429708439) (lf 3293467) (lf 1062939679261327396) (lf 14429708439)) (node (lf 1450033) (lf 1117018065000661092) (lf 1450033) (lf 1450033)) (node (lf 6241820693) (lf 8855301945472603127860) (lf 6241820693) (lf 6241820693)) (node (lf 9298240007368016167084) (lf 1062970470351863900) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 121506572181645) (lf 3293535) (lf 8781650087062056714310) (lf 121506572181645)) (node (lf 2023609) (lf 8264916049926136627228) (lf 2023609) (lf 2023609)) (node (lf 105180088500219139439820828) (lf 9298276022413756923988) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1153054011731837104) (lf 8560181039900245147660) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2617548835) (lf 878288799225069596) (lf 2617548835) (lf 2617548835)) (node (lf 4362592303) (lf 9372026939125384740892) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 78070694699022) (lf 141302345490593) (lf 141302345490593)) (node (lf 8523833451) (lf 990869989521752078) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1204359) (lf 139105067180253) (lf 738671707312914452) (lf 1204359)) (node (lf 125905424130211) (lf 878297595452440606) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362477601) (lf 9371954882630858309662) (lf 4362477601) (lf 4362477601)) (node (lf 57731139018789) (lf 81369229582356) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436219425) (lf 141304224751857) (lf 891800691847757856) (lf 5436219425)) (node (lf 3288702989) (lf 1144021519816441908) (lf 3288702989) (lf 3288702989)) (node (lf 6241787981) (lf 8855301941074556616748) (lf 6241787981) (lf 6241787981)) (node (lf 136905372803241) (lf 5369266227) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 85232590831888008332066826) (lf 3178801) (lf 1071953475720052784) (lf 85232590831888008332066826)) (node (lf 106114751783081) (lf 6641602569237720039448) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 9150539925943575281722) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140203773485231) (lf 6493920523659648335884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122606352326807) (lf 3285391) (lf 9445732885811436437596) (lf 122606352326807)) (node (lf 12416622761) (lf 8264952078723155656732) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 9150666050922397696102) (lf 69825498701915) (lf 69825498701915)) (node (lf 1859763) (lf 5903651735997144842254) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1171591) (lf 141304358985967) (lf 999880487445594132) (lf 1171591)) (node (lf 6912598055) (lf 878307491728326696) (lf 6912598055) (lf 6912598055)) (node (lf 1153027619828400288) (lf 9150395800859894513704) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099008066820260004) (lf 1112519960179884058) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 46732801187861) (lf 3162371) (lf 999887084515360800) (lf 46732801187861)) (node (lf 130303739076749) (lf 1080971125838446656) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465167) (lf 8486529189186280128556) (lf 5436465167) (lf 5436465167)) (node (lf 16846282987) (lf 135802974240838) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143888236565) (lf 3309885) (lf 1071965570347876420) (lf 18143888236565)) (node (lf 417827) (lf 6420178592157042720796) (lf 417827) (lf 417827)) (node (lf 991317) (lf 9372026955618059157562) (lf 991317) (lf 991317)) (node (lf 70926084202577) (lf 720652911562194956) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 8191210140077751713934) (lf 3391869) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004372998078618) (lf 9298023790048298139676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194702) (lf 1112485874379390988) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16712114357) (lf 6493992582353198022670) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 122891) (lf 70927023841393) (lf 8117360110635189665818) (lf 122891)) (node (lf 10920940892388331929636) (lf 1008913530458210348) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1035945575395639430) (lf 9298113868637915480104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 1112518861070893088) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 954862087519273109) (lf 3457297) (lf 8781442902787499622436) (lf 954862087519273109)) (node (lf 131403519221927) (lf 1080981571400237142) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965261) (lf 9298023799943902789678) (lf 7583965261) (lf 7583965261)) (node (lf 110016824881924623227781164) (lf 127555362160720) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 51129237020685) (lf 3195211) (lf 1153051255569743940) (lf 51129237020685)) (node (lf 9002839869819446395028) (lf 8412471988117571960860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070931) (lf 9372062987713613070400) (lf 14967070931) (lf 14967070931)) (node (lf 132507192107241) (lf 8781442889593360089100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123705863954585) (lf 878300893584719896) (lf 123705863954585) (lf 123705863954585)) (node (lf 8389140509) (lf 9298167905236374257692) (lf 8389140509) (lf 8389140509)) (node (lf 70925010329633) (lf 1112519959240359948) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658034793) (lf 999877188910612494) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 81605370723245044522893318) (lf 70926621089857) (lf 8560280126788628873242) (lf 81605370723245044522893318)) (node (lf 15637881001) (lf 1035935128356700206) (lf 15637881001) (lf 15637881001)) (node (lf 876623) (lf 9150368781461153497132) (lf 876623) (lf 876623)) (node (lf 62129454227497) (lf 1112497971423395888) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 18143619768341) (lf 3178785) (lf 96762392510512) (lf 18143619768341)) (node (lf 3288719401) (lf 1117019164512288870) (lf 3288719401) (lf 3288719401)) (node (lf 64327135043605) (lf 8412670159695316156468) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007367613317292) (lf 1071984262045827123) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 990878240020267148) (lf 3391845) (lf 9445795924111591833670) (lf 990878240020267148)) (node (lf 1564839) (lf 9297933718055750565916) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 9298167937122211463254) (lf 123709890978005) (lf 123709890978005)) (node (lf 958563) (lf 990868890010124300) (lf 958563) (lf 958563))) (node (node (lf 15235063971) (lf 878300893853155356) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 9297915704756752678942) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564941984) (lf 990890333842407438) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980599003) (lf 1071934784022380558) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1597587) (lf 139104664527069) (lf 792714903646765076) (lf 1597587)) (node (lf 99517413531813) (lf 963877533244899358) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 9298275992726942973982) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 107598382910851810972958756) (lf 1062947928283119636) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 5570207763) (lf 141304224686273) (lf 1044923081460056096) (lf 5570207763)) (node (lf 7315234853) (lf 1008913531397734458) (lf 7315234853) (lf 7315234853)) (node (lf 7315497029) (lf 8265096202707324796972) (lf 7315497029) (lf 7315497029)) (node (lf 1117020816129425576) (lf 120958292295748) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 87421711769747) (lf 3424565) (lf 8707854091473201627184) (lf 87421711769747)) (node (lf 132503030833321) (lf 7084360455804573614104) (lf 132503030833321) (lf 132503030833321)) (node (lf 712789) (lf 9150548933142830039098) (lf 712789) (lf 712789)) (node (lf 8855513644349823500462) (lf 8117234002149041668108) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87421577519247) (lf 3482023) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526425) (lf 7822257242551085383708) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701903) (lf 9372081032898448162936) (lf 69825498701903) (lf 69825498701903)) (node (lf 8389599349) (lf 693632413309550606) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 10134610055) (lf 141304358887615) (lf 1153002877057892372) (lf 10134610055)) (node (lf 15503532199) (lf 1026927928699289640) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 8264979106917989695528) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 98417028661280) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 1153009474127659040) (lf 83418980840616371454885892)) (node (lf 61027123601455) (lf 963886881576763476) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449862223) (lf 8855473077860397006892) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 1062958375723958342) (lf 1941613) (lf 1941613))) (node (node (lf 15944730714125) (lf 3408193) (lf 127550328799300) (lf 15944730714125)) (node (lf 1466531) (lf 8412426952121298173980) (lf 1466531) (lf 1466531)) (node (lf 794649) (lf 9298113881832055013440) (lf 794649) (lf 794649)) (node (lf 62129722695761) (lf 8781370831999322030092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6509830175) (lf 3408255) (lf 6509830175) (lf 6509830175)) (node (lf 8389140539) (lf 8412670146501176623132) (lf 8389140539) (lf 8389140539)) (node (lf 9371954918370892693662) (lf 1112497969007476748) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16443547861) (lf 8191093037137563779086) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 81000834017453136196747268) (lf 70927023808609) (lf 990876586591420442) (lf 81000834017453136196747268)) (node (lf 11342766245) (lf 1080971124496269356) (lf 11342766245) (lf 11342766245)) (node (lf 7047012421) (lf 9150611973642008690728) (lf 7047012421) (lf 7047012421)) (node (lf 62129454243941) (lf 98417297096740) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5838725143) (lf 3293461) (lf 1044925280483311652) (lf 5838725143)) (node (lf 11745419407) (lf 1026943873429831776) (lf 11745419407) (lf 11745419407)) (node (lf 14430150867) (lf 9298239972726016966702) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823949) (lf 135805524607056) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88521223397517) (lf 3178845) (lf 1062958370958999622) (lf 88521223397517)) (node (lf 417831) (lf 9297915703657241051164) (lf 417831) (lf 417831)) (node (lf 16846119067) (lf 9150548947436481200212) (lf 16846119067) (lf 16846119067)) (node (lf 132507192074417) (lf 999876089398984716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 123708011454621) (lf 963877532842246168) (lf 123708011454621) (lf 123708011454621)) (node (lf 8388976669) (lf 9150611967044938924060) (lf 8388976669) (lf 8388976669)) (node (lf 70925010313297) (lf 806234502782550030) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153058410315284712) (lf 1152999578522910734) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 113261375774854) (lf 116061638510497148122693696) (lf 738678305187987488) (lf 113261375774854)) (node (lf 15772016813) (lf 1144021519413788718) (lf 15772016813) (lf 15772016813)) (node (lf 1695949) (lf 7084360466799689891884) (lf 1695949) (lf 1695949)) (node (lf 8121098345) (lf 990888681219186736) (lf 8121098345) (lf 8121098345))) (node (node (lf 10330428900450345598996) (lf 3227941) (lf 1062946276330995760) (lf 10330428900450345598996)) (node (lf 7583703087) (lf 1135039060579942512) (lf 7583703087) (lf 7583703087)) (node (lf 120960574963860) (lf 8265105214304626065460) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129856897071) (lf 5903597691702104670220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 52229017165851) (lf 3359079) (lf 1071977664975962192) (lf 52229017165851)) (node (lf 2023591) (lf 7895990175650529263644) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 9298194964217533874272) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056437) (lf 1071933684510752780) (lf 2056437) (lf 2056437))) (node (node (lf 29140078370853) (lf 963877533110681628) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 9297942726354516951070) (lf 8523341855) (lf 8523341855)) (node (lf 6913040483) (lf 1044933529370951694) (lf 6913040483) (lf 6913040483)) (node (lf 17114816699) (lf 8781713106670514438158) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 286725) (lf 70926889492573) (lf 6493974571253223391252) (lf 286725)) (node (lf 88255274414894044227608610) (lf 1116999920441557020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 7822257243650597011486) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 1071955127135223822) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435940877) (lf 141304359002337) (lf 7305703374689027883040) (lf 5435940877)) (node (lf 128655344124076) (lf 1008913530995081268) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794255) (lf 9297969755648862617644) (lf 1794255) (lf 1794255)) (node (lf 128108608659625) (lf 1112516663121346608) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 101715631349909) (lf 3424553) (lf 8191246178216592326704) (lf 101715631349909)) (node (lf 62126769446953) (lf 1144052856904466556) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376054867) (lf 9372026952319524274228) (lf 6376054867) (lf 6376054867)) (node (lf 110621361578709332567638062) (lf 8117206980551277395980) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86441664369572614550798358) (lf 3195245) (lf 1153043558988234832) (lf 86441664369572614550798358)) (node (lf 8120639541) (lf 9150368772665060474908) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344076) (lf 9372063005305799114848) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4630618117) (lf 1139548161054703836) (lf 999880487445495828) (lf 4630618117)) (node (lf 1026915284316102818) (lf 1116999920575774750) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197695649) (lf 8412490009113151242280) (lf 141300197695649) (lf 141300197695649)) (node (lf 134706081112293) (lf 806241100657721370) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10403111059) (lf 141303419248833) (lf 8117459193125526880288) (lf 10403111059)) (node (lf 15906250925) (lf 1135014320964337722) (lf 15906250925) (lf 15906250925)) (node (lf 15906611405) (lf 8265105209906579554348) (lf 15906611405) (lf 15906611405)) (node (lf 7449960547) (lf 129754385449028) (lf 7449960547) (lf 7449960547))) (node (node (lf 120409073901723) (lf 3424567) (lf 8781695110963702595632) (lf 120409073901723)) (node (lf 1080961229026328744) (lf 8855392002071987912728) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510272537) (lf 9298167921729048674362) (lf 6510272537) (lf 6510272537)) (node (lf 62129856946281) (lf 693631313797922828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122606218043535) (lf 3408249) (lf 122606218043535) (lf 122606218043535)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 806225706555179020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389566549) (lf 7305631307199385174030) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11342651527) (lf 9445881521099734106334) (lf 720660608143589402) (lf 11342651527)) (node (lf 15503515783) (lf 1144021519011135528) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 9297996775047603634216) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 98417028759584) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117108525703317) (lf 3260685) (lf 9445732852826087604256) (lf 117108525703317)) (node (lf 91277957943850287122137102) (lf 1080980471888609364) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165199) (lf 9298276000423524368428) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930605) (lf 120952453726259) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6241361947) (lf 3227973) (lf 1062970465587003460) (lf 6241361947)) (node (lf 3557072917) (lf 6346436651858344083484) (lf 3557072917) (lf 3557072917)) (node (lf 6241869851) (lf 9371954901322555981888) (lf 6241869851) (lf 6241869851)) (node (lf 70926084153425) (lf 792710504794947596) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6509830169) (lf 3309953) (lf 6509830169) (lf 6509830169)) (node (lf 8389091373) (lf 8265105201110486532124) (lf 8389091373) (lf 8389091373)) (node (lf 70925010329693) (lf 999897532962947084) (lf 70925010329693) (lf 70925010329693)) (node (lf 1040503) (lf 8191147080333092323342) (lf 1040503) (lf 1040503)))) (node (node (node (lf 112161730035853) (lf 70926889590897) (lf 990876586591518746) (lf 112161730035853)) (node (lf 11879653541) (lf 878300895061114926) (lf 11879653541) (lf 11879653541)) (node (lf 7047094341) (lf 9372026945722454507560) (lf 7047094341) (lf 7047094341)) (node (lf 7584161895) (lf 990890335318802468) (lf 7584161895) (lf 7584161895))) (node (node (lf 10671546515) (lf 3195163) (lf 990882084149657636) (lf 10671546515)) (node (lf 131403384938639) (lf 1144037463741677664) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 9297996781644673400884) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 140749501890640) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88521223348365) (lf 3342685) (lf 8781641079862801956934) (lf 88521223348365)) (node (lf 1564857) (lf 7084324429206577840156) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 9298185950421209350228) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303419314353) (lf 891789697402585100) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1008911880453079192) (lf 1116999920173121560) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11658900736126092673052) (lf 9298194926834138529820) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 70925010214945) (lf 135799216046094) (lf 70925010214945) (lf 70925010214945)) (node (lf 2056315) (lf 8707754993589701623822) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 286739) (lf 114852675792889672658419804) (lf 8117288049742616723476) (lf 286739)) (node (lf 88255274414894044227608580) (lf 1144021518205829148) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 9298113863140357341214) (lf 17114325167) (lf 17114325167)) (node (lf 55531981545509) (lf 806241100255068180) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3288604685) (lf 141304358904033) (lf 8560081971703559094304) (lf 3288604685)) (node (lf 3288703013) (lf 1116999922052169780) (lf 3288703013) (lf 3288703013)) (node (lf 1925339) (lf 9297996777246626889772) (lf 1925339) (lf 1925339)) (node (lf 136905372803301) (lf 1112519961656279088) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1269787) (lf 3440943) (lf 999895880608383024) (lf 1269787)) (node (lf 97318524526761) (lf 6420178589958019465240) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976533143) (lf 9298023806540972556346) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735783) (lf 8781289767206029213708) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 105014166282395) (lf 3342701) (lf 1071986461069115472) (lf 105014166282395)) (node (lf 8120639529) (lf 7084360458003596869660) (lf 8120639529) (lf 8120639529)) (node (lf 9298154428528259072156) (lf 9150666049822886068324) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2056403) (lf 666610815545278478) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1105927) (lf 115457138711704186634747966) (lf 8191246162823429537812) (lf 1105927)) (node (lf 1368103) (lf 878297596123529256) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119008) (lf 6862999535715749363752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008067021611234) (lf 135800021450778) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 29139004497941) (lf 9482770506746634698944) (lf 8781541979780278698016) (lf 29139004497941)) (node (lf 97318390243469) (lf 1008913531800387648) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 8855446056262632734764) (lf 5436465223) (lf 5436465223)) (node (lf 16846266603) (lf 135805658841156) (lf 16846266603) (lf 16846266603))) (node (node (lf 981886983818403986) (lf 3440955) (lf 999907975236206660) (lf 981886983818403986)) (node (lf 1466419) (lf 9150593950447406153752) (lf 1466419) (lf 1466419)) (node (lf 794709) (lf 8855473085556978401338) (lf 794709) (lf 794709)) (node (lf 70926084202601) (lf 6493974566855176880140) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325083) (lf 8486367050803601473564) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612375) (lf 1112477078286237708) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980582645) (lf 8560009904213916385294) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 11275534470) (lf 9408965512754617893054) (lf 792718201376342042) (lf 11275534470)) (node (lf 31339370061861) (lf 878307491996762156) (lf 31339370061861) (lf 31339370061861)) (node (lf 127008023044231) (lf 8486367057400671240232) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407143297191) (lf 1112511164489383968) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954848893111279762) (lf 3211535) (lf 792723699739787300) (lf 954848893111279762)) (node (lf 11879702671) (lf 1008923977362178134) (lf 11879702671) (lf 11879702671)) (node (lf 1071978770998018190) (lf 8264979110216524578862) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 110016382146554406048989228) (lf 122057803939920) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2214830093) (lf 3162439) (lf 1071984262045827140) (lf 2214830093)) (node (lf 828761849185206420) (lf 7084306414808068325404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832853203) (lf 9298239982621621616704) (lf 14832853203) (lf 14832853203)) (node (lf 111225898279995991999184944) (lf 8191147079233580695564) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 106113677910173) (lf 878294296514854936) (lf 106113677910173) (lf 106113677910173)) (node (lf 8389140533) (lf 8412724189696705167388) (lf 8389140533) (lf 8389140533)) (node (lf 6510338081) (lf 1112518859728715788) (lf 6510338081) (lf 6510338081)) (node (lf 2023655) (lf 891790796243107854) (lf 2023655) (lf 2023655)))) (node (node (node (lf 3154370575) (lf 70926889525313) (lf 1071941381092147226) (lf 3154370575)) (node (lf 12416589993) (lf 963877534318641198) (lf 12416589993) (lf 12416589993)) (node (lf 647245) (lf 7822203208151649861676) (lf 647245) (lf 647245)) (node (lf 7047274537) (lf 135801497747504) (lf 7047274537) (lf 7047274537))) (node (node (lf 14429642887) (lf 3326235) (lf 1071946878650286116) (lf 14429642887)) (node (lf 26941189365801) (lf 1135032463510175844) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704818709) (lf 9298023803242437673012) (lf 5704818709) (lf 5704818709)) (node (lf 8855504637150434525356) (lf 1071977664975962163) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 720662262378037388) (lf 3318163) (lf 8707908146763358076998) (lf 720662262378037388)) (node (lf 1564851) (lf 8412490002516081475612) (lf 1564851) (lf 1564851)) (node (lf 105181121531399715726917660) (lf 9372081013107238862932) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153054011731804336) (lf 8707754992490189996044) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6644080675) (lf 878294296783290396) (lf 6644080675) (lf 6644080675)) (node (lf 4362592287) (lf 9298275991627431346204) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474209) (lf 98415820800014) (lf 141302345474209) (lf 141302345474209)) (node (lf 8523833403) (lf 999877188910710798) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335431) (lf 141304224719085) (lf 738671708118220820) (lf 1335431)) (node (lf 99517413499043) (lf 878300893987373086) (lf 99517413499043) (lf 99517413499043)) (node (lf 8657575985) (lf 8855473070163815612446) (lf 8657575985) (lf 8657575985)) (node (lf 59930162274341) (lf 98416223453204) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1225023082331373580) (lf 141304224751841) (lf 87966299488288) (lf 1225023082331373580)) (node (lf 7315267629) (lf 878307492936286266) (lf 7315267629) (lf 7315267629)) (node (lf 7315529805) (lf 9150449846254446313516) (lf 7315529805) (lf 7315529805)) (node (lf 1117024664621465828) (lf 12013142084) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 85232590957989897477251082) (lf 3211569) (lf 1153018270220681264) (lf 85232590957989897477251082)) (node (lf 132503030849705) (lf 8264916047727113371672) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553853078) (lf 9298113878533520130106) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140203773452463) (lf 666609715228344332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 105014166282383) (lf 3309935) (lf 8781713156148537688168) (lf 105014166282383)) (node (lf 12416622745) (lf 9297969746852769595420) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034719) (lf 9298276037806919712880) (lf 53332690034719) (lf 53332690034719)) (node (lf 1728691) (lf 6493947546356924235790) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1237127) (lf 141304358985951) (lf 1044916484390387732) (lf 1237127)) (node (lf 11342766243) (lf 954870334661230632) (lf 11342766243) (lf 11342766243)) (node (lf 1597507) (lf 9297969753449839362088) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611172) (lf 792721498770374688) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 83417800140907063963435012) (lf 3260675) (lf 1044923081460154400) (lf 83417800140907063963435012)) (node (lf 1062946280693858444) (lf 1116999922857476160) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 8855464070661142249516) (lf 6375989319) (lf 6375989319)) (node (lf 1958123) (lf 990900781685899334) (lf 1958123) (lf 1958123))) (node (node (lf 18143888236557) (lf 3326269) (lf 1153030364848504900) (lf 18143888236557)) (node (lf 417811) (lf 7822131141761518780444) (lf 417811) (lf 417811)) (node (lf 696345) (lf 9298276008120105762874) (lf 696345) (lf 696345)) (node (lf 70926084202545) (lf 8117288045344570212364) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (node (lf 4362559541) (lf 9371810766343270563868) (lf 4362559541) (lf 4362559541)) (node (lf 8265145767599913156766) (lf 98415686483980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980549861) (lf 738668408778031118) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 221195) (lf 70927023841377) (lf 8191147086930162090010) (lf 221195)) (node (lf 10920940896786378440740) (lf 1026927928967725100) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486466157489704943750) (lf 9298167911833444024360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 1071944679626792992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 3178773) (lf 891802890871013412) (lf 1237015)) (node (lf 105015240155279) (lf 1117010368419266646) (lf 105015240155279) (lf 105015240155279)) (node (lf 794705) (lf 8412670156396781273134) (lf 794705) (lf 794705)) (node (lf 132507057873125) (lf 127551335628880) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 6241361941) (lf 3260747) (lf 990900775847329862) (lf 6241361941)) (node (lf 1098977826827436180) (lf 8486258964412544385052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16846151899) (lf 9372081002112122585152) (lf 16846151899) (lf 16846151899)) (node (lf 141303419363565) (lf 891789696731480076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 123708011454623) (lf 878304192119652376) (lf 123708011454623) (lf 123708011454623)) (node (lf 3557138461) (lf 9371954881531346681884) (lf 3557138461) (lf 3557138461)) (node (lf 6510321745) (lf 806225706689396750) (lf 6510321745) (lf 6510321745)) (node (lf 113643749955258445950943288) (lf 1044913185855406094) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 96217938911367) (lf 70926620958785) (lf 6493992592248802672672) (lf 96217938911367)) (node (lf 8560118009301034123428) (lf 1080971124630487086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 647179) (lf 9297942734051098345516) (lf 647179) (lf 647179)) (node (lf 8121032805) (lf 96762392371248) (lf 8121032805) (lf 8121032805))) (node (node (lf 1677910037) (lf 3211553) (lf 990888681219326000) (lf 1677910037)) (node (lf 62125695688745) (lf 1135033563021803622) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785941) (lf 8855392017465150701620) (lf 121510330785941) (lf 121510330785941)) (node (lf 1957999) (lf 1071986461069115443) (lf 1957999) (lf 1957999))) (node (node (lf 990879889489035404) (lf 3424613) (lf 999920069864292432) (lf 990879889489035404)) (node (lf 1564823) (lf 9371720694350722990108) (lf 1564823) (lf 1564823)) (node (lf 123709890977949) (lf 9372026971011221946454) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007715) (lf 999876089399083020) (lf 1007715) (lf 1007715))) (node (node (lf 1368227) (lf 878304192388087836) (lf 1368227) (lf 1368227)) (node (lf 8523341883) (lf 7895981169550786134046) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 1112510063769780238) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980598971) (lf 1152999578523009038) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1597603) (lf 9445872513900345131228) (lf 8117360107336654782484) (lf 1597603)) (node (lf 125905692598437) (lf 1008913529518686238) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691323553) (lf 6641602578033813061672) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678058756990325784612) (lf 1112518860265586708) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1812127763) (lf 141304224555201) (lf 1062937480237973536) (lf 1812127763)) (node (lf 59926403915789) (lf 1026927929907249210) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167947789) (lf 8412670155297269645356) (lf 5167947789) (lf 5167947789)) (node (lf 1117024664621465768) (lf 135804450734148) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 102815008792731) (lf 3473717) (lf 8781641067768174051376) (lf 102815008792731)) (node (lf 132504104607917) (lf 9150395792063801491480) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120885333) (lf 8412724206189379584058) (lf 8120885333) (lf 8120885333)) (node (lf 9372026984762365821102) (lf 8191020978444014092300) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606218076311) (lf 3359091) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711688377) (lf 8264979100320919928860) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 135799215906830) (lf 69825498701855) (lf 69825498701855)) (node (lf 8121131109) (lf 8117261024846317568014) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11208351879) (lf 141304358756543) (lf 8707854076080038838292) (lf 11208351879)) (node (lf 11745419427) (lf 1035935127954047016) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 8412553059507934543912) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 135800424005664) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 83418980840616371656237060) (lf 3490055) (lf 8191345248612301635616) (lf 83418980840616371656237060)) (node (lf 61026184060943) (lf 1008922877850550356) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 9150620983040286703660) (lf 6375989263) (lf 6375989263)) (node (lf 62129722712165) (lf 1112518863621029958) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1946378261) (lf 3440961) (lf 129749620490308) (lf 1946378261)) (node (lf 1466515) (lf 8855148809891132719132) (lf 1466515) (lf 1466515)) (node (lf 8120967193) (lf 9298122889031309770816) (lf 8120967193) (lf 8120967193)) (node (lf 62129722695729) (lf 6493992581253686394892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2214830105) (lf 3441023) (lf 2214830105) (lf 2214830105)) (node (lf 3959857197) (lf 8855392004271011168284) (lf 3959857197) (lf 3959857197)) (node (lf 9371950412022486253726) (lf 98415686582284) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16443547829) (lf 792711604306575374) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 112711552966797) (lf 70927023808577) (lf 1044919782925172762) (lf 112711552966797)) (node (lf 11879653543) (lf 1116999921515298860) (lf 11879653543) (lf 11879653543)) (node (lf 663623) (lf 8855473075661373751336) (lf 663623) (lf 663623)) (node (lf 66527500755045) (lf 135800692441124) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10268893331) (lf 3326229) (lf 1062939679261229092) (lf 10268893331)) (node (lf 16040452263) (lf 1035951072684589152) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 9372026949020989390894) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823917) (lf 130849266335795) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121506840682651) (lf 3195229) (lf 1071965570347958342) (lf 121506840682651)) (node (lf 417815) (lf 9371702679952213475356) (lf 417815) (lf 417815)) (node (lf 1810525) (lf 8855446078252865290324) (lf 1810525) (lf 1810525)) (node (lf 141303419363505) (lf 1044912086343778316) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 123708011454617) (lf 1008913529116033048) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658630516849915559964) (lf 9298185919634883772444) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 53332555735073) (lf 792711603165724686) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445854497302812360888) (lf 891790796914212878) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 113261375897743) (lf 116061638510494949099438144) (lf 8191093047033168429088) (lf 113261375897743)) (node (lf 12550774947) (lf 878304193998700596) (lf 12550774947) (lf 12550774947)) (node (lf 1679555) (lf 7822230229749414133804) (lf 1679555) (lf 1679555)) (node (lf 66528037642281) (lf 990890336124108848) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 88520954929301) (lf 3260709) (lf 1071953475719954480) (lf 88520954929301)) (node (lf 3288703017) (lf 1144046255204073539) (lf 3288703017) (lf 3288703017)) (node (lf 134154714497172) (lf 8855446060660679245876) (lf 134154714497172) (lf 134154714497172)) (node (lf 69826572574767) (lf 6493893502061884063756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 52229017165839) (lf 3424615) (lf 1153042459476590672) (lf 52229017165839)) (node (lf 9076653869361316282518) (lf 8264925057125391384604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 9150666047623862812768) (lf 139103322218709) (lf 139103322218709)) (node (lf 2007267) (lf 1152998479011381260) (lf 2007267) (lf 2007267))) (node (node (lf 55528357437477) (lf 1008913529384468508) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 7084360459103108497438) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1112516660839645198) (lf 15504023779) (lf 15504023779)) (node (lf 16846119099) (lf 6493947549655459119124) (lf 16846119099) (lf 16846119099)))))) (node (node (node (node (node (lf 155655) (lf 8658067565) (lf 720657308803399700) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1134992876326060043) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 8264979101420431556638) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 1153019920428040206) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288604687) (lf 141304359002305) (lf 792721500716531744) (lf 3288604687)) (node (lf 128655344107682) (lf 1026927929504596020) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925327) (lf 7084387488397454164012) (lf 1925327) (lf 1925327)) (node (lf 136905372803303) (lf 1062947930162167856) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12416393365) (lf 3457321) (lf 8560181059691454447664) (lf 12416393365)) (node (lf 7583703081) (lf 6641530511643681980440) (lf 7583703081) (lf 7583703081)) (node (lf 6376054855) (lf 9372062981116543303732) (lf 6376054855) (lf 6376054855)) (node (lf 110621361578709332299202606) (lf 8190993956846249820172) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86441664369572614550765582) (lf 3244397) (lf 1062977062656868432) (lf 86441664369572614550765582)) (node (lf 4362543145) (lf 9297942725255005323292) (lf 4362543145) (lf 4362543145)) (node (lf 8265136760400524181660) (lf 9372081019704308629600) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023635) (lf 6493920524759159963662) (lf 2023635) (lf 2023635)))) (node (node (node (lf 2483200005) (lf 1153060609204256988) (lf 1044916484390289428) (lf 2483200005)) (node (lf 1026919682362613922) (lf 1135014319085289502) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197630113) (lf 8486276985408123666472) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307766132901) (lf 135800021352474) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161240211) (lf 9482770506747171700960) (lf 8191246169420499304480) (lf 14161240211)) (node (lf 11611185293) (lf 1144021520219095098) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 8855401020266358947884) (lf 14832738445) (lf 14832738445)) (node (lf 8255299691) (lf 135805524607044) (lf 8255299691) (lf 8255299691))) (node (node (lf 837756402579759250) (lf 3473719) (lf 8781713125362212110384) (lf 837756402579759250)) (node (lf 1080969475564880044) (lf 9150539907251877609496) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 991319) (lf 9371954898024021098554) (lf 991319) (lf 991319)) (node (lf 70926084202605) (lf 8117261023746805940236) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122608365592719) (lf 3424633) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341787) (lf 7822284264148849655836) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862871) (lf 806229005090111500) (lf 140202833862871) (lf 140202833862871)) (node (lf 7852564565) (lf 720654011073822734) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 11275534470) (lf 9445881521099734106302) (lf 8117288053041151606810) (lf 11275534470)) (node (lf 8486285992611741450374) (lf 878297596391964716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6912925767) (lf 7822284270745919422504) (lf 6912925767) (lf 6912925767)) (node (lf 128108608413863) (lf 87968916832288) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136316053) (lf 3293453) (lf 8707908125872637149216) (lf 117110136316053)) (node (lf 11142328850567594819598) (lf 1117009268907638868) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040845519) (lf 9372062976718496792620) (lf 16040845519) (lf 16040845519)) (node (lf 68726792429613) (lf 120958292295760) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18143888187405) (lf 3260741) (lf 1153042459476590660) (lf 18143888187405)) (node (lf 93091568007182266614972436) (lf 6420223628153316507676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255168603) (lf 9298194946625347829824) (lf 8255168603) (lf 8255168603)) (node (lf 70926084153393) (lf 7305703363693911605260) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6510092321) (lf 107214463729675) (lf 6510092321) (lf 6510092321)) (node (lf 8389091357) (lf 8855401011470265925660) (lf 8389091357) (lf 8389091357)) (node (lf 53332690051105) (lf 1112511163147206668) (lf 53332690051105) (lf 53332690051105)) (node (lf 974951) (lf 8560081961807954444302) (lf 974951) (lf 974951)))) (node (node (node (lf 112161730035853) (lf 70926889590881) (lf 999883785980477466) (lf 112161730035853)) (node (lf 128104984289445) (lf 878304193596047406) (lf 128104984289445) (lf 128104984289445)) (node (lf 860229) (lf 9298275998224501112872) (lf 860229) (lf 860229)) (node (lf 62129454243881) (lf 1062947929356861476) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14429642899) (lf 3244315) (lf 999889283538616356) (lf 14429642899)) (node (lf 131404458745999) (lf 1035953271707844708) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 7822284277342989189172) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127590573) (lf 140754065293392) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506840682645) (lf 3162463) (lf 9445723866517553774662) (lf 121506840682645)) (node (lf 1515687) (lf 7822194192156302082076) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 9150666041026793046100) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153054011731837160) (lf 8117459182130410602508) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1008911880453062808) (lf 1135014318682636312) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1564735) (lf 9150666010240467468316) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 891811142040076302) (lf 141302345490653) (lf 141302345490653)) (node (lf 8523849851) (lf 8781541969884674048014) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 548883) (lf 141304224768237) (lf 8191075026037589147668) (lf 548883)) (node (lf 95119098552483) (lf 878294296917508126) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 8855446048566051340318) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971973) (lf 98416223354900) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 5436088333) (lf 141304358904001) (lf 8707655924293503942688) (lf 5436088333)) (node (lf 26941055082509) (lf 1135006070465912884) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398220994) (lf 7896071249239915102252) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132506789388457) (lf 108863664209988) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 32437673631771) (lf 3457327) (lf 1044931877553176624) (lf 32437673631771)) (node (lf 106114751783085) (lf 6641584554839210524696) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951430) (lf 8265096210403906191418) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192058031) (lf 5682263784414951669772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122606352326811) (lf 3162479) (lf 1153051255569743952) (lf 122606352326811)) (node (lf 8120639513) (lf 7822230220953321111580) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976408625308) (lf 9298240002412830916708) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056371) (lf 8117234003248553295886) (lf 2056371) (lf 2056371)))) (node (node (node (lf 4764852231) (lf 115457138711704186634616894) (lf 8781541973183208931348) (lf 4764852231)) (node (lf 3154452519) (lf 878300894658461736) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231053472) (lf 7084360464600666636328) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1062977070778040484) (lf 1112516661644951578) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 46731190542357) (lf 9482770504547611443392) (lf 9445624766435030515744) (lf 46731190542357)) (node (lf 130304007577765) (lf 1026927930309902400) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 9298167914032467279916) (lf 6376005711) (lf 6376005711)) (node (lf 1941739) (lf 108857020432435) (lf 1941739) (lf 1941739))) (node (node (lf 981886983952621714) (lf 3178813) (lf 1044943972181000260) (lf 981886983952621714)) (node (lf 434227) (lf 9372026936926361485336) (lf 434227) (lf 434227)) (node (lf 8120967253) (lf 9298194943326812946490) (lf 8120967253) (lf 8120967253)) (node (lf 62129856913489) (lf 720652910756888588) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140627843104910) (lf 3187075) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16845889723) (lf 8855301932278463594524) (lf 16845889723) (lf 16845889723)) (node (lf 122610245099679) (lf 806234502648332300) (lf 122610245099679) (lf 122610245099679)) (node (lf 16712114405) (lf 8707583856803861233678) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1376408) (lf 2105473) (lf 7305703371390492999706) (lf 1376408)) (node (lf 57727649128485) (lf 954870334929666092) (lf 57727649128485) (lf 57727649128485)) (node (lf 963883583311200390) (lf 9150449844055423057960) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266394310) (lf 1044923081459916832) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 954862087250813074) (lf 3260687) (lf 8191147092427720228900) (lf 954862087250813074)) (node (lf 16040468655) (lf 1026938375871692886) (lf 16040468655) (lf 16040468655)) (node (lf 6510223439) (lf 9150422825756193669166) (lf 6510223439) (lf 6510223439)) (node (lf 110016824881924623630434348) (lf 135804584968272) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 6241394717) (lf 3408201) (lf 1153049056546455620) (lf 6241394717)) (node (lf 1098979476296319140) (lf 7822176177757792567324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846135515) (lf 9372026958916594040896) (lf 16846135515) (lf 16846135515)) (node (lf 111225898279995991730552880) (lf 8560081960708442816524) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 123705863954589) (lf 878296495538143256) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362444829) (lf 8855446047466539712540) (lf 4362444829) (lf 4362444829)) (node (lf 70925010329681) (lf 1071933684510515212) (lf 70925010329681) (lf 70925010329681)) (node (lf 2023639) (lf 78070694838286) (lf 2023639) (lf 2023639)))) (node (node (node (lf 5301854223) (lf 70926889394241) (lf 1153006175592775706) (lf 5301854223)) (node (lf 128105521225897) (lf 1008913530592428078) (lf 128105521225897) (lf 128105521225897)) (node (lf 876621) (lf 8412499018511429255212) (lf 876621) (lf 876621)) (node (lf 66528037642341) (lf 891809487940640816) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7895918115861830975622) (lf 3440927) (lf 1153011673150914596) (lf 7895918115861830975622)) (node (lf 3288719405) (lf 1144039662764933220) (lf 3288719405) (lf 3288719405)) (node (lf 7852433429) (lf 9371810779537410097204) (lf 7852433429) (lf 7852433429)) (node (lf 9298240007368015970476) (lf 1112519964609069148) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 990879889489084564) (lf 3342687) (lf 8781695123058330501190) (lf 990879889489084564)) (node (lf 1466535) (lf 8855211860285916020764) (lf 1466535) (lf 1466535)) (node (lf 105181121517887267174711324) (lf 8855446079352376918102) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1153054011597586608) (lf 8781541968785162420236) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 11208532131) (lf 878296495806578716) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 9372062967922403770396) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 78073312182286) (lf 140752589668572) (lf 140752589668572)) (node (lf 17114833147) (lf 1044913185855504398) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597575) (lf 141304224719069) (lf 792714902841458708) (lf 1597575)) (node (lf 125905692565667) (lf 878307491057238046) (lf 125905692565667) (lf 125905692565667)) (node (lf 8657575969) (lf 9298239963929923944478) (lf 8657575969) (lf 8657575969)) (node (lf 64328208785445) (lf 135799618797588) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1204243) (lf 141304224751809) (lf 990879885126303776) (lf 1204243)) (node (lf 59926672416781) (lf 954870335869190202) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448781) (lf 9298023798844391161900) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052579048063144) (lf 7986610244) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 85232590957988797898440714) (lf 3309873) (lf 8191345257408394657840) (lf 85232590957988797898440714)) (node (lf 132504104607919) (lf 8412490000317058220056) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 9371900854828492554298) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372026984762366017742) (lf 7305577262904345001996) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 122606352326799) (lf 3441009) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622837) (lf 9371756723147742019612) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 9372063014101892137072) (lf 69825498701911) (lf 69825498701911)) (node (lf 9224480056518695862450) (lf 693632412504244238) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1368199) (lf 141304358985919) (lf 1062930883168305172) (lf 1368199)) (node (lf 11745435815) (lf 963877533915988008) (lf 11745435815) (lf 11745435815)) (node (lf 565315) (lf 7084387486198430908456) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 806241101060374560) (lf 1892455) (lf 1892455))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 1062937480238071840) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9150611975841031946284) (lf 7449731143) (lf 7449731143)) (node (lf 1925347) (lf 1112510067527876678) (lf 1925347) (lf 1925347))) (node (node (lf 2214830107) (lf 3350935) (lf 120952453726276) (lf 2214830107)) (node (lf 1482931) (lf 7895918118056491204636) (lf 1482931) (lf 1482931)) (node (lf 8120868889) (lf 8265096213702441074752) (lf 8120868889) (lf 8120868889)) (node (lf 62129856716849) (lf 8191075021639542636556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214846493) (lf 3359103) (lf 2214846493) (lf 2214846493)) (node (lf 4362559533) (lf 7896161312436369653788) (lf 4362559533) (lf 4362559533)) (node (lf 9371954918371161194654) (lf 135799081828364) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980549845) (lf 7305649321597894688782) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1155085) (lf 70927023841345) (lf 891797393312874522) (lf 1155085)) (node (lf 10920940896786848227366) (lf 1035935128222482476) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436399685) (lf 8486529186987256873000) (lf 5436399685) (lf 5436399685)) (node (lf 9076870067985174806694) (lf 792723697793630244) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2080579607) (lf 3227925) (lf 90165322743844) (lf 2080579607)) (node (lf 131404458762415) (lf 1135024766928781398) (lf 131404458762415) (lf 131404458762415)) (node (lf 925777) (lf 9298113871936450363438) (lf 925777) (lf 925777)) (node (lf 139104396091627) (lf 135805256138832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6241361933) (lf 3293515) (lf 999907975236288582) (lf 6241361933)) (node (lf 466995) (lf 8855193845887406506012) (lf 466995) (lf 466995)) (node (lf 14967070875) (lf 8265105231896812109908) (lf 14967070875) (lf 14967070875)) (node (lf 132507192107185) (lf 76971183210508) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 106113677893785) (lf 878307490654584856) (lf 106113677893785) (lf 106113677893785)) (node (lf 8389042221) (lf 8486529180390187106332) (lf 8389042221) (lf 8389042221)) (node (lf 8657838173) (lf 720654009127665678) (lf 8657838173) (lf 8657838173)) (node (lf 141303956283625) (lf 1062927584633323534) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 95668115988614) (lf 70926084087873) (lf 738678304382681120) (lf 95668115988614)) (node (lf 11745468579) (lf 1116999921649516590) (lf 11745468579) (lf 11745468579)) (node (lf 876635) (lf 9371729710346070769708) (lf 876635) (lf 876635)) (node (lf 66527500738601) (lf 98418102501424) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 31338296188949) (lf 3244321) (lf 999895880608284720) (lf 31338296188949)) (node (lf 4362477615) (lf 1144040762276560998) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206549) (lf 9298113875234985246772) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826572574827) (lf 1153051258992459884) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302559) (lf 3457381) (lf 1044956066809086032) (lf 1302559)) (node (lf 2023615) (lf 6862972507520915324956) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 9298185957018279116896) (lf 139103053766869) (lf 139103053766869)) (node (lf 111830139851395718072385586) (lf 1044912086343876620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1859747) (lf 878307490923020316) (lf 1859747) (lf 1859747)) (node (lf 4228243487) (lf 8264916051025648255006) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668512) (lf 1112511163281424398) (lf 140752589668512) (lf 140752589668512)) (node (lf 17114816747) (lf 8707854072781503954958) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 106663500726406) (lf 1153060609606975724) (lf 891794094777991188) (lf 106663500726406)) (node (lf 125906229469349) (lf 1026927928028200990) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744817) (lf 6862963506918730334248) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304034852) (lf 1071938082557026324) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 10134659219) (lf 141303956250849) (lf 1071944679626932256) (lf 10134659219)) (node (lf 7315234829) (lf 1035935129162006586) (lf 7315234829) (lf 7315234829)) (node (lf 7315628109) (lf 8855392013067104190508) (lf 7315628109) (lf 7315628109)) (node (lf 1117024664621449384) (lf 135804584968260) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 120407194837147) (lf 3506485) (lf 8560289146082511536176) (lf 120407194837147)) (node (lf 132504104607913) (lf 7896161310237346398232) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839167513) (lf 8486511182484352008250) (lf 5839167513) (lf 5839167513)) (node (lf 9372026984762097385646) (lf 5903651734897633214476) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 105014032031887) (lf 3391859) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416524441) (lf 8412553052910864777244) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 135801497608240) (lf 69825364418591) (lf 69825364418591)) (node (lf 8121131093) (lf 6051252710184853962766) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13355835527) (lf 140204578824415) (lf 6493974574551758274586) (lf 13355835527)) (node (lf 15503515811) (lf 1080971124227833896) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 8486340035802906968104) (lf 1859779) (lf 1859779)) (node (lf 131407277777123) (lf 891811143248035872) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516071190675) (lf 3178765) (lf 8560280130087163756576) (lf 99516071190675)) (node (lf 61026049777679) (lf 1026937276360065108) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 9371981911925203976236) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478821) (lf 1071965570347876403) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51129237069845) (lf 3522881) (lf 130849266335812) (lf 51129237069845)) (node (lf 1482805) (lf 9150296715071022415900) (lf 1482805) (lf 1482805)) (node (lf 991257) (lf 8855446067257749012544) (lf 991257) (lf 991257)) (node (lf 70926084186193) (lf 738667309266403340) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 4362346525) (lf 3473791) (lf 4362346525) (lf 4362346525)) (node (lf 3959857181) (lf 9150539909450900865052) (lf 3959857181) (lf 3959857181)) (node (lf 1843297) (lf 135799081926668) (lf 1843297) (lf 1843297)) (node (lf 16443416757) (lf 7305703364793423233038) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11544002701) (lf 70927023743073) (lf 1062934181703090202) (lf 11544002701)) (node (lf 128104984289447) (lf 1135001672419401772) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047094343) (lf 9150620980841263448104) (lf 7047094343) (lf 7047094343)) (node (lf 7047274597) (lf 90165322604580) (lf 7047274597) (lf 7047274597))) (node (node (lf 10671562903) (lf 3375385) (lf 891802891542118436) (lf 10671562903)) (node (lf 12819226767) (lf 1080987068958376032) (lf 12819226767) (lf 12819226767)) (node (lf 14698602707) (lf 7084387492795500675124) (lf 14698602707) (lf 14698602707)) (node (lf 139104396091597) (lf 130853897093200) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86322065875085) (lf 3244381) (lf 1153030364848586822) (lf 86322065875085)) (node (lf 319511) (lf 6420241642551826022428) (lf 319511) (lf 319511)) (node (lf 68725718605853) (lf 9150593983432754987092) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303419347177) (lf 1062926485121695756) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 864779649745649816) (lf 1026927927625547800) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11658900736126495391788) (lf 9371972895929856196636) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 70925010313249) (lf 806241099852414990) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153058410315284664) (lf 8117459183229922230286) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 927837191354310790) (lf 116061638501487749844697152) (lf 8560027928508030550048) (lf 927837191354310790)) (node (lf 15772000419) (lf 878307492533633076) (lf 15772000419) (lf 15772000419)) (node (lf 1794253) (lf 8264952087519248678956) (lf 1794253) (lf 1794253)) (node (lf 7584161833) (lf 999895880608145456) (lf 7584161833) (lf 7584161833))) (node (node (lf 10268893333) (lf 3309861) (lf 1153018270220582960) (lf 10268893333)) (node (lf 4362477613) (lf 1144046259834699888) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 9298167918430513791028) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 61030076833839) (lf 639588117464072204) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 52228882915351) (lf 3457383) (lf 1044957166320730192) (lf 52228882915351)) (node (lf 1515577) (lf 8412499009715336232988) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 9298240000213807661152) (lf 123709890928797) (lf 123709890928797)) (node (lf 2007251) (lf 8191345237617185357836) (lf 2007251) (lf 2007251))) (node (node (lf 55528894308389) (lf 1026927927893983260) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 7822230222052832739358) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 1062947927880466446) (lf 15772459235) (lf 15772459235)) (node (lf 9372081034554964132026) (lf 693635711039127572) (lf 9372081034554964132026) (lf 9372081034554964132026)))))) (node (node (node (node (node (lf 286727) (lf 8658067549) (lf 7305631310497920057364) (lf 286727)) (node (lf 88255274414891845003001860) (lf 1134992876326379548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 9298023791147809767454) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 806229005626982420) (lf 1876069) (lf 1876069))) (node (node (lf 5436088335) (lf 141304358969569) (lf 8117360113933724549152) (lf 5436088335)) (node (lf 128655344124066) (lf 1035935128759353396) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794243) (lf 8264979109117012951084) (lf 1794243) (lf 1794243)) (node (lf 132506789404841) (lf 1071953475719815216) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12416458905) (lf 3506473) (lf 8781541988576371720240) (lf 12416458905)) (node (lf 7583834161) (lf 7822122132363240767512) (lf 7583834161) (lf 7583834161)) (node (lf 122609976631495) (lf 8265006138411358617658) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192090855) (lf 8559928838321111941132) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88521357615255) (lf 3260781) (lf 1071984262045827152) (lf 88521357615255)) (node (lf 4362543129) (lf 9371729701549977747484) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344028) (lf 8855473108646722584676) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023603) (lf 666610814739972110) (lf 2023603) (lf 2023603)))) (node (node (node (lf 4630683653) (lf 2089087) (lf 1062930883168206868) (lf 4630683653)) (node (lf 1026919682631049378) (lf 1144021518340046878) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 869299194036617376) (lf 8855211866882985787432) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134705812644005) (lf 84667764465690) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7748434236364146507923) (lf 9482770506747171700928) (lf 8560181050895361425440) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 954870336271843392) (lf 15906218149) (lf 15906218149)) (node (lf 15906480269) (lf 9371909854331165917228) (lf 15906480269) (lf 15906480269)) (node (lf 16040960235) (lf 130849266237491) (lf 16040960235) (lf 16040960235))) (node (node (lf 981871590655615122) (lf 3359035) (lf 108857020432452) (lf 981871590655615122)) (node (lf 1080969475564880040) (lf 8265105198911463276568) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 712729) (lf 8486529196882861523002) (lf 712729) (lf 712729)) (node (lf 62129856946257) (lf 8191048000041778364428) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7010483411371519295630) (lf 3449251) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8254873627) (lf 7896071240443822080028) (lf 8254873627) (lf 8254873627)) (node (lf 123710025162911) (lf 1112473779751305228) (lf 123710025162911) (lf 123710025162911)) (node (lf 7852564533) (lf 8117288046444081840142) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1245318) (lf 9445881521099733975230) (lf 8560009910810986151962) (lf 1245318)) (node (lf 1384489) (lf 878300894926897196) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 8265006128515753967656) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526599) (lf 135800424103968) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136348821) (lf 3326221) (lf 8781713116566119088160) (lf 117110136348821)) (node (lf 11879702695) (lf 1135023667417153620) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 9372080991117006307372) (lf 14966972559) (lf 14966972559)) (node (lf 110016824881924623630630988) (lf 135804450734160) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2214830101) (lf 3293509) (lf 1062971565098647620) (lf 2214830101)) (node (lf 101716973625493) (lf 6641584557038233780252) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087579) (lf 9371981922920320254016) (lf 6376087579) (lf 6376087579)) (node (lf 62129454063665) (lf 792710505600253964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87046201075363972919820312) (lf 878287699444989976) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362510381) (lf 9298122869240100470812) (lf 4362510381) (lf 4362510381)) (node (lf 6510338129) (lf 1112516660705427468) (lf 6510338129) (lf 6510338129)) (node (lf 2040055) (lf 8707655914397899292686) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1171471) (lf 70926889590849) (lf 1044919782925271066) (lf 1171471)) (node (lf 12416524453) (lf 878307492130979886) (lf 12416524453) (lf 12416524453)) (node (lf 860241) (lf 9372080988917983051816) (lf 860241) (lf 860241)) (node (lf 8121032807) (lf 1071946878650048548) (lf 8121032807) (lf 8121032807))) (node (node (lf 10671546503) (lf 3277083) (lf 1044925280483409956) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 1080989267981631588) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241820741) (lf 8265006135112823734324) (lf 6241820741) (lf 6241820741)) (node (lf 9298240007368016167116) (lf 1112516666074136668) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 121506840682637) (lf 3211615) (lf 8707863110767084290118) (lf 121506840682637)) (node (lf 1515671) (lf 7895981168451274506268) (lf 1515671) (lf 1515671)) (node (lf 105181121531399715726983244) (lf 9298239993616737894484) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1085498367919587504) (lf 8191246158425383026700) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1335331) (lf 1144021517937393688) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 9298239962830412316700) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 1112497969141694478) (lf 123710025212065) (lf 123710025212065)) (node (lf 8389615675) (lf 9445624756539425865742) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224768221) (lf 8560009907512451268628) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 878296495940796446) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 9298167906335885885470) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 135799618699284) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5436219405) (lf 141304358772929) (lf 8781442900588476366880) (lf 5436219405)) (node (lf 59926672416805) (lf 1135014320561684532) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448837) (lf 8412580083304722071596) (lf 5436448837) (lf 5436448837)) (node (lf 136904835899561) (lf 135802974158916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 85231410240267290920763402) (lf 3522863) (lf 1062946276331094064) (lf 85231410240267290920763402)) (node (lf 132503030849709) (lf 6862945483724127797272) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 8855392020763685584954) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203907735727) (lf 5903624713299868942348) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88521357582479) (lf 3211631) (lf 1153052355081388112) (lf 88521357582479)) (node (lf 12953526453) (lf 7896017197248293535772) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 9372026978707803340900) (lf 1826911) (lf 1826911)) (node (lf 1859795) (lf 8781316789903305113614) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9666409167489918418951) (lf 115457138711701987074490430) (lf 990873288056635412) (lf 9666409167489918418951)) (node (lf 6912548903) (lf 878304193193394216) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933327044768) (lf 8264952085320225423400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099005867797004452) (lf 1071941381091909658) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 46732801155093) (lf 9482761497348356702400) (lf 990879885126402080) (lf 46732801155093)) (node (lf 130304007577741) (lf 1035935129564659776) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 9371954890327439704108) (lf 7449747535) (lf 7449747535)) (node (lf 16040943843) (lf 108863664291910) (lf 16040943843) (lf 16040943843))) (node (node (lf 1286173) (lf 3277117) (lf 1062958370958917700) (lf 1286173)) (node (lf 483379) (lf 6346391615862070296604) (lf 483379) (lf 483379)) (node (lf 6510256153) (lf 9150666026733141884986) (lf 6510256153) (lf 6510256153)) (node (lf 62129856913457) (lf 7305631306099873546252) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8191210140627843072142) (lf 3219847) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16845856923) (lf 9150449837458353291292) (lf 16845856923) (lf 16845856923)) (node (lf 140202699579551) (lf 806241099718197260) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712114389) (lf 8781370833098833657870) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 106507) (lf 70927023841401) (lf 792718202181648410) (lf 106507)) (node (lf 89464347826477860678582308) (lf 963877534184423468) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1035941177349128326) (lf 9298023796645367906344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 1112516662047604768) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 954862087519248530) (lf 3326223) (lf 8707655926492527198244) (lf 954862087519248530)) (node (lf 97318524477583) (lf 1035945575126450262) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965263) (lf 8855301942174068244526) (lf 7583965263) (lf 7583965263)) (node (lf 110016824868412175078228012) (lf 127550328799283) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1946329101) (lf 3162443) (lf 1071986461069115460) (lf 1946329101)) (node (lf 1098979476296319124) (lf 8264898035527627112476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853147) (lf 9298276011418640646208) (lf 14832853147) (lf 14832853147)) (node (lf 111225898279994892218925104) (lf 8707655913298387664908) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 106113677910169) (lf 878297595049787416) (lf 106113677910169) (lf 106113677910169)) (node (lf 8389140525) (lf 9150593952646429409308) (lf 8389140525) (lf 8389140525)) (node (lf 53332689952801) (lf 1071955127001006092) (lf 53332689952801) (lf 53332689952801)) (node (lf 2039929) (lf 990869989521653774) (lf 2039929) (lf 2039929)))) (node (node (node (lf 5301985295) (lf 70926621089889) (lf 8191345245313766752282) (lf 5301985295)) (node (lf 15637815465) (lf 1026927929101942830) (lf 15637815465) (lf 15637815465)) (node (lf 745551) (lf 8855220876281263800364) (lf 745551) (lf 745551)) (node (lf 7584161893) (lf 891811144321777712) (lf 7584161893) (lf 7584161893))) (node (node (lf 1253401) (lf 3473695) (lf 891809487940780080) (lf 1253401)) (node (lf 35737416622121) (lf 1080990367493259366) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 8265096207105371308084) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298226494919463764140) (lf 1112518865902731368) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 990879889489084556) (lf 3514795) (lf 8781713137456840015942) (lf 990879889489084556)) (node (lf 1466519) (lf 9150359765465805717532) (lf 1466519) (lf 1466519)) (node (lf 105181121531399715324264476) (lf 9150593984532266614870) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1007733) (lf 9445624755439914237964) (lf 1007733) (lf 1007733))) (node (node (lf 1351843) (lf 878297595318222876) (lf 1351843) (lf 1351843)) (node (lf 4228341807) (lf 9372080982320913285148) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095008) (lf 135799216144398) (lf 123709958095008) (lf 123709958095008)) (node (lf 16980599019) (lf 1062927584633421838) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1335443) (lf 141304224653533) (lf 7305703368091958116372) (lf 1335443)) (node (lf 125906229436579) (lf 954870333990141982) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862469153) (lf 9372026940224896368670) (lf 70922862469153) (lf 70922862469153)) (node (lf 107598678076773038304280612) (lf 990890334245060628) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812111379) (lf 141304224686305) (lf 999887084515262496) (lf 1812111379)) (node (lf 3020201997) (lf 963877535123947578) (lf 3020201997) (lf 3020201997)) (node (lf 6241755205) (lf 9371810775139363586092) (lf 6241755205) (lf 6241755205)) (node (lf 1080992019110461608) (lf 16576544836) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 85232590957989897410068490) (lf 3391797) (lf 8560280138883256778800) (lf 85232590957989897410068490)) (node (lf 106114751766697) (lf 8855211858086892765208) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272597) (lf 8265105217603160948794) (lf 6510272597) (lf 6510272597)) (node (lf 9372026984762366017710) (lf 666609716033650700) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122608365609119) (lf 3457393) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526441) (lf 7084387479601361141788) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 9372081028500401651824) (lf 53332690001951) (lf 53332690001951)) (node (lf 2007157) (lf 7305604285601620901902) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1630343) (lf 141304358887647) (lf 1071938082557263892) (lf 1630343)) (node (lf 11342766215) (lf 1008913530189774888) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 7822257249148155150376) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 1112485875721568288) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980840616371656237074) (lf 3547567) (lf 1071944679627030560) (lf 83418980840616371656237074)) (node (lf 61026184060967) (lf 1144021520621748288) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181903) (lf 9298185928430976794668) (lf 5302181903) (lf 5302181903)) (node (lf 2056427) (lf 1044943977214443590) (lf 2056427) (lf 2056427))) (node (node (lf 51129505521691) (lf 3375425) (lf 122052099571780) (lf 51129505521691)) (node (lf 1532083) (lf 8264852999531353325596) (lf 1532083) (lf 1532083)) (node (lf 991329) (lf 8855392024062220468288) (lf 991329) (lf 991329)) (node (lf 70926084186217) (lf 8560009903114404757516) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4362346527) (lf 3383707) (lf 4362346527) (lf 4362346527)) (node (lf 4362559517) (lf 8265096193911231774748) (lf 4362559517) (lf 4362559517)) (node (lf 9371954918371161129118) (lf 891811141905858572) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980549813) (lf 738668409583337486) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 3020136461) (lf 70927023808625) (lf 84667764604954) (lf 3020136461)) (node (lf 10920940896786848227364) (lf 1080958476085649452) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 581701) (lf 8855464068462118993960) (lf 581701) (lf 581701)) (node (lf 1908841) (lf 806241101328810020) (lf 1908841) (lf 1908841))) (node (node (lf 5838675991) (lf 3277077) (lf 990882084149559332) (lf 5838675991)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 131403519221903) (lf 131403519221903)) (node (lf 7584096337) (lf 9150666020136072118318) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091621) (lf 129754385449040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88521223397525) (lf 3342667) (lf 1044943972181082182) (lf 88521223397525)) (node (lf 466983) (lf 9150341751067296202780) (lf 466983) (lf 466983)) (node (lf 14698569883) (lf 8412679184486756958292) (lf 14698569883) (lf 14698569883)) (node (lf 141303419363561) (lf 990868890010025996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 123705863938201) (lf 954870333587488792) (lf 123705863938201) (lf 123705863938201)) (node (lf 8389042205) (lf 8855464061865049227292) (lf 8389042205) (lf 8389042205)) (node (lf 6510321697) (lf 806232303759261710) (lf 6510321697) (lf 6510321697)) (node (lf 141303956185273) (lf 1071934784022282254) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 113260302033030) (lf 116061638510497148659695712) (lf 7305649331493499338784) (lf 113260302033030)) (node (lf 12550791341) (lf 1135014320159031342) (lf 12550791341) (lf 12550791341)) (node (lf 99740291233317385855844362) (lf 6862999537914772619308) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 7047258153) (lf 135801497845808) (lf 7047258153) (lf 7047258153))) (node (node (lf 2214797333) (lf 3178789) (lf 1044931877553078320) (lf 2214797333)) (node (lf 62126769446959) (lf 1117024662070427760) (lf 62126769446959) (lf 62126769446959)) (node (lf 134155184283858) (lf 9371900851529957670964) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826572574823) (lf 5460875833932270125068) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18144022454287) (lf 3539301) (lf 1062970465587003472) (lf 18144022454287)) (node (lf 1368215) (lf 7822203199355556839452) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 8855473106447699329120) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023669) (lf 1062926485121794060) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 954870333855924252) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9371720695450234617886) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652128) (lf 1044913185855266830) (lf 140752589652128) (lf 140752589652128)) (node (lf 17114816731) (lf 9445723835731228196878) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 1409392645) (lf 1153060609606975708) (lf 81369229721620) (lf 1409392645)) (node (lf 125906229502117) (lf 1035935127282958366) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 7084324435803647606824) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307766132963) (lf 1071955127537877012) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10403094675) (lf 141303956250817) (lf 1153009474127560736) (lf 10403094675)) (node (lf 11879686309) (lf 1080971125435793466) (lf 11879686309) (lf 11879686309)) (node (lf 6241755149) (lf 9150539918246993887276) (lf 6241755149) (lf 6241755149)) (node (lf 1925227) (lf 127555362160708) (lf 1925227) (lf 1925227))) (node (node (lf 102814874558611) (lf 3359031) (lf 8781650074967428808752) (lf 102814874558611)) (node (lf 864788446912544936) (lf 8265096191712208519192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 794711) (lf 8855446063959214129210) (lf 794711) (lf 794711)) (node (lf 9372022478413690945710) (lf 693631312992616460) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606218076303) (lf 3252619) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622825) (lf 8855274910680699322396) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 806222408020246540) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8121131061) (lf 6493974567954688507918) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13355901063) (lf 140204578824383) (lf 720660607338283034) (lf 13355901063)) (node (lf 11745419399) (lf 1116999921246863400) (lf 11745419399) (lf 11745419399)) (node (lf 6778691653) (lf 8855274917277769089064) (lf 6778691653) (lf 6778691653)) (node (lf 128108608643271) (lf 1112497970349654048) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 99516339626131) (lf 3195149) (lf 9445723845626832846880) (lf 99516339626131)) (node (lf 11142112670088899641358) (lf 1035944475614822484) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972615) (lf 9298239971626505338924) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930661) (lf 1071965574978715718) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1946378253) (lf 3547567) (lf 140746078945348) (lf 1946378253)) (node (lf 3825639461) (lf 9297870667660967264284) (lf 3825639461) (lf 3825639461)) (node (lf 1794139) (lf 9150593972437638709312) (lf 1794139) (lf 1794139)) (node (lf 70926084186161) (lf 738667310071709708) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6509830173) (lf 3539327) (lf 6509830173) (lf 6509830173)) (node (lf 8389091381) (lf 9298113862040845713436) (lf 8389091381) (lf 8389091381)) (node (lf 6510338141) (lf 990890333708189708) (lf 6510338141) (lf 6510338141)) (node (lf 9298276040562678857908) (lf 792711605111881742) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13691486349) (lf 70927023743041) (lf 891797393983979546) (lf 13691486349)) (node (lf 15637749927) (lf 1135014320024813612) (lf 15637749927) (lf 15637749927)) (node (lf 860231) (lf 9298194933431208296488) (lf 860231) (lf 860231)) (node (lf 57731273498665) (lf 98417297195044) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10268893319) (lf 3490073) (lf 8707755005684329529380) (lf 10268893319)) (node (lf 16040583343) (lf 1117015865977405536) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 7822257255745224917044) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 135805658841168) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 121506572230805) (lf 3277149) (lf 8191345269503022563398) (lf 121506572230805)) (node (lf 93696104730989123072213014) (lf 6641602571436743295004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 9298167936022699835476) (lf 68725987057749) (lf 68725987057749)) (node (lf 132507057856689) (lf 1071933684510654476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1008894837821505688) (lf 1035935126880305176) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11658900736126495326236) (lf 8855473069064303984668) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 8657838161) (lf 1112485874513608718) (lf 8657838161) (lf 8657838161)) (node (lf 1121531563521933496) (lf 8191246159524894654478) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2214715405) (lf 141304359002361) (lf 8707601881097975398432) (lf 2214715405)) (node (lf 102266259734690) (lf 954870335466537012) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925325) (lf 8412526040109193527340) (lf 1925325) (lf 1925325)) (node (lf 8121032745) (lf 999897535378866224) (lf 8121032745) (lf 8121032745))) (node (node (lf 10805780631) (lf 3326245) (lf 891809488611885104) (lf 10805780631)) (node (lf 7583703085) (lf 1135043458626453624) (lf 7583703085) (lf 7583703085)) (node (lf 134155184283796) (lf 9371954894725486215220) (lf 134155184283796) (lf 134155184283796)) (node (lf 69826438291503) (lf 7305550241306580729868) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52228882915343) (lf 3539303) (lf 1062971565098647632) (lf 52228882915343)) (node (lf 4362543157) (lf 8486285986010308657180) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 9372026976508780085344) (lf 139103322218653) (lf 139103322218653)) (node (lf 2007219) (lf 8560280119092047478796) (lf 2007219) (lf 2007219))) (node (node (lf 55528894341157) (lf 1035935127148740636) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 8855247890182446678046) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 1112518859862933518) (lf 15369789603) (lf 15369789603)) (node (lf 2072701) (lf 693635711844433940) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p41180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ae7f28175095a12bc9798195031245a49639061130226b4470902b25ef023c7b3502b895211cc23792f50226050c09d915f240640aa97ac3a305c21acc143801300f14bce25784a9012242ac978c03125df0b8403c52d3906e152425281690bca161496985b0a5db052c09a8f20a5d326bc4ad52d389e614427f3c6b3050e006c2464fe5896212bc86f84ad095211c4237846b25a64b7c7f28fe31fbe3f9c97188370d9a3f744c3899112be4ba47d185e90b6e15547cb8143099a15aa975c24700894ba6237846b0bb64b5a973c98723c215aa972c2a504414b8e2a488370bca16da86fd0df05263f8a86fc28905160a4c86f916f25c30b84359921ca5a7213425684af096212a4238846f08d64b4c36689871322257c266808f01224b7496f8fe51fbe3bfc96d8fdd0ad6054c09781431f12017c7cb847d24214b7e25492cea5bb4b3c7d152db8bce12940b385490b6e16142c4883d25b31ed440e52d7829a15aa96ac09f10494b4e25884a9259e3f8a968c6b3050d4b3e0188076a59b027c965c555024d4b1e238846b258e459a907c4a5241d4b26238846b21524b1e14986cca58b1f343e485baa5871f343e485b0a58311fc16c81f305014afe1b687910c9d0b5e16b8078a57b06540cf904091cf264447352bb83de0aca95cc75b0e354ade0f78286a56b20dc2db52b383de088a958c6cd255f16e44b052ad883e108c1bd52ab88f64aa619d833900394a9e8d986cc922b25ac48a52a5a54a4a9c2e385d323214a9e952917b0b7e460a952c5c90bbe17548b952a3887246b41bd844f08a208cc25f801d09be143a950c271253f041402551df8946477a94ec049008e0e74084529b831e064c1bd52998942007c02c91b30d9516e64b589888b6b16e424185b4a52f0394287522f8f92101c91748478f92211a94ac7f310394a4e3f287c310a21bec4155291866a03041c9834ea51f3cac0a09086a51b179c2c4495792ae11da945c40108511f763e387dc8fc31f1c3f05289873249261cb8044936b49244da5287935e260a8e8c7c723a14a161d091d0a5071a4493e52818802223421749b7936e26d293fcefb011a3efa93ec7c7073e1f6a93dc54702fe044293cc373085d49de0ec842ca4eb025c0885273822249c68da88bca4df03a4936c4d90a2149ae4638935129124664d38918924f26dc4934f859f0a40640418f10a4d33e84933c083212549960a08ffca4c71a1c9305105a21a441422a90f6a4c308e4328525f8c3e1e5292ec0af2049496e3e3868f0fb549663a4873f0e66462a916c7c72459495e3e3839f0f561a443ed525588161c62929c39708020c742145251818a1612927c1531e4949363e487ed1085492e19a838f0f6e0d3a924c9b71341491e91e8254920b266448252458dbe2082921c93b134b269c4d252418f66207a1a9c33506a548fe3f6881ca47b24144cc89a8a4770cd41c7834e835b1b6c11241a983520dcc0d652398f6e207a91bc7b7127b1fb440f48b7916e24f291ac5fb0c5525f64cc897ca4671f1c3d6923106ca1f6a4cdc7c70f620e543ed48b99172266c3ba52318bf6194248bc9b3122d48be3fc8846923f22e448f835e920724ec4d3890292f326dc4bc522d8f561f6a4cbc999132d48ae3c6837aa4531fb43ca48df85a20dea45ac8b511bd489e19b87c90ff21e521a6c33506990d4619a8350a44b43e440190f2a4471fb442252218d5a487290fc16503c948760f78280a437251446bc99111ad20962a7812686970cd41a54821904a1de44105219969630b41de8c34a42f1f3407084d90a1d48563e387ad23e5311e3da8822988b3134622852d188d46f61f4841906be46f449b51f58f8e47d2319c7cb047a180c327462d8c5a1dec319443189ce13ac7c6442d88620d8c21652139a8635fc4388d829b2735246c988551b29484604f8126a41f059c02f520d8f7218aa905c16300bd482615884a700c1481e4c28943933e250a902c3710851480e252816900bd48061cd87e092170d7c48589a71245113e21c844e89ff1f1c1cf87e089f313e43be84fea3ff1de43c584f6a3fb0aac030490d933224328fdc33b01c646b2329c2390ca547ce1cf87de964b47cc5928b290a2e2caa8fcc0c509f547de1d087e0a3eb0e843ef51f3963a2c9c28d8b1e963b14842968b1ca3e309042fd864ea3df1eb43ec51ed80ee01e4024804701d210241ce91aca3d70b3438c51e98932183436551e7871e10aa8f2c56b23c7230c8f0c99112bd477e356848ca3bb1a9c24651db820203228ecc94711fb25ac47e51d788120dea8eac2a90dd5474e2aa848ca3a31eac3ee51cf859601e28e6c013239709bc02451c98092011c8e3c39d04e547161cc842ea38726cc4ce494b935a252a8e0c013009146fe39486caa37b26dc48f51bb84c601228dcc269009146be20687ed235d23264d688c8a36f03fc1bd51b5935a2382465c8e3135e232a8d9c98912d623128d8c8c111f3267c47c51af8f9216a44418846a35b1f2c11c837aa357101c3fc83b0a3531e943608d56a34f132403e51a5842200728d1c39903aa04228d0c7c90e26467e1208654a33b1be411882c0a337466c6c8867118b9466e32c865f18c1466611c864e964314b429d85211641355e32c85f90c2d2c865908d57232f038428751958bf218e2106c20d00392c6e1bf83871635) (ReplayFast.packedGroup 6 0x459625492f0a2c312d425591609f2f022c7bc491180da12d425b84b3095612a43ff8f97094a45947cb87ff00da12d425984ab095224449789180a36704bc09a85890a9e4192488c4a5052612d425584a908e211ac2a48f6f0b12160c85b812f02d205842718411206e41ac04b8031259e4bfc0ba8061056a49d447089ad1302244446986cb0612091c02282a501de43ac0fe80b6a2cb37bc7f58ff10a924c727cbcf9700d945868b08f789f2f12dc2558f9722c73c040458fa49f2f1ffc25984ab1f2e3dcc04590b09f2f12d425582e90952458c7bc8f551f2e1d5c22c8f74a2c70a4c25a84ab05d212a48b092e31f2e067c3ab808b2126410c859813f1ec9458604590b69f2f20dc7cb515f81ba4a72856c015091942960cf92cc9f2f22ac452839b084e069417285b709161c6a7b7d2e3034645827b5c373084d3d96239847108d6008c8f491b300b13aee3e6926e9d731f340748510933f02e446ac99f11a93ad60f782249d6710f435a848c80db01b43ff84a91eca3acc8ac8f6f0526201475a931b21bd23c64d688f09d6b457425284a90a9217942c1858909c604bc0b3816902c24284814905f0822025c75a8031259e4bfc0ba8061056a49d447089ad1222234c1848247008a0a9407790dd068602da75ac5e50a923ac42548fdb097a456c971883725ed3ace03684a9096212bc25690a51ed6457c759809121593ace7cb87ff032a01ec03b803b00723acc4048ebb1d7245bc94691709d6706547598eb522c64594946d2ad05ca17a441b88a903c60e841bd515fa2be20248b350ada152202485150a59eca483c85250ab8a924a32852cf65094a12b425784b100da1ffc254809121523e8c85590a525ba20140d1916121594c7e0188048a63b4b8c41b858325ef49bc2d8526d82d2162c4fa84f509e645a6358848ca2c315242f288370b0616c47b6c7cd24d91ac635886af0f293d960368f6d1eca023c7b74f97900a201c8b04f6fa2b220248a94f6b9fc620247ee4f659ed620247b24f6d80da12a48b48f6d25ee3e5c3ff847308de11ac2a485e70b12160c097816502b6138c7b78f632052417c00f8097263a01627b7c4b125fa3dba98ec8bd118226b44cf88e111aa04541df80b89edb12a47b692f7a1be4bdc98dd15509764bc47ed52f7895a4bda7b6d1691eda4c6497ec4a9259306549674f6d9eda023c7b54f6d89623db47b7c08f1dfd3db60368805095e11f42548195011e3dbc95a8f6ca2d34bf404780911e5d437e5fc915b097245525fcc4af095a45a2266c097016501ce2a492e3247e16da037c5d51abd01b698d84cd2592437c039847108d645647ed86cd00da12f403784bb1302261c8ad9155135a2644470895f241e454c98e905f02b201742aa8159031a12a495a8129104209dc5fc531d88e611bc235814324ea04442b6902920c30254271816320c14c6e266807326333d8c0408fdaa62f1554094531583ea0a1a95ac5e925694c4e42085b6a623041c133804ca61f1dec3c48822a61b20dc38d530b8f56208a984c2a500c94bee21e8794a5f31acc82052c980e6133496480851fb54bce359848ca0830a9490e4f1583de0882039cf15099a12a403992f92142051c0a692fa80e7133478a90df00e64bcc82084a900ee004482f92f582b24bd402f52f380e6133486f810b25be05d40ca92f2a60f310c1d98c3280e712a403992ff806201e2039d2df25fe4b2420884cd21be01ca982cab5091901ce03982b502ea11c4235915920be1b340cf898322aa26bc47989130612091c02280ef0b96071a97fd2df099a437c964841125fd4c0e1cc8426a5ff12a4018807908120ad4085817508e211ac75891591d5e4bcc36681a31302260c4d689af11c2244c93a83092052091c16c9304a593133485052bd8b8615aa78ac4cd1e2a4af496f81891ec604fc82f52bd9e2a3e5c26692df208305d40ca818925e53f9600992d09e4311cc237846b130226244d6896b11c22314088800100b13c567cb84a92592260c4d78913006201dc03c82b508124af47f2904109724c0c790819925fe10440458147061236dc6dc8f6d1e2a091c1719305a6020112981c13525fd4af6254803100ee3e5c964898912d623144c189af122626044d688e126064af482084b9095200c403c930505c23db2982c08b25fd4106852808b1ecd3c867909040a57b067c95e8f2181163c82981c4a9006201dc03c8409056a05d4239846f08d649d4088800100b23cbc6db8db905c23c542088f6d05b20c2425c82471ece01140d19301820a0dea97fc2e121554b26238846b0d9a4b240458f6aa5fb42840458f62a5f34be40c4905f028604ec97dd153240640a297cc12f241e01dc8a980110286017c82f92f588fa049a93ac47308de49d2979c4a908e611c4237846b22b2455482f86cd097226048ad89ad11c24bb697a8112a5cb040402352c783de4b9286fc29322b140ae0cf92d49fcb3f940cf92ed208204fc7974fe5825e3f9479792ed028e15549088f149fcb04bc0a58155027e053c851904125aa401a7efc991125d3e5e14982911ed5231e49a88c6899b11c423584b1095e12b486f8fe502ea40ac7f18fdf0d9a26044c389ad132223844af84cd011e024477f8fa3031a3e5c963812f0286017c2528fdca58f11cc237846b022215ac04b8fdd24063e22830c1010195)) (q (ReplayFast.packedGroup 6 0x847c58fb70202078c20783df07c60e8c19e80cd0d6607bc0088bab050d4a36254847308e211ac2f3854925c64c4c7f988050d9a26244b588c500b2007c8d981651f1549b63e6851092f7269c4bd4fe780e601b425492f11fcd46ce0f081df215b0e64214502b85264b827f3c4b5096612ac25492c923013dbe1cc8044975f099c94f499da5ce1b3244ec2b305c21acc95b43dd933a1dd2039c06d096612ac238846f08d601cc1ee917322fe42c4404814d05262272478c47308de4c6a1eec06d09560f7425b928d1fdd1c1e359871a87bb01cc03684b7095611c4237846b05260f743838fe91012053444e47078e0e12ac0cf88f1026a053483148f189524bc44784bab808a0ad45d3c247061123c614984b5095611c4237846b11e245e2383c293096e12ac238846f08d61c1c96f8fe911e3202444ec6cd130e26444af85d70ad51c1e0978135028e053483192cd205d15d6009822287bb0a4c039806d096a12dc25584a908e611c4237846b215e3e9485b88090d9a26044d688e107ba05d40cf904302864bb22b9c01100ed0f7603684ab095212dc7d284b5216e0b8403d407380e615cc2fa82e90ae610b403680731ede16f425b84ab07ba10442ba8fef0e0e04bc09a814720d240ac81a4707896e12ac7f784a9259e05d40cf920320d223c481a457580da01cc7b7857305d210b41ee84110a9216f425a84b7095612a4238846b052615d47f88ff3100a1b344c189af11e6270443e889d0b4e1c1c0a38911a4063e2a383c89d02ea16f40e387070a522e9a44ec89d025e04d40a38f9925aa3e2a44ec4a50e0e27d49794707894a15fc55a92f28aeb01b40398f6f0ae60ba421683dd0b7a12ac2ba8707033e4b72383c147026a04bc14984110a9201b425584a908e211ac9628707100a1b344c189af138221e441385bb24064c7441280a501461442383d03925aa41b22bac06d00e63dbc2b982e9085a0f742088549094a12d425584a90aea4b3c0ba819f0b4e22744fa8bad174e123422387071755227625285bd095612a40b4857f113a20146a58ab51a76123422387071a89227681c88f120d90f762a484a5096a12dc25584a908e611c4237846b216a42e47d290b70526201420986cd1302261c4d6899111c224bc44e83df07ba04bc19e92cf02ea067c82181170276025480480cf0d6615ec982489d8a924c822b9c06d00e63dbc25984ab0bca42c42b98709828e480c8184573895612cc2f290b1082212dc7f58ecd096a4604174891102ea3f9c384854b0ae615c42868bad174a2e9c44e851b175d3f9e2f288a311420ffc2138367073206ac2898161178a2c242948be48e1317947668ecb0b7a12a438481691fce225c5d64709a1621294254903111e241940b089f5175a123438492fe9fcf129493648f1a4ea03dc47088f1038d244625984ab096e4b7c7f546b1826a3c8a2bad18f0ed220145d6857f1a9501ce03684b5096e12cc25582e9095211c42358911085a3dbc25285751fd63fc47f78fa51fe615241498411100a1b344c08987135a2644470892f00e605d4358812f026a051c2c485851f323e2c3da809f103a1fcc09546b1896612ac25b8feb0a9212d47f88deb1bde129425483df07463f9c3588f989fcf12cc25584b71fd6152425a8ff1094a12a493a8f8b0d6605a44fa848c80e7152425285b71fce0f7c09785890b0a1ed40394fe7894a0e8c3598fe7091a1c3c55845759ede1294174842d096612ac254847108d642b48c1917f2162201420982930d9a26044c389ad1322238449792cf02ea15d40978135028e46cc83290310a9e027c2c2812b0f6a4a522bac4b3096a12ac8c084a908e611bc1ef83e3067a4c842a7906524ea0444818809502d2033c2ba8bb0a6430e8c25293208d6305845d889f50256161424680a50f6a1ac2856d0ad25ed4b86144828b25c243a298dc3df022646d449652f789564a3625a9165231542b62a48f6f095612a4238846b052642b48b486cd1302261c4d6899111c224bc9678175033e4a3496ed20326394a3620884a509520f7c1d19203264249be25a84ab20d649d481b5169896a12ac254880525e2463a856c2931ede12d425584a908e211ac85c90b7100a1b344c089ad11c242b40ba819f2086480c96e50ad8a9212942db807b00ee1c448564f6f896e12ac9379162922301b425a84b7096612ac25489111dae45fc7f7918b216a152497181a5033e022c7bb84a51ede203c1d89320922301b425a84b7096612ac254847108d60a4c48886cd1302261c4d6899111c224bc94684a525ee37bc6f58feb1fe23e942a4883725c610442d8817501d24b4c7c5814724ea0f7c7cc83a302c204ac2c48019014a20548b452f7894a11ac23882930d9a26044d688e1096612ac25492f71d963b348589325102a203c98d812f026a051c83290310a9e1614993c4f31d661e5298dc4a509524c6a992c4ab096642c425284a923664c6e9019031259e05d402f927502c2419297bc4a508d611c414986cd130e26444978981135a238425a84ab0952152497b8411263620dc97185b1033e068c3e692d3263a0f7c991c3a326430b847f3531d826a051c7ff531b8952480c81b92cf028e05d40cf927520d54bde25a84ab0952391c85b92e302ea067c0d1904325a64b76804813b24e94a3603684b70956458c036926fa2c2) (q (ReplayFast.packedGroup 6 0x233e49a88ce924b26bc492402f92de00ba4b5c99912e923464cc88d087bb26cc1ee4965936626c24aac9b312e124a64d9892892a725ac4e1493192d624c2490c9ad124122c64d688b092a326b44c6494f935a259223bc95308ed24964a884769247255423b4921929e11da1afc92506bd22ee491835e916724841af402f917600ba007c8b3001d22c6458800ea50b1f1c942529387ee4a4a930c7cb24c1498e3e59262a4b7137c94b52238f92488a919c39f24b51a063409232a4631f2c9185253911a494a8f7c7c723dd48063e39200a3e71f1c8f951f18f9647c2329c7cb0ca5114e21c845290871f244214b1b87122c6a425c7c9109521163e4884489c310ec27047df8f8e1f7a3edc7c70fb51f663e387d890931f2442440a78676029a1a7c335069d19463e58650a33f1f2c8cf46558f961952326c7cb0c9946663e591988c9f1f2c327445188721142226c4390899181621e8604a32f1f348cb450d8f9a143228ac7cd0a29143e3e6850e8a271f34289471189921c423c3c787257d495e4489256a4430a9c91052158d1e4852970c03d0986473a939c04f0272025c9398058a5bf0c6414052db802e09ec095526f853e4872081c37b020648ee1a380c8a38708843dd923aa3571304246446f8a9a11ba8b8c1ef003945be1bd9169820e09ac022506f82022624135825b253641bc0ee516788f2120c2c25165859e0dea4c9c96b1325437e414870285af132416b506fa536106c188837b007201d2830c04d0092041c1648d3a92b704044ad502b884234ee0198d3a9a8b106c16a83269a7700d41bd495b92b6032a668c01304fd256e0088044925b481c36548f384de0132470c6b3059a0a023bac8090ad51c4e1af877523862482388c03b05c601e22d5c7b3104515ce1c78399019111ce1c880c8888f06641bd405b80da016c223916508d511be2a5879488d7437c25984b52301111e25584ad0e82459a02dd2fd00da12a4235906f095645bc02d812f029604d40a3814d0ae645c47ff920325b5016e036846b20de12ac25a91ab0e4212a423792d3095612d48d5902b22de1044174842d095211cc4108c9517622ad417c808b19a245c4389871100b6351424684470b5634ea239d16f082212a42a492cf02ea067c23984a511c111be036846b08de41ba470c08b22e111be8b492f688d712a4036872125ce4b84470806d095211bc2359061096a3b7c76e9179216e462c0a684110e7620248c392df02ea06940d1892d0b7a15ac4ad89af11e6071c07792ff13120b648b0c27106f524b60d181a500da418425a918b0e76461c76e8edf09520c1401892ff05b20dec13887d7008a04141cc84f918891ac6496814b0d6124b6798813f2085238625488e1106e01b439092d291c34bb425a92e1095242dc8c588e1025e04d42b9906a91c312d414990b708224b7c0ba819f25e6458490184a5206e49bc47089ad125a01841f182a5068643aa979c4b525be067c83581750bca15243ff91612406129481b926f0b06025c47084e3135a018446982a521d600941a180b8a5db01b439084a920c24b9e41b92d2a5c3133c03652dd91564c2c45652dba2ee1cfc8bd48e3935e238a969c2e10e0d4b369668143029a410a966d0af026a418a964c01701994a7e35a9314a4eb1a7434d85fb0ca947de3ea88ae88e740ac25491f70e7e11cc83451f7895211cc83651aba4b2463a8b8cf770e7e3dea8b7d0b50e7e42e2837d06f22b21d248b8506f8e7e1d048ae5061a0c24564257916ea0c31ca43a0915a8ae715540cf8572917f26bc45f5045887612327c0d0450286054c7c050459f1a04ec7cd4fe7866e46aa4c8caab156e2164559495f92be26444a245738ae6049a7b2cf651efa050c7934f65827e05548374f2583124b52790c8090d9909e613c848c9e3b0b741bd499d819a05c24c4c0310089260e2c485850fe61ed499343b1866e10141d849119222052c09a814d1e4924be17091a6922324440aa81431e392446799813f208911c6238846f08d620244ce48f18f8e47da288c337076111ce99188f080e71adc3ca406d80e601b425a84b7096612ac2548fe71bde3fac7f88fef125e06340c88f9908e604bc09f813b02863c047c58fe925a612942f385490b0a16243da84f3103a144441e85b088e712ac25b84b31fd606347cc8175052612d47f8847308e211bc235898312223fa440486cd1302261c4d6899111c2257c93a81110ada41847c54911895612dc2598feb096a3fc44c1818d1f3205d4149847108d612940b390ab0ffe1b344c089ad11c249d44884983831a3e640c88175052637bc254847108d63c0479086cd0ffe20144048ff31fd217a441b85490b62260c7f68f651f99260e3ab88ab0a22072c26c8586925f01b425a84b709563f9c7f884b31fd601cc254892f025e260c78089891fd2050c0a98f99259a3e2a4c1c12f027e053c0aa8f991f164b547f4492f80da12dc2558fe71fde0a4c25a8ff109663fac03984a908e211bc23589831e0226247f488090d9a261c4c8892f12be15ac2b685bd253e103c1ef83e307461acc9468fb706863e2c0b1810103bd4a7e0f0816309d23e2a946c2a5175707bc1424989a5c64b6a4c1c29305d211cc238846f08d64a347f488090d9a260c4c38989135e26444b58913125e257c462856b0ada01642de84e3003e) (ReplayFast.packedGroup 6 0x1e0412091d68fe31fbc3f8848ca8fb0fdc415547b8cb620b2320c0370c8151e625281670b0947ce45688ab0f5647caa3bc6b324dd51d61fd8510a8e70764215538f807a4e3aa38c7e5105551be440840b0e1e488aa36c7b70fe614441b1840324420d3208dc11b076151ae35386eca8d31fb442352bd8a824af2a33c549098a1232a32c7f30509518e1558064a8a70564a2940638afe018aa30c16100c5517e49089810d995176482891aa837506c908545b82b6153c2c2545989161612a2bc5e526a105a60b48064a8ab15540ae9210a8a706340ef5351898a4d42a28c47723c2159aa27c157031a4842a26c7c70d29512e263819500ed505699e85412829512640b85eb0b12122c3735447884a0ca247fc8ff13155116322837aa88712fc22754418aaa06baa14c09f285150fe353871aa85b1eeca1653ab8d664eaa982c09d06f5248e9828922a87b1fcc288543b851e1a84a1a940ea86f0a84a1b5165a2ca50e60d18076a86f0b2c030807908fe004c14054358b72248aa19c637189550c60148613088150be0ae805ea85b087c1a6542ba59e102497f529d8a164a72a14d2db0039509e13482249363130c01b89b0a84b12940b0805ea8470e0c3e954218b1216143da87ef0f29507e04b93eca83b1fe42038844a83710140955419898e067c9675417855e0182a0ad1e108ed4e464719390a2bf457c023541385420182a08c1050195503e30991bea81700c48b28b1d281506764638058833306640ce8b1d281b0deca05c105131150260748512a37f1a848df54078062473a8b0c25f22c15016165938ca2cb01dc8b28078a8070e4c1a75401816a4ffe46d896285c70b8c172837aa7fb13cc35553fb83de0a9c1114f1d85b23c720d2c1a3034a0dea8b2c40922c94fe601891baa7ef137c93653698b8a4da29fac15f27e7027c09553f1842e00729f7c36303554fb60bc93eb8a8e0442223c19d088d4fa60828d3aa7cf07cc1bd53e580260892480c91f120209529e9c43927a54f8e07e837aa7c301041bd53df812e02d29eec4a3103213d42c553db83ea18129ecc281050a08d420182e68c83130432053d7894e0ac403253d5894e0aa403153d38d4e46aa9e8c8d711854f3e46a88e4a79b0b1c8db53cb8062011a9d1c7b127454f260bf89aca78f0b1c14053c58092004c9d953c381921ef406553c18fe60ec29dfc195098e4b3a9dec4c90e224a6c96753bb8bd61622355c6ab0d521e529d4c4a327514ee606480cb0f7a0d329dbc7bb06a54ed60fa862ea76708841118629069d4ec623787950d5612329d7c2a30dd54eb63398b56a7570b841434925924a259a9d4c6eb0dde205c3b553a78c9e1e3c28753a58ab20ebc09553a3872a1f729d0c54d0a9e14429cfc6ad05460a029cec5570f294e6e1709220a733128c37390459032204423790450f294e5e0c49326a68f04e49a35395894e4e4e1548060a723259c2d049b1889e26c4226538f898601e29c6c2a304de1d7c19152ef89924bba9c5c0310392064c0c79389963a01129c3c8130f294e162519383902e1b9a9b5c2ad26d54bb68da92eca7030e441a7537f87221ef41a7537d880e1fe4425525f8c46497a9bdc5fb0c9d4de643f881ea6ef11e424286eaa6eb01dc01c837aa6e7239c23b53718d4e1d44375536f859648829b6c54302294dae3aa82630646351419482d1252f46dc94b53698a8215a28dbc107236d4d9e28580eca67b150499e53658fa235729b1c75f0c4a1baa9b0c2b524414d7e2018510a6bb031c1a7535b8f6a207a9acc549097e477a9abc2ab00b94d5601b935384d20112999c02726654d4641b85b0a5e31324978534f812e04f4088534d8ff60ec29a5c37b2693038c073801ca68f025c088534589f6162a9a1c167094a018a35ec6bd0ad94d060088046a67f0a8447051d3898a474a99ec5bf0ad14cee01b801ca67303bc05a533788f2017a99acd3b00894cce365920726294cc6152805ca65f236c4c5532d85420172995c2cd064d4ca621281e2a64f055c908532584de0c9a991c1ed00394c86212875b064d4c760a8801f00b14c6e36684750ad546560ab9194934f15544d3531589de1102989c00b04094c2e41b88aa889318d4224530593261c02979d1b50a864bcc08852fd84c60d3297bc54112414bce0068920a5db150c04b8114a5cf098c19452e382024b4e1318044a057106c81552bf8202011295dc26f008949ee58e927aa56b151c4d65299858e0dea94bd02b008949ee1bd82d1064d49ce260844ca3f3132496751ed898600f403e5195813e032a321c64304893c9635992d125760a0a5fcc6a105761c0a320c641089d2c7612d826b06f5270e261803d00ed26ce01b843922e1260e19b8982936300c48f649af809e4a624d6c01f24e5269e26292b493331314989498d80a649ea4bac7bd23f125ce29d8b1c905b1f148ca463b8f8a18ea31cc7c50c71110621a844087530cbc1d447d38f821f4a3e1c7c3105920be3e1882e90571f0c4154449886e112208bc053022d043e029810e822b014c08a411380a6044a088c05302210d16196834480e301440384059809e01624b7c1571e4911ae4b7846a92e31324969496f89562fe249fc4c525c5243e49f890e921324fc48448bb934e22ea49ac9a712e524ce49a893291ff24d447f48eb926a23aa46dc93511b5)))) (q (q (ReplayFast.packedGroup 6 0x1682ad3c4eb2861569613481ef0c4a088aad1c3a10fb956860c99160ab3f1294030559d8062017c99b84792b37039c9675599897e1232acbc48300ed565625c8922ab27139c99e559189461612ac7c0bd003956362a0856aab17123497dc43b25f5507e098941ea14b057485255898d660a0a9efc13127bd561e3d787d8ab0b10dc2a084b31241560e2d48846a89f1554a27534d8d5a0a02091c1232699560626c850c8e3b073ca7d47178e3a121438b557f813e0492991c43900824c8aa3bc2cd28ed55f63de80c5280555ee11886f9105955e63cd86752aef0e2c3e955758de620aaaabc3f32aad55ce34884feaae30e3cab7c7b7069955b644a839b23a155ae2bf85f6aad303040845567818205aaab2c2630445558e3d587d8aac3102c424555f90aa55763f287c2aab74e8c27f8224a95352a402251b1a3620822aacc7eb0f85555e3f5859b0f8555463d89550aaab0ffc2154903870a240c1275553872a0d3aaa8c3950fbd553e1ca87b1069955367ef88c2aa97128402c52f5887210eca7c528b87362224945515f8312056497a805f002211e403b40e78812011c02480e722be041411a837aaa9301240739160aa8f20ec0cb85b6a98323c427f804c919f233c4b648cb82fe263446594c0aa8b0e741bd554391e20112a9fc413100e21e2a9ec18923f1326689d8c9921f254c6a9f95312a7955061488f5caa7f54bc89d553d81123f52a9dc4890e3d260e4c1812aaa730a940304d35882634d2a9bc4c3007a270c22681750a021682a9ac393069554ce048909aaa633a8c4d84c99a276326402480372a5f116c897552d810e426aa95c031266e072403a552988fe0a12a93c29700b150de1509436aa4b027c9938557104a548e9e184f7019554860098633089d547e01b844eaa3b17ec32653439aba075c5de4c99a276547484d83131d463a949768fd51932020c7ae4c99aa3a426c18c934304de4524907805d228605640b1905d193211740238037225d4d0e248849522864d0c7ae551da2760c641898087011a3f547ae92ff08f20182976c03104d6096c94d80749a6b201c1ef4c998a86409c097855b03aa075c27c85d309d2326469a8569076a4bb44ac41878146061c093551b87220d2aa8cc25903da0882a8bc09d01fa0332a8ac6290c421e52a89c1cd138554461c18344a6e3202435092a68c7717e431d4bab854e2eaa158c625094e0ac49b8543780c211e4a1b550f829a17142a0849d0ee954360f7827e895712ac81b550b81d2143aa84c6250dd140b62aa8507014a13827c7c195138512ae2588f8f095640b470f89b0aa0f15248ef53e1807e4f82a82c34319d1540e4cc8654aa033ad415954ff882a53faa2ed45d068953fe209908ca35710e48d54b0586862c12a7ec03d09861132a7dc399085553e6070926c92ab25544d154f783f607f41f154f5a7ca0112a79c4eb017153c604b898ca9df16a42068848a88749b4a21850ea9db1f041c680d5117553ae0f68487006a007263bc3cd07a60f0466e4b6398ee53a45af83b316c553a663b83b7077a31e2938c499091e3dda645c49b092a3a4a642c11524e20162641c335191653a464183c516bd31de5b08c7707923212a74cc8b077e0ef45b854e79c160d0c72b4c8b866e0cd46458c7707ae2d827a7cf411e9d539626984d5195547de40a91f6a9c7538c64a8c830766322aa71d4e3190a0efc63c54e387720f2c63b4351818a0d42368c0df01b60072364c6c908da1b42a70cd3b0039537ea6f8da1011236f2a6fc081011e37baa6ec2db05be0deaa6dc24d18ad5346a6794d0a9b3184c3078f5aa9af09341a1820aa9ab0d0c7c354d38ea651aaa68ce751bba020c6d754cfa99e02040478deaa99f36ec0448d9ea99b3d540448efca997118c78354c991fa231402c54c78c3e11ba4b9c7cd0f8e25caa62c0e5003907d619c81f508dd530e39d874722750d463de8350a19f3bdc0448f169e133f1c7a78f0901123dda7e3d0cf221e020c7e350cf811e02047f74f4185220a5c8674d6f85163d02595c0e300392ca65948f75091e3d6a594c49b092a44e2593cb2b1ade2c9c29b8b289adf14f429c8d6e9657147c2928527165546f6177822d2379530601684b700e152fe0408fcca97b44dc0bf8fcca9771afc5b854238f3e508aa5cc9a5132952de3348bde8cfb198c33c867d18b92c963e587c90e2925ce5928973296e148c28e8d5ca96f35642978d6e92e714d44b985291aa952d6a5a94b70cfa19bc62c54b7a96a318433b8d8aa96b19e433f867318ad52ce35084af12414ae641b92b88b1b05042a181108b0f161c23e858ca9630eac1d7884481cf039c06e8046a95f1fcc08d51c7808e012411a91c6a95b20a42d154ab894a504a953c4a1254e0162a54c19703222c72a53c15b104952962aa818d0b65528e1898280a69f150c9a754a18d5a0a12a4fc4e9267952764af856ca93724cc4b150d9a1ce118486c549991d6258aa4bc8bd00b152560c39388a927040420d8421277234ec04e9388a923129402f548f83124b3a35ec6bd08815236023804901ba2c7299bd33725fd51fe1c2947ea82f129ca0b548b80620b5aa44c22f0cbe094aa43c22104461a2c4cd54859092210c1b186f18ef21f72374c6e908fe1bc2a41c2410c9d520600e92a904760deaa3fc2551207240c20c51d78f1a) (q (ReplayFast.packedGroup 6 0x9ac137938f05a60b3c4e184c30872522c01892a91d5a114c3e586331655376e2318455214d375625193b0920f11e4a1448b1895a173e2a3892089571d7ca84435b8a8615048324359898e00c48b241138a8e05e408943558d5a0b2c14143338062472a198c33b066e04aa08ac4af095501a607180dd019100be2e785e32321003e007802f1bd2023c0178069001e0a8c6ed402f866600bc04781152b6d00be034835500d20cc419980690512126c01182a306b2016422a802e86b3053c09f8e0912de38821aac2a31ce50cce199808f01163af472043338666394c1518068866701a4198c2a31c6500be0118435009e0cc419988bd1162231447e80690512003c1ad8359005e241c1aa82a71ca90d561aa83591baa0954ad44d9d82ea209c2d145ff898e067c03b4069801e01a46f485ff001e01a40478dda80d339e49ce8069011e0452642c0592a9a0f6a08ac333065e126c0118291277e3b2408a8e27027e151c642411586660cb424d802312de3844275814f01724f4402c40698bfe4e7473c8333065e39cc9df8e7d00d2388409f85471cda0452195c1ef26bd01a69df8e7d0216056c2a78189104a56c40c3812913864b3c052814f090a132428a937d00d22cbc5b3859d16e501a66ce832b00d20ebcad29515275139e69ce8e79011e3af2761c26700893af624d80231d86055414893bf00b23b2446191e12a8d39e69ce85ff1ca739e473981551b3a0cac24d80232b72388475e88e511ce23544618e5300b238240348101244207bc16c82dd1312099c94b4e6d895a238c4b3845509a654dc73655b98312270c22a8e6ca73b4e7404795b7811639029cec5ff1c6738cc0468e728ab315649ce55b580624b929afc28526be0a02ad9c47d09161bbaad8ce21272e38220cac4c7032a01eaa64c01b0441513693685baa76b131c03e5375813e04b294bc37b1db600e404e8481003945be3dd834c9de71de43c4862e9dc33ab42294edba5364dd2756c7cd01d20dea6fbc7cb2899375624d8023052e53247794d9b8d5a0a145d593b48bff003c2ff8de9001e17fc0468dd51b36118c6fb4d9b9b360cac3af8e5d84de39369c68329058e0b2494b4cbda36e01122ffc5ff0ebe1d847268ee11d9e522c76d86ad280e0b2c9b792e1098e0a0c1408e5d1d5a3b249be8633052e18dc4148cbc9c9b02342ff875f00620cac35682cb050601d4140840503e639340c7818907621e048b750df8972437a726c4631c9917fea0285fe965700c45958b1c8bff1ab4a0382cb26de11e414086eb0dda17fcad7c7b30c5d569e07e8988aa4b0374084450981ca1422a74c1572a494dc614e9370a9af0094a6b51bd870a46f2999c49d26654bce02992f298ef31dca7453c98a8e4f22a59c49329655126251944897f31ca45fc402d855a00b2ac9c4992b4d551e24b9592a8e717a4aa35367871e51ca01fc03f26cd4d8e1569362a81f1264a075315804e4c52ad2c2a72b491c761ff871caaf71964abd555f87da557aaacc3f32ab154463cf9510a4e3126c9385431893250c298ec49f2639269e0c689a682d312940b44bab8d5a2eaa9edc89325091ad635a93da86a30e4c1a855238f6e4a4292dc0e11ed948ce3e6925a9c031eb491948fb91f63802a14c4850dd93bc616382c9236d01a614882971ca9003e0078083010239ca007c08300fe003c7788ead006e50a40344ef181061164767400f801e09bc0418ead11ef00dc024402d84de1d7c31282230dd2205c00995af0095003e1518083004610d40288333066200b445888f7001e128c356875f06620cb437593630c0e3bc472e400f8106003c761535988724d62034c08300d1081e2a7815b0b11043e0e894a680d3548c0a7807f1c820204739800f1d8600dc011843500a20ccc1978331065a56c47138207021e01a445888d329e5081e1998331065a23a447288fd11aa02cc07792d3009a23cc72e82471d9e184410355b18946008c24d8333065a056c27580b911ae230c4a2805908820a2430384651d9e1d7c13788f30dd25124ad7d2850d3956b61fe82e6ab571ab4376552381063842a14d2e51c814db6134804ca5ab15042d0400f81064b5400780370102119473991cb1d9d003e041802300a238447568151005a003a96ac07f0106390422b8ead24ab00dc9724e5389de394a8cac4e31dd53af60a08ebc8a13038428495229de7008c198832d0c223bc614b82089dd704048ca4ebd86660cbc9b64dcda4aa1c5247dc8fb1b993a9e0c5841b03c13a1e31187949c3b17ec70e4e5386660cb400f8151017138763419198933f267c46048fb91f63a1c0448eda801f0ccc19884351d7a235c00748fb9db623ec7758ea71c3a394c02e4ea7804e3a9a775ceeb00563a9c23191cb1de13bae47d805106660cc4030805d1d4e129409784351dd622c44698ebd1c3a394e0b180871ca53af6199832d09de02e2733c15f25a923ee47d8e87054237366e680831db523eead582a51cce23ec0148ea69c5f04bc02f48fbab560aa477982a51cce0a24ad8805106660cbc198832d2b5e082447b88fb11623f7c015802d1d7a10e4ad688091dd6483c729841107b604bc0a381351c3a38bc2a79428ab5b23e44c295ad0d9156c63098ea6ab5f10d475355ad8e823b6aad5c0811b9956a6198832d00420802a07c28f281d12ce2e585050966) (ReplayFast.packedGroup 6 0x1a8439386ccacbb1a8439386caacb71564096565988c2115c7ed565788f216ca90fc101243d4dc60aa9370ac9f0a7c973564b89ce45e2b23c69d0d3617ec31855c18ec61094132829f06514a7e01e844c8d7b11d446191e11182250c24c86bc9363057cae04073850e4a7c039400988c2002473a8457136243fab20c0fd008d5886232918480130024b2796212c8e592c9df849b2b6a115c8ac89c302ea0624b205655aba214343be84d9069a545aa4bc1392c4e525ab29d03320ce4ad48be564fac8e00c400496212c9e4bbcb258295277e00c424d845725ca594c2618e3f271e270c227844d08120b640c7850f0f1e1e4cb07864eaca743748ad9029237e481cac9564b88ae1194b25565180b2053c81b564fac8e4efc01896210012126c21a860d0c26115cb2590dd2c924394261938f1386113c87582b5031218d435087292b2a4122b26c14f00b1581e0189605277e10e471f93af2c0d592e9df80312c0a4f2cb1f80ff1daa3b44b039156ac93439c32090dcac8f5884004808b1c86115c4d890a0ab1b1714ac65645806258149de51e98d421c8c8f455b182b656c273ec15b0a9e39f2b21c15110064a9ab20d17f206a43a4834828d25691a963529186ac7f00c48dc563d8e521cec8c3563b887a07c400e5639866a0332b1bc6130c1a439ab1ace5f1cc24582352c45922b515163528545124158ce33a8bd6826704cc9f6562f8f6618c2b0fc9b5105512be257961e8d6f1adc140562d871e0dea73fce7f1c464ad47055621811e0026018962108c20024960c45721fd002623080092c52457cb18962f241e4bc496084572c5958c622b905eac5f3b5c4d895c6ab2b014c2a39594ac5b1264029915322b6437402d8543040958ae2719430ac5311846dd845713623d8ab13c4b90b9d028605084f6ac4b179c2a48998ac4700c403a562188724aa44d85499ac2e52649a7561f8d421c02b0ed2af0d91586e0b19330ac3305d44e156178a8613bc09e8568ac2b46dc8b08044a22f445c88086372235584e14988090d914b0696082a503de1e04030847f26bd5846261844f138619140c9818f2c1f45848db804cac1b20240a1856aac170624a535609aafa0d3c3db858689b71ee426d84faac0f10e4261938f1386064c94d9481048248cc2295605820e3b0ab01c23504e558061fe8428899b0d0c26655ffa40e1b3aafec413217157ee2759028abf31a8425a8920a7bf13ac9ef55f7914610b2afac293101250e2af9c401109157c6a4d83e2abdf057402e55ed88fe4102af4c1f10c09579602995e8abc7105c4148878abb71a84366542b854a4aca98dc2931012053498d483d907a1ff29f9c15d27e522c602988b0917322e44d052c180620a940f78061258211e423d942b259e4bfc00e80e32bb65794af18044924b014c492523b820a48ea492c547124a1682af5c4a52a7157a62a194b2abcf0ffc213507d8c26183483e55e5846a099caed55e387264b1aaedc37b054a576aaf0c0a3003948f691e87d2abbf0cd419c8224abbb183457355dba5560182aecc2192a3538be2528e2eabaf11ec030544581fa0274065444784ce09641bd41a38346111ca2255d581ba0deaae9c01d013a3c72ae8c0fd013a03b2ae7c07909021214263801d050e01d4090c0e30241572e39c87272245464e39a874723255116ad381aa975f4a84a22844e834700c40d195ca888f00c45d78446ab9b10e49d789b0ab7f099cadf55cb975e0dea756c2e523d938fe2618eac801300243e587cd0062114471f8e7188ae3ac271fc7cd0f9600c422884551c7e02447384f2185263c82ae4d2330039571e22b9158ab8b0a9413955a99d5e1164768559d88c2517e22b8f628953150c25440098012517c01892a90872518622b8eaea8bf1154a1d8e6f012238f2a1dc03108724aa2a1cc6a10e52517a499c9331315209600580b8895304dc2b4446b81ba028c4124119894a5182004c4612b52046422b8008840b10d4a1d4009886a43fc7b19159263e56740738499048e09a425484c7099243748aa915b051e503c3508205130200242e7846b2871570e0b095c18a9e162a102c0290c26503c47f8204ab7f0d1c11055bd8b721b3a2d0c1790a8e1682addc0530a8e4dcca0f55b991f2002410252b1aa1e2024958536982924da2adbc09f02ba032a9b4c4ef26d156c62a78128ab53130c07345cf80a6173a9bac55526e9376e309828f0d95046607384790902130c2638ddb28524c7cace8031008e01841ce82a5238e09cc03a837706e207cc0d58119003950e682f816122a5376e2318ddb01224412090c405024206aaa14cf7508b23d8a073c031259e039c97f53f58e0225444c052f78a9e4fd2235c46b25ee45529d8c14b029e40229d7c03125514e76114924b06510986130834704514a5e0a58155215d45960b9937502dd430e24d802302823b24853d1e300b100e601c94389d93150c0a0856a9d7b11f424586ec9d5b1f2c3e6803d08a539f60c481289cf305540a7900a9ce7136427b4e6d85a6064c03a4b2b9656013272ad38f05a60b3c7c784c3007a2cac227844d009a1f2c8cb8793236d09b6210826d0651394e27384eb1c2d262608089889c6749ac98e4e278d5a4eba710c5c10bb2430a708cb2b271e0b4c16789c3098610e401895a713124aa4082940b1d5a38263e584529657))) (q (ReplayFast.packedGroup 6 0x56ea595c9c32a4a2caa8d8c14f068646c402c4e1b83924b3a70cce1b1c320dea8b6c45508c645b2b65d6cb230a11648ac56cb88aa118c8b556c9859649aab63c4c7280d369e6d38da506f55b16165939eab5f10f423d84890dda56bc37549258a0a2492b61c943088150a6a14845508c63da2b60c48f092e3dc2b5fd53500995af609a8f36ad7700c4169807507fe0c9a611ccb1184619a465a5607831e581a5b3c031280e0b2c03a926b03a207245b391670f161de427d56b9806201d40e78326ab4f10942f581e4a00304fc0aa9000a81b569ca0656b7a2de55bc37456b5a9f60112b59c24700995ac614d86a10e4626bab57c33325c2592a017c5db005d5ab62ee9172a4571e049154b67890611e48b392d90b112cbe5b48b2f0b2e2d9ab55c03100ea0c9c06e96a987320422b53c12d02e15a9623095c6a8835104095503b89d6139c81d51c3a5ce098c0f791c32cc95a8e31a91eaad430ddc1b28108ad3f020c03f9008a73b0ab43af82650c4a4e74255569d81065a72a32d46526bd5a7603f90b2ad371fb4b4cc7ab103d5a5e15186ecad2b5114067833b06f55a4e24d80232d230554853968f900e4af2b46c1791f315a2e6f28de70f295a26245858aacc30404b309492ad0f07cc1435685900e15bab41c09f2d03055c064567f8c0e389aa70c0fd26694a6699a80fd25311e163c284f6a95b1d7c9bb4783897a151c0bf94ac8bfb0a7c13196632cca07bc11095bf0f7618ac3c1843d0f1217f49af8281013e0b24a7053e980924fa4026567da7461f743d68224acf70a7c1648322acf3100438d567784de23dab28c2d12ca158e619d9638aceb051402c56738f961f1c34d5663866a0ce411051eb8d6647aab28c2d506f558de3ac82cd06454e9e16593a6ac5b47443ee87af0b15570619a962cab530b349684707859a1c1a9d3c29f06453bc644993a29da7201420a83e2857b0af4778938f1da6592a75bd5a908c6115475b515d93864572935c4250ec64c928aac33706720a1a830c15520c1439e0c793a69de30b2c15e455d900a1572769c333057938ce230894988ae455246fc49b263a49ac98a47658976248215ec2bd28ee1d9245dc4ef19e10af623082bd117658dc46f894908ca46224a4d663006e4b9414e80230936252439b90331de2564a4a4c29d0046126c4a48059118a16e4769494988ca598c01b92e51c65237e23290e6917711843b287590c8223cc8e6826f1a8a03fc08384571d5e3ac41bd8d3b11be190a3b2c76511762524ae0966d2bf7115c8ad494991761d944a495c18d7a598a4a4c8bb0eca0af4ae087250046126c14e86a10eca22ec4a486070d9626144a184412cda24b422b95faab8359b4a60c45722b92526b328764917757043b2c29d057a008c24d84610eca463c87588050c2622ec8c386a50e6e00dc36492e52ca2262a45dc29d0046126c4a447658936008c15e829d08c259d435086b911761d9431696730d9653044c28d8b128614c422048bbacea0a7415e8023117659dc39288f3125a03bc81c959309d6053c1a1894511ae02eab3bc6a1053a008c24d86cb1316231c02c814f125a09bc22b88f7205122ee35088baaceb1a8414e82bd0046184cb1b88bba1da24b439288bb202559ce39187252311252649690372b262524b28c8c72ca159c63dd940288ef11dcb37d1e10ad9570604195c0acdb099447b566b806e1142b34c63f0d6959960f7829f2ac9598681592d29de325244638e3300b13b4e40286c89d9f15042b344af856a18d42574c8f802e033a636c29f05092c5639286a1117525069d18224925b040447948bb900a053c953455d8e4a576a15ec941057a0a6c232855c8d7b00dc8dd455dac9600dc8dd846121cd0af64a0966108ca15743ad8425109a1c8424d82bd0202592c01b91bb2cce020c873918720661a844969592857b06cc17486b9009a098c18c83130c5a599c6368c8f162a0fa41c38419010624ec7678ed3230e598c15e803711764b9407990328abb1194b328023093610d435e81012cce157421296650d7a040407f802309364f3404190e71da240ccac98949118e01647788b1d025e04e475390669de33b4421293cd1de20c9a35ec6bd2c971184b3146bdacca599c011849b086a00dc97296690abb17a42f5808321ce40cc8be91752c9613ac25d931d02a21af42ae5669806e4b9421280230936079409780591182250c23090e72b2640cab33c4612c6d59961318049006e020cb31c46522af115c8ab5661928211942308fecab83098c02480372cb14f363e387c911594cae69d9480a3ef053c8175061827e418a719c14f2065237e6a288de9283109435c802309361d8cae0826f264a0ca41448461265641843098941009a040471985eb23ee0b24b2387c72cc6251c4a485b9118e0164b30812f0d421b3c3ff858709f61e4c9e6566382020b1c8db95931c2538ce30982890046126c21a8e330d4212f4b2589490aba231cb26902eac9750c42739593205d38ce8bc964b206e38cca1856619dba3b7c9e65061884a1d8c13793251cc2397c830532b88c210943b1826f06524c94ae0802309363edc99595931f16597e080804ca65737bc6f58289084a25244638059025e0b2416391b703ca05542f58fe8928310943b1826f265515760278947128225242dc8921118e1b3c2ae80588d9b) (q (ReplayFast.packedGroup 6 0x31dc5cb8b89076a2e2a5cbc3c707762e5a774cee91dea34fc42f8d829deb217443a8d509dd321c443788571a85037e06e80df00ed3aee35486049cff15249a88ebb127d399603c840900ed38661118391088e34ecaf04dfd89d2409a6e4c4df01ca029a6d3c7af0fb933966d48e9299bf337c6d380831b9233946fe4dc9ad56369c047848f1b5200e47428031277e09aca508dc9259e05d49728e7e9b9300c424092a89b870cdc5d54db7890201e201ec03d0986113a6d3ccdf1b521dfc3c983350676369c6d181012c7203240b284f69b4f36a466f8dc91b3e4efc6e18da7095a00c41358da52d56025c09d84d308aa36dc4e1953702ea259c47181109b93337c6e4806719cb4ceca684cdfad5636a4b588089241e5abc3c6877f06da0dac1b0879306de0cdc19a84fd1c7a38647428ee9272213bc7328823068633d466f880707723bd42128ce4ad6338f4b558dfd286e0022b57d20302c659d2b40c33506760404b4056ab9d465aac734808f1c7a36cab55d417007236ccb45c0831bc159d63bf8793066a0cec27b80ce9b4f0db41b5836106de0cdc2a085471b7e39f46d3530d898a4c32b2ac2ad04ca18941145647894e482ab20c15b2575582635384a328cd573e3bf8793020213eaa13c339066a1894a1347038b361c0aae4c039001156a619b833b02b20492a93c15900bd52861448dd6a7571ab48aa426b866e0cec1354e3986720cdc9d54e35808600726eec337066a38d45c54dd786720cdca504da99bae3774048808f1b51375e6ee82e90122022471c8dd71c7a0022a63c337066a0c1c544948d87662a7aa45c6e50c6150361e48c2aa8170a94a03c36d06d60ce419b827f050a1acc1734e3d8d5a0ce419b82a9050937766ee9405010e38e46ee9405010e4a7c22a8e3c9bbb00e46ee54058f221e343bf8793253e5a2c22a8de0a7f354a4030539185564bca104c02504114e2e19c83372b513a36230845b1d194dce15692f2a6770ce419b82a329414bce1319662a5db128c9e952e182c24aea94fc43906720cec99d4e3597620efc5cb4ddd9c6a3774046929f1b5d4aee2a78330a53f39a484ed395001137766ee80871c69425e24f849b226941be3118dd49da709941568625095608a434e88192aa53a5601e84c308724a7ca9095c8924b053449248ab915e22ac3eb883b06f51806300864e9d2345ec2e2918292db12644b64e6d859e478c2b74e5b8c46531a72ac6532a3a18cc1114e3b8906162a712c49b2d8138462a393730225383e1c9960898435b0c460494d833e4dd20cec19d131524ce0a98925901215ba1aac7b706a500e69fc80388333007cb3a4039ad5e522c01c8eab00725abc49280392d5e0d5474b8e3f1d1e396c24a819908ba3a820ccd6af04de262470793bf1d3a38fc747843700620b2ca0280751d4a06240cc8e2486ab00e4b578e3b06aa2496a1b8db486ab00e4b57808d1d2d00e6b57948b00723aa41aa45a18b42507a25ac54727224d1a202c4c72a0d0d660a8931d23c6527a1aad48b2d5e00e41aa94371ebd0d56a4596af007244f40468c21213900e601c803125521204a03426b831201dc241812c83330094350829b292d00e6a1b8038828b124c24891428073051401c81991c225abc1358f5286670a8c1aa426b828a00e40cc826a85a704fc167426b828a00e470896af21223844b57808d224d00e601c8e11006239b44c4906f163a09ac9c596548073131c01c835906c6502a167c0212a4d06660cc96af08b63d520ccc333028a00c416580752b9e07cc0cc9407098e1214b5782cf080a0a0c151845f05a65abc49284b5129a24cc350826f19325aea492c4b5226e44ec35089248667117c1998b28929b5abc492833312650b3e01882cf291a01d2492c4372126415c2e5892485a7253489b42cf80620b3c169940d2c822c720a2c14518430b2c976931e96cf0d0c67f496d8942124c7aa4145a86e05122d0c5a111d723ac4b6494ba5e625620a2d2e116ce0514b57894b1eb611747a9494b96ce5abc0a2894b08ba30824a5d6af12953086046909096cf4b84b578145224e5abc595c45f22712536046909692973d6c499c08d2131182652381fd14a517fe30796b0828b50dc0a244af804a051c25744ed98fa30840fe8ca8895f0d0c05943a181c2144a0a2d6af028a39541d0846988923d521d0d6b9053a0514b5c86b92d5e5b34b6483a10e4e11a45b384af26e24082257cb1526e24512234c03125750e8680f8b15227d0516b5c96af028a3cf414c96b9028a5abc7aa84931e5a3cf478986b9028e0d0c1d087631ec215744998ed287435b1cb578f550742112622d8f52828b5ae4b5796cd095e435480f96af212603dc14d84a1028a016446088d5117a252c01896af1d223a54027826f162a0d0c89f80b301761d8c0058005001a025c04c84ed2362415c30386090bfe44dc25c854507ba253432b851908d2112434b44af895e5ae21d0c26f009a130c4e1929f1656037428783a10efa591a84fc5f51afd12beb5796cd053a12bc0469004895f1c9c25086a12d5e2c540a789af00b2181c4628993095e1d8c046909e895f09bc02687272d5612bc34b56b9ad5e00c413796cf280a326402280311cda46dc16796b8ad9f5abca02913b213602347ae420986860822b66d6cd1e26009479e56cd8042007c80855bb886e) (ReplayFast.packedGroup 6 0x155c3e487c703de2cfca3a94fb02461d84b6286ad0c4a22940d786e32b32592c74b84671d41048eabe83fb17860e4c2138b350aae048c6d087c90f8e07bc14f9565069253ec41188a5062a00e493781af090a4b0a6d0d16728b24b0c93782cb035d2cfeb328426966b4a443dd96648aaf2cd41c983fb1786109c0f7829f058e559435b855728e92cd61c983fb1786109ca7d95c124561ddca3a834f2522399c908829f08fa122c2aa921d28c60c541658bc91b8a226c75e8b351be636ac6e08da11b9605ec4048b3e9be737fc724807f1be537fe6ff807f1bea39426ffcdff1beb0a744048b709b8b518c5e487c90f9a165c59a4bc9979236ac0a68dc0979305540a58e48966b392c6e2807f1be9155e1bc8349066a484424387fb0aae2cd4ac78795043e090c35a4bc3820253aa59ac4870916563c11f921c8b2f2cd42cb8bc30b3a2f4a2cbc59b0b2e2f2259acb37166a16545a057278fe651d2788d0cf1e213c0e7a480891e055336b9394bfa99a023ca5f57279e8643c4b92c0831f755c8eb9090fb0e4e43c2b90c7410e5244f201dc03b00e95c7e24e84a11ead53ae1c9834f0eee0cd41fd94eb043234ec02454eb87f60e4c1a787790eee51d43dd81ef066a53ac00c8e18aa830a4caa054eb839e07541c9834f07f61ddcae0877928ea53ac09355f99012054c2778bbeaacb0e4c1a787bb2ac908de9f8916e846708dc11952d5896e05fc2df92d4a9d30404a744473809a4d0423995f8aa8b1ab41538bab03de1bac37686290c4251943f992fb0f2a155c24647d98fb247bc3d586e681bf13240188711008e012473280df2a895c76131965eae370b34ac4546d8fe651b440e57198432329a119c23300395c5e3cd866d0fa55c56a6e9220ae270a94946847f00c15c465dc853117b11fd63fa8842a34f184c8d3570f8c823ef28f4c23505cd242ea128f92857f242c15f419d804612840ce91e8a3bb13248ee545988fe5162b86c39b2c59082e2bf882084071ab414140038416000c101570b8c26183c8a04c07980e35040db8c0e980f07140dc8c0699fb33f41d98d40ae13169ca04507facde261a83ed07d20fe431266cc7790f1218c260accd900d63052b83d1f3064d5c063328c5898af5c04b838c570cb6316ab83c6750cd2361ab82c66d19bb33743e957018cf619843368c54a0ff5c0483f861121355c0e32c96fcae0318343079074adff1a2493056fd8dee5bcab7dd6f32df31bcc8cf56b18df619ec66e96b0adef1facb7ac6fb2de720ac3a696f1932e26f24cac6f90e9a26544bd89a50c721dc43e9558b8cee444e0fe90d8a1fb444c23090fc8dab204436a88192b155bbe0c88197088d3a1e74386e6addb00dc02356d1a3f259760ba84b2ac7b0ffc214534f82fe12d296ac505269e23ac96a54b9812e04ec05a51a785363082172c2e5234d338e4bd899499bb52e43a64ca7872255ba5d1c33507220dea5c9c2192a9d2e265c483bb07aa0f4c5d14b8997262e241ec8ce297270f0c1e08b9297ef0f541e18cdc97eb163c9524bf397e6328c5fa859d195d2fce6538bf30b2a2fda653c5970b36329ab12c3b5079e0f1c6714d939a9e364cb698d4ca933125ca4c4d4f904e353ab0bc85b2da1308624d8c20a777128c9dd4359893e0d62af3c4972c2d5746249965cab971d04b1e46cd89261b328c9c741232551e63a095ca9c43072caf345db8bb638825fcc4bd17f1506e2f3947883e318840f85351813e506a3d4c7a926a105162478144a12f125484b4c6d83de31b2acbc1972c494fde01995d089570ab42555315892e4c52072c0e527ed390e6d48e429daf337c76b52a3a7c24a8aa10c48b2841031604f941b01894e5e01881892b2e4e5aa3cc54928f15bae0ac932cadd3058c99655f9809a4d049dc821901912ebe01b8baea6eb10dcafc52b9898a4ae2837c1a107564dd275dc0372371238e471934e8c8f187c83741f183e2191c75d56e782c64d5ab71c4c92dc55b963509435237d5b8e97786b305c2004c00a848d00f6048c9684b23964614f46b256e1a62209a48e0967d0d3947960a891e526395b66b6c914922a21d1487c56d9adb243dc39b90fcadb31cfc39d914c88635b640408430a9b31c3c20588449ab3536479e4d559aaa147c29b8d58adbf00440244f41853a3d02b6ec1510bfd35566aa85251ab931de3c28c77088d5b36b668c98adb75b647ab84e91e255b6627584e71e315b56b698d931b335b4c6cc4d4f9a9e364cb6996d49a9f215c42f88511a9d5b5e20482e69b3321ac6cc56d390e2216cb6956d590ae213c6a556d390ce365ab68c84f10b23502287c36f0f26143ab67c311072e5802610c02318420162b66c29b052a432265acc991e860a3c79e4cb19962199c65a56038626580ab64c4a72a4d4da624b9368ad8f075c02353bb902e4eeab61d16f0dcd56662aa84392b315b0677986e69c3b00dc2278e1d00915aee350849d0e523c82b5cc18d294d4c2e2f4930a9d93127c76453b580624ed2301c23d0c061942ae9c1ef2ba55ac633d9422ad570e6c3d688a10fb94d461c080af068945c634591ee9deb0a4414b90c8818b13e404f923b0f0a31dc8ff8d3b1dea031407e837b088e07b4112801d0f724bea77ac4f9013e1e1463b91ff27864bec8b847858eee1e1263bc7930efe13da5cbcbe917ca21645e64b6396c6))))) (q (q (q (ReplayFast.packedGroup 6 0x55f41c9920300be017423c847b08fe50b403d8f492ade2264b8c82130e36563cab68037296a49d462d4f499e923e040a192cd1f22022481e4f81836a06fc6048565181d3d2678181b5037e30141e28c0e9e07421c85780891f4d31767738c5c9d7b3af4707cf031ee101960978e0f2a6a4c5c7278233173a0194109801d0902121c2db4ee79c5a0ffc724819f024604040978e0f1dce017c23c847d00f604a4786cf0d1e523e047a48089205d3d267c0813b0112418a794d01b02764142786ceef1f0202240a981431ff53bbe0a981431ffd3b9e0978d27024a04a400b848b050d3af675e8081029e406a75ec14f1f19394680d814f1e91393e23c847d0b6d38b60cf83931c5939260cf839307fa38b621395c10eee37fe080834e9bf7073c6fac3ff035537ce1fe823f2b8108ce1c980bd0465372e1e18b689b83213c5e94bef97de218c4278be89b232e645d0852d1735362e4bd86388aaf34acb4e85569a573eacb4e8f369a4f04bc7078b9c98db052c09f903e98c33c2c0438f38978711ec2438584972f00dcb25419f833e0c7418a831b0246470413f469b88fe5a220cfc19f024655f419a869b0eee1edc3d887bb18c254d405e80c1172e4bdc9018c6d17862f942988bba9787480c5e183170dd2090c668843f09aa43547aa913b052e52ea668cb6517320f0c5df4bc3a406161c0ed869d09aa2f0c89c4c6d8b0e076c6c5826f0d392e5e34d8c612a6a03043bb8335292631b46309535018202f434d87bb0f621edc3bb819f024655f419a8b97083a36425cbd4fb1a4e0c5c34e82a129f610046688b9717864532693c3fd08020f9417486e900ba33446958d27048531b663095350d361ddc19a81db1b2210742fb4bc380722f0cabf8d8b1b220ff46364d91963a4fa2636c2e907ca1004693971098c346ec1c981230d361ddc1a481090836570411f8da08d370e4c1a6812317560e4c1a68c61069e10949d1869b02464a440e7957f26ae106c05e819f18da20846c8830d0622372cae08ee71c5a371c0a08dc09b9707b411f82232c7618aa6c8c393069a048c6d04c6d87260d3463081232522076cabe945918d91a6e132869d0d36087c6c84da1853e54326c8cd870645362e6c596bd1e51362e09f814b208d34a63e387c91149318663094fb07260d34694967a9a5720846958bef1b13201c402914297df2f9c5f5885717dd34ae410914522a237d47b04b97972e34ac434885117a534ae5f5886f17a1112e2258c3c98b7316c8238143217934a61c992fc9a4f10fc5de8b7717762f045cc84d510ae5bda630c393069a098c1c99291069a067c63096731c9e00e49ab8dfb00fe371a630c393066a10749f4834e98b7053409a9070833f195caa8819e8cfb318433e86670cfe316a65dc64b0d4e1304612871a97870ffc5b5419f833e048c5e18cba9973199c33f8b52987f162c2fb4c3d89c21ff43ca4c278dae18aa612c7c9080257025efc0bd2c76563c21c86509787349c5e18123061a0c546c38b350f764a44612867b0cd234ac65c83c117bd3096613866116a630941e08c3c984f2d5461f83c1184d349e5e18d27062a361c6948b349b0f0ff43e582412b8134a669383151786195c1c9833518c21f2cb2891f098c319f46c8866b18c1349e0cf8123197732eca864b6b96d6069a668c3ff083655fc4884be196ae19ac5f04cbb9786067c10f831b296932c60ea95689787067c0918311062e083c13f4b3f8c0e2f0c59f4c5d8726042262cc07f24cd30ee0418fa0984703048d14b9d973a308c78681431e31308e09d924e973b053c8004233869e1df4053419f87260d343bd87772a6a0304ab8954f22de195c09182332b8210040cf828918462e74b8d864e973b2e7461d8d2707822f5261dcc590cd230ec1e08b5098b334a41e08bd898ab315432e86770ce6317262acc550cce19ac62c4c5598aa19fc6c44c2387260d343bd954f22de195c18e8c23191332246588d870cf23622658c6670cc6362a644c65d0cde19cc6c8419f88020e4c1a6877b2a9e45bc32b819f063a0c5c6118cb10cba19cc65d4c23a33219442608706833f54d4060840107260d343bd95712a9e45bc32b819f0ca2193c260870706365c6a0cfcb350636067c6114233872654d405e954f22de048c6d08233047a2cd418d831519a254d41c9916f2a9e048c6d081f32b1d067e644865b0cea067a644ccc316de0f146444d2d97c2197c5ab4b9d973a0f0c1ec8b490cea2e825cecb9d07822d6433a8bea973b34b432f8c4296d75104092424397b62e741e18b6a847b08f41214da1803612246d08311050d368600d80151b42091418a8b349b43090462fc48918af006c1434bc38cea19b451e4b3f947e2bdc3388ae8966b315c8cd8d8b2e023622091c3fb024654d41c98b350202109a59ac3fb0726048c1a687772b8254d419a825b27d1090e121958e8aaf021c7ba419f96a630941ec8c5e82470e4c1fd8bc3084e07bc14f812324560b1c35b412387260fec5e18427166a155ca7d8b3f043a368409188a3033e4e9c0d7419f87f62f0ca7d8da10246228c1c98427166a155c59f821d28ea067c2f2935717921f1c3e5869b1b8a371cb4e8dfa9b8b19f45aa94b717c937067738dc71bea3bba6d0c39307f62f0c21381ef053e55941a4833525f634ecac7412387f62f0c1c98427166a) (q (ReplayFast.packedGroup 6 0x72179c07318b61fbc611828305e63e322f0c67517b62df459c8bb90abe01ac2f0464f977a2fac5c18f9116ae157c2f0c2f11f81165e2cb8d2d17b1165e2cb8b510cb62d4a2cbc6690cea2f52270c4812a750bce1c987bb069e50b40cf82c100e6195c62d87ef18460a0c5f0923526f6534c17942c18506316c3f78c2300e60e4cab7924b058239243db84e10b2e195c107804317be32222cbce490506316c3f78c2300e61edc1c9956f058252d4270c657043a371491885fb0c9e32ec91a42c1833e492c44c82f2848724341604073872601cc3db8243112a1f72121c19f00e6138462d87ef18460a0c71683ff06ea39246128123066a090c2f092ad113221341c9956f0f6e55f42cb962307ca3b9c13488f70f4a1a6471d8e4f0b6a49b43c5878f09ba26642c286551046189434a45978b2e47b475d8ee690171beca3e47a597363fdc5e94699837214b459945e1833e01cc179924a89c3076c44d842c84870a0c62d87ef184601cc925819f179e090c42682f3820210b2121c2831c5a316c3f78c23184a2fb40918ba10fd639245c1807307ca067c12190fd11323e9c5f24243872655bca868b832afa5c64121407390160bcc62d87ef18460a0c612957d00e6084c7818dc1179d090e1788b57032b14b45a64073901655f40918c251c9238b41f283ff0506316c3f78c230726090ca1682f30f4a08cc0cf819500e604041a682b3085a1e5c452875d04e6161c6c882130bc213845998bc1177a2d6c5a645e1966e2f3c5a78b5b17a513862af90bd0bc245d2109cb3d177d06564058c5b0fde308cabe82f30b0e0a0c71683ff1c9230941c98109083e0652039d57d06ea084c61e8101006e0d2410c82132afa0e4ca168375066a1a6414380730916138234cc3ff29f20e843c784dd276a266432a86991dcd165e2c783a10b2d202e1798393048650b462d87ef18460a0c71683ff06ea30940cf81232afa1ec4aa7834f042608643ee889f2aa223dc4b283a10b2e202a4b2c3ff0b6a53e43c784dd2a061a5a405cc3d006238cca6647a596ee2cc45ba8b87170a2df45bd87a50fce166c429855f2aba14b44dc8b8312ca202c35f8b81113e4e8a179c393048650b462d87ef18460a0c71683ff07ca3924612819f024655f40ed8e2f085a2134450904705e62ddc5988b8717062df45c087a516762d14abb89a1136e5574a38858f0b3a1bcc37b8b7916fe465c3c7869d0c9d2cee1c9942d16fa55f45ae8b7685e70e4cabe942d2e2255f41f290470f420bcc5dd8be5173e2cec5f48b5b16aa2d760218075087e53325adc7e7065e1f04116838b2aee268449389b7123e55745a1c17d07510bceabe90470f422d0c5f68b5d16b608b41c5957705e6491a5aec393285a55f4021807517ba53325a1c6bf0df64a4c4de899705f21d2a121cc5b0fde308c1418e49184a067c09182430c0e32c45a18b5d03b638bc21686e9109a2da45b88be70d822dba5b4cb690d8a2dbea868f4e96d32dcc5b686fb25261afcb78874a96bb55f4668858719722d742af8b690a5a40045b74b698d8a080c88c4b5d8a5a40045f54b43824639241418c5b0fde308c65882ed2afa048c1418c5b0fde308c0cf8e4919a232c45a18ffb0a5a2da471782f916d92d0eaa783930f620d3c4f68b5d05e22d0c10780432b1d4006a86954e8487316c3f78c23050639240918393048654348b74ffb97422fac1e18b6e99632dd45c283c316b91e8e3ce87a317d5308e0ea95668fdf308c3f784a5240632c27fbc7eb17a62dec5db8bcf179a2d3c3ce86fb2c3e372e33d95768fdf372c72483932ade1edca9193d710461fbc8204fa78df6135cb794dcb850638b41ff8e49184a067cabe8dcb085a076c0ea93a3032b3e9c0ca8b3d97d614b45e84195a74606542988bce832b14b42af8b3d17da3e44429859b1fee06548c84fa7a7462edc29b8bbc9e0721944298bec9b97316c1418e2d07fe0dd419a92ad02da372cabe8b330a6214ac59e88a1166d372e62d83351c5a0dd4956816d1c924cdcabe8283033e4f547d38b77170a372c7fd8f03010e05dc8274f039e06139c8404ffb810a022478184e72125372e6e58ffb09ce40047814fa78506316c19a8e2d06ea4ab40b693d50246392499b957d00be017423f8fa70432553c035903d208f2fac2988bbea07b372c2308ffaa00302447e04ffb9fde20247f44fa7a3820a1a6e5cfd510123f3a5e3cbeb178e146c5df4bdd978210fc5ee4cb99736372c5e84be199722f827c8cb3d00d62e0a7c6cf8d0cee4eb27c6cbd90cfe2d42658d3092a6905b6060816c98b738b41ff81230726316c2458cb102513b9e7738f819f02021404490b29f033fb40488faa98b70e4c6588c5a9dcf422c7e28087221938ee858908901123ea2717c1db2bed2f2e5e78bcb0cea2d3a62dce49024638b41ff957f256e54d2141ce2d07fe048c1c9812f18b6076c141957f02111a6e25386e685070e4cabe8123033e392462d81db085a228c44d82831c5e3d2423092cc850704bc488869b1c760a0c95b82b29c774e14a1684a30dd9317623c8e3a98b704bc71683ff1c92048cabe83931dce3174abf8c5b1222161ca2c92b72add30f61a480bd066a563cb1d848709124bd461e4f499e92425409a90589e9305340a1903e98b7048c71683ff025e3174abf819f1dce10b41ba8e49184a) (ReplayFast.packedGroup 6 0xd8419b83351bae10a436f8413185a30d41df8c4e835b1ae466f8339066a091c1268e5f035a08823c7ce39280d1d3e3a7878f0f461f9c9c594d08fcf00e43d247a3a99e1e8c04787ee8e9f1e3c3aa874e8f1f1e3c3c8877f06da0dac1b0929f0ca21f9c35c9417094e1d4c9048cdf00c21f6c21482731cbe39d47718ed10db6104c1268c4d1892196c62547e78fce1e3c4ca4b218cce2ba24cac995011238e494f8de508ba37e24cad29f1d6e3a4a4b2cda91c8602146f587efab923a4a3f3d38b0fce1e3c3b647e78f1e1d6c73a8da9241e1e9473d8da91d023a143c8877f0f260cd473496af0c5613f43068e0b09de33c4a0594e68f4b5724734478f8ea21d5c3ac86410f1e09a4aef868b0f4a58fca6847a584d21e343bf881d263e1e946d48e431cea02146f547a5a63e1e94026836106d610a43c9836f066a483cb5795cf24da394c6aa81d103ae56a47868bc7174a0f2c5c647a59bc23a4c0448e688f1f1d5c3a887590f1e1e94ae4803123f2339495580470392017a3d2c6410f4a1f9c77180891c091f9e76b878d0efe1fbc6ec8deb1b52483c40d8df110060dac1b08337066a10a42098ceb1a160d0c1de87e71ba51fbe76b878d0efe02240428e5f1c86483c40d8ec510060d8419c8337066a4b44b00841319d6342c1a183bd1c261f9e0b18ddc8f4b39bc73a84551cd11e8eae48db28f1f1d643a7ce3929a108ee2d7840d01d2211c3c58514824b08ec0924673810e3bea327c64f1e1e5a7c7c1464f8c9e3bdc0438f168c9f5a7c0468f8a8bf71ff497d45e188f61bb4318459787fa0c5421745659e3e3d5c09e8f12847708ec71b808f1c8d112e1ff83fd2c450fe6047913a85e7098c95942c180123c22141d08b221a02347a6423d9e763ec403f90728477022c0468e76846f02347d04213ac9644e422d912c833f50a47ad419582fe5262092cdab1b6202446de41239e3240bc047901a80e711ec24486ee80cb023404780831f3d010e1c9819f00860dc4213806502020964a9a40658726067c0218371084e08dc1c9819f00860dc421381950726067c0218371084e07540ed957d0b0e048c109812500ca348c2968d3280cb01cc1c9819f00860dc4214842703aa073c0ed81230aca08f46908aa118820a0c18282f11a5e3334446823f0476563c1a785170efa34640329196847b01cc1c9819f00860dc421381db024608f42968c38847b15941c9819f00860dc4214884d084e07540e781db0456048c11e852d15320a0c17d830505e2321c68f8ccb285a22346c3823f0476346c6928d1d2b1e19d4abc83f9069e26843be8979136e019431d955d0886167428a8d1685070a0c08581011e5108f62968c04824b01cc1e2832f04260e4c0cf804306e210a44268427039e076c11581251b02314c5708c0f0f821e741c583f1058208f46bc86692aee26844d48979123e241406c8d7105e60d340fb825285e71df43dd926d1aea110c31d42c187160e4ca9a834f03ee1eec6ba86752af226a44828252824b084c1c9819f00860dc421381cf024a14b460c412580e6084c086819f0726010c1b884270202048c0cf839300860dc421381cf03aa076cabe85870ac254d40928d27241241640048f0c824b158409281290022120c23e807700be3af2141d0512afe04a4728847d00bd084e0398393033e010c1b88429109a109c0ea81cf03b608ac091957d0426357c6b48d1318163144086838b07823284a168d630cea55e44d089a9136e2414aab8d6b111a359c26b8305049e07dca9a957f209d084e1c9819f00860dc421381d503b655f42c380730246084c1e28d0c842701cc091957d04260f14688421380e60e4c0cf804306e210a421381cf03b60de4091957d066a084c14186750cf634ec080834f0efa1eec5908d61111a0192141c799109a073cabb89a1136e0f146018283111a34542cd83f92ab90a0e2b183c505e6343a109c3c5186d01ce1c9819f00860dc4214884d084e07540e781db024655f4039828304261ffc1608b9916662edc5de8b4d0f3255dc4d089a9136e265caab8bc1111a2eec18284d70e9e334435f942d17710b061c9819f00860dc421381d503b655f410987ff0b0e0a0c0398429109a073c11581230f460b04446844b04562f3c5e68b4f1b960c141c592468897157c2968be516ae0bce26b830522110b06426957d1b221ffc3d1832f0fce14ac59b8bcf17a62d3c1f887c1071655dc4d08927136e247c5a187c284270a0c1c9819f00860dc421381d503b610a4abe82c1042622645dd8be50a5a2f32160c28300e60e4c0cf804306e2109c0ea81db06f255f4160844b2ade492c0f682f32b1e37cc5bb8b7b0a5a2e0a225d57d04250b061c98371084e07540ed957d0582084c0ea81db249608f4179c9f713f614b450142c187260dc42138429109a07540ed822b046e2fac5ac8bd117c60e2c17884d713290a0e1c9819f00860dc421381958f6237fa039c6572aa201cc1c9819f00860dc421381d5039e076cabe85971b0e00ec0ca82378202492a0cacbcb0b0e193c2f0819480e70e4c0cf804306e2109c3dd8dfe808701cc32b9551072655f40918c251c5a0dd41418c5b04661fbc61180730582067c02182f308f611f423f8657066a3e345f087bb046e48c42fd844a8087195c1c982730086087410786990ce6280c00e469993fa))) (q (ReplayFast.packedGroup 6 0x37aa3a7c7911cae0cdcb89874e8f231d3c0fb87910efe38f47428e690c62184c3c98da91ce91e4e73481f70efe1e4c19a920f2d5e39ec70584fd29ce22ea3a7ce7519be1ae43a7478f9a9e5b546a9474f8f4a5342276c1d300ed0456276874f0f1e045414487ef1cd11d3e08a82891bae1d3c276811505123b5c1479407001239623f7c009280d1d3e08a82892cc609a43a7878fa94204523a7c4ed022a0a243c7876689db4cec08a84ed05120ce419b878689db0454276874f1dad1e1ea9494128e9f0a7414c8dac89db045414492f2834f337c7574115822a00e40d3436f8cbe444a0d3c1a7022a0dbc6dd82a1034e0dbc6dd8339066e4fe21b7c1a71bd6045499d8ed7022a01fc72182bd1d2509fe76e929f1d7e1154754426ba55e15ba08ac74f0efe0db41b58793066a04540d38edd1cea09ac1738deb29a20aec0428e43241e3b1413f82691cbe3a4cb578e1309fa13bc1a18cc884ff0db41b08767241209ca135c1150e9e0db41b0827f0e9e069c76e81150f1a0dac3f782690eba397c422826b1c7a36ea135ce9300523b8c01887ef1cea022c6458e432b6a4efc1358e131d9638a409c805911860dbc8f0968f1d8909fe3b38dc304e506b636f884f1569069e94f8e8c822b13b408a8da9034e4efc746850f29f9069e0449404822b045405484ed04fe1d3c3c6877f06d60d843c981ad034e37ac3f7875d1d263b8c3c38ec509fa13bc214881f0826201c69c47878e9e09fc27681ad034e37ac3f794271cbe1d741b5878d108a3b7408a836f9dc60dac1b083350852104c1a18a7d19da10144148eca834f1d3c2768edd022a0db41b5806705ce1e1c76282bb00ce02a41b5836106de227c90792e11c86042471481a701ee05dc585489f80ce53423c3c36d06d61d3c03382e71dba13b415d827f035a045405487210efe1e4c19a855b0f0e509c74984fd1cbe13bc6358cc90db607f466947879dae1a8474993330c0e184caef8e5e822b13b413f874f06da0dac08a8e130f0e3b140d6891305ce37ac44f8e9292273b141b583610fde2624018875d1c8610bc9548ee3082e17742fb8aaa835b1d9c0d68ed0913f384c48995df1cbe227c30993ab1dad227e709874f1dba4eac44f49138e9e3b7415d878d06d6181c345889f0eba1b6c36b88451dc631c463a884f18e5227e25e8051092e10d476b86a1237e260449085431c525a044b24787a40636eca68808b1312390a08ac4ed0e9e1c846d481150f0e05940b389948f0f1d3c39084ed022a227c6d4808f241e368a08ac7871c3e0454489898b132b023c6d1498b99be1a8470b86b9092636a43c6877f10123c8441189811316050c703915f0112374a4c5ccdf140a281caf294b31c0e14fc198491399be385c2498da9011e368c0ac8e0700a6150c4049439086a383244fcda90fcf0cd419d91da8f0f36a43c396af161d1e1e6d487872d5e023c6df478799be1a842498f211302023cb3a8cdf1b52058c0ab8da52bca10d46d944ed89da382c73a8cdf0d7236a473480092d5e5342276c7210e9e39d466f86b91d121e343bf8793015213b43c38e7b104639a427e95f88f0f337c3508da9241e4aec711813b19be1ae419a8daf135e007c30392a70ffe540464144ed81521c843a78e7519be1ae43b48e890d42124c6d48339066e0cd409787e71cf617acb2081670f0e388c6d78097135e007c30392a700b2088c3ff88c11cae539ca7188d509da02e444f852d19011f9e0548cdf0d7236a43c6877f066a156c40488230d9a26044c588c7263a36bc0ac8e232bca2a3452e82a529cd09fe3a7827f1cea337c35c87670cae3a243f387210f1a1dfc4ca89130f0e39ec411880916711e1e0978e7519be1a8435c8da9066a05940b38e0b1b5e0acc4d786071d6909fe3f3874f0e421e343bf83350f0e36a466f86b90ece195c5a1827f03ee244c159816702c6208c5988b391666202444f88a303aa385c1a18c31185e14ec5864b3996622cf459c8c4e92270cdc19a8c1d18360ecc1df8c1f167a2ce213fccdf0d7209fc75480090112380a13fccdf0d72124c6d486a1011e09fc48980891689244e35c878d0efe059c4118b310612244c9438f210d96398c30395de84ff1ae43c6877f06c20ce419b82b50576455413f8485168a059c15288231cc6376403d8b31101238846274b459b3e00246d94b438cae2652587c08f1b9d265619b8335169e486444f8b39132a0efc1e28b46932b0cdc19a8c2b07ae2d223c3c74f0e423b743c38ed70d422c3c4ca8b43168a2d3e19b8335169e0edca064b4f866e0cd45a383b316912d1676b878d0efe04bc598882302ca059c6dd8e13003e4a9a5a1cb0f0822390a4cac995161d2cee6dd808b1c852c3e3f38b0f16762cf644f8891189d2cee3f387870e9e1d9c58786570f1a1dfc19b8335167248646278897104616046224b39909a0dac1b08337066a223444c88a3084e319c6218c3318ca314c1de942316b226840e589b72aae2fc2587c36b06c22ccc44f88a3084e0cdc19a8b0f185630bc61883c5168e14ec0ea8b0c961f0efc1eb8c3918822d240ea853b161d2cce19b8335185a0efc61a47878e9e3b743f3836d06d61d743c38ed12756375c17386df0db62cc462a803d113e50cc7574b31866e0cd49838995866e0cd41dc83cb18551f9e3a787690d72337c7718e7506d6) (q (ReplayFast.packedGroup 6 0x33c46e78c7499e311ec3aa8e268cff33946c282e904fe19fc3aa848908f610f424084390dda1b9c6d78d3318ea1944200836519e210aa33fc755087a10e457b8aef24c219fc51e4dcf891211ec21e8481208a1fb49204dcd81063f5a6e0cdc115e537165188867147d37065788867155d36fe0418fd29b0b1d7c6728489090e12046c2836906ea1f1c3e48e97164a3aac3988afd15ee20a442c885b1d3a2b7455892c503a610aa6d7cd7515f22bdc4338ab09b5b0054240830d00f1367e6cf8adf15c2218c56e4d858ebe122423d8d852d2d36965048a0110c6280a6d1c48700320724b534d9f9b3e2be44378afe9b3f21a44328af69b0b0ba413f8d849b2335e457e885b15ed361e5418861152136166c28d868bbb17745554d878912006c15182849af335e442f8871160136163af847b08761fcc92f8e269b07360c42f886b1605360e57e885515f135e655b8857156535d66ba8ab510c62aca6bac87110d62bfa6b8c87115bd35ae6b5886310d6280c0ec8ab29ad7282457f81d910e22ad26b4d5af0fda54526b1c015008d3556243848125ea16ea6a9c9ff088a27e26a2c6610cca28fa699c7210912120438c8af1061619ec51d4d2f808a01ac38e8a209a5b08e432a4d278f6e08925a5c01509022d2a089c3a302253496a0b842c9a432a4c4fa8cc9077a5c6453e4d1d8f7a0d4a68dca7d1a330efc5494d178afa030c27c4d1595ce28e433d8ae887870f0c1da83b914bd0f0e52583c31569344e6888a4b077629f2688c3b50766291a687c9d5076a2732686cd0d14920f545514d0d87760efc52f4d0180160802678c48109121d54592843d002a10e4024936b24c21c6418595ae99cb10e46728ceda98244fa672c43908c2116c8994ce381023fca669cabb158a334621d84390a7614844eb94f9157133363d9862a9997146c29a89d8999327d454983c51569331e938896d193133161b39278998700dc2264cbb8e7a1cc48924cb9829e0b3a658c54f25d932561d78baa99271764b424c8b88c23d6a068c583018e1622050c0d101420322644c625190f3d6c2308f7486770cec052951499070d941a7951899031d0c87e4139827249948104c3d987a052c0a681471e3131d612092310e2931ce24b949d262931c644a899498d713ac8174c6799be3b42632c3710ca2373262dd54f019931560958017050d314e35686e6989f1b7c448882097bb0e745ee4c4d8fda1eac43f881c98970fdc17c96f4989316049ad4c4587065c5a621c397063a4a02620c899071e0c54b004c3d9cf23c3c0a98f3298731fcc4114c3794ee219c53a491dab7e005c91d48b59102488a1c0c267009a47041c9822086bb48f412b434580665782129c3810f4e07f433b834504a624741ae88b501f130d61fe8311085d30c680c8165221116ae37285aa985f16046234c2585ea0fa420c4c23872e0c5c2144c1d83aa4c0a60dc397062e109a60cd5791352241412b4c0f871e109a605c3fd061a109a602c3890832490cb8b474d8df255ec671874c980702c405689d094332864511852913912fc61c7842881f703ec02142418e2a090438d46338c661d6c3834bed8c06194421e801c97d70fa4116838512011dc606e8dfa8c3b450cb8590d68c3318643b8861c97c70efc5af4b9f85120a02323cb9f0c8d2f864c0895117f115ae2a18143053258742b54bdf890647725eec23512ad2f6e6bd8d7d10ce34f25e8d3bb0eba2f425eac84b11512f4672d9448979f063cad0413982a204e4831808f20a200e40418f9a9797360c6c288671a852f1e3c587790ff64d125e0c36706c606ba5dcc1d72ad52e8606e840d23592e7e5cf8c95109e324a5cfc85b10aa330a323ccc7192e219c66244838a96120c3234a8d854a07bc546942a973700549444b99884e4c0c9244b878912006c5c1c3fb16ff0ff41434b7d802a01225bdc7b509ed2de6406881325f52dde1fd91e696eb3e8421c8fa308aa3e925b9c41315691b1e4a291e1128e16e40a988090ada11d43634b6f83e60b649a64b698f6e0d3a5aec7f125b116b62d6950a905b08c437f882c96b70304a9a4b5387fe06ba280c82921be1c1423a86350b3e1404b354b4f8a8212e4a284b4b861e01e2179c26305e6470402682210f764a425a4c26f168f0a84b1b4b458eb209bc6a28790968720246b14b3d85460ca259cd4650dd92cce4448844966349fc7cf4b0f85d2426c58780091f592c3e04490b4961b03ac9fb4b0b872e165a546d381044d06ae73281aa80830104325844e8da3181ca1541098da2042252ed03f08c2410a503c00900c91d960288764940b28141828301175928165aa8307169526be1fd889b085526561cd87da93170e6c4508da692cb10249a5495788125752489c7af2b4522ee3cc867f0fa5227e3d8955281d703aca6242538f4e07f4a2e825289b31364a2147ef8fea493437646cd90121b32031c6ad0552018c37647a588ea11b42df84e70acd1e463c880350066583a3c8c0470092097c8db47878af613da19cc6a1097a255a13fc74f06720cdc13f82a10f0d09fe3a7933b04fe3b5c01c87a5057a1e423d2cdbb08c209fe13f874f022a1e343bf833519ca3a4c66f87270d721e946d993912d5e483c72c8e0d1d32202441187938686340213fc79304fd1e963a780392d163a4a3c9d38b0e9d1e466d48e4300fe) (ReplayFast.packedGroup 6 0x2adca778aaa9c1b122423d86910d1e1b9a705c39f23a1381e533830714e537860358fba9a8b104c20a90808c8f19fc244801b0c8e0e5c6a24ddd891211ec24087510e321a0c3734073891211ec376868d00e53106244847b0d221a3c3754b9b87f6317a323c67f0c8e2b3a5c3ca3d10ae2dceab68a3e8fb7337c7494647802a3dba1b8cce50fb62dcc1b88b9b081e0e6c1cb8b870c8e29025cdcce51b5e377451e8a3110d629021b8cb730fb60dc4175867f21ee3a7c7508ce5091211ec21e8481003241142098b870e66452c38a87ed24724d6c6208a3114fa2a9c1ce8b9b13a9310600c8397073228b451989cb1737033492e4b87947a0e5c5584b7385d619fc87b8ce5170e2dcc36f86d71bc2104c5254b73970e2dcc0398b9b1c0236fa5cdcce505d619fc87b87db173637141c88c4114fa0f545254e058a362a9a620c86705fa296a5cdcab505fa297a5b9cb8705d619fc87b8ce516e61f6c5c38b9b073e33946208e03156621945554e0390ce21b456f4c4199ca2e1c3ed86db17360e7c1c882eb0cfe43dc21e843b0826201c5598a7d2282213c1eb83bf156e27d4549857d0f7e489a5cdc2eb0cfe43dc6208ce4970f2e6c3edc37105d619fc87b8ce50fb6104c5c386df0dae37845148a4b14aa374cb6792532296291437f8a609bc30bac74f8ea1090211ec21e8489208a19fc87b801b051643641138bab18cb1fcc91c4b8799ca0bac33f90f71d3e3a84209848108f610f42449045245a2e1c5588ab30e6635e4437914b0fda2aac632884726b616945538dcf8a362aa26a2d6010fc210a23edcce51a8a1f6c5c38dae9a8b373c6a2870f05d619fc87b91391bc236de00a8db69a8b0bac6a28dcf22720dc433f90f71d3e3a8427096031c06591404890989c0743dc6f0c0891fa53516175867f21ee33945c38c41882628c25c3c67f159f2e1c21447e187f60a1a323c863147d0dc631a82eb0cfe43dc6728e03082637e2175c67f0cae191c6a287e1159e1b7c36b8371087a006c21c8af115d2296c32692610e1a28fc1118a7503f60bac86443719a8a2b3c36b86df022a191c32b867f091211ec21e801b090210e41b8867518821f243f690452472089c6f08dfb8e1619326f0c47b1bc22952620c6d70dbe33946fd885b1bf2380c51d8c4109c21daa620c3970036310411396029c0710f421c86511bff0d949024dfb887a10e457a9261148537e621e8439155e498451843718dae339421e843915ca1934328870b06ca0dc4576842910b62ab2567cacf1be7091c5be4acf8fc23514323865719ca2b3c3e88af0959f10f421c8acf0c9937c621e843915ca498451c4acf887a10e4930870b147e29044278a428fc3195c21e8439159e19441b287e098e3290442a8a42959f195c4cd8d450c8e2a1c56786df0f56295463883c7155d2b3e32b864719ca2bcc5678af510aa48045574acf8c8e2bcc32b867f159e4a2c5574acf99ca10ec21c886d15b623c4ac389df157e14745678dd98b4a14326b4caf10cda2b926a2c67f19ca35146b44c65891210f4240843918c935a632b86470cfe10f421c8aef24c219441b283710fb62cfc6b484291561191e672867f0c8e35163a2874321e11f6610d82728c8f339432387d91bb21f4457b46699a8a19a457b4dd98cae1f6c6ee839b1562199451847d98c8e195c244847b0fb237626f2c6590cbe28f26ecc6471ad2196c32c8af69ad3103c33f8ce51bb235a26eec39f0fb535a632b843b15ee36bc57487451af21b947348e6b1ad137663e88ce496431f243f692fa96172acc32d8aac8c8f191c5858b209ba75b3c92984e0964319745904b0baae62c2a61ac65d15792c2e323866b0cae005451c865b2a8628fa323c6570cfe339423d801509021b6c36b86471b7e01843358a41147e213c521876b299a1c3c03c471f815e4042323c6471ba6380436b86db0cfe005424092091bb20454387871f04ce3d0c73590f1299a02349de90808e3f339400a84810e3e2bfc52d8b01297e0bf4429807715662b7c0e98b0a8e3f339400a848104ce1c7c52f8b03297e0bf442c8077156a2b840e98c348e3f339400a8481109e219c4328ae3156e52fc2768c348c8f19fc6e98e010dae1b6c31a8ce5091211ec2408ddd0e3e5b3c3238de180c23bd47a1828b1e79377623d801509021c3c0308dd980f253326e9c6571b9f19fc3b54d85986e299a63ac43921f618dc877467f803631d433f8313273d19fe63a867f0dae1b6c6c28ce51b7e373c1e18dd31bb2292c4338a5e9bb310f421d8ddd15462ad41e3885b151e37645814ddd887a10ec1ea83cf109e29f45498ab71bb31eec9134dd39ba6296a6e2cdc51481374e57f83cf1565373e00d8315273d36fe21e801b290e33c63d6862e8cff31d421c8d85087a19fc3268489003636fc6788ae51ba60a041898dce9ba70c646e7c677147536fe89c801b282e3d6cb628dbe99e3122423d8cf105461bba678cc750912006c36f8281062619743358a3898eb0ba413f847b19ca361433f82a32b5e31d4240954498eb10e421e864d1d1e3a8475586370e562bba334c669147919fe6c2848908f6120421c8755164a374c33f8e9f19e231d46e796969ba712243aa847b0fb11f6e244847b245a1f6c3d686e69a670d843bf87da8cff12043aa96a308723614174827f090212243aa8b250cfe)))) (q (q (ReplayFast.packedGroup 6 0x97474f80190192033c75083990f6a20743f686429d7b097474f88b500e6339400c8add1d7e03240678ea112261ed440e87ed1d793afe12e8e9f1a5e005400c838f01f64d4c9dc4ebd95fa3ade42c8af68c8722d4744864308510976243825d00e611ec41085851d531ed421d84fa8c87120438342d1890222d4744839b0e0e10a212ece9f116a34bc0398ce5090e11ec00d80151b3e1f1c1cd889f00be3adc7548e810662061c744837b0852097416886429d6f280457c83d7151136b66d68ea9890e11ec2c48139141221a44fd4ea199ca006406480cf03b6244c6cf4e9f8912006c74f8281085a005418883fd2d693a7e216831716f93a7600d839b2cf9349e00d87b31a4d3a6600a80449d1b006c4704e8989121204742c3fd2cf13a06740873d0e4a44f2740d13b0e62453a73dcd550be939e635f8a529ceb11ec02f4e6f87fa0a02734ca5b10c6296245ac8b51cc738e42164e5f8e1e1da271cc31d16f937ee23d80611b6f0c6c21648b59b6e22d41cd831b159d36de244801b1bf622d400d839b0912580414048b59c72575c0398ce51cbe36dc276831507fa5b3cb00838f299232d452d8a5110b222d43878a609cbf38e4244801b1bf6397a45ac85910ca298445a8a5e9cbf38e4aeb94cc9cb3122400d82809c7301cc71c882106361da472c8db7241e09dc44e4e59863601cc71c88211c93483ca664e39863634bc0398ce5091211ec00d87691c7228bc20092530e1e2fc47248e5780be0564728cfe7050d3926244843d003610ec1599501050e189c9134e3988f60764276805f299938a62d4922e9c1b122400d82849b5b13b4a664cb5ad9a32d2697c489003634bc6d68e03863637ee18a82809bcb10f421c8dfa9b5b01cc3b68d2f99ca01cc7018d2f1c1a0a847144d2f9c1a38a46d6830d062e01cc6728d2f1bca2be44028e2f9eba3f54041913a9bcb122421e848108723794577864d0e361fb4626881d0f661592697ce0d1c520c345398dad062e00546978fd29c533834039848908f610f400d843900c2296447082810c9a0c445778de522920a747ad4e0d80e65b642168e0d002a53346db96cf00910fe61fc8f5c9c1b01cc672920f1042362457c4de59bca19a457387ad1329380e70187370e7a44e2701d1490e8644ea68aca4115d6562c5474b3f95ce1b1457c4565967e345209cc1390ac901ce6f980729b2307540224a2f945e3644571884f15c1364642c8865160528be57f8b0110a62b7a276c015090213b249acac51586215c564460985f6292a1abc43d08721c348cf42578f5a568c025425184ae0d5c12841fb8c1207e40fd8a8491db2ad4672843b087236bc558868110d221445578aab156e11146ec8aa88f0f116c87746eb8dd62c0c4308ae08dd721b442a8ae28d2b21b44398afe8cff380c57f887315c10dc620990f685ef146c56542eb946e21d44308a3d28de290a039c07305d61e1c8e893a306c20e7c5168e23076628ba175c78700e60bdc1b88ce5091211ec21e843b08723644175946f2342102c375869528d209dcb8c861910e621c456e85a515a2146c323c1ad1585186655085a787662a2a175cce50d720bac1b887871b22191c6bc8e0d00e61b7c21e82f708721d448cf8e2915e219fc71c8e2f088a2b4c52d8ae90876169c47689350c320f1c93681f715160d9cab74e3988721f347478e2d888a2b4a2d3cce506e21e1c6c886471af2383403986df087a0bdc21c8751233e38a4580886115be28fc1f6823515e2045433f848708f610ec24086d50bee17b471781b30b1e1114569926d0b4e034c1b98a2305ce019c0c24e298876216c53083c70a7a2a444f3853112ea2b22706c48908f61bac7148af69b231e1c039864719ca1b5c6c880730dca0dc43118489087a006c21d922705091e1e323837114621e1c6208d75956610ec21c853d13aa53e471c47878c8e28c40398ce50dbe2ac43c38e0b1af11e1e323807314621b7c55882f719ca102ca3487871c162aca3c3c43b10de2aac2d28aa90a362a9c0d6c7b50f0d01ce17b864706e2339471680731c1a36bc3a88d75156606b455a956110ca2aac2d28e398a4a2aa26bacce50c8e0dc47168e0d1aea01cc71c8e291c7b2c0442a8afe9c7319fc17b8e2d046a0dc467286471c1a36bc3a8801508165584173944b1a8938be21c841321dd38b617b864706e233945188a411b8a31c4435886d147a28dc3a894d92ac21de42d295a3146a149c4e542f78c8e0dc417b8a3119ca122400d915505020a1c71686df1c4628f44388a3e9c5b33945208c7110d63f9c51e87512961388e3e3848908f610f424087f3208a5a6217bc371091210f400d848122aa0a1c17b87c70d221a3c70693990fe65a6217bc48900360a1c140864706e2339421e843b05ee2acc0d68fe7245e489ca5887511bba2ac43da886f154e2aac2d28dce835b2acc6bc8ab7035a2ac217bc3710c8e388c244801b0502339417b8d791c522c0457b88550dbe2bfa714c86710b62c0c36f8afc85ef122400d8287244219fc672843d08763f9c91394b10ea2377465387b505ee2bdc2988ac285ef121c438887505ee2a2c56f90c9235e35141a193272029388e244801b050e33942408a671c4629e47f394b10ea229cc38c88710d1229d2711c85f10b629cc3488a749c3f10349114e1799ca2ad4559884f10ca) (q (ReplayFast.packedGroup 6 0x10e452081fd0c0e10f46c18af90d2e0c0c8d0832721913a8612b85f1116a3394799857d158e55cc6c1871f1d413cce672848708f62b842c188750f5e4a0c57c4c719be631c2794c86b1e330f2c5444c7184ae3394436886b0be222d46388d831d3b2b7438f857d15a214645614c7184ae339443685f1116a55cc51b8c710afa1c7c5198519146902be12b85f1116a03ec0398ce5087a006421c88ed1be6371474e8aeb150a28e4435886d10aa2b9c56c8aed24c61a442be871f15ca23c455e8acd13ba03340574dc59b5e371478c8aeb10ce2ba278cc68d0c5923b621e857f11da58bc787cad910e62ba2476ce9d15b221846268aec84af03ec039843d04ae23b43188e9d0f722acc77bc531154d23b62f888b501f62ab44768ef7156a15fc2c08aab154e3c3c51892571e053c3e07d8aad01f622d42f88ef7156a1604553857f15563c0c12b80fb1dee2ad445a85f10afe2aac7878a7d03fa23b4039848900361eac40e87f31526344c143830f056643240b3907501224352787c0fb00e633943db954f103a2acc3f68859156d3bde0398ef711d93af6205870f23d123b612b85f1116a03ec0398ce508722ac44768ab51b5e1afc89790db1d7a28c40fe954f14f93af607d8ce51d7a13fa476c57f1e1e2aaa12bc0fb00e6339478c8ab51b5a03ec12b8aad156a01cc6728439156236bc43488510d7e2aac55b912f0e3e2aa479493a311d93ca600d955a9e3317c445a80fb0afe1604555852b154d3c3e42e886f156e31345594f038a5a2aca12bc5f1116a03ec0398ce5087a095c2bf87b3103a2aac31587ed156e217442c8ab10d162aca12bc0fb19ca005478182571b5d3c0e07d8ab500e63bde6728dad900a32622f8c5f101f636b47408ab49d7b1a443448ab1155e21a4428844515562adc6ecc71f155123b600d88ed088a08943448aae8be333940398d890be11c7e21d84391bb117c6740871f0be222d234ac69515c2075c75e89e49deb339457f885b160603ec6d78489003630da72fcce515fe216c58180fb087a006c21d822304421eec91383c3154517c66728aff10b62c0c07d8daf0912006c2f88c37986e0a026f0c7bb0c6130de244801b29b21fe414245f199ca2bfc42d8b030d2a2b8407d8daf002a120472f83190be2102c387823529de01dc17345f199ca03ec6d78e5f06322bfc42d8b030d2a2b8400a8481186e17c40e68079144a0bd46f045f19d7e34bc51285a90be1397e6728aff10b62c0c34a8ae101f636bc0398ebd13ca075c75f8e5f186e34bc512840d1da303742d481ae9cbf0c3c72f4ebf802a120403b80790e1e53ba75ec0ef1d311f766d78b5b1d3211ecaec83190566482c6a2471f916a3a0474f954f1d3e1c7c1cf8ebd0fb902be057844520393af63d78ac71d7a1ebc563843b08723afa38fca8f00e63a74575843b087229040fe871f12262b1c75fd4f91d43146456a471f88761c7c62dc7af09ed1c7e4f28019158e316c38f4e9d887a3a7274fc0151d3e095e70082569d3f006c9d18225073e3a7c5708da7158e3a8475ec53313c93a8667281d711e209946a24e9f99ca21d4ab98af89d3b1eb43184e8180e6208249ac43d0c5618c434794c8916b22d449a4dad80e636246724d2f836e01ac5ba48b581f627d467284870032190c45a8a0310e6216c43889fb141628043e491af0fda045409392fb1fce1edc4f983b313e122d607d89f50c8601cc67288b513f621846268a0a916b03ec4fa864327b6271c2bd89f7090e11ec21d84392c5a0d9c936851d13f1190e672848708f610ec00c8a090b16219c501891327461ebc168c0c909f503ee672848708f622d474f80fb03b20b4420086431a5e179cb8694691b4934be3218e9f01f6076449ac07319ca20846c48a088c8722d474f80fb03a607642768019090e049c1688fe70c86100423d805f03b6339449a8429071e03246d681390bce51a249ace9f01f6076400c848703a6049c1688fe70912006c1438e9f01f6076400c848703a6049c1688fe70912006c18682848c870064243812708f6017c5008a21153e043478f8f95078202040358a5920960c3453942d19d3e03ec0ec847b03b622d40398ce5090e10ec21c82d11042179c2bd970d0a1a24d43218e8113c2262e28e8ad08c87122400a84810e365b3c02242d19d3e03ec0ec8019090e074c093847b00be076c45a807319ca0b446c48af914122c0c5ce88570196262c57f42d183b211ec02f84ed0912121c240858b13160974740871b059a533212ecaf715fa213c57c40fb916a339407d864304ba3a741688d2f15ba2bf42c0885315f13a76321825d116a01cc67288211b122be4570885d160534be74f80fb0396121c240864304ba16dc0ea88b502ca227c1688add144227845618a8915fa02bc2cd902285a3190c12e807319ca0b447404643916a3a7c07d81d500e633946cf882102ca16049258d2f0c862b7c4ed85351575190e4378a8b13c6190c5624d2f95ba2bdc2968ac284bb3a7c0398c4d073611ec45a80fb03aa3394243801904ba553c6d38583019a362457c8a8f15c22794563864389ae02bc80f425da51634bc1328e9c81f73a7c45a807319ca1224240801904ba3af47408b251d420cd41c780fb01964f0c97d86430fda369c6cf464399ca01cc75e8e811d420e3c3214ea199ca01cc45a8ebd1d02) (ReplayFast.packedGroup 6 0x38041cf8da70cfe34bc422ca6f087e29a233fca1d087e285a121c0152d8d060e6728867081e00542408daf0cfe0dc44c88a2307d60ee455087f9245e101ca6c858f0b4a21146c2807d15a61bcc38580d91b8208c4288810b1a5e06cc0c188ef05ea090a4c8cce506e219fc4338e2907722a824bbc40d2b05206e0398ce50d8a2aec345843f15b1186e0398e010d2204e6573843f158503ee3de84fc815f300c53f80ab13ad01ce6728073015e04bc09c881b0c36264461b8c6d01f6360c64c89771606200c81084f90d2925de6728c3701f602bc30d885512ed03ee057812f027230dc4c88c6d0c36206c07d807319ca2adc55a8a7d10a22ac464c8803204202ac05889d512262a9a6e2c6eb156e2ad44298aaa99971e3455b885d156130de74081390f5626443e380af025e121c23d80192c5a017c1b092fb0fe604ac61b814f02763c7a61bcffd027e3c4a4c8c61b027202bc09780191321206e30d8139015e04bc00c881b1323033c48980c8903703ec40d8991156a04e4057812f00e633946368d88903704e4057812f00e6121c23d87ab0fda2c8440d83612c59264661b899098db121c23d843b0b161ebc27d4c3787a202ba4c8c0af0c3625de1e48a8e8d8b1b1457c887515c11b16435886d15b9186e9d181388be325dc4c8413981f617c46728139156a01cc36245f1815e04bc67281390cfe0dc41d88fe7015e339409c861b10ce17c230dc3b715450ec62438019025638a409343719c7a219c42d8b02827302bc097807319ca121c00c861b07620cd43db825702562c8461b8c6d10b625dc665813906e215ec4f385351591332e0978e7498db0cd43db8b2101f601cc6728ab710b22aac41094030af6275429a8aa6986f01cc12b80af01f6339441083350f6e2c8400c812f090e04ac61b8ab710b22aac2bd80cb025e11ec02f810118da3cb409a8f1e986f0cd43db8b2110b60edc55243b1815e04bc07d8ce5003210e41d880cf01921ed492d8c370af6332c439887112ee2b746d6c7c90fda045497d4ccb955214845554c37815e04bc00c80cf0d2f1ed421d84f6876303ec34b8a7d076213e477b43d38a6a146c4ea92f515510ec6672807301f602bc6d6812f08f630dc55b8859155615ec55380b107a60ef45258a9304ee1fcc1d88ccb200a052c02f8f12999700642438127087610e40e8818724da332a1d8c01509023ff41d88135142a01f48028f870bce05fc8114dad822a3a8c5588d458e7e09fa61bc7ed0f9204bc243847b00324bec3da8585235e049c1de8fe715251a5e672843b10b61a5c45ac7b509f51a5e74080af025e3394243847b0b0a1a5c20a83c9076e40145488a7b0bce48ba34bc12f090e006434a91af024e3f9c1db8a7b01622a5234acac901622a4230dc0af01f62acc30d83c91515186e05780fb156601cc12b85f1876e2a821b8c7b72805095e3db9294815f03ec0398ce5091211ec00d88b50be2095c057861b06e21a542bf858112ee1f243f6869715be345408a946f25f6349c1328d448d2f339403980fb116a17c412b861b0d2a15fc2c088730a622aea34acdaf0cfe32642be86971c150dc634a861b04ae01cc21e83710c561ecc61b8a8b07962bfa61bc07319ca0dc421e862b0f66095c906869790ce14c456343718d2a186c05782570be222d407d807319ca006c1128227186e1a5c4388873087a10e4930857f1e1e2b7456d83190cb60dc261bc695015e006c11382250c36095c2f888b519ca122423d8c370afe16044bb8adf0fda3454a6c83191a8b3514a2d8e50986f02bc34a801b044a186c11380fb00e6339434bcdaf06321db234ac61b04ae17c445a80fb00e6339440e8daf19322014672861b00e622d42f88257103a1a5c0578e5f0d2a0a7c6a246c59b5a36ba34bc07319ca186c07d88b50be2095c40e8daf193202bc10e82191dea219c57486c514b5186e05780730036186c34b894192821f7621e87ad0d1618aa34bc2570be222d40398ce50d2e15fc626878d8f1a21d442f8ae28d2f02bc12b88b519ca4e8c7948e9e8c373394ab98257048e1a5c6c180af0be222d474f886b10da3a72057c0af2a9e02bc12b85f1116a03ec0398ce50912006c30d886710b620746d787dd186e2c0a40ec81d19c9186e05782570be222d40398ce50c3620762bf87b7247e25da30dcce500e603ec12b80af0be222d45ad8e991b5e326457f82472a3637140b286c51a8a0c6452d40af81f601cc672861b103a36bc64c80af1c17201457f40af8c3602bc303881d116a17c467282570cfe15f43df843d0876219c42d8a8f1606489c1d98aa2903b186c12b85f1116a33942bf881d1ae334546b88adc9a2b21d44398af6903b339412b861b116a17c42bf8581015e01cc68a88731516382c0fe81ff103a296c18c82b302ce3512705c97708f610541d990751542516c7f34d1595762b7c29a851b13b64bd45654c71880e0a1a4bbc97715c6216c56f497790e62184580481d946e21cc51f47a7946e21845214697916a17c42bf825719ca382c34b478d95fa218456e4697947a21d451b461b8c361eac45a85f10afe095c0398ce50d2e1e3440e46978f561f1c97d8c4d0fe6361c1d98a990cef2184552461b815e181c12b80fb19ca31c4547837f0f4e3a845208d1503fa19dc34b868515e608bc2fc861b12ee2424209824e8d2f))) (q (ReplayFast.packedGroup 6 0x49c3e38015173a282c200928b0e3e0ba4076827f2711061606980d7030a0dac20083fb0bf62a943d883bf152106160c280d3073610a211dc43b0f5e13f20c2cce501ae38e40c2841b01a60e6c11d86f1166508ee2448e8d061a315c67280d71c720614243801b002a00647f3922f283a06344708127062e36420c2cafd10d22b8a06acb9d13d9034e12180d319ca218c06a8d9f04ba07641d88fe71b4a0f1454f40d5830a38e4069c18519ca090c43287c101ae01f421e80151b5e2adc555823b13aa0e341628a93065e035470b81cd081a16a44bb86f30e1e1c2c3ac875505ae0ec40d887791b0a370431580d307de08c4556835f12fa51ea06ac07d048633944328aab047627541628a931b5e061450a80d506de0f0a06ac3f101aa0cbc1c68daf05d21f041af890504aa0f0e5188319078509561c687d104a90b1606b807d156e48bc2d283d884773394121886500fa2aac06b8ab703ae0ec47f382be830b339412188650366035c03e823b1b5e2adc55583d70ff248bca0e8e2929b2163c2d286f30e1628546c28aa91b820fd406c823100d60614477890d058913b629489d487af01f411d8ce50486219455582bf03ae2754672886500fa2aac06b83d7156d0f662948aa887af14a46ec42bf80fa332211dcce50486219400a848104760afc2cb8a2f1b3e27ec20081cb00ee317c387831b9bfe0b9a15fc0d7090e00641be82bf03a607640938fe714150afe3e08ce5145e367c54189fb0ff25074196838303aa072ca6c870b13b6286c6e98a6d15b6035451b806b07ea08c417882be84773394121886501ae04bc1eb83fb063628bc11d91b286371f040e981db045a09dc0ed87c103a608b4672886307b2076c097801906fa0324276847b00be339418d8e691512278402b80ab1e210f661ec8a6086fb0fec5f8422d825e006424381270912006c14083fb17e210a46118fe706fa290c5488a2713ce29e411682f1065a035403583f5057d0f5e06b83c5154a10045f883d714f5165e0ed8d628637100427681db002a1c3c1738235008908ee21c81cf0476276c2948aca8487035c03e8ab316021004121838f085201f45598243071e0cd406b8b0108021f24672831b03b207546cf831d26690c6e03e8ab301ae2c046728a031c72367c1d88fe7078a2a82121c07d1566339454582430c8607646cf831b07aa296a121cce500fa2acc06b8b01151619946cf80150486494c022424380fa2acc06b8b01080242b206bc07d19ca209c1218a2f0c36097406b884f1566165c5458e630ccb0764321c3d71405165e121807d19ca035c4278ab3104e186c12e8a2f0912006c1c786430b2e2ddc1434643871e339442784890036076450183c515420fec70184288bf71224243837507f617ea298c43b12e9035e2988ac70486035c57f4531848614c457f461b90ae214457f424380e6339430d86430cca0bbc33586812d56090a340cce50c86199417788510c3601ccb5581388cd72b1c4288ac28ccb1994428885315b9199657c885d15c1190e4c8864315d6186c1cd8073087e369c56346439322186c67288530c862b641778abd0cca4bd428c8acc8ccb005490086910095190e67288530c360e6c32186651b4e2aea332c61b0736209c00d843905de4e8c53f866503b623c42cb957325ea59f434284e114d228cc55c8abf0dfe07f422290e08ccb0054ab9804a8c8710fc039461b904e01f40398ce5156a371442882ef15622a9c1b8c991060710fc556407d80e63394207807d104e21546e283711b060bbc4c88ac7048710fc57540d7887214f418189e480fb035c03e824286df36bc117822d1b820d5c6c2424395fe10e41218531158e0c0e92d852515a9090e57f853d13c9035e03e8b0319ca10f421d8439048638043d68681132229049138af30d8a2be41c28303045e2a8c3e286650e3e568c19783e715aa279406b890085df10ec00c89130f5e369c433839505a1090e03e8b0315d601cc21e843b087e2b1c3d7922715460ecc9d18a8e83071ebc121407d99ca21b403e81830dd61b14a6c87f907722a62121c39526b9060e03e83d1030601cc32182ef048618ec38f94d90ef2568c1b789d70a4e2ae21b7c43f13ba147456642ef99ca21ac3d695a31322360c56189e10e3e262a03ec3d103063394435807300fa0dbc321861b05de360c4c8863a85df339443580730912120421c871f1c5253bc4bb87792b460bbc34089910e310bbe09c870b0d3210fc5378a3915ca27745668a9b05de1f14335868a8d3329a45198abf13ae30d455c8a9505de1f14345c0d70d31186e0398e010c7625dc3bc861b24f918ee576843f15910dbe672886d08721bac3628a6d04762b2cab98ce50d8a1bac51b836f070a08b417786570d0a1a2c56d8ad9088a18ec4bf890904a901f60c18ce510da01f437586c514da286cab98a3710360dbe1b78ad913232644601481b85de339436286eb087a10ec32b868515b61f1440d89130f5e276c91380d515321a661978bea86df181c51b801b133637941128a8306de2b6a03ec699079e01f2321c43b0f5e219c32184f6980738043458dbe8d33060c121cce510d64e8c78c407d87a2060c039801b0876005400c807d0c8627b44c88699087e316c4fb407d8306090c03e49918db61f72433c43b0afa316a03ec01500920054240807d00e6) (q (ReplayFast.packedGroup 6 0xf46222890086a30f44477826900fa1d5c348830b087610e417a881b06fe0e241c38a8b14ea278c1a882350c360b9c4458d55158a0dcc28a851915a5206e1e888ef05ea09a4348886715fe206c53a486787a223bc17a807d0eae213434686570616219c5758a770f3608d430d82e70806222c3e98b0307ca2a8c51289a111761fac4db8ad50b3a1f0a433c30b11de0f4417a807d0eae219c484888b0a4a29aa445c2352dad219e32b807d109a09a4348875d10ce1f4c4d089b711de0f4417a897d1316186c445853714d9262e40d8a7892fb0f4447782f504d2557c40d8a110b3a22ec535481b8796206a4bbd0f10c26443a1e8c30b08720f4449ad0ef08c243fa1e8c8ef04d201f43ab875d109a1a4432b843d0872498c1858913126a2bcc578886707121f4c4d588b707a229c411a82e70806206c4bac3b315390f46578838915e601f4426806b184a287c1e883cb038224246a98a8716b6277a49ac30b1226111403e884d0d1a1a4432b893507d225d40358909144625dc1c48419127626943e987990f362baa4bbc1b703824bd44e4497587d221345698ad5159a1e641c487d3134226ac4bc88b7105a106456b81c511162b2a49ac07d0eae0c2c45d8ad514d608d4173840307722a5a492d2430831244e7dd84551f7d242621d84391d71240600a84391d1e5522477c6911ae922ee00a92f5008d21b67da808921b9206e00a8277008e206c1e883b916b627ca3d7c2f5184a432c0438fb086170c2c3d1cb7d06330c64244801b294501f603e80d3156919e606980d71605198e5758aad07962a1232ec48908f610f43d787ad04361e8a185c439087a2df4185865724c2198c577865d0cce2bda32ec439087a2df4185865724c2198c57782630f5e1974573466396fa0c2c21c843d0cae498413182470cc519be26b8ada8cc7195c33186790cde2bc43d78df08f471bb4315430b96fa09bc1854317862e0c44140470f89aa3372185c48908f61e8c373886d16fa22ec3d1870f15ce0a841858481002a01e44778f5b1fa6020c89c48ef84c6599a387c481091210e421e8b7d24c222ec18587190f4623bc572870f14dd23be21c843d16fa498435f8af30e1e29da45dc7a3091211ec373886d115722ac52f8e7914b122ae59f86c30d822baa436c43922d6452422a91848aaf155c6958fed011a3c1a3d1cb7d115621b410d87a290db122423d86ed10d922ae1378b7c90db098c3164867887a1e5c3d087990c622ba2432c0dd16a5214e4a4913690a31f1c56247d58faa1e52427c3cb10370ee453d47e78d7e462a3e2d517035d1ec689a80831f9d1ebe21e8cf08f470a8c316470f88721be4196914a87eb00941fa46f18fce59822fdc4010bf51bae2de8cca8d8b222c75f46a58f5a24d234cc52d19a11a2e3a48cba8d0b0e745d04681871622ea335c7a304fd19961e78bf68787217c1e1435f822a531a15fc01f06bd08ce07b82be81b7036c119464389325c7a105c89b041516b626e85ac8083130402040d38ffe034a30dc3131d79179619a8e18834726240d145a5a79a22aa2cbc0531c21151600f94968a7b127498d44ed8ebe3b4a1fac29723610fc600f964287df09a4b1a43d9893a4ac2102c49904090f5e23f942087871c846cc438d893e47921b8c5e51cfd0dbe24e892486bf0a7458a432f89721512196d16d0d490c7624c8dda861b127479042bf804e4f7a12ec28b29ad090e0e98a2481b310f421c96fe81a7090c06c80d301ae339400a825d057e10041869289085d0c36121825d061a2bdc06c807319ca122423d84391be628fc18b8e690dda1b0c13796ca861b097406c80d319ca035c12182bf0802218c21583990a7a278215fcb0110c62bf212ec24301b2034c06b84870876120421c8b7d072e0c746218cc5085e2c041ff944d0a2a149456b424381b20e6c06980d7085610041fd93a315220efc55241fb83f628e451681ff14510616561852f13c1036606b807d00e6339421e843b156e061453e80d904862aac4348ab113222ab421f8aa70f5e489c68c424381b201f4121425585de2a9c1b8807281b3339403e80d31566219455580d90be9094e0bf8a5c81b301f46728ab310ca2aac0c28a7d07060cb406b8ab70b4a16a45548a1501b22a4c12984ec81b3036403e8ab30f8233946d780d7156e10f421d87f9244e5074a6c86f30e1636146e083f504620d7c4be947b0a362ab43dc8aa684a701f406b8ab719ca2acc4328aab0b4a2aa41298d171c09094e1d182be830b10ec21e80d700fa2adc129922727462acc67288651556061415f425380fa034c9d18ab319ca21945558185090e11ec3de8c3e830b01f406b8ab701f62a9c55981838e3e373a07dc43b018e15f407d40d380fa3394243847b0366034c0c28255155621a45588303030616249d18252830701f40c280d319ca0954555886915622644556807304ba060c162425d80fa034c0c28ce504aa2aac4348ab1060606cc53e825d04a50c0e4c88aad00e6244c162c43f154d094e53e8ce510d22ac44ea82530a5e2a9a129c991155a10ec3d784fd250602a41298a3084bb01f40c280d7156e056c7f38d1884ab061403e80d304870bbc55380d7156e1c7c55480730486568c3d6830284872a9c28e89d4830b034c06b848708f6061417781d90b16076400c81db019611ec02f848703a6) (ReplayFast.packedGroup 6 0x35c240848900fa1c6c11d830b07ca2be453b865115e50f9603e80d7114a213424084890e3608ec00a807906160fdc1b583e50bf60fec1ff87bb0cba1a3c57e865115e91a3e11d868f15de287c17c86fb00d63f22347c7e5078a26f4486868f153e0efc544468f85f2467232eca7314f229d45388a630dee51c433089b528450fde426839707ee29e4213859d890e11ec21d8019087217a42f581d903a6143402f89ef024e2844535859d1ec90fde24084890e3608ec00a80790cba2bbc57b8afd04621f9437f83f7078a23ec4dd868f03b6074c4f094ed14411a3e1cb84268cbb0e5c11d865105f22bd437d8fc900d6287c0e984268ca30be437c85a989aa4442086c68f0cb901f603e801b091231c203ec0d70616122421e8481087201f4069810d111e22242d48719047219443418ddd117623bc48082f914da14dc53a4901a21e1afc56c853715d123be11c843d0872194445d86830f92120400a8079091229cc57388ef00d628848aa954891df3f347f7861304d23eda45dc4d509a62b722d4c5a926fa317a345c08501023cc22d4c23b0616035c03e80d3021a223c44487c90902005403c88330d1629cc5368a7514e2135c33085a922223fc417f80850102291485b88bb1ef116a606b8a730902005403c830b091211ec21e843b0b5237ac7df8fed0f2a1ca44778fee8b53035c53983970902005403c830b0b521ca417f8081148a240445d84269203122423d843d087653447ba8e871e1123be31186e6917711ec02f920b02b25764a3a8a63077e29922d4c397061644342d48426910f3d1c03f90848d1708ec1cb866f01ae2b74185839709a6120400a80790912006c00c868b1f9a0a1c2888427289e5ae47c58fe909de13e4561468b8912006c0358a21050e14440c684268b1311ec26991111fe20214040806b216e3de42c48a208cdf120400a8079061611ec17c856315b61be48888fc90106021c0358f51211e286c2c4c1cb00bd158e17c848708f6135c8888fbf0df201ac50f8e210b1227fc2b19108847710f421c8d2c821b035c2af823b0616120400a807908721a2c3378913010e0432345c4392106420422a90848cdf3ef404390fe8abf381c17a82f9156108ee03e80d30902005403c830b085e08ec44385e90abe19bc22a94cc8cdf122423d801b1cad157e21c843b0a1a11ec7de910301063d1402f952703ae0734826817f143108ee18580d70902005403c807d01a610bc3e4848908f610e445780d90e32157c7de90ef01063d149079527241644047f3823b202e13bc54a83b9154d157e06b80d3115e0364337830b091211ec2d4865d0dce157a337c66f15dd157e2af863718ea449439c95dc8abf11ec21c8fc501063d34890920f241651e488b823b1586157c56e45a984fe1e42217c439045b43fc086c45721e101f6240801500f2035c1858af914ee043421784d500fa29dc57c82f9091212047df806b144a16a445780d90e3208b457945a9887243fc2f497090d16442a217cab501ae2be417c830b087234bc512842f2106421426b8ae10e3e16a456a850521111a2e2828ad4885f07040e289e51da22b82086ca7701ae2be417c8481002a01e41858397021a223c57084d71f7e01ac51284270616121c23d81cb1412017c2c48f4702aa4422086c39714ee035c57c82f90902005403c830b091211ec672842f021a2bfc06c8e010e322bcc373868b045b1be4888410d99ca29dc57c82f9104e1f3c3e08d9f03b2076c0e98d6b07622894116806b154604347c948a3955629b46978a1a8d33334c34c85350a5e2b7a34cc9db0d32278a28ec8a313b214744eb48a3914614742918aba91472b2c2978ab89037228c40d8acb0a762b4a451c9db13c614844ec40e9890e10ec24084390a1a49b407485b6911b3434523488b887610e4074851490cf2c042ca8ade903714a42918ade8a3b147428b89da8c3711eca9c812481af035c30d84390425186e06b861a8f5f0b9c346c4031755186e22f84392c9610e423391268a3302147e64445839e04945ee43d188f6307402f43c58dfe51f21a8c3510382070c555435193aa07144ed40d786a2035c069888d11461d5c3ae83c507f60e5c346843d0872498c185844523d20f44069875d002a14648dc82b28a330fec213847b002a1ebc02f444586a20f141fd8397022a0c2c00a848100f201dc11a84271db606243c0947481af0d443488aff01ae228c28c40d786a20f141fd8397022a0c2c06b842f16061f243c843c586a21a4422288a3078a2bfc28cc53715c10f1634883511c1a1114451875d061614641e28aa10a6e2a621e2c015078a0efc30d87af83aa011a30dc47b00be27c410c82b28a330d441cb830b0912006c5bf8426888b0d4406980d724a62c0a1e8c47b00c2122400d8015299a3c248dc8b9f14a629545308a4514a2184c37f84d321d50d4634686910cae10f421c9263022a0c2c244847b003601f4426875d0eae09a41a8806107a2294c52a8a5b14961e6c1c487d3135622dc28c84450509146623d8061002a120403c8a45299a3c2430987ae888b0c2c00a8481080647a40048077121224042228a4e87a3122400d8cb500124f621a8c07d0eba10f421c9263022a0c2c00a848111de0d44004807900ee399413b89090a322bcc1e88ad48a3300542408e6500ee00241dc8a9d152e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120400c843904822fb438a40d381a628f41808ab081a70c141838a3080fb035c03e80df034a05b411e80d30436043435f8a89077e0c2e13b8a9e821b2a141df82771535035693083c481a701f41e783fd072e08f40b681a501be034c06b830b08f60184455810d0a4a2294069848700320f5421386c303b2076c0e985eb0192049c06a452591560ff4069847b087a10ec21c91a1111e202421383d50d86294452a8a5b111a135c33092271fce189c3dc945b22e90f5652c83d515110f3e0b681a501be035c29285fb0d860f3c558452582da037c03e82770a4908f62ce816d034a1ae406f807d046a035c1858489087a005424085a9056622ac2f0810d0c5a1ddc138804717ba01dc11e83fd236e109a11ec43d09121ae415988ab0bc21ddc06988a7047a102c8db423d8d720acc2fd8293053208f22d4c47b00c201f4185827702da037c00a852507fa16a22cec16d034a1ae406f80d7061610f419b877f0c6222ac159852506d600542d44219810236ea0b6c1a501ae05b410c450d887a378210cc489087a22ac10e87bb0bc105b60d286b9061611ec00a82192bb20acc9059203285e017c0b68046834b0c2c06f80d7091211ec28686e7021a167432c807d01a6229c32e81a50816034c00a84810ca23bcc41891e92a9201da32cc335066e1492328c43b002a497c8e3450d834a01f411a830b0ca2143413946518b3a069406f807d061611ec1c8852504ee018412185fb94960f2c523450d9dae16740d280df00fa08d4185847b0bf60acc02f82770ca21434aa78525909e346a286c481002a01dc03e82350616069406b80df01a6167432e88a708160dec8f48837003210ec00a84390a1a03b45ad884f15521494559465180fa3b5c06b80df01a6167432e8015081255222fdc47b00c211122cec07d046a0c2c00a839707fa167422285a987a2011a2cec07d06160e5c1fe80df01a6035c244848708f6005400c86ed008e0f442138c1d25ca076c13b812b277616265ce92f513f6147c4fc42439e8235bc7a741a580fa08d406b830b091211ec0d2821b00c21bb41218397088b1944784424388f6035c24481a504361bb403080df01a601f411a830b0cba3c2413385a8834b035c06f80d30bf61974222848908f61b9c0fb807d046a0c2c32c8219034a0e7c2d4859c834b034c21e8439114e468412181a50b1119763e387c9114d196623d801b00c2089c78483910b5117ee24480d708f61b9c03e823506160e5c2fd95ad0ca3002475285a88bf70e5c24480d708f61b9c03e82350616120459285fb0b533b5c00a848100ee002494d90f92a6644ea222c48901ae11ec373807d0616005424085a907fa0f4422280771e1111161fe83d11dae11122d4c48901ae11ec3738ed700fa0c2c00a84810b521f1c5ee80770bf754e478445a98912035c23d86e71dae037c069807d002a120445387c917ba01dc06b848908f61b9c185859d061611ec0308f088b3b0a9478445898cc61e84069884d0b122abc5598a7d1aae25546224589963616241e58a8a8b131e84069884d0fa60f2c4d48a8712d6355a1f2c1a515ee0f160d28aef0cb62b9a121cf19156106966b486590cc22ba206fc07d01ae2be41218307156a0ff42408489034a2c9411a830b09aa0f9400a8481008e0f4406f94d11b7601dc04583c481bf0054023843901be46dc345965887cb12041fe8489164a3a4c00a804701be0f44a6642438616035c57c843909aa08b20d2c0d715f201f4185848908f610f421c919f15e6069437b8b03081647a412186e707ca158e004972321f10f9657c830b0e6a1ca4004913a8487120400a830b00fa10f421c919f15e6035c57c81a50dee2c0c20591e900ee1f2411a82430e660bfc1838ce514be2ad410d83971c42223c1398a0915c206fcaa48047078b073c721424389020054185807d087a10e48cf8af301ae2be40d286f71606102c8f480770f92043457f866104fe005421c95492209069606b8af9061616a406b8af900fa08d41858487002a120400c82ff060e297c55a8277072e56b403b8e21008e04ac26a87711dbe3b740d2407d81ae1224240807d0e3608ec33c884d048604341e28af914ee2bcc57582f90cb213543a643c58912035c23d8243021a1b9c1cf848100fa1c6c11d830b07ca157c1e28afd15ea29e42fd8aec878b035c03e848109121c6c11d8243073e04341f2855f08f61b9c33c884d06161f942b1858915de2b9c11886ff078a17e487d9125137618346c545898616035c240848900fa1c6c11d8243021a11ec373839f07ca157c2b186fb0b51158e5398a7114de1bdc32843e5891211ec373867909021c6c00a8079061622841f2856314e629b45388a6f0dee135c3f345638902005403c830b0cde2bbc56e86ff0b110f9624084890e362bf4571856314f1090e03e867901ae1204244871b0476005403c830b08f6229c45283e50dce090c2ce8afd15ea29e457682f90bf71be4328459d909a120400a80790bf629cc5388a6f0b3a1bdc35f8ff9224a021486345fb8fca17ec5778ae505f21bec328c6bf224917ee11886ff078a26ec4bd85fb15ee51ec57345fb878a26ec4bd86ff05f255ec7e48ae900d6198450e8c4b03a60fde043908e848719e4426848109121c6c57c8a7715e62bac58182f90dee19643a68fc9010e01ac121908e87cb) (q (ReplayFast.packedGroup 6 0x1fcc54c43b185d201f41ae889b113209fc212847b034a017c06f83bd140227b426b84f707620a741e844f781be06944fb835d084a01f444d8885090e00542408439038606e44e389e90857496c2d891cf10c90f467238b7921690ef6243847b090200640df83b100ae296426b86b11c8e4ec44c192968763122421e801b087600646d58f3109ae2b0c3da8795274a51921aec4890036380c1ae8ce507620f441de885d10ae2b7a1deceb715b90ec61ae82e904fe01f41d887b5164233945718afd10de55b458043b186ba0ba413f8ce501be01f455d8e39158621744378ac9158a0dd63d58b2086bb069406f807d1c720dd41ff8ac913ee10041d8835d14fe5c9c1de8a9487ff01f40d6c43b03590dd6672837510ae01f421583ff104110ae06f807d0af613f21ffc2e904fe037c03e848908f610f424083ff0af6214482243ff85d209fc23d81a500be037c03e848700320e5c56289f727b6388c065812b17390e5e34b807c86eb037c03e820b8876191a0d2c07d0876006432683ff05d20e5c13f81a50afe082c2b28d2506ea4d9ca7d8b7b019906961ff82e9072e09fc0d2864d00fa037c00a8abb0b021c644108d2506ea49242154397834a01f406f843b072d0ffe0d2864d00fa037c21d842d072f226c27b8aba834b193403e80df034a0e5c2ce83ff085a226444285ab13ce29840e182ff0bf7135c84243ff85d209fc33783ff0b3a0e5c32680df00fa22644428b790b56279c0e184d71c8d0ffe03e864d0cc60ba413f866f06ea0e5c2fd842a86eb1224243847b087a12041ba83fb07fe41148b2466f8b3a01f406f86790cde107420088210b022b2233cc3970bf519be2ce864d00fa037c21d842b110a13dc564459d80fa10ec27b807d01be19bc2ce8ce48cdf037c0d2864d00fa122400d88991586135c33c94af05090e5e0d285bd0c9a01f406f87190d1e122400d8e6f29f50696326807d01be19bc1cb86bf0732548c60586c3109a221444a87191586135c0d286f915911c66061865c8df328cc53f8a692d622b12361c6bf00fa1934337866301be121c38e94fb07f610048b2858115922b0c26b86788d7f193474c8397872e306c6058b9a8cdf22646db466380fa10ec337920316f6198a2d5cafd110a16aa331c5bd0c9a01f406f86628cf3209c2de8487090219e2337c5bd0c9a037c03e865d0cc719bc331868f912a334a33cca170b6e06e42cd90b08cc7037c6728dfb0cc519be326807d01be2b244428ce51bf634942d5886f189a2b12326c64d00f9198e42e8ac28cbb1ed411046599586285c26b885d0b3633947b98feb084a0204885464d83aa076421d956d0d3213de3da858109ed16ae5618afd0fda31222cec85909fb55b456242218876160427e41fb81fa010a0fcc2470036088421e81fb0f6618c436b8a8903f229622b2c07d113607642bf820b1a4a05ca128c7a912362414128435da496226c00c936723ce076c06543178a362a0206fcdf301bd043621e843b021a15943e580d70f6648a218ac1fd06b9035e21e843901ae19320e5c43d08721f8c3f98c4b154229d41f996fa81bf037c0e583150912006c18b43d1aada01f21b5c01525c90c561cb884d159d072e06f807d087a10ec0e58a430f921fb418a8a3707a204543ca87ab06d50f4651b807d147a21bc5b943158396290c20080df109a005402281db29f5072e06f807d170e037c42683d1146e072c51f8827062a076c29a89ca862b01f400a8019062a01141cc8bb9135e39ec1ff80dd16d50c5600a848100f20c5421641cb839601ca1e8c84d00e6216442e8a3f147a072e4c8843f1471037e03e8ce51136225406f81cb146e0dae2968a3e862316742cd8a0c839701f4672889911360e5c13783110f9608e411d8e891176109c1cb84e3002a12041b580771db6073c0e596391d262f0c729436b802a011c3c883d129a10c46188807d19ca225444d84e3002a12041b58077039e1a621b5cce50622107c03e88850902122444c871504de006c8f4828104de107c03e88850902122444c871523d2226c44a84e308f6006c14387f328ea516c2d58692862301f467288850902122444c871504de006c188825f2b5a39643f08c1a86230e5c00a84811cca109a06fc07d19ca226444d8895110a11ec21e8015090210e406b864d01be109420e836b18360c4403080790aae098c1f295af19990dae21c843d01ae193451e8a43146e043451d86f709ae461a06fc07d19ca226444d8895110a00541b58423009210e421e80d70c9a339406f83e50cb2197456e852d15ed197632e910d2b96461232ed19328f2448232cc07d0d7219646338b788cb30de47418ed504e6023c9048dc681bf01f421e87b30c56037c31786e5101a370c328cb790ca2537c6ef8db1010639da328c48900361204a47935e86d710e421e807d1132221406b864d112a10ec328810d07ca0e5c3d9862b01be18bc40681252a2a0dac2134651802a12047738e65084e4c0c2fdc3971d31178618081c5210d01f603e8b7c8b531484554459d8b1e16544458a348a4b0a94316450d95ee146c568421f843e14321fecaa7037a27da1eac9d703822a9a1e7c89d0ac50f160048fc88483076c8e2423d80123d0a0d2c30505f228aa0b6ca75156634bc511410d8cd228ec577867b15e1037e21e862f241218aa06bc489002a) (ReplayFast.packedGroup 6 0x20ac2cc85912871042e1758ce500fa220444880ad00ae10f421c8ab3156e167436f82b303ee1774556838b24c65c645578a7d1616508c4d089a312f2249c48b882d2a22299c054827702e22a4c08583f30fd60ea21c5c057155a07dc672807d11222acc244801b1a4e28c461c838b2af20a1c4d48357120a522455745dd802a16ae10d80488b3b04541758ce5034a01f42ce880d0ca116761758ce506230c4403e8489003615ce61c82848623015c525807d00361ecc3db8813155a29f411382431e8207fc1498f3a85d7015c03e84890036213417585f105ee4914188435d8912006c03e80570be20bdc188d46f05010bde6b88aab156621bc55842eb909a015c03e87ab05d6495c49e84f685d701f4426805705ee034c175924506210bde03e87ab04fe2c8417b431180ae182451842f780fa1eac02b80df109a005417b8aab06ba011217bc7ab087a10ec13f87950fe621343c685ab248a553c6c383c71a2229220d2c05700fa0bdc0d2884d0622045459085f10ae64a141a8457380fa21341888057022a2c842f885ab24ae15cc3d389910b3a17542f0459d80fa2b64175859c8b57495c00d9245290d167683981fd2a9e2a0a175c2f506020bac515457380fa495c02b8303802a0c0c022431180ae01f41888b2109ef1bac3c68aaa862309fc6d48e431d8a105c2ee41a585ee01f421e843b034a0cdc2b941a5815a05bc0858ce5034a015c03e848722ca0c44448888115662a8458083e70fd60ea449489b90f86163c433888b15a50c4627b83108b130bf41838a5889ef09fc6d48b3a8623015c67293cd090e02b48b282f7034a13dc0b7810b00fa122421e801b08762c843ca87e3050e0c445588a9f15fa0f9c1d4892913721f0c2c7859511162b42188c057087a10e41888ab715260fcc1d48929137220ac2b2c6f30dee13f68cf8aae89ef015c03e843d087600545558adf0f8e224456e830704fe1e543f98a9907660ed45418a51072f548cb8c8044834b0bdc056805700fa122400d87cf076233941cb8e43164222b40b7817309ee069408580a914a22aac57186df07120fb461c882305662a643f181f7050e0ea41ab892b15b624644d2951107822a0c10f8ad8834b02b417b83b119ca0e5c72180570f9e01f459088ad09fa10f421d84f7034a159452485738fe604943ca456582e601f46889523018e15864e685238a6a29320d2c0ad02e602a40b7810b05ee0ec467283971c86015c3e7807d164222b427e84870dbe30e441182b322ca1f8c0fb81a5122e24a4a88852307ce0ea2291c7cf00fa29eca9180c70d3106961c489b90a5a069455283ed0f86163c2ca888b152d069649c89b900fa0f9c20c83b301d2148caac8595034a2a02291ca91018e2b2227ec07d1642339402b8487156e05bc08584f714961b7c61c882322ca2a4c3f183f3075224a44dc95590b1e222c0dd44f789ee38dc7958b79053a423227bc2911b562de41e8c293161d0ec63e7805700fa17c41e88b2110de21cc1d8439780fa02b402b83510e321f3c05743318d3202be66992f5015d0bde03e87b70f561ed4056801902e6033466992f5015e06d656f851715a502be29682f6815b01f405780ad0f6a1eac34c40ad836a015c057835103ca390c03e8b21015a271c074852313f102c624384810f9a4b0c725859513f102b60568057015e0d440f28e4300fa2f2421e843b016106d60568057015e0d440f28e4300fa10f421d89fb179202c60da8794815b015c057835103ca390c03e8487087a10ec00c8ce501be02b455589fb01620f4459087950f1a1fcc92b812b146e2974180928e816327ec02b81e500324f0c61e40ad99ca015c05781e506a201f400c80ad072e032c19887ab0f6e02c42f8433190c2390c03e83311642227c5058ac90d2a13da056c057015e07941a8807d0d2e27544fa801901962a9c2b080ad201513de2b0900a88573c0c55340b18032033c68a887328de2b145018a8b14ea158405882f520350f4602b8aab00fa17c456f8b2110e2045456e43c18f36196c3e9435d80ae01f4672835d0be22acc590886f07630454558435da50a01f2198c05700fa34546d685f081bf1f1c3e485f0815f02bc00c807d090e4e94198843d08764bd406f87b707262da43ca834d002a4b9430d40df80fa1a5c06f807d0d2e015c1ae83b107920ef6553851715510ec6540851714fd0dae13b8a4c86bb2aac1e48a828623071418385fa848300247aa41bb9552165455b41a586020bf40919719149e165453041238622290a06fc9f913ee145c4fd40af80ae005424080af122227d44fd8125038a134c721908505ea1a2c4f7959b16e902be080858880af122400d8b8300ae01f400a80af113609049248428815f015c00a8b9900ae11ec0d2805f01be01f400a848103762aec4fb8bc306ba2b241b5842911322b0c26b80af039e355403b8658815f0064065924b015e048c0aa8f1686d7108c1cd8ce510b22b121aec1a503762f0c06f89f700ae01f400a888528d210a48d9944b031a0d7478641bb86d606ea1aec0190ae506ee754807c836b121c00c87f3101e04ac488405786ba1074212801500ae306c024405785d201f41ae889b04fe1094442847b034a017c06f8487002a120421c83b113f62aec52887b500ae0ef40dd81b513b610ac50d43bd887a10ec6d583c10f2a))) (q (ReplayFast.packedGroup 6 0x9fc0858ce500ae03640d292dd0fe6015c03e80e90d2e147410f83bd076e0ecc0c2851714fe548c4fb418593f2548c54040c780fa02b4174827f0216339402b80d9087a069496e87f30fc622b43d58439018e06145588ab71526135c1f982850cae312cb7996fd14ce1bcc27e4285956e2ac421e80d70c562abcb818aac830b02b40d282e904fe042c672805701b201f496e87f3018e061410fc0e90d2e2a5c28b8a94830b02b40d282e904fe042c672805701b201f496e87f3018e22b43d583b707660ed410f81851401087e05681a505d209fc0858ce500ae036403e92dd0fc61fcc06381c50716135c10f89f1050a27441c38419126e26dc175ca9105af10f421c880b1056298c37986f7233e2a1a142c4390392424c22b90a0843f02b40d282e904fe042c672805701b201f49e692dd0fe6031c0e2838b115a0e54aa781f7050a548c4f69719043e27ac19389fd12ae19c41158902850b069403e824381d21a5c28e40c780fa0ba413f810b19ca015c45687ab15562a641d98a83076e27eca9180c701d214720d2c0ad05d209fc0858ce500ae01f400a848110fe2c843d987b7034a090c56f8add15062b641c48c45134226ac4bc88b7078e0ecc5288a9904ee01e41938a6d184a55ec0d9835115b61a144514243834a01f405682e904fe2c843db87b30216339406c87ed188e21fc0e2828504862b145618a7f157a30141f483e7078e29a41b58a94850b06940e2807d015a0ba413f8b210f6e042c67280d90fda311c243848100320a1416b85b305d605cc97a80cc85d7121c24085b300ae4bd40f142d7834a07141428481015a0ba413f810b19ca01f402b93cd01b21fb462382d703c604046d1840726fa0b348f58327047246da16bc07d05d209fc59087b700ae121c00c817322ca0334a8b8105080e49ec9be4285834a01f405682e904fe2c843db87b30216339402b80d90fda311c43f84870032033c0f08127187a3f9c52e8a01140627f44f983a51809090e03e80ad05d209fc59087b70f661e5c0858ce500ae4f3406c87ed188e21fc00a8019081a090c42586f305ae0a1406782eb187a193c5008a0313fa27c41a084d72e090bae03e87ed081a212c174827f00ae12040f282cd23d61a14193428585d209fc00a8019050a0724066949502e10a163e281728487069403e80ad05d209fc59087b70216339406c87ed188e21fc00c85af048652bc1428173019a02bc30c4285803207240c6899c848700640678243187a06345ce42439406146c4fc41a580fa02b4174827f0216339402b80d90fda311c43f842b1555042e02b807d09ee0dd417b40d980ae01f49e68b78815b015c03e843905d6339408593cd034a2aac55884d7015a1ae45bc94610fb502b61758ce500ae0694555807d015a1fb443f8c47085502b600d848905d6339402b810b034a19ac5558311056602b41438ab109ae1204456842f01a608d406c839f0e2a111413495ca834b01f4121805705d6339408593cd08720a141ab8b7905660c2c0568a99153e135c11640ad80ae0bac672810b279a01f45bc81a5015a1fcca578c3925ba078c693840704b246da185c0570abe0c1c185428580ae0bac672810b279a06940d9807d07ce0ecc180828516f20d5e1af827e860301f43d987ab0f6e2a145458a89060e3012142c3b300fa090c08582eb19ca015c41187ed115a0a140698b93060e2a22142c10b00fa02b41d9828515ba06165449523018e0612142c24307660e8c1e780ad00fa005421c94cd2582135c1cb8a828487015c1758ce502164f3403e84890036162413f8b7904861edc2b942438216162402b82eb19ca4f3403e827f16f206940d980ad0036344414287ab0d4a30e4113824314910a162c4805719ca4f3403e827f1a222de400d88ad16421ecc113811b04862964529828507d63012121c3c704862a243608a84850b2924a578a0e82372a2c1e38a5a82170bac67281a5015a01f4244843d003610e444888810216046c5be926306ae0c0414244e18e3202ba18bc79d14fd0c0602b807d090e10ec24094af03c616dc38c919706020f1c545831714fd0d5e0d9805700fa1edca918ca7018e078c10e94af07160d5c2708aa115362a741c48925078113861da8d0f0a46296a1c5c3ed07ce2a921abc2fd0ac2296a180ca5b149a146c5274123887a1b5c318411b80fa005436f82b30b5601f405686df056607dc08582eb19ca220444881a50366122400d811b1a4e089461c8823050e1f8c1ab80c702462ba45788b01147e08bc32f83ed060251fa091c389071614b427089a90246241457a9489148514b62968abc818f031c11044e1aaf20f0451d412387da26844d589b7116e1f0c20c830102450e2e1c48a3715b219d41808c18823701f408582eb19ca2204448843d0872498cb8c811b15be2b8c56c8a8315b60e2432d83c113420ecc4bc8a99105a09dc536411b80fa5c6421e843924c602b436f82b303ee0a2408582eb19ca220444881a500ae121c240838b0fe6046c13b8c4703c616dc27080af14ea2bc45808a2305ea1bfc2cd911e871718641c58a8507662a6a1d4c3b315410e2e1c58975150d0e2e3cd838903661ffc32d85f9078226844d489a3135626dc4b58917116e185c321838b14f65444054865d1b462a543d489d2871710cc1f384190766271454887eb2ab2) (q (ReplayFast.packedGroup 6 0x10f4b8b87d315ca1e743158abf102e1a5a058c389284626ac1e483b3116e27fc54e8419295e06dc50f40af815a024c03e8883112e10f432b866d0cf6035c6f88a3b0f6618ac31786e5043a29541e38a86815b015c426807d0126225c5588883156e02b44498ab301b210f421d80b10f2a203c1e980ae8163015c049807d11062adc4498ab3112e2ac442687b50f661edc5538aad14fa31144d089a912f226dc4b580b11526037c557957b14ce09dc52581ff2351037e4268057012601f44498ab3112e2ac43db8a7d0f662ab41c1866d0f2e037c06983151461037e03e8093112e220c02b884d15622adc4498ab30f6e29f43d98aad188a26844db80b115260e0c33687b5154e1e5c05680d916f2122423d848104761bcc38d827709aa10fc0308a4b2a82337206cc335066e29f454983830f3e02c44dd89a51b961f4c32b86611bf102c63f583f3087a10e4405882b0aca299a056c057012601f44418ab7112e2ac424484810f962c9455786f71d5602b4776805700fa139c057c697154d02b602b809300fa1f345548893156615ec702409380ae01f405680b119ca024c44880d91565024e03e8093016233944078815015e015c0568aab087a10ec55893cd09ae1e54749827f05d219ac004920f1bd6021472140d980ae02b40588ce500fa024c4078815155610f421d81150f2a1f342d440b180ae02b403e80d9022a02c42f88ab316421ed419840b181b2213405840d9815e02b402b8ab10216351476b40b180ae02b403e9257060502be056809300ae01f4244847b087a120440b88191022339403983b101be2acc8228d33066e045413f80d31c0231045568d2118920b12056c09300ae01f4244848708f610f421d8481015a213406f841304fe042c82280af00be16143da8b210f2a17c43f993a324ae1f745b180d92a0102be21e84890126015c05680df090211ec03e8415082609fc822810b109a01cc0578061241e03a48fe830f169623b4058907d01b21d642f88e1f02d903a620a8413109a01cca7f82a511da184c83940af887a12240498057015a037c240847b00fa104c13f90450216213400d8015003202bc07485f128de01e414394af245e3f9cb5c816d82da21cc45140e980fa006c00a92570fba0894a918046815f02bc21e84890126015c05680df090211ec03e841304fe4114426843b056602c41ae8d130f5631343ca8d870fe60f1c52440af887a12240498057015a037c240847b00fa104c13f90450216213400d80af016203642f8946f25be2df206cc43d0912024c02b80ad01be120423d807d082a104c13f9045021610ec3d58c4d0f2a361c3f983b30cee0612058d54f103902be21e84890126015c05680df090211ec03e841304fe4114085884d003602bc6938b21128217c2057c0ad082609fc18c810a815b024c02b807d087a10ec6728815101e02b41ab8b210f2a02bc2c080d90162487c27d40b1890e120496187cd1c9603a40d283c90162282a0d2ca910b2a2a02074ca83079227ea06cc1bd038a27ea057cce501b21f1c3e680af036a334a06cc0d912e601f4049880f102a10f421d83570f290366056809300fa205421d80190b020b42056c07d0126203c40a843d08760cd43ca87cd06d21f1c5b4881b090e11eca919250812701f423d80ad00be024c19a87b72a462c841214093815a4e5402b809300fa11ec056805f01b22adc0748ab30fda0bda074c7ed0f564de206cc05701262aac23d80ad00c201f42438481104e036436f84f719ca204c45680e90b6206ec0d240d9904e015c0498aab08f602b402f8487090203a42d88aa9037603643bc81a50a422aca0d2c057155601f423d80ad00c2017c6278ab109ae0694110871924160d4485841a580ae0ef455540d980fa015c61783bc812701f423d80ad00c2017c0498a8305d6339406c81a5189e2b7c14282f7985e0cc2142c09300fa0a1454141a5834a0bac67280d900fa11ec056805f00ae1fcca5792dd143606dc17b42eb80fa11ec0568061109a49140858add060e09fa049c07d08f602b40308093109a21844398875248a2bf4b4d8af68127071403e847b015a017c67280d901261fb4440882305d60bdc1d9807d08f602b402f8ce501b21fb4617887f06622a8217bc07d110211ec056806100be12241d18fe704ee0c2ca17815920820a84801834320e50bae03e830107d60f9c50994af14f5024e03e80930485087e1758a88818f106461283ed14f1024e67280d90126031a06cc07d08f602b403086df06ae0362049c07d08f602b40e2806100aa10f421c87e30fe60e2c10f809306fe0ecc1858a9f154a106449b89b7101620ac53286f30dee467c54e4093838a2a24548830709ae0b5c4de88d10125087e03e847b015a018402f8c4f043e13842d3421f80fa1fcc10f40c780fa11ec056806100be121c00a848110461eac0638a8b16020ecc55094af04ee01dc2db8a2314ea01ac2cd82f505423f0a063c07d0f5611ec05684e100bd02b606387a30159061602b8aab022a01f421e843b16422b8c1f681850f2a0a163f981a587662a620c2caab05d210f43e587c701be2b6c56f8ce507121d843b184190c5624ec56c89a50781031e05682e900ae01f4243827f0216339406c81a525ba1fcc063818515562a641d98a83076e27ec8b2952303c5061603e80ad05d2) (ReplayFast.packedGroup 6 0x2b432b801b19ca015c03e843d08721d146bc827f164204343d9926107c9031e04980b180fa00549ed8046815b006c039809300ae02c40638aad015a0bbc16240ad80ae031c056801b19ca024c6bc8ab3015e060c55340c7816202b400d807319ca01f4438830704fe031c59080af0f56035e562843f15d1031e00d8ce510be01cc04980571af20bbc31d40b1815a006c672809300ae01f400a87b3016209fc5908d7927b6380402240b180fa1ecc02b843d01a60c1c17f8a4b0436522a056c0571562024c00d8ce5015a2bdc42d8afd015e2b0c38f850c815f0ffc04940ad803601cc04982ef027201f404993db13c2006c1778ac30f561f1c0568a8900ae10f421d8e0101a628f413f82510f2a07dc0fc86e519b102b600d8ce50126015c03e83350f6e2c840568ab115fa216c7788af6815b01f43db83351642006c672809300ae3bc46bc401b80fa024c44b88930036031c3db811b01b20cd405680af0712120424488830c6a1c54426843d086610ec06b83ed021610640de81c101f603a43ce87d3134226a44db899701621bdc415882f19ba1d2c3f187eb0fd2133c268808d0f2a165c6e886b91046509471840b1883202c406f411b8c6a10f432b866907ca0874317410b926e26dc49d89a5015a0fb40578389003601f40498897109a1f4c3b7879d10561bdc10540d9818e02b403e8093112e015c08540d7818e02b40578389012601f44418897109a2bf418380d701b226ac45b8419037a0704505952313cd0366057801b012601f4441889715fa19840568389109a1f4c3ce81ad1591035e03e80ad0126220c1f583e90716289c53c94af04ee282c1e68a60818f02bc00d80ad012601f44418897109a031c57e8a910cc20c1c1d98aa501ae0fac51394af0792282a06bd423135622dc1d98aa5071210641e481b7141652bc51340c780fa024c44b80ad018e1624185830707662a22063c0ad07da02bc1c4801b00fa024c44b884d018e035c06c89bb137e269445b94230832198406fc0df153d036605683ed015e0e2400d809300fa225c42680d9153e037c20c893b134a199ca1140df837a06dc50094af14410366057879f015a0fb41c4807d0126225c24084891106006c31a8715109a11ec37b866119ba20ac41794230ee6163c4d089ab079209fc4bc88b70c7210641178231036607040db808d01b2017c4e389eb13d227bc6e88bdc81b3024c03e857f0bdd035e05680af0712006c049807d1106225c4268a8914f6198406b821f0ede1f4c4d588b7083206f40db89f1295e284a06bc389137626fc4d288b70fa610643ce81bd038229fc4f88d1713a1031e05683ed015e006c049807d112e21343f583b315120b5c1c489bb137e269445b83b308322a241db81c10cc227c44e887d31a2e0c5a057c0ad012601f444980af15160ea4056809300fa224c0578a8b06fe220c58083ed0036225c57b86f7060e120424486350e2a213421e843b066e1fcc08d827714ea08c406387950f660f94574874d2af625fc45b890f0832021c16140c788721f347168ec0815f024c03e888311262c0400d889715ee1bdc05683070902122431a8715109a015c21e843b066a1edc0578aa10fe61e541b48e8b2c9e55ba057c3ed0fd620ac4df88b7018e0e1451f9719076a296a00dc0ad012601f44418893112e213400d8af716022bc418380d70cae02bc26a81ca818f10641db81c11406548c4f140af812601f4449801b15e21f2c21e843b015e2a2c19a87b70f2902be049807d1126006c57887cb015a10f421d833d07662a8419b8795015e09dc08d40af8036024c03e88930f662ba4056889715ee0c1c57888831602015c24484810e3629d411d86fb1a4e0c9c51f81fd21a1006e056809300fa220c44b884d087a10e41c480af15de2bf406b83ed0cae031c5449423134226a44d589b7120a22dc06c801b066e0db454f86550fd655d200dc07d0126225c544888301ae195c3e580ad091210f421d84810f2a1ecc1e38a5907662a7c18582770e3608ec00d40d9815a024c03e88970fe65232063c07d0126225c44180d70cae02b457e83ed0f960e244268057087a10ec21c83350f6e1e543f187f3101e2a7c06389a1135626dc45b882b01621bcc8cf855e818f1f4c3ce91ff158502c620c83b703822804a9189e0815f02bc06c80b101be2df200dc01b0f9602b4049807d1106225c4268057091211ec21e848108721c6c19380c70caa09fc0db822b16f25404143805f295e283450e81fd049d037e06f816d015a213411d86830de60e240c28a850f361c3a0c2c79f0e1d05b618380ac81bf02b403e8093112e015c06f810b81a65c642c440df812601f444180ad0f961edc21e843b066a1e543f9838b0712213406f89a1135626dc45b84190f961edc21e843b066a1e543f9838b0fc610e40de81c1036e042ca9189e7101620acb7c89ce82171f8c50589c713d2202c1c980dd23ae27ba07dc0fb0a62271a074c05700fa0ff4a9183d481bf01f43e587b7087a10ec19a8795101e02b41c4884d002a5c5c3e9879d23fe2af43418048816302bc0568389012601f4441884d15ea0c1c1f680b1150e037c20c893b134a1f4c3ce81ad157d036605780ad0712024c03e8883112e213406b8af5060e0fb40588a870f6e03644d588b70832037e0de81c113fe548c4ef40d9909a)))) (q (q (ReplayFast.packedGroup 6 0x110c0dd851d094e0474b649425285e0184144810d03820244489410d8d4e129c16296c9023a01547db8fa51f9a3efc7f584451fd210449b484ef0686125c086451da5e21472291c4ef0686148668080b88a3b110c2729659299906ee9ca81bb09ca110c978851b9662458c04881c083774e540dd92f1299906ee22a939509ca1d4435381bb0a36115c7e6451b899200c49678b2505d62f3c4c44517acb23f320ddc4e503762e749788fcd1c4a3c047db8f991f163fa426a82cf0686025c277899e8377139428b81bb1f99145e272844325e25962286c0811e7d13969ca84e489fb432c042907889f731647aa44e58666139227bc68b110d13c60a98413100e4af4a4d824289cb019c22b94cc89c33c5c040901889af46dc47944d58042007c80944d3852e126c9e444d182863c8a267c4571ea9131e25183530f7a20642c54491a3b20972129c17b04a5123e0a7813f1ffd12367f687d11fe506ee35c87db03751226aa683e2830706240c14487a89e413a242c09f02ae4ee2241c1551a69065e0cb899887bb139427883dc8903189486a447b8b863dea086c33112c225743ff88fd11aa1a6c303810c888b3e2c08e8f16887b1bc40ee42d186ee0d9401a80a705a110ee0c2816e887340ec6fe443386fe57f4842442f9de64902215cb5516a219b45ab441989960b0a205c45508ba4522203c03908aa3f4a202c4f527f90e0e251875307050ffe24885c11d9d067e221819e84570a9c11543fd8a8658321f9c48f09223d5a0cfc45d033d0fb635495e8872f17ac3ae821f072e121470d43eb9dfa4efc7ac43e980723c2a1f3c755059a0a8c470971b064a180c20d842523d61c5c26287f9108d0f9604b813b017101e6151807886670b349c642cb80723ee203cc3332d8a0b2c009807900ea241c0c493c087ab0d0c0a7800087a73f549df914685bb0b740c9c1932c450f3e0aa968e82db08041d181e702d90f260f782a504d2088c9638627069e320c1b182e70d6e1444a864387870e3fd21e0c1ef24422eac08f83ab003a00d417343bd82b24d5a1dac2b52c450ece3b1944687631acc16692b8875307bc0ff4397902e34a45e84395854257ba1c5c47d08f221040cb85ba871357b498443878012450a1c2d57d1d6906ee26486a70ea22c940dd43838d4e4e0a1bfc411082a43f218ac36506290dd62a484c704f10db62258c1a86d70e3c1a543699f6600e486443619faa00e487c410d804a0a2c086435f801608221aec2990d990d5e40492d6821b051c0864351868600021a2c4a70d5a4752140c2e105010cc60a695f12b19090e1458343100e0f8a0e0c1c104863cbc198803901063e8a1a0c92f1b3a25c2198c1c104863cbc0479082863b47846494015802a0d1218cc01516b90c5e00a9348862b005499540eb802a03aa084c01502110c4600a8e34861f0054ac7430b802a1792181c0152c110c0600a93f085ef00549d742f3802a3752177c0152a0d0bae00a92a885b700543f842d7802a519a168c01529010b1600a91d2858700548ef4285802a469213cc0150919083600a820c803b005400e4261907e1ff212ac8370bdd09462ed90be83f7098c15686252caa09840fd9334849f005401881ef054e4884adf95d283eb546cb5f41bb802a1d4435384a323ba06ec241877b0c7a07d430242438486070422a8f2d007249a2121c1c108aa3cb404790808463019479580891df1070622d9091038208c483b823ba6ae0aac179423188b6070411894ab214508c622d81c1282e42a430984930462401c277931509aa1b1a118c45b0382505c854861309260a84af78a5d09aa134c08d41c18462070484180891f4508c60e0823101121154840423188aa3e82117c4ef0ad108ae00a922103de56fc16d94dd12ca2c320e0d4370381047600a91f9094e477408e805e8383070435c800908b64242110c015094a0184263854904f24bfa0e0d3950381087e3ae93848417257446a800083ff1ab459c41f9802a10120e5c54928ad0706004909a837b05543ba41bb802a1a9c26484a317be4e620dac80d270d06be1a18f3e835b131438341a5ac460b64b0a4185802a027c00e418382ae55fa0b6c6ad050d04e646a882482471d6c38b86330982180a08dc8090ad504361a188250411042e87a80091f8502ee00a809f024e4d440d792db269102de05b90f309d6406a05bc4e709d24052000c0bb000202da07dc50b175d03a62a7959081bf37fcad640d981b2037c0478081212600247d240df81b24214503908081b301fc046808b1f7e572487840d79e623cb479580892b923be206ac01508164caa069c01f2c99031e01a824481633c740e89622815f00c497790fa815b020c7de4093807243ba03ec29905264322039c3671ed5015e24c95da8037458434e4019a862481c18e4015812602c40578057003601cc6728015003218ec42d80d68033024c00c86c500fa51bc8d780af003601cc0638015803201f400a87b3024646e405640c7887219fc063806b2cb1031e057801b108a01ca02bc0570032006c0498255156601f400a804725ea2aa428d81ad154d02b600c807d087a309a00cc05701b22ac403e80ad018e036457b80d50cae006c6728057002a006421c885b15fa2c841b0836d04fe2fb417480d30b121f641f240d58cae10f421c877f0f66035408640d9818e) (q (ReplayFast.packedGroup 6 0x49cc2d583cb0ea61ba49859233041916aeae682308b334fec01f455780e65aa22a9c069007e154c01b804504ce0f2a2a9c753007e0a9c37445519a1233a41df8d4a8a1303b48fd43cb96d202721a4d0f302aa3d0a1a3c1a31e8d0cd69cd803e8377372400e40bf97b602fc6c088711a81068e19190f0817f21ac43488631a7d01a619a810100d21d4c09384c1017e1b740dd40bf824e00fc1a380bf006e068a1a3c03f024e0d1c1a4833500d21d4c2cd84f7006e0f2c2f644f783be58f40f243cb8ea604540f884c10d4e10241e581912e290f2e2608409022a077427b837d07961e5227bc4c10a0e1544229870b0b750f2e2a9883c866b0cd41e544959796585c6c088551a7d0f2e03481270b360f2c215c9c3046110263e68e08879700fc1a38037063a08c219ac59b006e13047328230863b0454260938f0e221c3477040c1882634f2034c037007e01a409380bf0182068e0d1804485db0c7417f82fd05da333a18ec31d18de0bd4648431d860e0be463442e5a8765912171c2e319fa348a171c2e307960efc68342e399c20ee4673423189ee01961188065012219ca112c0ed164a0eacb2d4127813a00fa05ecf75063a44e204ec1ef054e089a034c069013a02f4b7640c788c243da04ec03f00d20cd426086a7164a00dc04e80ed1d5a0d240f8812703464afc48880c68347083c00e40c7aaa2102204ec069066a00fc26086a7164a0d1c04e80c727c24afa04ec347066a4f841a4820f088e03f4a22809d062e1252063c069007e0cd40639551068e13043538b2529c20dec2ab864b1669031e01f8069066a0d1c26086a7164a068c00b809d06f60b8c223864b018d068e01f8069068e0cd426086a7164a4f8400e93230b32083c0d1406989821a9c2cd806906c603b428480690d4e1304076859b085600dc17284f680d313043538b25007e089412c82672d2a31dc01b8068844b577c112801703da032491d93e28a1304040ee841f2c021004a1f442b8d4e130401f86b919be2c9411544098856155a076c40d08121c6a034c09d0a1203f403480ec8b5316a47b881531e2d16a60aa91f689a341842688f7088f73dc423d8f72824f156409344959ce603b21f9c49507e5169e5c48b7117c62d822cecee9242635ec42d8d3c85ab1d5416a943f107248da215c42b0b3a19ecb19459d97ca19c45ec4599a6460dec28493f68b2f166406180448777165ca71866519d60eec68543c39a9e1e3c6c983c310c635422cdd477007d166696495172601165e207962529c5094604f80c5019d00be01782508923184424845958286413a117c153045d16468a08153204916262ac93d28b0b478c1674117822e001403841ab835601da2b4c247131115960488f42807f4bc401f45219eea1f447bd403f8a4215a4a0b8641007e159477345739fd201fc7b844f789ee458c5984569807e148432085570acb11942b485650ae6505c28c90f08ae7159401f84fa8ad70084274813889f713ec7e6449189224c52117c497045d15a601f8565212614843208465216515969ca8564808301048e445658ad215942908641007e15ac04685210c821594a6585688ad7118c7d545698aca00fc11b8efc8acb021c01f85210c82159423185568acb00fc0418f2c8ac32f04aaa455f81de5aca290c521007e004c2af8fdb21fe0214850455f802600fc0e0852109a602447de453188ce592c8964521a82e00fc00985211fb63d8c03f90a08a43505c0e084d3011a3bfa269c087038100fe9ca803e899311948864425a1963efc7a3910b2032134c827422fa62a257c11743e785225a4a1c1cfe911be3e2a191d0fd22125a4c885431da2ea4624b49917c860713bc639419f88ca3dd208ed17d20ce05fcb29403f823a067c320803f00f73fb42328fcc807f04740cf8641060600fc0d8831d299900fe174827f09821a9c3aa8b25059a0a8cb8d870723d614849cf832300f63f9c325818d002e2c748db803e860704740cf864107ce06c4181831d88ca0204886430387ce53320d8cf7508ca3d5208ec52d033e130418e83030c8232c42908755070617ac40b8425023a22bc1b387ad0fbd04763aa83830bd6205c212811d115e06c43d691f526510c7623084c9063a020c7d994cd1f2a3f3c24a82d3118647842e98ec9100e0f9c7ec431d88c20c72199c74719010c76264819f299a125401b833307ce020c7e78fb31f0e3f640aa8cb909d20c74461452d88c25332264c461099114863aa82a32e3648bc383451b82a6551a264c19f0887190420ec4671eb50f9e2128324866704048b48484864b1d5416682a30649067e009819f01590a061a1814f0a41067e19983e6821b043475840ad815a4c6487f40ad815a3bfc0448f44815b023c056410d9b72020c6f34013a5e2004c221819f0502067c009810d282e155c20e84591f99107600984fb0026043422c855685034e5414042c58a0a33e2140c4f70a35067e009844303820244043808d0502004c22181c1011a0434a0b819e85034e5477d411d85aa20e420e970680f70b5420d832480270b1426486a705c25b8c977807b0026062414086e1023914762098242858b043422183e705891396b259138888b513c7cc4139868632e41fa813911810b169ca810d299a110cb2541bb85b648e208ec2e112e24bbc7f38fe4821b569419984e50ea2) (ReplayFast.packedGroup 6 0x253c2d1806b0776397486c43cb858e135a1ddc72b10ee199c382439386720c9442682e904fe00fc0099179060243aa19cc32503f62134174827f007e44d419c90d486af05542c2432586ae0c942308f58864b0d5c42680130b9a0e043988829064a0e4c2318f7f0bda35fc1d4d5f32ac24c921c9c01306ae0e0441485cd07250e769be956104050e4e398884d100e17b46be924d1afd0c96009884d05d209fc01f8357070220a439885cd1eae3bf4403832510921034926956118290c966da8d7f1b2e0a8c19281d90de22fa40a98f12864b330419483251a990e062308f5e86af020c1ab837388c23f421abc84d05d209fc01f846103f608fc3d8833980420a5cb48432b897a05fc3c188cf00e10c961e38ca71a050ac6158917886030a5cb4942679de6210a05ec0bd21b20a5c7ba423f86d2020c79e421d843a08fc195910c807f00fc009832517560a9c910840323d20b9c78a93fb06ca00d43dd830104ce027c1a7433596122f9429a8bba86673ba42ce833310e621846ca43338b3a3ba46a688591a910cae3999186864b5c7415691c285db2f9442c8be8841b44e4395913c807f083401f42b1ad2646020fdd0971c4a0fcc7aa41a78d5a0a9c376403fa412004c0d3803f1bfe56b4910410d83f62f92034cf7901023fc201fc069034e0ab43748629132a00fc2728013055a1ba4a8e82630cf900fe03481a7055a1ba401f845d1912020c203403f883610840868263007d069e15381a6847f1cac3a29110843b1d2419987312245069e00986e9034e4df43148d9a834f4b9c0718013078643f40d3810905d9069e97380e3078643f4009804905da08fc3d741098d1a47a2034c2a70026241c70e86e8807f042499a4013866a01a400981a70d4e087401f84a326c60ac405641a7843a00fc158801300d2069c056431d8522120a18bc2a707510c4624e835683ff128c0ff41bd893a06f2127c2f7049d038e8f780e281b7122c06d430b893e0f3a172c49d07f90b560189352850b0224345428385ee59120e7c1cf10c9099e3db946c84cb18841f642618972140212ac1150da9046e24e811a84a71274363422b843a4ea210dc0510671018e252806283f71f3c5f741a7843600fc10e8625055a12acb2a94ad05aa087401f96550c4a1d441328df70956492c35c801300d2069c0fd422986b240a210dc21d007e0ac410d422583ae013210ec01300d2083a04ecbab18ca027210dc01300d20c9405642178382428210ac049070234ea108c4130aa1083e298964b224d03ae26f80eb0a2901a63208068841b0a9ca844069a53e01a20f8c5c721e905be6718f7a80d301a425186a7098200dc204803f03e241148d5854d0a965454034803f09461a9c15386ee824f17242ef910a81c7266c27f822881c312ec9a7402f805e038407196ad2161047e129968d1f49042607f80432a3246da017c02f1d2242e2071c5d10b8642ba070c5e30bb6173485d40a7a26a170c89b40a18142170c2ec910a814344542e6910880d300fc904803f03e2166c0348629006e028405387530db61b6436b80e102e22e740849605069e038c21483fb0b4d038e01f8629006e0424b02834f03e21b6407086d70db6038a084c03f03e218a436c80e10dae1b6c3a9842d021259c40714109806e0114133820c814f1304034803f0c52047c05080370812166c35380a71d0a05bc08480ff11ee086c6eb8446821300fc01b816f098210241728045043608446eb8447002a05c45ce84f901d653340848431016d04265838bbd0a522ed2053c069007e18a408f80a1014e042208fd1f5006e485402240a7823e03fc01f8037041e0844939831109be049c053420f807e18a401b9605069e0a9c78a411f807e00dcb0284c1081218a40f886a7008a096410d82111bae083c0b880e1002a156414286e306f60cec08f8260841f07740768317088d0426050803f00d2166c61e8173041e085413382110211085627c8a05016e2eec5de8b4d0cf60a0a107c037007e1304353804504ce0a140938dc908a614242154127898200dc2048c950675028605084c1006e102401f80690b36049c260803708121a9c742816f05ca4afc10d9407045505be21393031d85028601b803f00d2028410e8217061e0112050c4c1006e102401f80a1024f045411540e3807e1a9c9e980db0775028601f803701421a9c0f880690c52038ca8c820f02de4afc1089465006e028401f806901c613042048126841f130401b8409030a027c94f8211044a165a071c21b042a4afc21d40a1806e00fc03486290b36038c36d891d0142083618e82308143040405040e3807e01a426080370812038c153820d0dc60b6c920420d807e049ea3592ab0455038e01f80690c5207c405091f50202038c37286e301c20ea2071c8af04aa229a070c4c1006e102494f858881b71fec1954069807e01a401b80db02e2049c2cc820f003a047c5d540db873a00fc2cd803701c201a4106812707260d3c18e877d04621664107801d0616036c053837301c610a40ee430b841e00dc1c98b692b661304204830b03160eac094431d898201dc732831c873b00dc034803f041a1ba40938b690727099c1c98044841b0a9c01f40e18b36130401f86a70ea62c942a980370b32096493995cd01c216ac10694d1255908362a9859b00d200fc2cc839d006e))) (q (ReplayFast.packedGroup 6 0x1fbc66040f9909255840c940dfa09604fc5f440bf80561cc42e68829109a004c2f680bd864a35fc207924d290a02fa015c007002600ac05e913d01be43ac07c93951ef103e6145841300260ac407c95b5206d03e624d8029029e32e41a188c1190a23541d18e7d20d6025ca7940df817a004c89e8007002658fcae6832c817b00ac009808f08c24e547af409b889610a2015c007002600ac03c9110805700ac003406b8072001a015c01308c200e487d400780d604740038feb221602047b9920f22162134765803f21ca0a2c209801323021ccc154833901be3242003d395023a01ac4268013068a20a40938733017a10d41c98219000e3c0424d828d0d5a104c01582b505720adc178809b1f32056c2a7811118aa062ca0e8cc11a9a308c631409b893600a4169813f118a22f446088fd11aa026c19f816d1909026e027843509360cbc8da84b9027e173c35180f902fa026c9f540f99bd237b40d9891f116623740c08f8b01f205940808b08830300a41a1809707ba02e2015c8290e66104c780884d002600ac7cc81110316212466d831b1a9904462a7815b03ee004c73395b11f16131c1ce402b8e66104c146804f1bd237b425c882905a6151c46288bd122a254c4a7832f0b9e0c24351824b049217242d1887b10f2167c0c0817d0f32140c3894007823a0d14093839304321ccc414884d002602046de83e7000e3c8c0ad854f0586061c2658037005604049a88185257e5a0c0f98ba28057153c0ad81f70026433c263834317fe340c0c58848800f049c1a282bb023a02f41c98219010220a425c87330516104c42683e70a8e001c2e485a3065625a40158915174e4afa003c547051600a48678343012e04ec08888e911ca239c47e88d5119a02e4038843f000e08221f3c1f7002605d40bf8f2302b6153c73395b1098e3c5c1ced41d07390e4e05e8127068a04740fd8393079e3fa41808f00879f1ccc414884d01023dc423d854109e2201ca9f8f1713824ba4b478567232a13421c9c127023a0866426821907250ea676283e71b750e4e6f5803f1f6d08662868219007d049e1a28829023a01ac426801304fe43c47a3803f0726049c2a783a90586062c2658849006e4b941e74127a1963d1c24d8fbf209e0b4c45e894f024e1e0a1e7d0cb07e640621d4c54f02b6432c0098e672b62131c80c941d029e0d0c5ca439380d60474426827f007e432c7a390f1060244221a2c11d00d6004c0349110823b4e5408e4339894e0aa435683450dda080c3f99240864b35fcaf98d3c83fb11847a141d1a4aa02b208ec461017b5334035d395109a0ba413f803f002601ac25180bd023a3cfc7bc8f731eaa36f441481fd03a214847ba83250c221cac6c791ef1b2907f605e811d1ee6004c7bc88291eaa2134174827f007e3cfc03584a31e2e0d0c19c83a909d6172442688f303ea041c0fe8cff19ee369c0ed83c286733cfc78b83431ee6004c7bc88291eaa21347ba83250c221cac6c7820da76e340a0fec5c909d633fc2bd8cf6839f0d2caa7838f1dd1047605e801300d62134174827f007e073c08e41d184de07f20e7c461109a3d647af8db50e6220a40e7826f075207440fec1650de22cf20e8cf130686340c1a9834b2a9e20641c783c2839f3d647af8829094621347ad83250fa23654aa784ff23de340c63181fd1b1d047605e884d05d209fc01f84611e7902f6009806b09462134174827f007e02f41068023093604740e7826f075223cc49681f52dbe03bc083839303a2123c16788c111aa0ce483284cd20610ce62478829079e3e2c2e4834306710746426815b0a9e529cb16871d03a20cca1e7c829091e0b3c45e894f0b921e0c19c83431ffd0e4e24d903709d632e49e883d4847f056c2a783ec839f128c13788f3125a4734b6f901309d6053c0e7967f1841073e144832903fe073ca53411d841a02f408e846522f9047642682e904fe00fc03580bd002608341c983cf052e128c192882907fa2134174827f007e01ac05e8013041a0e4c1e7882909460c9424d823f023a04045cb8046847f20a40098297109a128c192823e87fb08fc7f6411d852e047481983f382b6153c1a1814f07db131c5ca423f8e5608fa1e7c013077711948c3439380262134174827f007e01ac2518325017a43ac87290d910521cac3e88d9523de389a106c01300d602f4251884d05d209fc01f90d5226e44f414b8829041a17241d4826f21aa23cc4969535203e0d0c0a7833999fe08945ca420da26e004c89e8829109a0c94106823e817b11841c9801306722134174827f007e02f46e6873110520a5c1d4823e873b0d0c6814339802601ac42682e904fe00fc23083390727020c7e84339909a128c19280bd1b9a1cc44148297047d0c963fa8843249a5b0211fc2a3198102f6174823e80d70ba413f832500d636f405e826f04cf0a8c72640bd864a01ac7aa8f7300263de44148f71109a0ba413f803f1e7e3dd4308872b100e0a8c1ce8d97085e363a035c32503f62134174827f007e01ac89b917321ca4a94403815509ce39b2035c325109a0ba413f803f06720e4c414806b21c602f495285ed125a07d481784f9068613ac67740bda1c60a5c4268013017a184439582a31966099c660406b897220a4174827f0a82170c18096930616201c7db8e61051225844ac899312a6) (q (ReplayFast.packedGroup 6 0xac0318415000e21342f985d1002607ec0538829064a02ac01c85728157029c39584b9105217442a0814d2d1e25644a785a302f600e47808fed060256947db40a7802645e47bc830121d601fc9b78ff0805b00ac0318007109a17cc00980a7282e00b2053c5d1109a43c489e8733082e20a419240799ef201fc01c8ff0805b00e427d402b80c6001c4268013216e424c414802b094600b48428733085a10cc6a6884926fa1fd4926836304222eacb61402d800e018c849884d002642dc414802b005a172415184a3014d00b6015802d0b92213400990b709460abc3f7882900f2027642685f480f30abc0b484a323fa402403c9078805b21340158013216e20a42fa85c9002642dc395884d005901e60e78b66805b3cc485984a3002600b483c8297054601ae3f78cae8057004c85b8829109a00bc2f9802b210a1ccc2198324805721342f9802f002642dc414802b282e004c85b872b216642bc4268f31060241e425586250139018e00380630e920ba42e6884d085a104c2fa8d3c80c7001c03580ab017e01e405e80630b9a21340c1c5f502f9018e009908f0552128c42687ef00c502f642680131ea23cac41480bc80f300e4a0b807880c7173441480631afd01e605f80ab00d6001c03c40bd8bea173442680bc80f30a8c42685cd0026318441484a300f1049e77e80871e59043660b85611a9902fe05584a300d6001c0098731017e4e4c7a840bf8e6202fca1b806700260fa205fc013017d02ae0358007109a004c2f9812701561184086417d885a0dfc69e410d8b9a213401c908121f620a41bf8324817b35fc1928849081a06dc60640ab8b9a21340558829017902ae055810c824f001c42685f300d617340098731024e05f401c911b1ea2423c253842d06fe201c6a0924d06661eac40f82db09861154883417d8e623d7ca0b90fa824f1cc405f810d87ee3f2205fc7310157505c630406b88c201ac0038039011a4202035c46100d5029e00980798fde427a035c007011a30ea015cd7f064a4df49268d1f077235f2003c84d0026001c0158079014e44dc8c0806b22161ccc055815b22be25bc73e8f7320625074209814f175a0fec214839b07320bb408683350af62f32055c0ab03163dca055d0650026460488587330936008c2098291027e016446288bd122a46d471984c313864e3c1618175056a14fc9a383090ad240c2053c079005602fc230920f1eb101e60158007109a02ac8af81fb014e44dc8b98f730046201c0aa807922160a4402c88c5118624c48f0831d0746060c81884ef254a15ba053c007015600ac05380bf0312457c22a89c31ecd029e8af8f59011e029a055c02b000e02ac89b9065024e4e547b94127a2e6201c426807922160a4495290c2815700ac00380ab024e4e547be4127815605f49ca85d91e4e049cada8f1a82fb4e547ac40ab811e029c0be80ab00f244520bec07920a502ae40385d900ce430c14b80ab08c600e4ad2911c824f1154a4c96191ecd02fe0478007005601e405040ab85964332053c03921e9028623090f48057049c05384a30056028439982e9017e20a4003884d0026056c8af818912de39f4a0e8be9082635341be83fb0852340c1cc817d165a02ac78b417d80260a44088816d84ee588a093c0a7094600ac0508733109a004c0b68317024e029c251884d000e00ac41480bf01421ccc2098013062e35340c993d517d23c8c79f813b05163c5c0be81108327059c0b28f3f1e2e0d0c1b58d0282db029c251802b01421ccc05f8829000e2134009829102220c5c0b6812790924df4af98843249a0d8c093416d88261ccc414884d1a9a05b4247817d8896308c4c4416d97d207540ec8b2d1afe112c1748429073614ec6ca40dfa49a0d8c108942d0dcd029e053939503f5029e05080bf0826029c01587331052001c426801301be457c23d85ed0649037e399882901be4e547b840df8b8654fc4e092e92d1e1344b238eee814f00ac0508733017e20a4003884d00260154053841307520a44b4980df02da21249be95f3108649341b181830ef20d3c108416d83123b1c1748d4d1bfe00c4b11844b2d9e32f206fc4130e6620a4426801301be21249be95f3108649341b18bab024f1de41a6821081bf01542688be91a9a07649528d7e814f00ac0508733017e20a489a80a72a7e0c2c97489c0814302fc050806b032601ac05f80070056037c05090f1258239dc251855b04fe20a442680130986551435682c3219615342a78843209e04fc5f48165186215e41a1820d0dcd028605f806b02da02fc03590f12212028406f802b105221340098323100e0c2c18089612196254c5d5887910ee50741e396d318ca340a06fc007017e037c093817d00d64b020c9cf470317059c9ea417d9c7e130c13f884d002601e410e86ad0586396cb349398824f02fc003817d017e049a0bec07902db4e547a34127800e213402a812700f20d1c14b95a52195049e426801300f2087208ed6192931037e05f800700f243c205fc461000e213400980f9017e037c174802b0e6217344148007109a35fc907808f082604746a68f53013614141b385131ae5037e23080de823b544c9c789c317d2074c6a683cd076e330413b8d3081bf00ac39885cd1052001c4268013017e01ac90780f91e8635fc22d90ef0986544ca4780de8223) (ReplayFast.packedGroup 6 0x424c19591272b9a1462195d13521260c747e685412a1e25844ac85b9129e5aecb68913c863b0214849425da26a12742a0825d006e062c32095cd25ca44f4b908fcd203e13e425c805109d22b04afa425da26a449c2df825d1f9a435489a82b7203e13e427492d50686054c82b815903ea2e3215bc10102c611cc02e425d893a457c82b8053056e2564172418ba1aa0a3c89c862d0e76183c0c58cb31012584c6c689852e3223e412e901f0202058cb418bd70286415a0b4c00902d23fa404290af063a0abc75d82ca863b438c1578037062e0b2c32092e522f240bc350831189d60062165c46522e90abe22b915282d3002410282af02d20b2c75d8f810c1a1cec1528310859705a4157849900120814031831d1f4a0b2c7738269052620242088331067a4b1a165c5c50a821cec30682ca863b021418dc457042d0c46149880919660c4465f4169855e018c2a08499001210d418e831b1f6e0a3c014861306563b9c32088f71fe2091c25c81688657184c7d285c50a821cec165431d855e018c004965906370c2c27e42af80120814031831b063a3aec1958fed09ce1cec30682af03050cae4048541093210d402884bb065a1cec27385bf28a21aec191832e863b002418e830b1f6d0c7601b805109760c7432092e5045f150424c84352bea08ba18ec31d0e760c2c86c431dacce150424c843510120c7218dc0630012081418d965910120a4c199826906560c1418382a52e264cc460f8c2907f60564a1e432b8da20caa199c32d0e76455a197d61b20650cb62a084bb093210d402895f510120a4c195860d230e0c963598324865720241498541093210d4b0989810eca1a7c192c2a503de4cc465f815928c90c6e031800906160c6a191c15306050c76b098981130e1d948f087a48637115c43643178e761ca48ba864122f108be2a090eb206e184c2df822e86234c3c666430b89ce50c44af8182860322bc20088a485970c44157d2af2c250816157820505960bb60478448855f0abc165c20505950b6e04096588597002415cc45701590abe102896d00c63d5489a9127009e0a542a094cd01b20abc86a8021056e22f40aa954a856f1504158d37525e244f2157d127052a013c74b8283227a4dd445e931d055356d480f4249868244f2114c4dd09be04aa102c063040a1184047809101ae12b4a668f570b82130ca478f1f138605d42a095372b6a259c4718f12840b018c01b8229017a0924004823104963cfc7808e0f0c26014425d8541040a3de4320862d1eea1cec13bc2b31965092e0408fb70c264b941c142498cd600dc4b68f55226a3a5ca6690d501b2130c4e18021291e39940ba818f20ae050495a954b203e231445e8989175e23f48da8247227216343079312845300dc1148009046209242328ebb1ee9092614a808125ca037a114cf55299a036410cd6071385084622d84671ed108368718343205d074e307811a839f3d8c1149152836f45d41ac9032834f50949018a5d29e240220c9c44b1839062e30794da81cf049407341838a8212742df88090acd05f60a38b0482d346fcb7295b9130904e65e095248223053c09c410d806a00cc95640eb81023fa206fcf8b06b23fa2060c835115902fe00b80ea817b0a3c14a8f3e81430a9452b406380c6028403180bd01120dca05ec06300125734055c45b2255029eb0988ff000501ae1af84ae80c700bc89b80a700c6483c03540a7a2fe45cc89b910b014e460439486a110a600dc8dc84e700324392053d1370c8238ca04ec2e50a5615b203cc0b927fe15b2035c0091fd6442c0408f7280c7442c89b80091fd60214858402fa2fa119489b402d86861222015c84d0026001c015802d00c601ac8c090b122161ccc20b802f085a01e40b08709175901e625382a9062e324414590e4805f42c401785f302f901ae0168007109a01ac2f180790e62060a03cc06b005a00ac0098091223d01ae031802d0056001c426801321824224398806b085a104c03c854f02c24f5c83d9203201a131ca824079894e0aa418b8c91051641ea035c02d000e00ac844884d005e17cc21680c080c700b4015800700c642c47b9808b2215018e016802b00c602340488f4a80c7001c016802b1e6a023c844402da82e00ac031802d1ee601fc01c8fea805b00ac031802d011a018e003802b1e6a42c404180391f5100b604380391e0900ae016802b0552128c030402b80d600b4251802b0ba2018c003884d002601e4414842d06fe029c0558f4700fe0272055c84d0e663534424937d0fea037a04ec84d06fe10b47df809d0026350c4249561081a588a053c4a3109a004c3f78d43192e35343998f4702960a5c5d980bd219501e600980aa80d7505c01c801300c600ac016800700f220a420a85d1109a01ac3958325014e0a8c25180130fde0444086817502f6399c78093b1052e2fa47db80bd8afe069a035c84d0bea01aa053c01300f220a442686b1023e06a415184a30fde2d042bf95aa80d70a8c00980791052105425185d1109a1fbc0358d43017a02fc0538f00817f17440a5807f052e2f4c7f68fb702be13b205ec11f03523042016c02b0ba2018c003884d002617cc016817d085a02fc9ca80bc817f45e43999108817b10542e8884d100e35049268d43105202ae7cb9110805b505c01640a782f61584608402d805a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c06f816f21f9037e06f874f1cee43c47df910b0936055c88485eb0946205c103904f08ca44345e8816518624f2421282892a11055e878845721fe00dc232910d1d764b948658f85052e0d6206fc01300f6037c2f584a3102e34a410380811f9a37ac7f88feb1f3210d424d8bd1025e05947c584eb052230842a286070d3e4e1206fc0811fd656947e680231fd207ec7db828d01be04040ab8f990282429caa34157ad06055c2428391071e0554502407b810201ea060c25f22c24ab4060925f06221e5202dc03d23e2314a029c05300b60606887806388c243e202dc18100b6014c031820505a60c2c13b808708c257347dd430ba10a43c48849203284a406482782e1a83e4f3c11942d3845a12b40e085c705a6002487790f30a0a480c80a94250b42412a169c1c10562070404384571f79081602981f12b9a018c029818103e2081413b84610563021c7dd427788c24202102d0f10b7e3efc02884bb09ce10d424e85411012514435091110c8213220f8c1d104590606031805300b606040e8920f056e02dc0638ebb0c8207c423090f283e320241ff89610b721184864835d21f5031e23380c683a311843c34181a1e204c690791090616115c86590ff1d76132202dc05321fa018c02d820503a217ac8788f43299a0a74098821905665392098d4cd00623d0c14e8e6b03a217ac87890ef026207c4282818105664d4c14183a12e4635b20c0c27f1956328c2b1851306ce4ef2098d0ef086e00c4735849304fe43dc39c81810506581402490fb02620964350863720964a6c1da9594830343dc7a1829d03024322104c7cb08a107460e8820581b23d0a0e8cf43053a0744878972509260d248798541101217040de838d12c640544638101059e0b5486441d1a1e23d0c14e81d1006243cc2a088090b820e34972901483a3020c7e08fc50a8220242e0838d1f0a11740e841eb8e464dc202dc0090462118402d40f18c825962056c4550159016e0298f4709324b04264803700463aec97290cb203225dc275811080a7014c078805b07f244ec907953283d3023c7ae40d78a4e167a02fd0570a8e3d5414a804f12da0acc02f913d2e4212e43508a571241017e17089711fce3c9202dc05300be57ac02f805b01e2024404794cd01ae023c10c84488263056c2a78189030e3c74b11405f80b6014c098805f241e06a6048811fab9a070202fc05b0e8203c4029806300be024404780d71ec217ac159811e8263016c07880530262483c0d3c09101123e82098c0f12999017e14782951e79016e029805b2bd6069a02dc0f100c6014c89f81311f9a016c84990d5034e1294a12920300be415c80f812f004a507c04b88e50686235407b80b2834f03c40318053227e04c47e6805b01b23d5202dc0311d2e483c2f5896d1eaa013c14a81a704320a0c893805b227a5c8421b86a1035209a49a989890742407c282814f0a8a2f140ad90568353086489384371d2e0a0c89e80312c0a3a4c89c80490c6e0964329929b1aee588c60982b50b26248a0d3d20f1eaa0a542f581a7056603d489386412e420cb207ad20f1eaa4354027896d01ea415c2a382d3056222f207ad0d5241e3d540ad896f031203d4b0541a7a1aa3d5414a91390e76060630781d2826303c418e806701e2392402940f581ea407a078c46101e1047e2e38caa81e300240788fef040a03c4029920f058103d614682b3029e48cc59740f184ee014c0318009023e37b46f48fa50462480c2528293284a3e2c0308f99283e23a447288fd1262235420880f1054a3eda078c0970262184c1a18209095e0f6c0f481eb01ea03c41d383a5030222ca08fc009010a08c4a1292032012129414981a9023e017c030812f034e23a415288fd09fa184c1a1800303ea0c145ff43318d420062188c63f0d2509de029920f001209dc188826911ee0ae2197c5eb243e043495f4311a41e0cbc7808f3f08ae02b401b86411ef24b9439486a106221382197c0811f6e0b6c01b86411fe24b9439486a106223e2a196ccab0a72147c2958b17194a485c64e4277801209dc168c4651fd909de029920f0102067a0e9c62d04ed014e02981d32a6244ea0e9c05303a60e1c044917683a7118400480531fde074c102c0852169074e031805303a6571c75d962083a743a4ae380a189ce00dc02392e501de40d428d81530686082a029c0530142074c0448fcf08b6573489441d38142014c196820503a6014c04480a1054a07bcb89933100c20cdc0b1815908fe4d7c82087810f161de43c483ad05a22a348db862b05aa3aec12441d380a602840e9832d812202240e095cd1f41074e029808901420514031820503a605a619580372b9a05a47d992e506ba3e1c4c384e902a6478499e432b849200c416e82eb08b63a3c3c841d383a6573412ec4671fa5074e2e087410492457c22d90d3225a074c82a424988b63f2a0b4d5cd0c823f5a050c46100a708140318169226a150412e805321260c747e680312a1e2564050894f0e765c8c89c864123f2597489340a1829a0a4c2e284710b8a1504149950f07b22564350894f0491014e24e85411d2e02847e6915f04320a0c82b912700b644f402984372be902862a084bb01421cecb9191390c82449c15b901f25aa415c0ac93308143014414980a1064b2024149849d28720c9489e425d84ba) (q (ReplayFast.packedGroup 6 0x6943ff845722b23abc758905f2052150c18186070c261e4486e836304d246e45b493e4834b125c77785e908ae456482f90291012150c04b80271abe15b429c940082e3592c0b8419d846a108cae2418b82b2549c2aa818d035e4b2a0b8d13b1f9a415c89c91270e76014425b8543086e0c940c540c189de094c98a401b805e006c06090fd21e217a473b874f08ae43fc25f84c919860674a8f40c1803600bc0d28f7b018204bc0e785492775030601781a5003603047aa845726b23d8a060c02f034a3dec00d8f710bd23d54273815701823c5c27c81b502e22edc23285371eea2ef4ad2889f1e7e0d0c5c641b5897e17a46de8dbb277e15540c6902d294a51cc2db850b106606d47ba916124be547c34e863f0fa906d60098f790e5e12445dd83c11e7d030625f80370bd236f46dd8101033e330c02692a12a3e142c28392a30d1203044098300816b14e405a41a5805e4efc671802f003617a49df807b006e12fc20480811bd63f34232951f089a3fb40cec50b0a0e18fc32292ad036a169207dc4e909ce407a03dc2b92999006e017807b1e8e006c09f814f01f505060a8814101f7121c80c401b805e01ec87e8f47221e069400d8549222243f414e822d097e51cc07d901921e2128406988c1128639dc3a7819d09d650c488690cb2a3e19148db935481f712fc73b874f21e2067407d910c8037442411684bf221e444435084a11cee1d3c14e880903be406400f84e901a607ac46288c3221a16e48f08cc30d9e15b4a8f850b0c0e14fc322947306f61f5c00d41dfa21e20249df8fbf222212f4350804f0942513c827854321e2074e21a84e708ed027640484370a8624844ac809c834b08b43208191a21a1194878407b805e01ec7bb8f7b0bd206940c88f7902ae12fc0e7854928e6152425f8037277e3c04097829325ca3c5c09d8f23031a061c2db882717f2263c94386a10e523d544b6846500ae503c3658f750ffe3cfc1f786070b0e0e149aa41cf89a2513c2d44191834a055c0e7893f2b2e3ddc3208f751eaa18340c8873b006e269c7918dbd1b760a4c09d81d31e2e111c95f41cf934e13420d2d3bf1e0206947bc84bd05763ddc350872902ae12fc01b85e90526073c7b8854928e6077c78b8f5509d6119400c8f7523723cfa0efc10102ca2f345b68b09170214bc159853b05ce2eec9aa8be506ca13d43ef41cf8d421ca401b96bb130225443808635089d06960ab86410361055e2678f6280f700bc9df8ce3005e4efc784807b005e4efc0d281cf01023fa47f893bf02ae1ca49df8deb006e12fc204829503be3e2c7e6819d09d6469c7f68ebb1f6d077e2f4810102ca0cbc0ef8b6d2dde0aca07dc0fb1985073e9df80811fe21ca49b880231f99055e09f814f02ad06de2f4818d2d72056c0db80e503c222142da41b78a920634b5c8207035f0394b2b4157888a3e2a0aac155052a008caa581572bf501ee017807b034b4efc040851680f719049df807a82af23142dc96bb1e1100be0299395005d035e2308ffc80b700841468058805f00bc02d807583fa3d1a02dc02f00a601d435c8cdf00b6035c08ed4cd01be112206bc46100eb016c0178053002636ec7bd8f731eaa3de46de807517a204bc0b2815b1e2e3c8c01384eb0222035c7804111812e0aec465898d1ec6239446a8ebb035e02e203acf5500263dcc6dd807501af037ca2f40759ee216fc7aa84e71ef23c04028807509f2115c7b181111d763cfc78b8f710b7e3d54273854103f612e421a85a90a360d0c4ac895d129e248446a86f501ae0002088cf171ab6569479f80a38b520a2c1a18bbb193a33ccaec822480eb3d5422b92551ec5016e017805b083a118402dc1b1005f014c35c802f19be01d405180df00b6074206fc0311c7e5842051c02f011e031a03ac52d005d016e047802f80a6004c06f802f21fa1d3c73b90f12216126c011805b221201d45e88c3109d61ab4ad293852196181c0884075894606dc878405b8b7e4b04ada84c32032523c08e904e805f037c029802f00b656d403a918302ae44da03ac05301be00bc02d95b500261ae403a87db227e44f474b8bd10bd6205c097815b20ae073c80f80970a8e0a4400f84b91d2e1ae43ed84a321aa314c1a186070c46396c1a9858309c6044405c846d11b2234c47e8993236a000c9a3830505e21c0c67d407580a656d40ab903900ea41b4148849b256a05d422b915c80eb3b8c77280311cfa582c0c480a300ea100c0d241cf8c4a0e5c16a41578bd6128c40b82071a52314c3038291091e308427184eb0b06384c72d405b805e037c0fd805b226e45ccada90311292130c4e18ebb291e05d4872906506b60a344d6405b805e037c029805b226a16fc0ab9057028256d480f84f906b213a417f82fd1776356c0ec8d3682af0624a74948f203e0d64144828d09024dda02dc02f01be56d4b1f803108ae016c71f84c3138600f4a7e8e65031e1914287960e80b7073c14690dc805f00bc02980df0026055c2518205227e205c89c845f224e016c9c7420580a6128c00981b7ac9600f4a7e84c3271e270ca4185ad1d65055e02980df02ae06dc89c91350e5e56d42df901f09f205442748bbb08be356ca899126836f037cada81b7043208120dbc1b7051a09de23290d8836f11940db4205852206dc22f81ce82af004c1dd913c81bf) (ReplayFast.packedGroup 6 0x22423083ea80f7017c017801b000e12fc177802f272a006c03d873300be00bc00393bf006e004c42680a326c204fc0408fcd1fd2139c75d8043091a042209fc02f0036001c9df807b01464d84399805f006e004c4268f551ee2139c75d85210086042666b8d6502124afc27c40a3803601ec399805f005e001c9df8037027e3f347f48fb70baa139c97284f901463e2a09fc05f003600bc00393bf00f61ccc01b80811eaa3cfc7b885d509ce4b9486784f90147028c6ad407b805e006c003939500264efc0344063839e5a1202fc02f0036001c9df807b272a00ba021c8f1274613fc8f794f4805f00bc09f8063027e00bc02181a303a1010e00d802f008604fc02f920f244a1cf4426882121920adc80a81f50f25068e75d80c6827f006c017813f0086483c02f874901123f549df884d034506960448248827f00bc00d87490086483c42684610112069409f8f8f034504fe0448749241e3f3c2ec8803006e483c4268821027e104c6a581db008d06962308749241e213412493bf03474a942f6813f909a36244108d7c81833ed47ee8f890c260302021c02f00861d3c02f8f4301063eec08ec0c701be0742021c043005e07a41608043805e017c09f80431b66047209fc05f2a8200bc249801b0e92010c7ad8413100a1f442ef887d299a270494388051b6a15743648f5f0506356202fc461005d010e047802f805e443c00d80430e4a1cdc888910d0c8208b2021c043241e006c4268821005e443c884880321e204c4273910b027e13e40b1944f0b2a2f9a027c15110064c741f888c308ea59ba021c02f008640647a390f1221e006c15f911108ca4b04320910c808700bc8788f47221e006c14e88050086059402784650e4a443488880578c824b02027c10121e21194886805f21964d549604043a1e2213488481a30baa513c861904e805f00bc907804f22ee44ec021903509de006c42688210826054c40384f90baa2efc6af81d91a71010e00d804324b21d148c286412b8d010e905847d0202483c00d816322ee21344108413100e2f9c6a58143008641a2027c02f241e006c39f8057226a013c27c80fb027d013e017920f00ae44d400d88030e7e482c080847d009d015e00d873f005e483c02b84f9019604fe4268821100a359a065c0fb18d5017e30986c9130a4d044a1962b0195015e15b802e809f058c89a884d1042104c5f38d4b0286415c021d68306fa4fca017c02f058244ea017c02f00ae069414a801b0e7e25b420980431f9a407c74b93bf057e034c89b913d117a0a0ca9e805e80872014ae48f8b08ca0afc0a78fed1fe21904021402f80ae069414a804f00361cfc4b68413100a00bc7e693bf272e44dc82b8547277e44dc018873f109a4bbc16e8849227a20a425c8afb287100be00d8805020206944b695c908ca3fb40178165035e3e6409f8043036a2db2017cfe9005e17548618f9880af006c39f8293100a02047aa84651eea06ec7b984cf1ec600dc32084bf089e3de431a84bd05761a849fa805683773d5439f84651eea133c7b186411ef2015c4148be0835f2134a2792f72d0648bc9d1825706fa0f0a0d2c2411e01010eae480231fb6016446285b912621b241f184590c0e184c19e8fed1f6e09a475a402fa89e4e5c7f58fcd2d263fa200dc01b005e4efc02181a508c23f620d2c04303d643f2021c043272a00bc2f48043241e006c9df858f056e06bc10281bb046a4a7c01b84bf11ee113c20481a4837713e47dd83d31f9e3e1c3a081ba846b00bc0d793bf2cb1081611a81af005e006c9df81e0835f00bc2f48205253e00dc25f8409035e08e20d2c1a50f2108e6021920f005e0adc27c85e9003607ac05b823921f243cc87b85d30e72356a11cc461003508d60178037097e102494f85e92a3e011c024810701fe08e41398447255a20ec8f94205803607f604481d083c3116c0f041eb8112006a0f0cfcb08c63f820efc29d01a506ee27485d31ab506d69aa82b2808700bc00d93bf0a59006e017801b008643f49ca82b7033b443c907910910124064878819d209e150c19189770c1a432c8868ebb258106762f4920f02b2549c0c68e4f03c222140ce404380364e540214171889a54840dd4043803600bc021913f02e240e4907917b231a20844048153036a41b42a183030c0e184c30690ed2dc246220dad039241e45ec89f8159033b13e4afc4171a41e45ec8c6944f02c641b4410880902862f9c17c8307060a2e145d896cf16b1010e017801b241e0adc27c8043205e45dc89a829309d605c40ce83171d7623dc106951b19e5067690782ae82e344d48bb91750e76183464e85251ac1010e90782b709f217a40b8929f006e12fc2048043033a06be47b87912a3e069641d841f0d1222b20ceceef01f6483c27c81a5227644e4149819d29864c3c6668c9d1ac2183c15290d4834b125c0d280272c4220240d78543012e15b44ae804711aa4ce20d7c46520cd067614988091ace328417c8307060a335469c819d18a106962329032808700dc25f8409253e17a40ac95270aaa06344d3902d28a6061c0f08e4f00864ab44198885111238743df87950c921ad20b8c2b701f6483c27c85e9277e062c7778171034a44ec7e68e971d26415c8938293093a202402884b70a8610dca1c809d227a1a7c98682df0f2106962f4818b1dde))) (q (ReplayFast.packedGroup 6 0x231445e8915086a58c4b138ced082620a418486fd1a8d00ee00d875d277e01ec08383a1013603fc083803125de4efc3ae80f92b6a0b7408a803b0dbe2dbc5f991b702ea062471592b51c2900ee251820700761f1c77285c9092900ee35684a306f63c7401d968703922f1c288407ba77e006c02682710d22026c0f19409164d01be0c8802e80d300bc01892ef003604543b3876901be023c00885eb2b92006c64c93bf226e03d489340418022483ca5f40338686053c059402f8022483ca5f84610022483ca5f8033002200d4020920f1e7e00a4017801b0eba3dec7bc8f011b7a0a2c031803726b24b947b98f1703ea1724275834300d23c8c09d811080d300dc08a854f02b6061c034806d0d0e4584b359443075608a2036c04d2dbe043a034c4a3040e1b7c63e4063a41e517a017d20f1ef23cfc00d87210ed200bc7bb85eb06620acc275852b0a663c5c0808b12808300d40198011241e006c390849b004601043ae806901023edc7f9828d2cb200dc9ac92e51fd63e2c2e484eb1972231445e88c111fa264c4a788d505020bc41304041a41e006c39080691f8e02043508fb700325964275803725ca3e2a01ac011241e0502019c011241e52fc23080330c820044907819f0066190408440338022483c0568011241e0b6ca2f402f817a028c7bb401180824e5400d802f006600c4033801125de1d9cae6832a806701049ca804100c6006c0198ebb006a1d9a019c06f005e3f3c00d8c9900220514031803311ee1a1ca8f84bf00d900ce017806f1f663f3c031801b19321c847e9925500663e1a01ad33102c600d2031c01100c60692036c1691fa1018e020939500da0104031961b04d250ac963967126d9018e020801100361c8403782b708aa018a037c089002101b6008808903c1018e0608fe2808300bc02080110036045403180df011e1072031c02f05da0042027c45d1eb50106a5f802f88c2004601780110062006c08a8047020e03fca9580411d2e3c72020c02f213a00460179395005e006c008913500820adc80f84f901f644d489d82931012013c86a826900d9013e0a98809093a1c840128343009e0c34b5d8475227a15b43ab8961227e24c428e404f930a261c46a91e101720004a4f856f012e03bc89b85bd28a6415a020c01100361d9c89c9135227600bc39082b7203e00cc86a8035ae264be499882df00c500ce1498343049a183c05340118082013c008801b109a1da432082ae8023010400d804f109a1da4320802f1042201c03782690022032c27c8c5105f601b2008c01b022a482c0808163257e256c008803500661e147b6923b020613dc1c585ec80df013c4038413109a2084020802f056e032c27c8d3900de43a481a834306d633d2037c807003621343b4864100f657e493b806e80f7115c814404f809e010475d82af00823aecae38041005e09a414988092c36032c27c806da8565c4c152862718723282027c0410036013c3b4864119d9013e020802f00361c843ab82b70196028400d802f00820adc27c80cb022a013c01b88f7008e097c34380ff08a2113c3e6944308f212fc956877d0f16137c030801d04ea208c036880900f643a2036ccd505ea34e2027c01b005e010415b87570e4201b402795c7092e10d440480eb0bd2062cb2c963100a2150ca1c95fa81d759647198051045d02868bb91790662438a020c01b0ece00bc35980412e264104998840302c6018e0ac80630a21010600d87672c9600dc020407b814245fa031c7790f1218ac546404f85160a4c874402f803607ec017884d00be018c89a8f5500f64efcada9137203e013cad290d5051a0d62027c01b2b6a407c390913b052a013a03dc063297d013e07d804e80c7006c017884d00be07ec0318009277e56d403d8f171ee23dccad284f11e7d01ee9df811501be0abc14896931291018e00d802f109a017c03195a500f5018e0758f011ee2006c01781fb0e423cfc0aa85d509ce004c7bc82bb00523dc4209828b100e068c0e7806312c2257448a893112860c24a7b84408347004c7bc83cf1ee5055600d884d00be1da4320945e81d7006c017884d00be01ecad280eb005e07ec0408fb70baa139c146835700c65a4c7f5407b803600bc426805f0ed2190415c405f8eda004c3b5402f803600bc89f91351eaa017c3ae913b052a52fc9df807b226d017e0178f55226a44e402f81550432117c8934155a77e44dc86a828d00f70d64154405fa97e00be00d8115034600bc00480df0eba5302017c1a3005e3dec00d875d1eee1d5ca2f801b0e423dc42738f790d42006475d8f3e805f068c00d807b01d6006c0d1802f00be3c2475d815480bf006c0d1805f0eba338a02fc05f05b5068e0a08191a77e05be00480132c964e3ca7e803d13860b6487341418212067a09fc2931eed042604082d0816b02d4af3405f806e017a051c0bd051a43a203dc75d02dd017e78495c9017a092a017c75719c5006e02f802f0036001c25f82ef005e4e5400d802f000e4efca66846100be00bc00d807b002621347a380a3043a042475d90ca8213006c03d802f000e07ec88485d521e2139c8848f470282161403140a3805e006c003807b22120504878805f09ce175425f8191006e547c05192e509f1028e5dd8d5b044a075c3448b2280f700bc9ca801b00f600bc003858f011e) (q (ReplayFast.packedGroup 6 0x2dc78f405b91e603fc137815b00da016c753864509ad0506a128a5c827f004471d4131853213bc0a98056823b056c07495a682071184081411985d200440d3410382060436174810c820704c420e80c70072047409f81030926119c8a088092282436415b81f509f240942c884e9068604640ac8b8c827f52ac063413188b6119c896412784d20a9497c82df0429035e06b84610022049c0d481272b9a0742093c011034e00441589080821b0244008810c82230044118410d88ce4262084c03701f101ae07b806a81af118406b40d584b612fc01b840905d209fc06a91b7032e05c206ac4bf006e1024174827f2952078c2d9841b0a162c72022c47d22d20ba413f804501fe075c0ea81c9063e393c2d98dc901a903ae25f803708120ba413f811081af042411d80d681bf5b9c07540d78212043406f80d7007259dc0e080870491035e2e9849301ca0b9408a96eb2dd2035a072d67704de25842dc845b21a62d1c1ae913081bf0434b3b803901be3f3c04380e4822b13a4499410d8212037c0868115007204762338fd3010e426208cc15321b2416c01281178686150c04b8078822b0ba413f8115006e12fc204811122d213e41a585d308ce011c86c90250b220d0c2748b8d03ae33ba08ac45b041d0436316810905d209fc01c80df1d363f3c30e8087212a039401b9169021a04460808163295210f2086d0d7053240841a58343054231fa084c46101be00e409381091ebe116c2218f5282131124058cf5708ce3d6c137966d2cbe23cc79e8f132db603bc1ae8153068602c207cc0e925a5037e06f80f9021a0422087c2a502320f22086c10d001212942a49425240601840878037097e09e413e801d1b92330a087c1c10122021c4898fbc821b0434840808904423e82086c091010e08847dd410981be03e4084800904610426796810780ca024411e40f9a95603e2081c0371d764b4c2fe80e881f700e409340f98072037c230812681eb53547d940df8022037c01b91cb241e119c64540eb91e603a61319665053e59c478a40e58382037c230845b2251037e907845b08c23d4a03dc4e9068603dc03d40a7836e5ae40c680a7283a03942da40d18a9e5ae420c401b812e04ec00d80b2818b1cd4396908a81831adc6d09475063d02ee35094352ba1026e40b876101350296b5c80a50bce056ca2784a301d222d4103405d82ba50bc02e847d017502fe25884ad021502f625281672156506c2f38549098a4b0c18c8371094a0b5c35784c102ce506c2f390ab07ae0c6428381ca816f025c01283430276263447288d5017214cc05940b1a65e0002056c3431621029e0c695b081471f3410440538e421cf402940a1912e208204dc6ad2d2d01ee0a4820b06dd01be151820280d31c9c9b8406389f20574062405f80620db40c9804480af2024020c4970c2650c4020894708ea56f2020c497293a50c2017c291027d00560f78bab075e005419d844727f5006e29780b88023004402090f1005e006c08a811c805f01040179395299900be020801121e243e4249802f00ae190487d805f241e3aec15b90f32192405405b88090ba60d740a9826a80bf0104a664057808200440e890f080831184020802f272a00448878e7700360454098910b00ae1da42f4819d0202058c023810d03c9015e0088056809f04ec0bf80970f0623ac9f5404188c200440178f470936008c96080371d764b948659019052e13ac06988c5118223f446a82810abe0f5201ac14f234d00be008802f21e20044063402f88c21324008c041005e58fc01a80410022483c02f802f04323d4c0278f5480bf023c020802f2c7e00d402093bf226e3a5c0178219006207bc00e80bf05ba4bbcb0280110036045402f80490ece17ac12c8447054e2eac94d80151fce0a445f94041808200d601780350012569400880350012128c01780310036017c02485eb102e096410393cb01fe00c4b0281ef05ba1ab4153922b26bd00d623080348077151c0bf8116806b00bc01a8ebb007600449078156807700ec0178009277e56940b7405b806e547cb3584d922cd00ee047802f0022006c16d805b1d7600ea02dc08105b61904168403b83de045402f87670bd6128c35682a72442205c11593d90d1a0b9c31486211e2a0de41b2846f01a24eca017c011003604540178031277e4bbc16e803b1c7e4e3c06f84c305b2017c3b382c31db646dc2f588170a9a108c42588a9073e013201dc03b0022483c234846100c500ee047803b00d200bc16e803125de4efc008801b022a435474b805b271e037c26189c305b2017c89c82c3031e4a6c2f58817049a15349d092ad1096487c454901f00de0e7c1a18c2d18660ee4615405b807600bc01892ef227a4efc034801b224e01ec3ae80f9277e44dc00d875d227e20a4ada901f0972435400887210686053c11f85c90a0a415c25a854702ea167cb11896712d20ad445f899300b611b486f407b80762cac893406f86a6553c1a5838f0ef22f5201dc08f093600bc16e93bf0022006c08a803b1c7e4e3c06f84c313860b6402f948f1db605d42f58423243e0a442329652807700bc034806f00360a4408a80110eba39c49df8e3300624bbcafd80f9093600ec03d810701fe02c203dd3bf003656d414880111c66008c24d8721009a4d0412382710d0e582c04d848f00b2) (ReplayFast.packedGroup 6 0x1c8bc41cf800e463a0e6c0072215072e00390848393001c83341c1800e42e20ddc007215d06de0039056836b001c7cc41b1800e41a20d7c00720d506a60039048834f001c83141a5800e413a0d1c0072219067e003917c833b001c8594197800e46220c9c0071da90646003915a831f001c814418b800e43720c4c0071ec505fe003915282df001c7584169800e43520b3c00721c9059600390ca82af001c83c4155800e438a0a2c007202504fe0038f3e823f001c8754119800e3982086c0071b79042e0038f8a820f001c7f84103800e3e92080c0071fd903fe0038fb681f7001c7f440f9800e37aa07ac0071e0103b60038fee81cf001c7df40e5897e152413c40d7806e4b8a058c00701ae0ba405f80910162483c232909281af035c06fc007059644d206cc54f04aa081a06bc007018e483ca559084818f001c0d840bf800e42bc05dc2e9002102c6174920f1dcd024600380111e61023e0038f70811b001c89a4089800e44fa043c007224d020e00380112109006e7aa800788c2006c04680830072004400d8007011e02c2041c01b011a118404180071bc602ec7d0401b80364e540448091010e00e4008801b0d72337c03480bf010e00e422b8f44817f03b4044808700721592044c0870072004408f408788c20464003801b1f76505c77e408388c20434063846100720974003c0870106118400380bf006e006c90480891e5a3d0c97192d301d2001a062c761288d02fe003801b2412019c0e0811104c60ab4b2f93112789001e043800680df0b2403783fb0641001e0418006815707cc07d4017829e002a003c0ed0036001c00b80ab00263ce439a8f2b04de23dc0e040ab800e005c00d80ab282e031406f40ab8036004c79c872d1e6d024e9c682c90795005e230801680cb0764677401780360044a0b80131ebe1cb43988f5b1ec209bc15183b2800f03b400b80bf000e019c0324017817e001c00d941708c23cb2003c461000e006c00894171e7a035c3af88f3125a13e4b6d953501563c4a003c461000e006c35c8cdf0126004401b80a300b624b4a0b8f3d1eb203fc789400780360044a0b80130702118400d8011282e3d642518093006e026c7b0882900360044a0b84a301363d8400382a30d5a036408081652cbe45a418993b9002e4e7a06ccf5b1ec21f4479e801b0946004c789834301b21bbc40c9563249a0d4c68240d98036004c7799171276e210c68240bf817e0364072846101cd03b69ca801a81cf006c9ca8f2c81cb12fc01b844f0c8a102400d86b919be0044137875f09ae106c164832681b3118406c40df8036004c0ab40d981b2019c00d8f2d282e04fa06cc46101af006c0089417083902fe0e0809388c2004400d8093282e36d405dc01b00221d7c13786b919be099a057d21b07c9024e00d8011282e0842005c34300460004059843f00160fd200dc4610036024c7ae808f0036024c7ae808306c1024e00d953100360d84a96801b21f2024cb3b952e8127006c87c8c99012600dc057935705564b4c0ea92e6815f006c90791430126174c87c803722d245241b08c991d4a337c86d80bb229e130405f902709f210e41a580af02a60d0c3a18b8d19de45440ac81cd0bd241745fe817f228d02fe8b4920b0202058c95f847f0de207749dc825b01da4c12057d0db2286326405740bb8036436c04990f9006e45a48a4920f2286326439696e9015f409c27c8439069602ae1a18cf28127006c205912e8037118400d4053857a004200dc01b011e014a03ec175268e2972034c4c301cd006e029809300fa014c11b801b00fa3eec034803725c603e2034c07d08b601a2049c0390022036200dc053011a006a034c0931f95006e029807d06d2008413f80ab016202bc00880390c823f5c393826f2cbe3e1c6f1849303ea03d403482bf03be3f3c7ec88c10bd6016c3b188d51f2a006c67d40b1a10200e47d040af80fa004401c825c815701f40e080df002101f604180538206014c05882692856189c963933125224db2029c0ab002202ec0298091038257342308fa080a702fc05d80d70156014c085846101ca3eec87980af0d4201f41ec40e580220704ae68f9e817f02ec06b80ab0162040c072809101ae040c05880ab0176039408380bf028a572422a970f078905162528fbb2dc643ea05fc0b101560a6406b810b017e124c3508145086a572430995d1130222c448541459f765734901942521de4054add904a820f0da4ae48fb081cb004424981c10c8257347cf8fa11f3a3ea47d784350d42503c4c088b1028102ee08380ab02060514072864102aa021c00881570962014404484350022124c83990870c260a642a080ba82ab021c08180e50c8202ac008815502af02248474155816202ac0838145096201440088155011241ca0aac4350022124c30982990176151c0a04145810e019c008813f82324202083c0d70156021c033813e81cb07f4055c103015659dc01c96592cee037e01c82488157040c05880ab2cee037c26940ab81ae02c408184612cee02ac26996770926483c22d91290b8e039408a818305ca40742718eeb20a902aeb3b80aa81f7191416382448163118408180d71eb202c4796810701f602c60a2845b1ea619047af80b100210516008845b1ea659b479e801100723bf41378db31b6a597c789805b01ff)))) (q (q (ReplayFast.packedGroup 6 0x27206fc15301bd036625180d88213127408a40578532015a01dc4bb0075034620980d0818f174406340f383e64f1a06fc0270a45034e24e95f481a3054c12140c78e66578a05bc011057a59b4ad296a4816b17543e893428147028c00240abae3a0042053c0110212592a051c0112e3a098c074804c80e31a842738497086a12f40288543027a025c038892111b6256405a4093a49a210c3fb85828123088c9bf822680e3127410d4005800a08c4002809b01460672037c06f06f50196b3b82d080b7023422b817f2cee00be232821c800b001400bc011125a00d2002c02f002e055c25e81d9037613a412c8151093e008412e825b015605cc14b8343118a22f4460835911fa24c446488d504160a0402d83e5017203cc52e8095000a155409592cb074605d41f08c8500e2201c8de402f8022019405382e904fe02440ed802f012608da048c2e904fe01940538017012202dc274849f0156230446a805b01de23ca05bc017014e0194174827f0122002c04640918232024c1654065814e005c048813b03ba13a409f826f016e098415c84f906860a8c3af83b304da0ca4b5b8255171a175403240b783ba04c400d40a78022005c06382b1058e029c06f80b70546094c2748151093e02ac14b8343118a23041ac88fd126223540cf828107ca02e412381c9012a06342aa812d074603141f08807032d02de16a80df09d2054427c849f056202ac2b582970686231446088fd11aa0a04151867518f6553c64f40ab85720b3a053c2c7014e0b442328e2f2dba07ea053c229057a023202dc2b906a1005e02d80170462028e10184572cee085a00bc01100b624b400b405b856e005c01ad2e5006e592c107845f040900ce0a78343006614cc05c4017802e020c0088284802f00d42ad80b705d209fc00b81d903b6029c3af81fb08ae063c8e6805b0145029e11b802f857a07ea00bc02f05d209fc01a855b016e005c0538203001709bc02680ef0015029e3af826f0de659cc8e696df0146016c068400b829e126c65c93d10015028e15181fe802f00bc174827f006a156c05b80170472080c2758289234d005e053829704de01340778037014602ac26b841b059249ac9928cc705a6034c9e88016814f029c11f82bd010d029e137814f0686029c2f3804d03ea08941d08b8f0a0a115c10340a78686053c37981df02b6029c2a781870a2607d45c8851f171d077e137804d01de115c0db8209012e12840ef93d100650b4e64c82bf011100be0a280350ab602dc169855b016e007c174827f04de04640ab816909d6115c026818b01de016c0d4802f26b2059a169c1570597090415e816880670084019404f8942077a01ac111009e0b1c2ad80b7006a0adc2a7815b098e0a5c16982cb05ab11940fd42cb82b60a5c16540358ab602dc16b82d52132403c86284eb00690b56232909b05aa401216bc2d108ca07ec10482d5829e17fa169c2530597053c1a182a316bd038610381b7010e1414070404f858e156c05b804f056f067404dc4650405013e01082b70596013c59481c9040a094c65c84eb0686230446a83e4809f128c23281b703f60b4c04d93590112013c10342d388be021a165c2cb05a3081415e8244859711940fd85ff04110b1e86c846502d105f614e954a82c305840d982cb02fa051c1a18411058e2e2a0bec161059605f2119c0b1046604ea165c4a506a61edc3de95c2858f11acb544233a95608cc0429395030108cea559425046501ae0b2806b03ad08ce1608085240605940eb81a52b26486c11942c1810a08d215dc2c1094a47f40d98ee7094a47f415d42c1820211940fe42bb810a119411a40ad81ee02b214fcc01077e2fea0a0c6ad0586396c9cc413b816206cc09d8230818307bc14f95bf01820b2494c40c183de0a7c060413b818e006c22b9677031101ae3099593128e251447e88d7053201aa07ac9b317560eac00a40bf88ca321a058c0b1016e03d4b3b80bf045903d60bf8457011902de05880f504b204ec901810303b20aec75d820b02ae02dc0a042bb806e12fc94e8cc284d31ca4198413b842e115c10140f5a41e02c407a8269021a004449681dd0036115c0c48ebb00b604fc12b813b016e4d64108413b821a09a400884570312016c12b8ebb027e24b40ee84eb004e23cc07782612b26251446b94b8809f1724027402f812e04eca5c93cf1319001e003802e8197001c065420d800e083215cc0070b510ade003848e8563001c26a42af800e10ca154c00706b50a560038520851b001c7774289800e4ec2141c0072c9109f600394bc84eb001c3584273800e462a138c007230d09ae0038ed884d3001c6dd4267800e3de2130c0071eed097e00390b684bb001c720425b800e391212cc0071e61095e0038f2284ab001c7bd4253800e40ca126c0071d99092e0038e468493001c6f74245800e4612120c00721d108fe0039158847b001c8bf4239800e42d211bc007206908d600390f0845f001c888422d800e4422115c0071ced08a60039176843b001c8ba4219800e45ea108c0071ee5082e00390b08413001c89d4207800e44da102c0072271080e003909283fb001c7e641fb800e407a0f5c0071d2507a60038e9683cb001c81841e3800e40da0f0c007205d07760038f1683b7001c70a41d9800e40220ebc00720310756003913c83a3) (q (ReplayFast.packedGroup 6 0x1240e8845708ca0032024c02f00a20124002845708ca0644b3b82708093012422b8465047e59dc122404989ce175c22b846504760124141405180fe0014133802f009b01fc01fc45708ca06243208c86805f08d404682090bae00140338027005e0754103817b007e01740db8f4905ca2564150971b236a044a01fc5ef0bae07ec27c80f709d22c7c09c8c08805f175c00281d5169251dc10281690c5a183c14c82a1076217dc654402780fe006a00cc9350c82068a006c21d0c8205fa002c00d000a00fc033801900a202c200cc027272a009c026855b007e001400686f30396006415281d9047213a439484f904060f4464e8457005e1d9a00cc00d000a00fc02681cb03b208e40ab84e90d421ca400c820280a302040e5404d804e4e54006803f0496390c013806b000a12f4379805100ce08e4101843509ce09a40ab80d30a86150452e820b02ba01341c4406b801a00fc00281ca807f009c9ca8085007d018e9818c0f0191013604f906f05ce0ddc18a403f800a060401f8005009a018c232845700de068a031c00500d6013201fc027240600fc002814d045900fe0138079009a126435080050e9e12f4115822d0bae139c01f81a528aa15540d0819b00c6015c0b24063813e0574031923b04a256dc1bd8d3b03da0c3a03cc04d09321a84002800d097a019c901805d00f206fc11681a509ce00fa03cd203009a12643508005097a014421a81cd045a139ca0a406f9d7624d2026c0050581009e002800d00ce08c2002c02700fe0012021d6a5041100ee2328208805f3aec10b4005805e009c02a8067000a0034101819d08ae59b410b402f801a026a013c027047600ba013c02f0076009cb368188804f115c013403b817e009a017c02f004e003401d8043009a139c03784e7282e59dc0a6807900ae5a9203cc14d282e12f4028824103161a8404e8395035101be24b8157282e08e4350880900f1010e01d802f004e013402185d709ce505cb3b806f00925a92037c45703150136017802700ce08ccb3b845702fd00ee017802700ce001409d813f0bae139c01d804904c21d7c137810d05d209fc35682a301e6115c0c48037009a4a8407e806e809350c44a291e106dd00ee09f80670276139c2ad8005001a077427c80f7029205cc1a18b072a6a2e32017c027001a02fca0b803b240600bc024814d01aa01b6273805704ed0126232819c807702fc01d941708ca0282021d417001a07640ab8131047100ee0338233005d009e174827f004e00ec00d81e90556098caf780c0807f04dc0bb894b0951009e013803b001a12f4028801b0406505c2eb82090d4205340219677010e027401f4043a82e08240b482050c1e1c8c08d803f872a06da01dc03b0476006a01dc027001a006c0fd820302d2505c2eb807b0411009e033823301190036008800d0366019c021805501560012006c027001a00fc02181b300ce0154002806d24420ad45d583a305d209fc02a855b05720124aa3895908ca23248da939d042600ec0c980f50391012691082c905d209fc15681e9009101b691082c905d209fc156824d0093098c10a4043802200fc2ad800d004e06cc033804909ce505c0028211055a16fc13195a5018a0a5402185ed1aba02ac27c4049801a505c00d403f80da06cc03380b100aa00140068027016e004405582ad04c6031402180a3007e08745fa85ed0432032c27c9364807f00440d9806701620154002806d016e003401386bd094600449b982ad04c6031401f86f3099601241098e550aea099431486d308be09e40b7846e814706cc03380b100aa001403680b7004e11940cf406d814606cc03380b100aa001400680270de602340f580112e3a0ab413181fb018a022401f85c900da00dc96980e9002101b60f480670996038403680d88147009c10340718c5a156c038400d801a019c0d980a300aa02c4013801101ae4d5c1de96e7025e0aa4075823d036208dc2df819481d7125c25e80510d4220240e940d78022028c03381b300aa02c4006802700a21bcc06b8457047e504c99680372cee11e40ac816302e1035e24b84e7086a1a84404807902ce16fc5a740798c2650c414c95fe801b019c0d980a300aa02c401384bd0022081c10486a1093a00340b49357077a5b9c09781b703f6527c13e894a801b004403381b300aa02c4404849d0d42009c1038051001a5ba40fd400d8b7e15042748153004a0d0c5a7800d00f1028e05d80a324e210d40d98067000a009c02880d7042202c413085bf09ce1a844048b4e81af004405b82bd01ab119412240a3846a06cc03382090d42006c0138207000a0144051808d0b7e1504250829d037a0d644ac81fb2b0a035c04340a38366019c002801b004e081cb8e8209053a12840fd93c9057e06dc08e808880e320840384045893a5aec404907e804f019c0d980a3004e08ec0084027804e0112038d6671685009e03381b301460044b7484650366019c0518011282e015405880a12cee5bac14696a509ce015c0a281a9004e01c2050c25321b204c4122404580ce06cc0518055016212f40288011282e082435080452cee5bac04381b702860272022c1b300ce028c00880550162505c104880902d20a640f4920f0c5a0814307872308be021ca09932d054212fc01b80eb08fa056465b8cb3008a028406a409d893a) (ReplayFast.packedGroup 6 0x254c0d58c5d0ffe205c0638254808f09d49f640198116002a003c005008200e40088125000600140038031003a07cc0f7941105d651141bd801918ba3992022c011002d010e001800500620baca228185013e5044003854f26a2010cae481e927cd010e2a78c8f27ba07bc1a6400b8082001401c822b010608d403a95c90936002c0eb824f02ca010c45e91b5008e0734022803f0946012c4d8815f0031012e00280390106010403a800b03ae08d424d822b2b92093c0b28043117a46d402381cd008a253c46288fd052e09fc0d2854702f2012c08280fd1e3a12cc9c7893480970014018801d03ce00e40b2804100ea08d401180cd067a4bac1004045812a027c09981a48017000c0028039046a57240228003000a00e400480050072073411a95c90d5a128c02581a5005e130c005404b800a00e411a82e10105011e0018005007208d4ae4804583f20022020c00500824e54ae440418082001401c80110062080c0b48027240650940fd81b7012e0884103941f11ca235402380ef095d009e001802680830094af5803e806f022c0ec4027806e0012012d2f10009007e00f8164800b009c00882310006009c008800501f6010401281b5000603fc08180e72406042c07b8160804b000c00280fb2406000c01380110206010409a80ff021603dc0128343012e02cc46b89450006010407f810b272a03b4ac981fc8083000c00280fb2406000c013800501f601040878003008203c40fe40418006001407d802700220aec08140058006001407f80030ab6001c00980ed004e039c14780110082040a002c0030ab6001c359801301da009c00881030bae039c12480f9251a0e8c002873b024e0402002c293029a00144988fdf12c2261c29e404382960b3a013c003004e07f2020c04103f900d601a81d0807f000c003403b800600de01892ef000d00d601a805b045900d600182e90de60022019c6a90c024664b50804a805b00c4175801109460a4404582030416097c21a849b004612e402c88bd0b9e1a7c232819d005a10b415785f5038217244148ba9008e350c0618092805b092c10f875d0c3e0504015c4570986085a003c00703fa0024013c4652cb259dc08040098012001c07380fb020e07f427380110206175c9ca80ed06de4abcb5d40098222001e01c8011000e009c9ca80090119009e0dd822d0116023a003c011000d005e00b8202803f022c09f40178116006a005c4571269001e0138009046a009c00480070016175c104801f03f64abc084400b84be08e400b81d9130e13a40a991e1008a060c2a1820b28322972003c027001600ac2eb80070012075400482092e42007c14986a1130e0f648f0820705ca42940db4007829a098413380072d761a84394898707b23f7c8f08211000a0b941d1894d04ad00ae004820280532c1c2ab8ba4804f4e54005801b001658a200fc2092d76075200bc25f2d7608e2005c00b2b9a07c2005c00b001b022c101400b80aa115c0458e4300d2085a002c41110120f7a001c00500060034005801703c5002e0028003004e0034008941704ce02a40ea84eb003e156c0a884f90052047c2328011282e099c00582708053075400895a5055a098c138964b018a00dc0e780e3016a4b4a00fc003000a0754013800d0022505c133849b003e02a40e88029035e025c015811f19724f44019402b83aa56940534029804e00340528003000a009c2a7800d02b64eec0e781d5002200ac3af846504e1009e001800503aa009c008800c804f000c002827300520034b748029004e000c002823b03a2078c098811e804f009c014c003001a001413981d500a6099a001c013001a000c10480111dae09ac2328b450489000e00680bb001a000c008802d28ee5ba4008827f017a00d4b758029093a2024146803b007e07ec0db802509d2045a01fc0cb00ad00ee008827f02322d12014c08d03c208340aa81a7019600a40579592806b18b401d932d07620b3415081592b123f9c0d68721007e05a41028089036e00d42ea811a807f13e40658070807713e410e808d02aa00d406582a1007d00d6b33860f02d100b6001802d001a2d24008402d806a00b4001800d002208ec0068011000600ec404932d267e0b34150812f2b123f9c09185ed254a20840368cad053205a201dc003007611fc0068011043a0234306932d059a49bc15081630c5a055427c80cb007f0a6464d403b801a504c0084035800600340ac932d002100b60018027a41e0032001c00d0022009c00682e904fe000c01681e9059a00d4168826f0eb24c9481592be806b00340018657006900b615e846500ca010a001c00d00060b44320875900860af40fd947702d20a6c166926b264a02242078805009e053c0164003801a119401d81fb12da51dc0b4860f059a1acc14d83f5009e053c1a181e7118a0a1c47e89310746000c1f08247100a4c840444027807e006a006c005001a009c12f402f8a9e09e2013c00d040611940ce864106350036006802f009a505c0428026805f00bc026c013001b021400640498a9e027c9a88062808320240a684e70081006606794112add00360068019004f00141174019801a08d400c800d804e52ac0064027804e00be03f800504cd009e00694ab009a0034a558026801b0014006822f005e003400cc45708ca0062006c02f000a))) (q (ReplayFast.packedGroup 5 0x13d401882eb021a1aac1ba82110b9600542618279005e15dc2b88257175205e40398df5166d00560d9959d0005003e003800109ea13cc0d98003000a00c4175808b0011002e251803105d6130c71f951f01ca0bcc31f8e9480130014ae480390456119422b81a3126a130ca8f863f05e500060028039001a06cc000807503ae005c46b88c30332126c004400183ee001401c800f056607e40038d1d001a138c208800b028e0d0c07b800111b2234c46a8931236a23d41ed83a3011608442e5941f038e095c0ba854f138604a4ac081890afa0b12007c1f7000e34740028039001a00540a580210032003c0be88c111aa022c00bc00709c6001401c801703ad00660a581f71a3a07e404581d7039a0d0c2e58b5f0afa31f200bc0f707a9003e0d98237001e060200ac00d0366077403a800f868602b4208855718f1003614b828b00e9002e04581dc8007009401f800902d2000c00d82a50006567c00d40038006080c01c808b046900260018009007208d2004c00903f6005c00592030119002e2ad803b00050026101800709c603dc1a1814705161044001800111b2234c49891b507c6022c00d800910120234a1281b7283e08841034009a72a0822001c00303f9001e0028039000e004cae4823500820112003c003000a00e400480070082001401c8011001602a40b5854f001a006cae482c309865672006c0190082001401c8011000e002c054816b0a9e080cae4802b0585002e003812f0016010400280390022003c006801504b207640af8a5d000a00e401640158082002c045801b2c520012006c00500720044006400f801601040028039002207e4006d5c9002d001e00280390022010400682590016104400381dd028e006c07b84eb0051003600a81f700160a440068023000e001401c80110512126c02c88c112862354462893111fa57240078043006a00dc1a180d101be13bc98a80b9171a1854305809906aa553c5df8bbd10021f0445c8680806f002c00380050072004401b4043800a0034ae486ad002a002c1488023000e00e400882890936016445e91b5118a24c42518291000a00e400882890062022c0ec834300861ffc40b82af07c5010e62e858b005e01dc29f807c802b001400695c900160a44003803900220a240208031024a022c72181d902ae1ab40f78bab24420a9c00e840316ca005427780db28ca00d462e82c2801b001401c8011001a002a003c00b0082001401c8011002e000c002803900120014ae480430016010401c801103f2001c12c8a5d04ea00b2003c0052b9200e40088041001600c40218007012a07e4a22801904ce084412b804711d2) (q (ReplayFast.packedGroup 3 0x6cc00184f309ea00c400591b92c95003e00280390456003c1278005001e00c400381ef054e007426d8090801f00140d98008801b001401c801f000a06cc9ca8009ab92000a000c0270366001400380390002480ca129491094a15f42c0806100be08840fb80071a3a00140d9800905c607140e1800d001e0d0c58c952501ba4fba007c5cb03c9003617181b9038a0a7c6034009806205b4090827b0039000600280310072001c0d9800d000213d4279800305d6572425180090822003c08686ab06ea084400a812f04ea153c0c2802f1cce130ca0481890a0a012496d8c8c802b00140d980070006572401c84a309e6) (ReplayFast.packedGroup 2 0x1000a000c00382168007001c22b8002800b57340024007802200e40024001800206cc002802700120034af58005006206cc0038003001646e42518013000a00c4a1484c302e200f4019802e80170034045800e800f06cc0038003000a0bdc22b8015080a002a00ace3f02dd002e0028013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41180 : (runProg 6 (evenMask 217) (s41180,get4 s41180 0) p41180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h36 h44 h66 h68 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41180 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u30 Z3168 30),Z7182,(R u1 Z5 1)⟩,⟨Z904,Z4176,Z904,Z904⟩,⟨(R u91 Z1586 91),Z5247,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2525 121),Z6161,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u8 Z356 8),Z3292,(R Z7424 u98 98),(R u8 Z356 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4440,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z5440,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2675,Z6478,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z602 68),Z3508,Z7654,(R u68 Z602 68)⟩,⟨(R u8 Z1218 8),Z4728,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2170,Z5648,Z2170,Z2170⟩,⟨Z2829,(R Z6893 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z740,Z3810,(R Z7810 u104 104),Z740⟩,⟨(R u27 Z1397 27),Z5111,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,Z5850,Z2374,Z2374⟩,⟨(R u121 Z2935 121),Z7037,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3208 u94 94),(R Z7251 u98 98),(R u1 Z41 1)⟩,⟨(R Z930 u66 66),Z4240,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1649,Z5320,Z1649,Z1649⟩,⟨Z2574,Z6245,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z441 65),Z3309,(R Z7453 u104 104),(R u65 Z441 65)⟩,⟨(R u85 Z1124 85),Z4504,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1915 37),Z5479,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u37 Z2703 37),(R Z6556 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z656,Z3574,Z7682,Z656⟩,⟨Z1249,Z5023,Z1249,Z1249⟩,⟨(R u44 Z2229 44),Z5690,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2859,Z6923,Z2859,Z2859⟩⟩,⟨⟨Z766,Z3858,Z766,Z766⟩,⟨(R u91 Z1430 91),Z5135,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z6032,Z2404,Z2404⟩,⟨(R u57 Z2951 57),(R Z7072 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3257,Z7298,(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z4308,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1737,Z5360,Z1737,Z1737⟩,⟨Z2626,(R Z6317 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z497,Z3375,Z7481,Z497⟩,⟨(R Z1170 u21 21),Z4607,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1996 101),Z5505,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2766,Z6596,Z2766,Z2766⟩⟩,⟨⟨Z680,Z3632,(R Z7755 u98 98),Z680⟩,⟨(R u30 Z1319 30),Z5072,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u37 Z2278 37),Z5736,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2875,Z6956,Z2875,Z2875⟩⟩,⟨⟨(R u8 Z794 8),Z3888,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1508 30),Z5164,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2437,Z6080,Z2437,Z2437⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7112,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3274,Z7365,(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1026,Z4368,Z1026,Z1026⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5412,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2652,(R Z6372 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u91 Z548 91),Z3441,Z7537,(R u91 Z548 91)⟩,⟨(R u85 Z1190 85),Z4668,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2112,Z5591,Z2112,Z2112⟩,⟨Z2795,(R Z6625 u104 104),Z2795,Z2795⟩⟩,⟨⟨Z706,Z3747,Z7784,Z706⟩,⟨(R u91 Z1378 91),Z5090,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z5803,Z2342,Z2342⟩,⟨Z2900,(R Z7000 u98 98),Z2900,Z2900⟩⟩,⟨⟨(R Z827 u72 72),Z4108,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u30 Z1525 30),Z5184,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u44 Z2453 44),(R Z6130 u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3103 u108 108),Z7141,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u30 Z3178 30),(R Z7194 u104 104),(R u1 Z13 1)⟩,⟨Z908,Z4184,Z908,Z908⟩,⟨(R u91 Z1596 91),Z5278,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2548,Z6185,Z2548,Z2548⟩⟩,⟨⟨(R u8 Z363 8),Z3297,Z7429,(R u8 Z363 8)⟩,⟨Z1095,Z4456,Z1095,Z1095⟩,⟨(R u101 Z1899 101),Z5451,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2682,Z6486,Z2682,Z2682⟩⟩,⟨⟨(R Z614 u108 108),Z3515,(R Z7661 u104 104),(R Z614 u108 108)⟩,⟨Z1223,Z4917,Z1223,Z1223⟩,⟨Z2211,Z5659,Z2211,Z2211⟩,⟨Z2836,Z6898,Z2836,Z2836⟩⟩,⟨⟨Z752,Z3816,(R Z7814 u104 104),Z752⟩,⟨(R u27 Z1401 27),Z5115,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2379,Z5854,Z2379,Z2379⟩,⟨(R u121 Z2939 121),Z7044,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3219,(R Z7257 u104 104),(R u1 Z45 1)⟩,⟨(R Z935 u66 66),Z4256,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R Z1654 u94 94),Z5325,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2585,(R Z6262 u104 104),Z2585,Z2585⟩⟩,⟨⟨Z459,Z3313,Z7458,Z459⟩,⟨(R u85 Z1131 85),Z4524,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1958,Z5488,Z1958,Z1958⟩,⟨(R u101 Z2732 101),(R Z6562 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3591,(R Z7735 u98 98),(R Z668 u69 69)⟩,⟨(R Z1253 u72 72),Z5033,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2233 44),Z5695,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2863,Z6928,Z2863,Z2863⟩⟩,⟨⟨Z772,Z3862,Z772,Z772⟩,⟨(R Z1473 u21 21),Z5141,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2418,Z6042,Z2418,Z2418⟩,⟨(R u57 Z2956 57),Z7077,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),Z3262,(R Z7312 u104 104),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100)⟩,⟨Z990,Z4324,Z990,Z990⟩,⟨Z1791,Z5367,Z1791,Z1791⟩,⟨Z2636,Z6328,Z2636,Z2636⟩⟩,⟨⟨(R Z506 u66 66),Z3382,(R Z7502 u98 98),(R Z506 u66 66)⟩,⟨(R u85 Z1176 85),Z4620,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2000 101),Z5512,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2775,(R Z6609 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z684,Z3641,(R Z7763 u98 98),Z684⟩,⟨Z1353,Z5076,Z1353,Z1353⟩,⟨(R u101 Z2304 101),Z5747,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2879,Z6976,Z2879,Z2879⟩⟩,⟨⟨Z804,Z4056,Z804,Z804⟩,⟨(R u30 Z1512 30),Z5171,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u44 Z2441 44),Z6090,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7116,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3278,(R Z7374 u104 104),(R u8 Z305 8)⟩,⟨(R u68 Z1031 68),Z4388,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u36 (R Z1841 u4 4) 36),Z5420,(R u36 (R Z1841 u4 4) 36),(R u36 (R Z1841 u4 4) 36)⟩,⟨Z2656,(R Z6454 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z557 91),Z3447,(R Z7543 u104 104),(R u91 Z557 91)⟩,⟨Z1201,Z4684,Z1201,Z1201⟩,⟨(R u44 Z2130 44),Z5604,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2801,Z6662,Z2801,Z2801⟩⟩,⟨⟨Z715,Z3755,Z7789,Z715⟩,⟨(R u91 Z1382 91),Z5095,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2351,Z5814,Z2351,Z2351⟩,⟨(R Z2909 u104 104),Z7005,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u1 Z833 1),Z4124,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1558 27),Z5189,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,(R Z6137 u104 104),Z2471,Z2471⟩,⟨(R u57 Z3116 57),(R Z7146 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3192,(R Z7205 u98 98),(R u65 Z25 65)⟩,⟨Z913,Z4200,Z913,Z913⟩,⟨(R u30 Z1620 30),Z5297,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2557,(R Z6201 u104 104),Z2557,Z2557⟩⟩,⟨⟨(R u8 Z373 8),Z3301,(R Z7444 u98 98),(R u8 Z373 8)⟩,⟨(R u30 Z1109 30),Z4468,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1907 37),Z5460,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2691,(R (R Z6537 u98 98) u104 104),Z2691,Z2691⟩⟩,⟨⟨Z640,Z3545,(R Z7665 u104 104),Z640⟩,⟨Z1232,Z4953,Z1232,Z1232⟩,⟨(R Z2220 u108 108),Z5677,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2847,Z6905,Z2847,Z2847⟩⟩,⟨⟨Z757,Z3823,Z7836,Z757⟩,⟨(R u91 Z1422 91),Z5120,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2385,Z5863,Z2385,Z2385⟩,⟨(R u121 Z2943 121),Z7053,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3239,(R Z7267 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z954 27),Z4272,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1658 u94 94),Z5349,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2592 u98 98),Z6288,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z478,Z3317,(R Z7463 u104 104),Z478⟩,⟨Z1140,Z4540,Z1140,Z1140⟩,⟨(R u37 Z1962 37),Z5494,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2740 101),(R Z6572 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z672,Z3603,(R Z7739 u98 98),Z672⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5059,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5704,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2867,(R Z6938 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z776,Z3874,Z776,Z776⟩,⟨(R Z1496 u94 94),Z5146,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2429,Z6056,Z2429,Z2429⟩,⟨(R u121 Z2976 121),Z7083,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3266,Z7337,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1012 u4 4),Z4344,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R Z1815 u100 100),Z5388,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2644,Z6340,Z2644,Z2644⟩⟩,⟨⟨(R Z511 u66 66),Z3395,Z7510,(R Z511 u66 66)⟩,⟨Z1181,Z4636,Z1181,Z1181⟩,⟨(R u8 Z2027 8),Z5540,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2779,(R Z6614 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z689,Z3663,(R Z7767 u98 98),Z689⟩,⟨Z1357,Z5082,Z1357,Z1357⟩,⟨(R u101 Z2313 101),Z5751,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2886,Z6980,Z2886,Z2886⟩⟩,⟨⟨Z810,Z4072,Z810,Z810⟩,⟨(R u30 Z1516 30),Z5176,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2445,Z6096,Z2445,Z2445⟩,⟨(R u44 Z3069 44),(R Z7132 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨Z326,Z3282,Z7384,Z326⟩,⟨(R u68 Z1035 68),Z4404,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1880 37),Z5428,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2660,Z6460,Z2660,Z2660⟩⟩,⟨⟨Z566,Z3469,(R (R Z7644 u98 98) u104 104),Z566⟩,⟨(R u8 Z1207 8),Z4700,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2137,Z5619,Z2137,Z2137⟩,⟨Z2805,Z6693,Z2805,Z2805⟩⟩,⟨⟨(R Z722 u94 94),Z3776,Z7795,(R Z722 u94 94)⟩,⟨(R u91 Z1387 91),Z5100,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z5821,Z2356,Z2356⟩,⟨(R u57 Z2916 57),(R Z7010 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4140,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5206,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2484 u108 108),Z6146,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u121 Z3137 121),(R Z7150 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3201,(R Z7230 u104 104),(R u65 Z32 65)⟩,⟨Z920,Z4224,Z920,Z920⟩,⟨Z1631,Z5310,Z1631,Z1631⟩,⟨Z2564,Z6222,Z2564,Z2564⟩⟩,⟨⟨(R u1 Z415 1),Z3305,(R Z7449 u98 98),(R u1 Z415 1)⟩,⟨(R u30 Z1113 30),Z4488,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u37 Z1911 37),Z5474,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2697 u100 100),(R Z6546 u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z645,Z3566,Z7675,Z645⟩,⟨Z1240,Z4980,Z1240,Z1240⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5684,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2855,Z6911,Z2855,Z2855⟩⟩,⟨⟨Z761,Z3830,Z761,Z761⟩,⟨(R u91 Z1426 91),Z5129,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2390,Z5872,Z2390,Z2390⟩,⟨(R u57 Z2947 57),(R Z7060 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3246,(R Z7271 u104 104),(R u65 Z125 65)⟩,⟨(R u91 Z971 91),Z4292,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5356,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,(R Z6310 u98 98),Z2616,Z2616⟩⟩,⟨⟨Z484,Z3341,(R Z7467 u104 104),Z484⟩,⟨Z1157,Z4592,Z1157,Z1157⟩,⟨(R u37 Z1972 37),Z5499,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,Z6590,Z2753,Z2753⟩⟩,⟨⟨Z676,Z3615,(R (R Z7744 u98 98) u104 104),Z676⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5067,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5723,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z2871,Z6944,Z2871,Z2871⟩⟩,⟨⟨(R u8 Z786 8),Z3882,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1504 30),Z5159,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2433,Z6068,Z2433,Z2433⟩,⟨(R u121 Z2980 121),Z7090,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨Z272,Z3270,(R Z7356 u98 98),Z272⟩,⟨(R u68 Z1018 68),Z4356,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u36 Z1821 36),Z5405,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2648,(R Z6362 u98 98),Z2648,Z2648⟩⟩,⟨⟨(R u27 Z531 27),Z3418,(R Z7527 u98 98),(R u27 Z531 27)⟩,⟨(R u85 Z1186 85),Z4652,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2093 121),Z5582,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2791,(R Z6620 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z699,Z3742,(R Z7773 u104 104),Z699⟩,⟨(R u27 Z1368 27),Z5086,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2322 101),Z5793,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2892,(R Z6996 u98 98),Z2892,Z2892⟩⟩,⟨⟨Z819,Z4092,Z819,Z819⟩,⟨(R u30 Z1520 30),Z5180,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2449,Z6114,Z2449,Z2449⟩,⟨(R Z3099 u108 108),(R Z7136 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3288,(R Z7403 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1072 85),Z4420,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1889 101),Z5432,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u36 Z2664 36),Z6469,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z586 u4 4),Z3491,(R Z7649 u98 98),(R Z586 u4 4)⟩,⟨(R u8 Z1211 8),Z4716,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5625,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2813,Z6886,Z2813,Z2813⟩⟩,⟨⟨Z728,Z3784,(R Z7806 u104 104),Z728⟩,⟨(R u91 Z1391 91),Z5107,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,Z5845,Z2365,Z2365⟩,⟨(R u121 Z2931 121),(R Z7014 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z894,Z4160,Z894,Z894⟩,⟨(R u27 Z1572 27),Z5233,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2490 57),Z6154,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3144 121),Z7170,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3172,Z7190,(R u1 Z6 1)⟩,⟨Z905,Z4180,Z905,Z905⟩,⟨(R u91 Z1590 91),Z5249,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2529 121),Z6162,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 Z357 8),Z3293,Z7425,(R u8 Z357 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4444,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z5441,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2677,Z6480,Z2677,Z2677⟩⟩,⟨⟨Z603,Z3510,Z7655,Z603⟩,⟨Z1219,Z4732,Z1219,Z1219⟩,⟨(R u44 Z2171 44),Z5649,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2830,Z6895,Z2830,Z2830⟩⟩,⟨⟨Z747,Z3811,(R Z7811 u104 104),Z747⟩,⟨(R u27 Z1398 27),Z5112,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2376,Z5851,Z2376,Z2376⟩,⟨(R u121 Z2936 121),Z7038,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3209 u94 94),(R Z7252 u98 98),(R u1 Z42 1)⟩,⟨(R Z932 u66 66),Z4244,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1651,Z5321,Z1651,Z1651⟩,⟨Z2578,Z6246,Z2578,Z2578⟩⟩,⟨⟨(R u65 Z443 65),Z3310,Z7455,(R u65 Z443 65)⟩,⟨(R u85 Z1125 85),Z4508,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1939 101),Z5481,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2712 37),(R Z6558 u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z660,Z3575,Z7683,Z660⟩,⟨(R Z1250 u72 72),Z5025,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2230 44),Z5691,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2860,(R Z6924 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z768,Z3859,Z768,Z768⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨Z2406,Z6034,Z2406,Z2406⟩,⟨(R u57 Z2952 57),Z7073,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3258,(R Z7299 u104 104),(R u68 Z175 68)⟩,⟨(R u91 Z982 91),Z4312,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z5361,Z1765,Z1765⟩,⟨Z2627,(R Z6318 u104 104),Z2627,Z2627⟩⟩,⟨⟨Z498,Z3376,Z7482,Z498⟩,⟨Z1173,Z4608,Z1173,Z1173⟩,⟨(R u101 Z1997 101),Z5506,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2768,(R Z6605 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u30 Z681 30),Z3635,(R Z7756 u98 98),(R u30 Z681 30)⟩,⟨(R u30 Z1324 30),Z5073,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u37 Z2285 37),Z5737,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2876,(R Z6972 u98 98),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z795 8),Z3891,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1509 30),Z5165,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2438,Z6082,Z2438,Z2438⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7113,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3275,(R Z7371 u104 104),(R (R Z297 u69 69) u72 72)⟩,⟨(R u68 Z1027 68),Z4372,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u36 Z1830 36),Z5414,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2653 36),Z6378,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u91 Z550 91),Z3443,(R Z7540 u104 104),(R u91 Z550 91)⟩,⟨Z1193,Z4672,Z1193,Z1193⟩,⟨Z2117,Z5596,Z2117,Z2117⟩,⟨Z2796,(R Z6626 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z708,Z3749,Z7785,Z708⟩,⟨(R u91 Z1379 91),Z5091,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z5805,Z2345,Z2345⟩,⟨Z2903,(R Z7001 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R Z828 u72 72),Z4112,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u30 Z1526 30),Z5185,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2455,(R Z6132 u98 98),Z2455,Z2455⟩,⟨Z3105,Z7142,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3179,Z7196,(R u1 Z15 1)⟩,⟨Z909,Z4188,Z909,Z909⟩,⟨(R u91 Z1597 91),Z5283,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2551,Z6186,Z2551,Z2551⟩⟩,⟨⟨(R u8 Z367 8),Z3298,Z7430,(R u8 Z367 8)⟩,⟨(R u30 Z1106 30),Z4460,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1901 101),Z5452,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2684,Z6488,Z2684,Z2684⟩⟩,⟨⟨Z618,Z3539,(R Z7662 u104 104),Z618⟩,⟨Z1228,Z4923,Z1228,Z1228⟩,⟨Z2214,Z5661,Z2214,Z2214⟩,⟨Z2837,Z6899,Z2837,Z2837⟩⟩,⟨⟨Z753,Z3817,(R Z7815 u104 104),Z753⟩,⟨(R u27 Z1403 27),Z5116,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2380,Z5857,Z2380,Z2380⟩,⟨(R u121 Z2940 121),(R Z7045 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨Z88,Z3233,Z7260,Z88⟩,⟨Z936,Z4260,Z936,Z936⟩,⟨(R Z1655 u94 94),Z5340,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2588 u98 98),(R Z6264 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z471,Z3314,Z7459,Z471⟩,⟨Z1133,Z4528,Z1133,Z1133⟩,⟨(R u37 Z1959 37),Z5490,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2734 101),(R Z6564 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3593,(R Z7736 u98 98),(R Z669 u69 69)⟩,⟨Z1254,Z5039,Z1254,Z1254⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5698,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2864,Z6934,Z2864,Z2864⟩⟩,⟨⟨Z773,Z3864,Z773,Z773⟩,⟨(R u85 Z1487 85),Z5143,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2420,Z6044,Z2420,Z2420⟩,⟨(R u121 Z2973 121),Z7078,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z3263,(R Z7333 u98 98),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨Z1000,Z4328,Z1000,Z1000⟩,⟨Z1811,Z5368,Z1811,Z1811⟩,⟨Z2639,Z6332,Z2639,Z2639⟩⟩,⟨⟨(R Z507 u66 66),Z3384,(R Z7504 u104 104),(R Z507 u66 66)⟩,⟨(R u85 Z1177 85),Z4624,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2009 u104 104),Z5525,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2776,(R Z6610 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u30 Z685 30),Z3642,(R Z7764 u98 98),(R u30 Z685 30)⟩,⟨(R Z1354 u94 94),Z5077,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2307 101),Z5748,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2881,Z6977,Z2881,Z2881⟩⟩,⟨⟨Z806,Z4060,Z806,Z806⟩,⟨(R u30 Z1513 30),Z5172,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u44 Z2442 44),Z6092,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7128 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3279,(R Z7375 u104 104),(R u8 Z308 8)⟩,⟨(R u68 Z1032 68),Z4392,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1873 37),Z5422,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u36 Z2657 36),(R Z6456 u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u91 Z558 91),Z3449,(R Z7544 u104 104),(R u91 Z558 91)⟩,⟨Z1202,Z4688,Z1202,Z1202⟩,⟨(R u44 Z2132 44),Z5606,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2802,Z6665,Z2802,Z2802⟩⟩,⟨⟨(R Z718 u94 94),Z3756,Z7791,(R Z718 u94 94)⟩,⟨(R u91 Z1383 91),Z5096,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2353,Z5816,Z2353,Z2353⟩,⟨(R Z2910 u104 104),Z7006,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u1 Z840 1),Z4128,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1559 27),Z5190,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2477,(R Z6138 u104 104),Z2477,Z2477⟩,⟨(R u57 Z3118 57),(R Z7147 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3195,(R Z7207 u104 104),(R u65 Z26 65)⟩,⟨Z914,Z4204,Z914,Z914⟩,⟨(R u30 Z1621 30),Z5303,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2560,(R Z6202 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3302,(R (R Z7445 u98 98) u104 104),(R u8 (R Z379 u4 4) 8)⟩,⟨(R u30 Z1110 30),Z4472,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1908 37),Z5461,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2694 u100 100),(R (R Z6538 u98 98) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z642,Z3546,(R Z7666 u104 104),Z642⟩,⟨Z1234,Z4959,Z1234,Z1234⟩,⟨(R Z2221 u108 108),Z5678,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2850,(R Z6907 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z758,Z3824,Z7849,Z758⟩,⟨(R u91 Z1423 91),Z5125,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2386,Z5869,Z2386,Z2386⟩,⟨(R u121 Z2944 121),Z7056,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3240,(R Z7268 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z964 91),Z4280,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1659,Z5350,Z1659,Z1659⟩,⟨(R Z2593 u98 98),Z6301,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z480,Z3323,(R Z7464 u104 104),Z480⟩,⟨(R Z1147 u94 94),Z4544,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z1969 37),Z5495,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6578,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z673,Z3604,(R Z7740 u98 98),Z673⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5064,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5705,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2868,Z6940,Z2868,Z2868⟩⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,⟨(R u30 Z1501 30),Z5147,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2430,(R Z6062 u98 98),Z2430,Z2430⟩,⟨(R u121 Z2977 121),(R Z7085 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3267,Z7338,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1013 u4 4),Z4348,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1817,Z5401,Z1817,Z1817⟩,⟨Z2645,Z6341,Z2645,Z2645⟩⟩,⟨⟨Z512,Z3412,(R Z7522 u98 98),Z512⟩,⟨Z1182,Z4640,Z1182,Z1182⟩,⟨(R u36 (R u8 Z2029 8) 36),Z5553,(R u36 (R u8 Z2029 8) 36),(R u36 (R u8 Z2029 8) 36)⟩,⟨Z2780,(R Z6615 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u30 Z690 30),Z3666,(R Z7770 u104 104),(R u30 Z690 30)⟩,⟨(R Z1358 u94 94),Z5083,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2316 101),Z5752,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2887,(R Z6992 u98 98),Z2887,Z2887⟩⟩,⟨⟨Z813,Z4076,Z813,Z813⟩,⟨(R u30 Z1517 30),Z5177,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u44 Z2446 44),Z6102,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3074,(R Z7133 u98 98),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z343,Z3283,Z7399,Z343⟩,⟨Z1037,Z4408,Z1037,Z1037⟩,⟨(R u37 Z1881 37),Z5429,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u36 Z2661 36),(R Z6461 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u44 Z569 44),Z3470,(R Z7646 u98 98),(R u44 Z569 44)⟩,⟨Z1208,Z4704,Z1208,Z1208⟩,⟨Z2150,Z5621,Z2150,Z2150⟩,⟨Z2806,Z6701,Z2806,Z2806⟩⟩,⟨⟨(R Z723 u94 94),Z3778,(R Z7803 u104 104),(R Z723 u94 94)⟩,⟨(R u91 Z1388 91),Z5101,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2359,Z5834,Z2359,Z2359⟩,⟨(R u57 Z2923 57),(R Z7011 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4144,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1566 27),Z5214,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u104 104),Z6148,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u121 Z3138 121),(R Z7151 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3205,Z7232,(R u65 Z33 65)⟩,⟨Z922,Z4228,Z922,Z922⟩,⟨Z1640,Z5314,Z1640,Z1640⟩,⟨Z2565,Z6224,Z2565,Z2565⟩⟩,⟨⟨(R u1 Z417 1),Z3306,(R Z7450 u98 98),(R u1 Z417 1)⟩,⟨Z1114,Z4492,Z1114,Z1114⟩,⟨(R u37 Z1912 37),Z5475,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2698 u100 100),(R Z6548 u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z647,Z3568,Z7676,Z647⟩,⟨Z1242,Z4988,Z1242,Z1242⟩,⟨(R u44 Z2226 44),Z5687,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2856,Z6912,Z2856,Z2856⟩⟩,⟨⟨Z763,Z3833,Z763,Z763⟩,⟨(R u91 Z1427 91),Z5131,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z5882,Z2392,Z2392⟩,⟨(R u57 Z2948 57),Z7062,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3247,Z7280,(R u65 Z126 65)⟩,⟨(R u91 Z973 91),Z4296,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5357,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2618,(R Z6312 u98 98),Z2618,Z2618⟩⟩,⟨⟨Z485,Z3347,Z7474,Z485⟩,⟨Z1158,Z4596,Z1158,Z1158⟩,⟨(R u37 Z1973 37),Z5500,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2754,Z6592,Z2754,Z2754⟩⟩,⟨⟨(R u30 Z677 30),Z3616,(R (R Z7745 u98 98) u104 104),(R u30 Z677 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5069,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2242 44),Z5730,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2872,Z6947,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z788 8),Z3883,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1505 30),Z5161,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2434,(R Z6070 u104 104),Z2434,Z2434⟩,⟨(R u121 Z2981 121),(R Z7108 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨Z293,Z3271,(R Z7358 u98 98),Z293⟩,⟨(R u68 Z1021 68),Z4360,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5408,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2649,(R Z6364 u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z541 91),Z3420,(R Z7528 u98 98),(R u91 Z541 91)⟩,⟨(R u85 Z1187 85),Z4656,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2100 121),Z5583,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2792,(R Z6621 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z701,Z3743,(R Z7774 u104 104),Z701⟩,⟨(R u27 Z1369 27),Z5087,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2329,Z5798,Z2329,Z2329⟩,⟨Z2894,(R Z6997 u98 98),Z2894,Z2894⟩⟩,⟨⟨Z822,Z4096,Z822,Z822⟩,⟨(R u30 Z1521 30),Z5181,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2450,Z6121,Z2450,Z2450⟩,⟨Z3100,(R Z7137 u104 104),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3289,Z7406,(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1073 85),Z4424,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1890 101),Z5434,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2665,Z6470,Z2665,Z2665⟩⟩,⟨⟨Z592,Z3493,(R Z7650 u98 98),Z592⟩,⟨(R u8 Z1213 8),Z4719,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5634,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2815,Z6889,Z2815,Z2815⟩⟩,⟨⟨Z733,Z3787,(R Z7807 u104 104),Z733⟩,⟨(R u91 Z1393 91),Z5108,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,Z5847,Z2367,Z2367⟩,⟨(R u121 Z2932 121),(R Z7015 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z896,Z4164,Z896,Z896⟩,⟨(R u91 Z1580 91),Z5236,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z6156,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3150 121),Z7176,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u30 Z3173 30),(R Z7192 u98 98),(R u1 Z9 1)⟩,⟨Z906,Z4181,Z906,Z906⟩,⟨(R u91 Z1591 91),Z5251,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2537,Z6166,Z2537,Z2537⟩⟩,⟨⟨(R u8 Z361 8),Z3294,(R Z7426 u104 104),(R u8 Z361 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4448,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z5443,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2678,Z6482,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z605 68),Z3512,Z7656,(R u68 Z605 68)⟩,⟨(R u8 Z1220 8),Z4908,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2175 44),Z5651,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2831,Z6896,Z2831,Z2831⟩⟩,⟨⟨Z749,Z3813,(R Z7812 u104 104),Z749⟩,⟨(R u27 Z1399 27),Z5113,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2377,Z5852,Z2377,Z2377⟩,⟨(R u121 Z2937 121),Z7041,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3210 u94 94),(R Z7253 u98 98),(R u1 Z43 1)⟩,⟨(R Z933 u66 66),Z4248,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1652,Z5322,Z1652,Z1652⟩,⟨Z2580,(R Z6256 u98 98),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z450 65),Z3311,Z7456,(R u65 Z450 65)⟩,⟨(R u85 Z1127 85),Z4512,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1940 101),Z5484,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2714 37),(R Z6560 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z665 u69 69),Z3577,Z7685,(R Z665 u69 69)⟩,⟨(R Z1251 u72 72),Z5026,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5692,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2861,Z6926,Z2861,Z2861⟩⟩,⟨⟨Z770,Z3860,Z770,Z770⟩,⟨(R u30 Z1450 30),Z5139,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2414,Z6038,Z2414,Z2414⟩,⟨(R u57 Z2954 57),(R Z7074 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3259,Z7301,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z985,Z4316,Z985,Z985⟩,⟨(R u36 Z1773 36),Z5364,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2630,(R Z6319 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z501,Z3378,Z7483,Z501⟩,⟨(R Z1174 u21 21),Z4612,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1998 101),Z5507,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2771,(R Z6606 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z682,Z3637,(R Z7758 u98 98),Z682⟩,⟨Z1331,Z5074,Z1331,Z1331⟩,⟨(R u37 Z2290 37),Z5745,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2877,Z6973,Z2877,Z2877⟩⟩,⟨⟨(R u8 Z797 8),Z3922,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1510 30),Z5168,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2439,Z6084,Z2439,Z2439⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7114,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3276,(R Z7372 u104 104),(R (R Z298 u66 66) u69 69)⟩,⟨Z1028,Z4376,Z1028,Z1028⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5415,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2654,Z6390,Z2654,Z2654⟩⟩,⟨⟨(R u91 Z554 91),Z3445,(R Z7541 u104 104),(R u91 Z554 91)⟩,⟨Z1194,Z4676,Z1194,Z1194⟩,⟨Z2126,Z5599,Z2126,Z2126⟩,⟨Z2797,(R Z6628 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z710,Z3750,Z7786,Z710⟩,⟨(R u91 Z1380 91),Z5093,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z5811,Z2348,Z2348⟩,⟨(R Z2906 u104 104),Z7003,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z829 u72 72),Z4116,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1553,Z5187,Z1553,Z1553⟩,⟨Z2464,Z6134,Z2464,Z2464⟩,⟨(R u57 Z3106 57),Z7143,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3186,Z7197,(R u1 Z16 1)⟩,⟨Z910,Z4192,Z910,Z910⟩,⟨(R u91 Z1598 91),Z5294,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2553,(R Z6194 u98 98),Z2553,Z2553⟩⟩,⟨⟨(R u8 Z368 8),Z3299,Z7431,(R u8 Z368 8)⟩,⟨Z1107,Z4463,Z1107,Z1107⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5456,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2686,(R Z6534 u98 98),Z2686,Z2686⟩⟩,⟨⟨Z621,Z3540,(R Z7663 u104 104),Z621⟩,⟨Z1229,Z4939,Z1229,Z1229⟩,⟨(R Z2217 u108 108),Z5673,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2839,Z6901,Z2839,Z2839⟩⟩,⟨⟨Z754,Z3818,(R Z7816 u104 104),Z754⟩,⟨(R u27 Z1404 27),Z5118,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2381,Z5858,Z2381,Z2381⟩,⟨(R u121 Z2941 121),Z7047,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3234,Z7263,(R u1 Z101 1)⟩,⟨(R u27 Z941 27),Z4264,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1656 u94 94),Z5341,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2590 u98 98),Z6280,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z472,Z3315,Z7460,Z472⟩,⟨Z1134,Z4532,Z1134,Z1134⟩,⟨(R u37 Z1960 37),Z5492,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6569 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3598,(R Z7737 u98 98),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5053,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2235 44),Z5700,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2865,(R Z6936 u98 98),Z2865,Z2865⟩⟩,⟨⟨Z774,Z3866,Z774,Z774⟩,⟨(R u85 Z1488 85),Z5144,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2421,Z6046,Z2421,Z2421⟩,⟨(R u121 Z2974 121),Z7079,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),Z3264,Z7334,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100)⟩,⟨Z1002,Z4336,Z1002,Z1002⟩,⟨(R Z1813 u100 100),Z5370,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2641,Z6333,Z2641,Z2641⟩⟩,⟨⟨(R Z509 u66 66),Z3386,Z7507,(R Z509 u66 66)⟩,⟨(R u85 Z1178 85),Z4628,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u8 Z2020 8),Z5529,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2777,(R Z6612 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u30 Z687 30),Z3653,(R Z7765 u98 98),(R u30 Z687 30)⟩,⟨(R Z1355 u94 94),Z5079,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2310 101),Z5749,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2884,Z6978,Z2884,Z2884⟩⟩,⟨⟨Z807,Z4064,Z807,Z807⟩,⟨(R u30 Z1514 30),Z5174,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2443,Z6093,Z2443,Z2443⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7129 u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3280,(R Z7376 u104 104),(R u8 Z309 8)⟩,⟨Z1033,Z4396,Z1033,Z1033⟩,⟨(R u37 Z1876 37),Z5425,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2658,Z6457,Z2658,Z2658⟩⟩,⟨⟨Z560,Z3463,(R Z7545 u104 104),Z560⟩,⟨(R u8 Z1204 8),Z4692,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2133 44),Z5607,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2803,Z6668,Z2803,Z2803⟩⟩,⟨⟨(R Z720 u94 94),Z3757,Z7792,(R Z720 u94 94)⟩,⟨(R u91 Z1384 91),Z5098,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2354,Z5819,Z2354,Z2354⟩,⟨(R Z2911 u104 104),Z7007,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u65 Z859 65),Z4132,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),Z5191,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6139 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u121 Z3132 121),(R Z7148 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3196,(R Z7228 u98 98),(R u65 Z27 65)⟩,⟨Z916,Z4212,Z916,Z916⟩,⟨(R u30 Z1622 30),Z5308,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2561,(R Z6204 u104 104),Z2561,Z2561⟩⟩,⟨⟨Z406,Z3303,(R Z7447 u98 98),Z406⟩,⟨Z1111,Z4480,Z1111,Z1111⟩,⟨(R u37 Z1909 37),Z5462,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2695,(R (R Z6539 u98 98) u104 104),Z2695,Z2695⟩⟩,⟨⟨Z643,Z3550,Z7673,Z643⟩,⟨Z1236,Z4960,Z1236,Z1236⟩,⟨Z2222,Z5679,Z2222,Z2222⟩,⟨Z2853,Z6908,Z2853,Z2853⟩⟩,⟨⟨Z759,Z3828,Z759,Z759⟩,⟨(R u91 Z1424 91),Z5126,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z5870,Z2388,Z2388⟩,⟨(R u121 Z2945 121),(R Z7058 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3241,(R Z7269 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z967 91),Z4284,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5352,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,Z6302,Z2594,Z2594⟩⟩,⟨⟨Z481,Z3337,(R Z7465 u104 104),Z481⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z5496,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6580,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u30 Z674 30),Z3613,(R (R Z7742 u98 98) u104 104),(R u30 Z674 30)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5065,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2239 44),Z5718,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2869,Z6941,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z779 8),Z3880,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1502 30),Z5157,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2431,(R Z6064 u98 98),Z2431,Z2431⟩,⟨(R u121 Z2978 121),Z7086,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z247,Z3268,(R Z7353 u98 98),Z247⟩,⟨(R Z1014 u4 4),Z4352,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u36 Z1819 36),Z5403,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2646,Z6353,Z2646,Z2646⟩⟩,⟨⟨(R u27 Z518 27),Z3415,(R (R Z7523 u98 98) u104 104),(R u27 Z518 27)⟩,⟨Z1183,Z4644,Z1183,Z1183⟩,⟨(R u36 (R u8 Z2030 8) 36),Z5557,(R u36 (R u8 Z2030 8) 36),(R u36 (R u8 Z2030 8) 36)⟩,⟨Z2781,(R Z6616 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u30 Z691 30),Z3668,(R Z7771 u104 104),(R u30 Z691 30)⟩,⟨(R u27 Z1362 27),Z5084,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2317 101),Z5789,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2889,(R (R Z6993 u98 98) u104 104),Z2889,Z2889⟩⟩,⟨⟨Z815,Z4080,Z815,Z815⟩,⟨(R u30 Z1518 30),Z5178,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u44 Z2447 44),Z6109,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3089,(R Z7134 u98 98),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3284,(R Z7401 u98 98),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z4412,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1885 37),Z5430,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2662,(R Z6462 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z577,Z3471,(R Z7647 u98 98),Z577⟩,⟨(R u8 Z1209 8),Z4708,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2162,Z5623,Z2162,Z2162⟩,⟨Z2808,Z6706,Z2808,Z2808⟩⟩,⟨⟨Z724,Z3780,(R Z7804 u104 104),Z724⟩,⟨(R u91 Z1389 91),Z5103,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z5841,Z2361,Z2361⟩,⟨(R u57 Z2929 57),(R Z7012 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4148,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1570 27),Z5215,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6152,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u121 Z3142 121),Z7160,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z3206 u94 94),(R Z7248 u98 98),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z924,Z4232,Z924,Z924⟩,⟨Z1641,Z5315,Z1641,Z1641⟩,⟨Z2567,Z6225,Z2567,Z2567⟩⟩,⟨⟨(R u65 Z434 65),Z3307,(R Z7451 u98 98),(R u65 Z434 65)⟩,⟨(R u30 Z1115 30),Z4496,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u37 Z1913 37),Z5477,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2699 u100 100),(R Z6552 u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z648,Z3569,Z7678,Z648⟩,⟨Z1245,Z5021,Z1245,Z1245⟩,⟨(R u44 Z2227 44),Z5688,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2857,Z6917,Z2857,Z2857⟩⟩,⟨⟨Z764,Z3835,Z764,Z764⟩,⟨(R u91 Z1428 91),Z5132,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z5906,Z2401,Z2401⟩,⟨(R u57 Z2949 57),Z7068,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3251,Z7295,(R u65 Z127 65)⟩,⟨(R u91 Z977 91),Z4300,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5358,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2621,Z6314,Z2621,Z2621⟩⟩,⟨⟨Z488,Z3372,Z7475,Z488⟩,⟨Z1167,Z4600,Z1167,Z1167⟩,⟨(R u37 Z1974 37),Z5502,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2758,Z6593,Z2758,Z2758⟩⟩,⟨⟨Z678,Z3619,(R (R Z7746 u98 98) u104 104),Z678⟩,⟨Z1307,Z5070,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5734,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z2873,(R Z6949 u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z791 8),Z3884,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1506 30),Z5162,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2435,(R Z6072 u104 104),Z2435,Z2435⟩,⟨(R u121 Z2982 121),Z7109,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3272,(R Z7359 u98 98),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1022,Z4363,Z1022,Z1022⟩,⟨(R u36 Z1824 36),Z5409,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2650 36),(R Z6369 u104 104),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u91 Z544 91),Z3432,(R Z7531 u104 104),(R u91 Z544 91)⟩,⟨(R u85 Z1188 85),Z4660,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2102 121),Z5587,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2793,(R Z6622 u104 104),Z2793,Z2793⟩⟩,⟨⟨Z702,Z3745,(R Z7775 u104 104),Z702⟩,⟨(R u27 Z1374 27),Z5088,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2339,Z5799,Z2339,Z2339⟩,⟨Z2896,(R Z6998 u98 98),Z2896,Z2896⟩⟩,⟨⟨(R Z824 u72 72),Z4100,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1522 30),Z5182,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2451,Z6122,Z2451,Z2451⟩,⟨(R Z3101 u108 108),Z7139,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3290,Z7407,(R Z352 u69 69)⟩,⟨(R u85 Z1075 85),Z4428,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 Z1891 101),Z5436,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u36 Z2666 36),Z6473,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u68 Z593 68),Z3495,(R Z7651 u98 98),(R u68 Z593 68)⟩,⟨(R u8 Z1215 8),Z4720,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2168 u98 98),Z5636,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2819,(R Z6891 u98 98),Z2819,Z2819⟩⟩,⟨⟨Z737,Z3789,(R Z7808 u104 104),Z737⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨Z2368,Z5848,Z2368,Z2368⟩,⟨(R u121 Z2933 121),Z7022,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z898,Z4168,Z898,Z898⟩,⟨(R u91 Z1584 91),Z5238,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2519 121),Z6158,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3155,(R Z7178 u98 98),Z3155,Z3155⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u30 Z3174 30),Z7193,(R u1 Z10 1)⟩,⟨Z907,Z4183,Z907,Z907⟩,⟨(R u91 Z1592 91),Z5266,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,Z6170,Z2541,Z2541⟩⟩,⟨⟨(R u8 Z362 8),Z3296,Z7428,(R u8 Z362 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4452,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z5447,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2680,Z6485,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z608 68),Z3514,Z7658,(R u68 Z608 68)⟩,⟨(R u8 Z1221 8),Z4912,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2207,Z5656,Z2207,Z2207⟩,⟨Z2833,Z6897,Z2833,Z2833⟩⟩,⟨⟨Z751,Z3814,(R Z7813 u104 104),Z751⟩,⟨(R u27 Z1400 27),Z5114,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2378,Z5853,Z2378,Z2378⟩,⟨(R u121 Z2938 121),(R Z7043 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,(R Z7254 u98 98),(R u1 Z44 1)⟩,⟨(R Z934 u66 66),Z4252,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1653 u94 94),Z5323,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2582,(R Z6261 u104 104),Z2582,Z2582⟩⟩,⟨⟨Z455,Z3312,Z7457,Z455⟩,⟨(R u85 Z1128 85),Z4520,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1941 101),Z5487,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2729 101),(R Z6561 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3589,(R (R Z7733 u98 98) u104 104),(R Z666 u69 69)⟩,⟨(R Z1252 u72 72),Z5029,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5693,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2862,Z6927,Z2862,Z2862⟩⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,⟨(R u30 Z1457 30),Z5140,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2415,Z6040,Z2415,Z2415⟩,⟨(R u57 Z2955 57),Z7076,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),Z3260,Z7303,(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100)⟩,⟨Z989,Z4320,Z989,Z989⟩,⟨Z1782,Z5366,Z1782,Z1782⟩,⟨Z2632,(R Z6320 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z504,Z3380,Z7486,Z504⟩,⟨(R u85 Z1175 85),Z4616,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1999 101),Z5508,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2774,(R Z6608 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u30 Z683 30),Z3639,(R Z7760 u98 98),(R u30 Z683 30)⟩,⟨Z1347,Z5075,Z1347,Z1347⟩,⟨(R u37 Z2291 37),Z5746,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2878,(R Z6974 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z800,Z4052,Z800,Z800⟩,⟨(R u30 Z1511 30),Z5170,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u44 Z2440 44),Z6088,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7115,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨Z300,Z3277,(R Z7373 u104 104),Z300⟩,⟨(R u68 Z1029 68),Z4380,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5417,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2655 36),Z6393,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u91 Z555 91),Z3446,(R Z7542 u104 104),(R u91 Z555 91)⟩,⟨Z1199,Z4680,Z1199,Z1199⟩,⟨(R u44 Z2128 44),Z5601,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2800,Z6660,Z2800,Z2800⟩⟩,⟨⟨Z712,Z3752,Z7788,Z712⟩,⟨(R u91 Z1381 91),Z5094,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2350,Z5812,Z2350,Z2350⟩,⟨(R Z2908 u104 104),Z7004,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z830,Z4120,Z830,Z830⟩,⟨(R u27 Z1554 27),Z5188,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z6136,Z2465,Z2465⟩,⟨(R u57 Z3112 57),Z7144,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3187,Z7198,(R u1 Z18 1)⟩,⟨Z911,Z4196,Z911,Z911⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨Z2554,(R Z6196 u98 98),Z2554,Z2554⟩⟩,⟨⟨(R u8 Z369 8),Z3300,Z7432,(R u8 Z369 8)⟩,⟨Z1108,Z4464,Z1108,Z1108⟩,⟨(R u37 Z1906 37),Z5458,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2688,(R Z6536 u98 98),Z2688,Z2688⟩⟩,⟨⟨Z639,Z3543,(R Z7664 u104 104),Z639⟩,⟨Z1231,Z4940,Z1231,Z1231⟩,⟨(R Z2219 u108 108),Z5676,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2841,Z6902,Z2841,Z2841⟩⟩,⟨⟨Z755,Z3820,(R Z7817 u104 104),Z755⟩,⟨(R u91 Z1421 91),Z5119,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z5859,Z2382,Z2382⟩,⟨(R u121 Z2942 121),Z7051,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3236,(R Z7266 u104 104),(R Z113 u4 4)⟩,⟨(R u27 Z945 27),Z4268,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1657,Z5345,Z1657,Z1657⟩,⟨(R Z2591 u98 98),Z6285,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z475,Z3316,(R Z7462 u104 104),Z475⟩,⟨Z1137,Z4536,Z1137,Z1137⟩,⟨(R u37 Z1961 37),Z5493,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2738 101),(R Z6570 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z671,Z3602,(R Z7738 u98 98),Z671⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5058,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2236 44),Z5702,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2866,Z6937,Z2866,Z2866⟩⟩,⟨⟨Z775,Z3868,Z775,Z775⟩,⟨(R u85 Z1493 85),Z5145,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2427,Z6054,Z2427,Z2427⟩,⟨(R u121 Z2975 121),Z7080,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3265,(R Z7335 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1011,Z4340,Z1011,Z1011⟩,⟨(R Z1814 u100 100),Z5371,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,Z6336,Z2642,Z2642⟩⟩,⟨⟨(R Z510 u66 66),Z3390,Z7509,(R Z510 u66 66)⟩,⟨Z1180,Z4632,Z1180,Z1180⟩,⟨(R u8 Z2021 8),Z5538,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2778,(R Z6613 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u30 Z688 30),Z3661,(R Z7766 u98 98),(R u30 Z688 30)⟩,⟨(R Z1356 u94 94),Z5081,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2311 101),Z5750,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2885,Z6979,Z2885,Z2885⟩⟩,⟨⟨Z809,Z4068,Z809,Z809⟩,⟨(R u30 Z1515 30),Z5175,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2444,Z6094,Z2444,Z2444⟩,⟨Z3052,(R Z7131 u98 98),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3281,Z7383,(R u8 Z310 8)⟩,⟨(R u68 Z1034 68),Z4400,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1879 37),Z5427,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u36 Z2659 36),Z6458,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z565,Z3464,(R Z7643 u98 98),Z565⟩,⟨Z1206,Z4696,Z1206,Z1206⟩,⟨Z2135,Z5618,Z2135,Z2135⟩,⟨Z2804,Z6692,Z2804,Z2804⟩⟩,⟨⟨(R Z721 u94 94),Z3763,Z7794,(R Z721 u94 94)⟩,⟨(R u91 Z1385 91),Z5099,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2355,Z5820,Z2355,Z2355⟩,⟨(R u57 Z2915 57),Z7008,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4136,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1564 27),Z5192,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6140 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u121 Z3136 121),(R Z7149 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3198,Z7229,(R u65 Z31 65)⟩,⟨Z918,Z4220,Z918,Z918⟩,⟨Z1626,Z5309,Z1626,Z1626⟩,⟨Z2563,Z6210,Z2563,Z2563⟩⟩,⟨⟨(R u1 Z411 1),Z3304,(R Z7448 u98 98),(R u1 Z411 1)⟩,⟨(R u30 Z1112 30),Z4484,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u37 Z1910 37),Z5463,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2696 u100 100),(R (R Z6540 u98 98) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z644,Z3564,Z7674,Z644⟩,⟨Z1238,Z4962,Z1238,Z1238⟩,⟨(R u44 Z2224 44),Z5680,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2854,(R Z6909 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z760,Z3829,Z760,Z760⟩,⟨(R u91 Z1425 91),Z5127,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z5871,Z2389,Z2389⟩,⟨Z2946,Z7059,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3245,(R Z7270 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z970 91),Z4288,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5354,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,Z6304,Z2600,Z2600⟩⟩,⟨⟨Z482,Z3339,(R Z7466 u104 104),Z482⟩,⟨Z1155,Z4552,Z1155,Z1155⟩,⟨(R u37 Z1971 37),Z5497,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6586,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z675,Z3614,(R (R Z7743 u98 98) u104 104),Z675⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5066,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5721,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2870,Z6942,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z785 8),Z3881,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1503 30),Z5158,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2432,Z6066,Z2432,Z2432⟩,⟨(R u121 Z2979 121),(R Z7087 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3269,(R (R Z7354 u98 98) u104 104),(R u8 Z261 8)⟩,⟨(R Z1015 u4 4),Z4355,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5404,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2647,Z6354,Z2647,Z2647⟩⟩,⟨⟨(R u27 Z522 27),Z3417,(R Z7525 u98 98),(R u27 Z522 27)⟩,⟨Z1184,Z4648,Z1184,Z1184⟩,⟨(R u8 Z2031 8),Z5581,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2790,(R Z6618 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z698,Z3670,(R Z7772 u104 104),Z698⟩,⟨(R u27 Z1364 27),Z5085,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2320 101),Z5790,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2890,(R Z6995 u98 98),Z2890,Z2890⟩⟩,⟨⟨Z816,Z4088,Z816,Z816⟩,⟨(R u30 Z1519 30),Z5179,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u44 Z2448 44),Z6110,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3096,(R Z7135 u98 98),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3285,Z7402,(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z4416,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1888 37),Z5431,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u36 Z2663 36),(R Z6464 u104 104),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u44 Z578 44),Z3488,(R Z7648 u98 98),(R u44 Z578 44)⟩,⟨Z1210,Z4712,Z1210,Z1210⟩,⟨(R (R Z2164 u98 98) u108 108),Z5624,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2811,Z6884,Z2811,Z2811⟩⟩,⟨⟨Z726,Z3783,(R Z7805 u104 104),Z726⟩,⟨(R u91 Z1390 91),Z5106,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,Z5843,Z2362,Z2362⟩,⟨(R u121 Z2930 121),(R Z7013 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z883,Z4156,Z883,Z883⟩,⟨(R u27 Z1571 27),Z5221,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6153,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u121 Z3143 121),Z7162,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3207 u94 94),(R (R Z7249 u98 98) u104 104),(R u1 Z40 1)⟩,⟨Z927,Z4236,Z927,Z927⟩,⟨Z1642,Z5316,Z1642,Z1642⟩,⟨Z2568,Z6226,Z2568,Z2568⟩⟩,⟨⟨(R u65 Z437 65),Z3308,(R Z7452 u98 98),(R u65 Z437 65)⟩,⟨(R u85 Z1122 85),Z4500,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1914 37),Z5478,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2700,(R Z6554 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z650,Z3572,Z7680,Z650⟩,⟨(R Z1248 u72 72),Z5022,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5689,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2858,(R Z6922 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z765,Z3854,Z765,Z765⟩,⟨(R u91 Z1429 91),Z5134,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,Z6030,Z2403,Z2403⟩,⟨(R u57 Z2950 57),Z7070,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3252,(R Z7297 u98 98),(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z4304,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1726 36),Z5359,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2623,Z6316,Z2623,Z2623⟩⟩,⟨⟨Z491,Z3373,Z7478,Z491⟩,⟨(R Z1169 u21 21),Z4604,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1995 101),Z5504,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2764,Z6594,Z2764,Z2764⟩⟩,⟨⟨(R u30 Z679 30),Z3620,(R (R Z7747 u98 98) u104 104),(R u30 Z679 30)⟩,⟨(R u30 Z1318 30),Z5071,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2276,Z5735,Z2276,Z2276⟩,⟨Z2874,(R Z6951 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z792 8),Z3886,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1507 30),Z5163,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u44 Z2436 44),Z6078,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z2998,(R Z7110 u104 104),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3273,(R Z7362 u104 104),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1025 68),Z4364,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5410,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2651,(R Z6370 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z546 91),Z3437,Z7536,(R u91 Z546 91)⟩,⟨(R u85 Z1189 85),Z4664,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2106 121),Z5589,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2794,(R Z6624 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z704,Z3746,Z7782,Z704⟩,⟨(R u27 Z1377 27),Z5089,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z5800,Z2341,Z2341⟩,⟨Z2898,(R Z6999 u98 98),Z2898,Z2898⟩⟩,⟨⟨(R Z825 u72 72),Z4104,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1524 30),Z5183,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u44 Z2452 44),Z6124,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3102 u108 108),Z7140,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3291,Z7408,(R u8 Z355 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4436,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z5437,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u36 Z2667 36),Z6474,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u68 Z596 68),Z3496,(R Z7652 u104 104),(R u68 Z596 68)⟩,⟨(R u8 Z1217 8),Z4724,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5637,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2824,Z6892,Z2824,Z2824⟩⟩,⟨⟨Z739,Z3792,(R Z7809 u104 104),Z739⟩,⟨(R u27 Z1395 27),Z5110,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,Z5849,Z2371,Z2371⟩,⟨(R u121 Z2934 121),Z7023,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z901,Z4172,Z901,Z901⟩,⟨(R u91 Z1585 91),Z5243,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2523 121),Z6160,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3158,(R Z7180 u104 104),Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41180 ok41180)
