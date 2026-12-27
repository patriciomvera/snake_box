import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s42047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 8486466143189543338036) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115288670369) (lf 135805525622892) (lf 106115288670369) (lf 106115288670369)) (node (lf 141303419347177) (lf 936845489851465754) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 114361222922252) (lf 61026049777679) (lf 61026049777679)) (node (lf 794711) (lf 8707601870102859120652) (lf 794711) (lf 794711)) (node (lf 70926889361469) (lf 1153035864554602528) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025421) (lf 9298239960631389061144) (lf 33537051025421) (lf 33537051025421)) (node (lf 828761849185206420) (lf 1112492472388780058) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9371954918371161194654) (lf 936836692953006094) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358772929) (lf 1044956071640924208) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7010483411371519295630) (lf 9150449844055423057960) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311917) (lf 1071953475719815216) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742819) (lf 8191075026037589147668) (lf 7315742819) (lf 7315742819)) (node (lf 3178801) (lf 9445804944504986124382) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3309953) (lf 2617368583) (lf 2617368583)) (node (lf 15637881001) (lf 9371909865326282195008) (lf 15637881001) (lf 15637881001)) (node (lf 647179) (lf 5903597691702104670220) (lf 647179) (lf 647179)) (node (lf 111830139851395718072385586) (lf 127557308727322) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 117660227125306) (lf 2080579607) (lf 2080579607)) (node (lf 131403384938639) (lf 1112470481350590478) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853203) (lf 8781496932788888633356) (lf 14832853203) (lf 14832853203)) (node (lf 1153060609606779068) (lf 6936768495413189017636) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506840682651) (lf 7084333436405832597532) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023575) (lf 1112485875721568288) (lf 2023575) (lf 2023575)) (node (lf 141302345490653) (lf 6936768483318561112078) (lf 141302345490653) (lf 141302345490653)) (node (lf 9482761497348356702400) (lf 127557309005884) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 106113677893785) (lf 9297996777246626889772) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472861) (lf 1071960072789655603) (lf 139101174472861) (lf 139101174472861)) (node (lf 1639378441399517228) (lf 1044931880505704468) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3244349))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 9298167937122211463254) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448463) (lf 936830095748923404) (lf 14027448463) (lf 14027448463)) (node (lf 1040503) (lf 8781713113267584204826) (lf 1040503) (lf 1040503))) (node (node (lf 10268893333) (lf 126458870415456) (lf 10268893333) (lf 10268893333)) (node (lf 132503030849705) (lf 135805256450062) (lf 132503030849705) (lf 132503030849705)) (node (lf 1567320846287716380) (lf 9445732841830971326476) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445881521099734106334) (lf 999913477492162596) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 121508719730829) (lf 9371909845535072895004) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526425) (lf 1071955128343183392) (lf 12953526425) (lf 12953526425)) (node (lf 1925347) (lf 999913476015767566) (lf 1925347) (lf 1925347)) (node (lf 3244303) (lf 8781713131959281877052) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 9372026947921477763116) (lf 15235080355) (lf 15235080355)) (node (lf 8523341855) (lf 129756331696236) (lf 8523341855) (lf 8523341855)) (node (lf 110620845065368920025317422) (lf 1153035863749296148) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3293515))) (node (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (node (lf 15906349229) (lf 9372063014101892137072) (lf 15906349229) (lf 15906349229)) (node (lf 14698602707) (lf 6051252709085342334988) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 1044931881311010848) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073885339) (lf 7084252369413516525592) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532083) (lf 114361222987796) (lf 1532083) (lf 1532083)) (node (lf 69825364418591) (lf 8707529813608332689422) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590897) (lf 9445795905419894161444) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 52228882882575) (lf 8265105202209998159902) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845856923) (lf 1071946878650048548) (lf 16845856923) (lf 16845856923)) (node (lf 13208400242012121219110) (lf 1153049057486176270) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178785) (lf 1153051260938616940) (lf 3178785) (lf 3178785))) (node (node (lf 11611218085) (lf 8855446057362144362542) (lf 11611218085) (lf 11611218085)) (node (lf 70922862567473) (lf 1071977664975962163) (lf 70922862567473) (lf 70922862567473)) (node (lf 9372026984762097385646) (lf 6493974574551758274586) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3539321) (lf 286727) (lf 286727)) (node (lf 1333096279248805926) (lf 9371909858729212428340) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 7121298999747529801888) (lf 140753059078272) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141303419347121) (lf 8707655920994969059354) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182836929063844724740) (lf 117659421818926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702671) (lf 1112510063635562508) (lf 11879702671) (lf 11879702671)) (node (lf 712729) (lf 936845488911941644) (lf 712729) (lf 712729)) (node (lf 114852675792889672658419772) (lf 8781641058972081029152) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537319477269) (lf 7895918118056491204636) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564857) (lf 990890334647713818) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 8707583856803861233678) (lf 1843297) (lf 1843297)) (node (lf 141304224686305) (lf 1044957171152568368) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 8191210140627843072142) (lf 7895990184446622285868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95507501207548606221221916) (lf 1153057306105086000) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846266603) (lf 9445453623052120358932) (lf 16846266603) (lf 16846266603)) (lf 3326257))) (node (node (node (lf 1368199) (lf 94568200896536) (lf 1368199) (lf 1368199)) (node (lf 15772016813) (lf 9371954901322555981888) (lf 15772016813) (lf 15772016813)) (node (lf 1925327) (lf 936826797213990924) (lf 1925327) (lf 1925327)) (node (lf 2023603) (lf 8191345245313766752282) (lf 2023603) (lf 2023603))) (node (node (lf 10268893319) (lf 123158187999296) (lf 10268893319) (lf 10268893319)) (node (lf 26941189365801) (lf 1112477078420455438) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846151899) (lf 127557308612620) (lf 16846151899) (lf 16846151899)) (node (lf 70927023726687) (lf 1044931881579446308) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 103914386186381) (lf 8264952078723155656732) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825639465) (lf 114361223086112) (lf 3825639465) (lf 3825639465)) (node (lf 141302345490593) (lf 1044931880103051278) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260675) (lf 8191345264005464424508) (lf 3260675) (lf 3260675))) (node (node (lf 864779649745649816) (lf 9298023798844391161900) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401697964) (lf 1153024867290767420) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16175177901) (lf 936852086518677524) (lf 16175177901) (lf 16175177901)) (lf 3350935))) (node (node (node (lf 9887652997285959254020) (lf 126454307012636) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 9150666042126304673878) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978771065200782) (lf 8707529812508821061644) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 2089207) (lf 6936714450018637217824) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 139653010145376) (lf 12416393365) (lf 12416393365)) (node (lf 864788446912544936) (lf 1112518859862933518) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853149) (lf 8781713105571002810380) (lf 14832853149) (lf 14832853149)) (node (lf 9408965512754617893054) (lf 1153035864823037988) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414157133615939724) (lf 9150666010240467468316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622809) (lf 1112485875990003748) (lf 16711622809) (lf 16711622809)) (node (lf 1908963) (lf 1153035863346642958) (lf 1908963) (lf 1908963)) (node (lf 3178773) (lf 127558114476124) (lf 3178773) (lf 3178773))) (node (node (lf 29140078338083) (lf 6862999539014284247086) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114341567) (lf 130855843324014) (lf 17114341567) (lf 17114341567)) (node (lf 140203907735787) (lf 8781641052375011262484) (lf 140203907735787) (lf 140203907735787)) (lf 3178841))) (node (node (node (lf 113261375897743) (lf 123156577386536) (lf 113261375897743) (lf 113261375897743)) (node (lf 103915728511117) (lf 806222408020246540) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832787605) (lf 8117288045344570212364) (lf 14832787605) (lf 14832787605)) (node (lf 16980599003) (lf 936852087323983904) (lf 16980599003) (lf 16980599003))) (node (node (lf 981871590655615122) (lf 9150287705672744402968) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 1062947928283119636) (lf 33538930286629) (lf 33538930286629)) (node (lf 105785658228184424395685918) (lf 6493947546356924235790) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889394241) (lf 8191201142220318539824) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606352326811) (lf 9298122870339612098590) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026797) (lf 114361020866608) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108013067185963174) (lf 5903651739295679725588) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3326241) (lf 8781650099156684619868) (lf 3326241) (lf 3326241))) (node (node (lf 6912548903) (lf 9150620984139798331438) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 1153042462899437660) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856946225) (lf 8191075029336124031002) (lf 62129856946225) (lf 62129856946225)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 8265006138411358617658) (lf 15637749927) (lf 15637749927)) (node (lf 9445602264933327044768) (lf 1112519965682810988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789224625) (lf 8117414153830718210074) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268876947) (lf 136351119769646) (lf 10268876947) (lf 10268876947)) (node (lf 105015240155279) (lf 135805256433676) (lf 105015240155279) (lf 105015240155279)) (node (lf 991257) (lf 8707655913298387664908) (lf 991257) (lf 991257)) (node (lf 139105067180253) (lf 8781650066171335786528) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384602653) (lf 6641602571436743295004) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564851) (lf 1062947928685772826) (lf 1564851) (lf 1564851)) (node (lf 8657838175) (lf 6936714440123032567822) (lf 8657838175) (lf 8657838175)) (node (lf 141303956250817) (lf 1062977067220303920) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10625756950164884652056) (lf 9371729710346070769708) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187757) (lf 135803646214204) (lf 106115557187757) (lf 106115557187757)) (node (lf 1958123) (lf 8117306064141126238228) (lf 1958123) (lf 1958123)) (lf 3522869))) (node (node (node (lf 11275534470) (lf 126454038577176) (lf 11275534470) (lf 11275534470)) (node (lf 102266259734690) (lf 9298239982621621616704) (lf 102266259734690) (lf 102266259734690)) (node (lf 778319) (lf 8707502790911056789516) (lf 778319) (lf 778319)) (node (lf 1859795) (lf 9445723842328297963546) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 138551351017536) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446953) (lf 846775145766289422) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224371956933029675162) (lf 8191345237617185357836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358985951) (lf 936852087592419364) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 103914654638229) (lf 7084387479601361141788) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543129) (lf 1112510064977739808) (lf 4362543129) (lf 4362543129)) (node (lf 141302345375905) (lf 936852086116024334) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178765) (lf 9445723861019995635772) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079192) (lf 9150548925446248644652) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808193998979228) (lf 122059750096947) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1957999) (lf 8707709960891962720276) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 11544002701) (lf 92369580261406) (lf 11544002701) (lf 11544002701)) (node (lf 11879686309) (lf 9372081014206750490710) (lf 11879686309) (lf 11879686309)) (node (lf 16107839694) (lf 6493947545257412608012) (lf 16107839694) (lf 16107839694)) (node (lf 13872528070710259515448) (lf 1044925284241145888) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (node (lf 1080969475564880040) (lf 806229005626982420) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16980353181) (lf 5903624714399380570126) (lf 16980353181) (lf 16980353181)) (node (lf 70927023841377) (lf 8781641061171104284708) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 18144022454287) (lf 9372062967922403770396) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819341499) (lf 1112510065246175268) (lf 12819341499) (lf 12819341499)) (node (lf 1859749) (lf 8781641049076476379150) (lf 1859749) (lf 1859749)) (node (lf 3293461) (lf 127558248693854) (lf 3293461) (lf 3293461))) (node (node (lf 10773132750418941878306) (lf 9297969756748374245422) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12819226783) (lf 140751448047735) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735727) (lf 8781650059574266019860) (lf 140203907735727) (lf 140203907735727)) (lf 3244381))) (node (node (node (lf 5570207763) (lf 98967589650476) (lf 5570207763) (lf 5570207763)) (node (lf 130304812884133) (lf 806232303625043980) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 8781370831999322030092) (lf 1761367) (lf 1761367)) (node (lf 17114816699) (lf 8707709967489032486944) (lf 17114816699) (lf 17114816699))) (node (node (lf 1286173) (lf 7896017195049270280216) (lf 1286173) (lf 1286173)) (node (lf 93091568025198314593337380) (lf 1112519959777230868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862871) (lf 8191048001141289992206) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926084087873) (lf 9445579739234849751088) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122606352326799) (lf 9150368779262130241576) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504349) (lf 990890336124108848) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257833) (lf 8117261028144852451348) (lf 15638257833) (lf 15638257833)) (node (lf 3227941) (lf 1153049062720667740) (lf 3227941) (lf 3227941))) (node (node (lf 15503532199) (lf 8264979113515059462196) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 1062971569863491678) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192107217) (lf 9445453626350655242266) (lf 132507192107217) (lf 132507192107217)) (lf 3342701)))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 15637749925) (lf 9298167921729048674362) (lf 15637749925) (lf 15637749925)) (node (lf 6912925775) (lf 1153052358504087662) (lf 6912925775) (lf 6912925775)) (node (lf 8892402629997261095088) (lf 8781496940485470027802) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10537345173) (lf 117659824472116) (lf 10537345173) (lf 10537345173)) (node (lf 16040452263) (lf 1071955127001006092) (lf 16040452263) (lf 16040452263)) (node (lf 8255152219) (lf 8117414146134136815628) (lf 8255152219) (lf 8255152219)) (node (lf 141304224522429) (lf 1153049058694135840) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569869) (lf 8264916049926136627228) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564823) (lf 1112519960179884058) (lf 1564823) (lf 1564823)) (node (lf 6510321697) (lf 1044925283033186318) (lf 6510321697) (lf 6510321697)) (node (lf 9482770506747171700928) (lf 9445795912016963928112) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 10625756967207516209176) (lf 8264952087519248678956) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138605) (lf 1112511166368432188) (lf 106115557138605) (lf 106115557138605)) (node (lf 68727060930667) (lf 6936768486617095995412) (lf 68727060930667) (lf 68727060930667)) (lf 3359035))) (node (node (node (lf 1376408) (lf 92369446043676) (lf 1376408) (lf 1376408)) (node (lf 128655344124066) (lf 9372081002112122585152) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989263) (lf 5903624713299868942348) (lf 6375989263) (lf 6375989263)) (node (lf 8389599349) (lf 9445732849527552720922) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 1112510063769780238) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725987057693) (lf 9445723834631716569100) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358756543) (lf 8707709969688055742500) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 121508719763613) (lf 8855301932278463594524) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622761) (lf 135805256597536) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564843680) (lf 8707709957593427836942) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293453) (lf 9445732868219250393148) (lf 3293453) (lf 3293453))) (node (node (lf 10699552943005363372067) (lf 9371954890327439704108) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523358271) (lf 15570960563) (lf 8523358271) (lf 8523358271)) (node (lf 69826438324327) (lf 999913476418420756) (lf 69826438324327) (lf 69826438324327)) (lf 3342663))) (node (node (node (lf 9961593097067773902854) (lf 126454441230366) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12684992677) (lf 9298276029010826690656) (lf 12684992677) (lf 12684992677)) (node (lf 1522266157846519826) (lf 8191048000041778364428) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 140754200477880) (lf 6936768493214165762080) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85232590957988797898440714) (lf 139654889193596) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 483379) (lf 806241100255068180) (lf 483379) (lf 483379)) (node (lf 69825498701911) (lf 936830095883141134) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808577) (lf 8781650068370359042084) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52229017165839) (lf 8264916051025648255006) (lf 52229017165839) (lf 52229017165839)) (node (lf 16845873339) (lf 127554355650596) (lf 16845873339) (lf 16845873339)) (node (lf 129757943185572) (lf 8781650056275731136526) (lf 129757943185572) (lf 129757943185572)) (node (lf 3244315) (lf 129757943038060) (lf 3244315) (lf 3244315))) (node (node (lf 99517145063587) (lf 8486367060699206123566) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 127558114238556) (lf 1581121) (lf 1581121)) (node (lf 9372026984762366017742) (lf 8781713109969049321492) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162463))) (node (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 806241099718197260) (lf 1433647) (lf 1433647)) (node (lf 135254830145746) (lf 936838891842076684) (lf 135254830145746) (lf 135254830145746)) (node (lf 68727732019293) (lf 999913477223727136) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129505521691) (lf 9150548914451132366872) (lf 51129505521691) (lf 51129505521691)) (node (lf 101716973625493) (lf 806234503587856410) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245099679) (lf 9445426598155821203470) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358969569) (lf 1062963873080770608) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 122606218076303) (lf 9297969753449839362088) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977645) (lf 127555362750512) (lf 35738221977645) (lf 35738221977645)) (node (lf 136905372803241) (lf 6493974571253223391252) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424553) (lf 1071984269562069086) (lf 3424553) (lf 3424553))) (node (node (lf 15503581351) (lf 9150449850652492824628) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728441) (lf 1112519964743286878) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507192074417) (lf 1044925283838492698) (lf 132507192074417) (lf 132507192074417)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 31339370061861) (lf 8855401024664405458996) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197695665) (lf 130857453862963) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507057856721) (lf 8117360110635189665818) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83417800140907063963435012) (lf 98967723868206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11142328850567594819598) (lf 114358605504524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967255) (lf 8781388846397831544844) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366109) (lf 8191345248612301635616) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 6641539521041959993372) (lf 51129237069837) (lf 51129237069837)) (node (lf 846776247694688404) (lf 114361223036954) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9371954918371161129118) (lf 8117288046444081840142) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224751857) (lf 8707854091473201627184) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8191075032088930599054) (lf 9298023796645367906344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311901) (lf 1071955129416925232) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255283307) (lf 1044923084412551188) (lf 8255283307) (lf 8255283307)) (node (lf 3211569) (lf 1071986469256413292) (lf 3211569) (lf 3211569)))) (node (node (node (lf 122887) (lf 1080981565829988363) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 8855446067257749012544) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876635) (lf 6051171644292049518604) (lf 876635) (lf 876635)) (node (lf 2056439) (lf 1062963871604375578) (lf 2056439) (lf 2056439))) (node (node (lf 5838659603) (lf 131953878499386) (lf 5838659603) (lf 5838659603)) (node (lf 131404458745999) (lf 806229005224329230) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846135515) (lf 9445579719443640451084) (lf 16846135515) (lf 16846135515)) (node (lf 1139548160517701820) (lf 936845490522554404) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86322065875085) (lf 6862999529118679597084) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361316282518) (lf 846775146974248992) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025212065) (lf 936845489046159374) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162371) (lf 1062963873886076988) (lf 3162371) (lf 3162371))) (node (node (lf 123705863938201) (lf 7896071249239915102252) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905971885) (lf 1071960077420576828) (lf 139100905971885) (lf 139100905971885)) (node (lf 1639378441600868396) (lf 8707655917696434176020) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3277117))) (node (node (node (lf 1206980094170578948) (lf 105563585773596) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538393350157) (lf 9371954913417183887446) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040845519) (lf 8117234002149041668108) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 9445795899922336022554) (lf 974951) (lf 974951))) (node (node (lf 10805780631) (lf 131956428636256) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607919) (lf 1062927584633184270) (lf 132504104607919) (lf 132504104607919)) (node (lf 1567320846489067548) (lf 1062977064804384780) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445881521099734106302) (lf 127557308809252) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6936696433977169445004) (lf 9150593952646429409308) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711688377) (lf 1112519960582537248) (lf 16711688377) (lf 16711688377)) (node (lf 1859747) (lf 127557308629006) (lf 1859747) (lf 1859747)) (node (lf 3260687) (lf 9445795918614033694780) (lf 3260687) (lf 3260687))) (node (node (lf 1859747) (lf 9298276000423524368428) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 135805525426284) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332567638062) (lf 8191345242015231868948) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342667))) (node (node (node (lf 95668115988614) (lf 95668786282536) (lf 95668115988614) (lf 95668115988614)) (node (lf 15906218125) (lf 9372081028500401651824) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 6493974566855176880140) (lf 14430134419) (lf 14430134419)) (node (lf 8523833403) (lf 8707655924293503942688) (lf 8523833403) (lf 8523833403))) (node (node (lf 102815008776339) (lf 7895909108658213191704) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466531) (lf 135803645886484) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664186958) (lf 8781316789903305113614) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590849) (lf 9445804912619148918820) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357615255) (lf 8486466131094915432478) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029082) (lf 1153019921904435236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777063) (lf 8781713106670514438158) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 1153052360450244718) (lf 3211553) (lf 3211553))) (node (node (lf 12148088997) (lf 9150593962542034059310) (lf 12148088997) (lf 12148088997)) (node (lf 70922862567457) (lf 1071977669606621276) (lf 70922862567457) (lf 70922862567457)) (node (lf 9372022478413690945710) (lf 6936696432321592819738) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 9298167918430513791028) (lf 11342766245) (lf 11342766245)) (node (lf 9445602264933595545776) (lf 1071986461069115443) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057660081) (lf 8781442897289941483546) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182836931262867980292) (lf 123156980039726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040468655) (lf 999897532962947084) (lf 16040468655) (lf 16040468655)) (node (lf 8120885273) (lf 8117360102938608271372) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658288700) (lf 9445723845626832846880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129505521685) (lf 8264852999531353325596) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515687) (lf 1112510064575086618) (lf 1515687) (lf 1515687)) (node (lf 6510338141) (lf 8781370833098833657870) (lf 6510338141) (lf 6510338141)) (node (lf 141304224686273) (lf 8707863098672456384560) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8191210140077751713934) (lf 8264925065921484406828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899919622172) (lf 114361826246707) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1941739) (lf 6493992585651732906004) (lf 1941739) (lf 1941739)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (node (lf 12550774947) (lf 9298194946625347829824) (lf 12550774947) (lf 12550774947)) (node (lf 1925339) (lf 8117206980551277395980) (lf 1925339) (lf 1925339)) (node (lf 2056419) (lf 1044956070164529178) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 126456722931776) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 806234502782550030) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070875) (lf 1062963870664851468) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634747966) (lf 8707655926492527198244) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121506572230797) (lf 8855247889082935050268) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 114359947681824) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474257) (lf 8707655914397899292686) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326211) (lf 1044956072446230588) (lf 3326211) (lf 3326211))) (node (node (lf 1008894837821505688) (lf 9371810775139363586092) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697948) (lf 1153057306910392380) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104396091565) (lf 8117414150532183326740) (lf 139104396091565) (lf 139104396091565)) (lf 3375425))) (node (node (node (lf 11544002701) (lf 131951865233436) (lf 11544002701) (lf 11544002701)) (node (lf 59927477723173) (lf 9298239994716249522262) (lf 59927477723173) (lf 59927477723173)) (node (lf 132506252353743) (lf 8781316788803793485836) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023655) (lf 936838893184253984) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 136354877866086) (lf 12416458905) (lf 12416458905)) (node (lf 8855301943827497320616) (lf 1071955127135223822) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16980386013) (lf 9445795892225754628108) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 8191345250811324891172) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 9298239962830412316700) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9150449853405299277976) (lf 846775147242684452) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15638225061) (lf 8191345238716696985614) (lf 15638225061) (lf 15638225061)) (node (lf 3195157) (lf 1062970472298020956) (lf 3195157) (lf 3195157))) (node (node (lf 29140078370853) (lf 7084360467899201519662) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 135805659644014) (lf 12819325103) (lf 12819325103)) (node (lf 132507192090799) (lf 9445723839029763080212) (lf 132507192090799) (lf 132507192090799)) (lf 3227993))) (node (node (node (lf 927837191354310790) (lf 131952670539816) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 130304812916909) (lf 1112467182681440268) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728661) (lf 8191075021639542636556) (lf 1728661) (lf 1728661)) (node (lf 16980598971) (lf 8117414157129253093408) (lf 16980598971) (lf 16980598971))) (node (node (lf 981886983952629915) (lf 6641602569237720039448) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339638464533) (lf 1112518860265586708) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025195735) (lf 6936669404126758780942) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926621089889) (lf 1044938479454617648) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 88521357582479) (lf 9371909846634584522782) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026781) (lf 114361223217200) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720846502) (lf 6493947549655459119124) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522851) (lf 9445732885811436437596) (lf 3522851) (lf 3522851))) (node (node (lf 11342766243) (lf 9298194936729743179822) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268019740704) (lf 1153057309057876060) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70926084202545) (lf 1044923084815204378) (lf 70926084202545) (lf 70926084202545)) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 9150449853951027707962) (lf 11879653541) (lf 11879653541)) (node (lf 9445602263833815416992) (lf 1153051258992459884) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141303419117745) (lf 8191201130125690634266) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10537312403) (lf 139649654702126) (lf 10537312403) (lf 10537312403)) (node (lf 131404458762415) (lf 1062947927746248716) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248956272664) (lf 8781442889593360089100) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 139105067049149) (lf 9445732852826087604256) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537050976269) (lf 6862963500321660567580) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466535) (lf 1112518860668239898) (lf 1466535) (lf 1466535)) (node (lf 6510338081) (lf 936838891976294414) (lf 6510338081) (lf 6510338081)) (node (lf 141303956119745) (lf 1071984266475061296) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 87046201075363972919820312) (lf 6862999537914772619308) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399665325) (lf 990895284127760444) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925347) (lf 1044925283435839508) (lf 1925347) (lf 1925347)) (lf 3359031))) (node (node (node (lf 1245318) (lf 131951596797976) (lf 1245318) (lf 1245318)) (node (lf 128654538801314) (lf 9372026958916594040896) (lf 128654538801314) (lf 128654538801314)) (node (lf 909391) (lf 8781289767206029213708) (lf 909391) (lf 909391)) (node (lf 1859763) (lf 1044957169676173338) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 139650862661696) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681343016) (lf 114361222938638) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1810525) (lf 1044956069225005068) (lf 1810525) (lf 1810525)) (node (lf 141304358985919) (lf 8117414159328276348964) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 121506840682645) (lf 7896071240443822080028) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825541145) (lf 999897534305124384) (lf 3825541145) (lf 3825541145)) (node (lf 1153045214564942032) (lf 8117414147233648443406) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195149) (lf 1044957171957874748) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453062808) (lf 9298122878036193493036) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592315) (lf 122059750793310) (lf 4362592315) (lf 4362592315)) (node (lf 69826572574827) (lf 8781496937186935144468) (lf 69826572574827) (lf 69826572574827)) (lf 3162439))) (node (node (node (lf 11544002701) (lf 105563719991326) (lf 11544002701) (lf 11544002701)) (node (lf 12685025453) (lf 9150666047623862812768) (lf 12685025453) (lf 12685025453)) (node (lf 131956429430990) (lf 6936669403027247153164) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303956185273) (lf 8707601881097975398432) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85231410240267290920763402) (lf 139654083887216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1080969475564863656) (lf 1112473780288176148) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1135030266232520860) (lf 6051198666989325418510) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70927023841345) (lf 9445723847825856102436) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52229017165851) (lf 9372080982320913285148) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 999897534573559844) (lf 105016045559963) (lf 105016045559963)) (node (lf 1941737) (lf 9445723835731228196878) (lf 1941737) (lf 1941737)) (node (lf 3326229) (lf 1062971571809648734) (lf 3326229) (lf 3326229))) (node (node (lf 10773096719422698307588) (lf 7084387489496965791790) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325167) (lf 140754065948800) (lf 17114325167) (lf 17114325167)) (node (lf 140203773485287) (lf 1062977065341255700) (lf 140203773485287) (lf 140203773485287)) (lf 3277149))) (node (node (node (lf 1812127763) (lf 102266124582956) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 1112477078286237708) (lf 130303739076749) (lf 130303739076749)) (node (lf 778327) (lf 9445453618654073847820) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 8781496943784004911136) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888236565) (lf 9371810764144247308312) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568025198314593337364) (lf 1153019920830693396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123710025162911) (lf 1044919785474965518) (lf 123710025162911) (lf 123710025162911)) (node (lf 116061638510497148122693696) (lf 990906279042711600) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 122608365609119) (lf 9297942731852075089960) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 1112510066051481648) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712081641) (lf 1044919785877618708) (lf 16712081641) (lf 16712081641)) (node (lf 3260709) (lf 8781713149551467921500) (lf 3260709) (lf 3260709))) (node (node (lf 11745419427) (lf 9297996781644673400884) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744817) (lf 1112518865231642718) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507192107185) (lf 6493992588950267789338) (lf 132507192107185) (lf 132507192107185)) (lf 3162479)))) (node (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 12416589993) (lf 8265105220901695832128) (lf 12416589993) (lf 12416589993)) (node (lf 1468229559387799558) (lf 1153057310265835630) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 9445818464107209818288) (lf 9445579727140221845530) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 131953475846196) (lf 12147957909) (lf 12147957909)) (node (lf 12819226767) (lf 1112519959240359948) (lf 12819226767) (lf 12819226767)) (node (lf 6241869851) (lf 8191201122429109239820) (lf 6241869851) (lf 6241869851)) (node (lf 139104127525053) (lf 8781713116566119088160) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223397525) (lf 8855211860285916020764) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023615) (lf 806234503990509600) (lf 2023615) (lf 2023615)) (node (lf 70925010313249) (lf 8707601871202370748430) (lf 70925010313249) (lf 70925010313249)) (node (lf 9482770506747171569856) (lf 9445804919216218685488) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88521357631641) (lf 9150395803058917769260) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472885) (lf 127555966754876) (lf 139101174472885) (lf 139101174472885)) (node (lf 1639378441600868458) (lf 936845489448812564) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440955))) (node (node (node (lf 106507) (lf 94568469331996) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8486511197877514797142) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 6051198665889813790732) (lf 7449731087) (lf 7449731087)) (node (lf 8121131061) (lf 1062977065743908890) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 136353804124246) (lf 1677910037) (lf 1677910037)) (node (lf 11216124835161333678120) (lf 999897533097164814) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1567320846489067610) (lf 1044957168736649228) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 140204578824415) (lf 8781496945983028166692) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103914386137229) (lf 9298023790048298139676) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 1062947929088426016) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214430625952) (lf 8781496933888400261134) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3326221) (lf 1062977068025610300) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 8855473077860397006892) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 16577790160) (lf 4228341807) (lf 4228341807)) (node (lf 61030076833839) (lf 127557308678164) (lf 61030076833839) (lf 61030076833839)) (lf 3162443))) (node (node (node (lf 9961593105863866925062) (lf 131951999451166) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11611185293) (lf 9372063005305799114848) (lf 11611185293) (lf 11611185293)) (node (lf 1761491) (lf 1044919785340747788) (lf 1761491) (lf 1761491)) (node (lf 136905708339384) (lf 936845490254118944) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85232590957989897410068490) (lf 5829873772398985314328) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 417827) (lf 1112485874916261908) (lf 417827) (lf 417827)) (node (lf 53332690001951) (lf 8117234003248553295886) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023743073) (lf 1062977066414997540) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 17044242358287) (lf 9371720695450234617886) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001394393243) (lf 135805256630308) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892455) (lf 9445732842930482954254) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 130857454665838) (lf 3277083) (lf 3277083))) (node (node (lf 11342749859) (lf 9298023799943902789678) (lf 11342749859) (lf 11342749859)) (node (lf 35738356162593) (lf 135805257089116) (lf 35738356162593) (lf 35738356162593)) (node (lf 9372026984762366017710) (lf 9445795896623801139220) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211615))) (node (node (node (lf 14161207443) (lf 131952938975276) (lf 14161207443) (lf 14161207443)) (node (lf 26941189316623) (lf 1112485874379390988) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568553951382) (lf 8117306059743079727116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727731888189) (lf 127557308776480) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 15944730714125) (lf 9371909843336049639448) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915996881045) (lf 806241100657721370) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699612319) (lf 6051252710184853962766) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358969537) (lf 1071971072335527984) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122608365592731) (lf 7084387486198430908456) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221977629) (lf 135805256728624) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117024664621465768) (lf 6936696429023057936404) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457321) (lf 1153049062854885470) (lf 3457321) (lf 3457321))) (node (node (lf 15503515783) (lf 9298023803242437673012) (lf 15503515783) (lf 15503515783)) (node (lf 106115557105825) (lf 1153043562411065438) (lf 106115557105825) (lf 106115557105825)) (node (lf 141303419363537) (lf 8707601877799440515098) (lf 141303419363537) (lf 141303419363537)) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 10920724719606218145828) (lf 9150548929844295155764) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197695649) (lf 130857454428270) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057856689) (lf 8191147086930162090010) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182728842672787832836) (lf 102266258800686) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702695) (lf 135803645820940) (lf 11879702695) (lf 11879702695)) (node (lf 6510272537) (lf 9445471633052583362572) (lf 6510272537) (lf 6510272537)) (node (lf 68727329235005) (lf 1044956070567182368) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569883) (lf 6862900449926877265948) (lf 51131384569883) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 114359545028634) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918370892693662) (lf 8191075022739054264334) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224751841) (lf 8781641067768174051376) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8191210140627843104918) (lf 9371810772940340330536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33538661785629) (lf 1112519961656279088) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040960235) (lf 8707583860102396117012) (lf 16040960235) (lf 16040960235)) (node (lf 3260721) (lf 1153051262549229676) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1171591) (lf 85772107743256) (lf 1171591) (lf 1171591)) (node (lf 11745468579) (lf 9150593972437638709312) (lf 11745468579) (lf 11745468579)) (node (lf 1486246157188972554) (lf 6493893502061884063756) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2023651) (lf 1071971070859132954) (lf 2023651) (lf 2023651))) (node (node (lf 10268893331) (lf 138550948364346) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 1112473779885522958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832853147) (lf 990906276626792460) (lf 14832853147) (lf 14832853147)) (node (lf 1153060608667254972) (lf 8117360116132747804708) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 103914386186389) (lf 7084360458003596869660) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515577) (lf 1112492472791433248) (lf 1515577) (lf 1515577)) (node (lf 141302345490641) (lf 8117360104038119899150) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195139) (lf 1071971073140834364) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454621) (lf 8855301941074556616748) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905906333) (lf 1153024867290284083) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175177963) (lf 8781442893991406600212) (lf 16175177963) (lf 16175177963)) (lf 3309885))) (node (node (node (lf 1206988890263601156) (lf 117658213859356) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477755949) (lf 8855473100950141190230) (lf 59927477755949) (lf 59927477755949)) (node (lf 14966972559) (lf 8191020978444014092300) (lf 14966972559) (lf 14966972559)) (node (lf 974935) (lf 9445804907121590779930) (lf 974935) (lf 974935))) (node (node (lf 10805780629) (lf 136354475212896) (lf 10805780629) (lf 10805780629)) (node (lf 106114751766697) (lf 1062947927880466446) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101305051) (lf 1071984264059142156) (lf 15101305051) (lf 15101305051)) (node (lf 9445881521099733975230) (lf 1062963872275464228) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117288054694580748428) (lf 9298167905236374257692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416524441) (lf 1153019921635999776) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 1062963870799069198) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 9445804925813288452156) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 9372062976718496792620) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 130855843250227) (lf 12953575599) (lf 12953575599)) (node (lf 110621361578709332299202606) (lf 1044956069761875988) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3227987))) (node (node (node (lf 113260302033030) (lf 105564391079976) (lf 113260302033030) (lf 113260302033030)) (node (lf 103915728511141) (lf 9372081032898448162936) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 6936696424625011425292) (lf 14698569875) (lf 14698569875)) (node (lf 17114833147) (lf 8781442900588476366880) (lf 17114833147) (lf 17114833147))) (node (node (lf 120409073901723) (lf 8264843990133075312664) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466515) (lf 990890334245060628) (lf 1466515) (lf 1466515)) (node (lf 105784551419033653416149022) (lf 9445399576558056931342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889525345) (lf 936852088397725744) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88521357615247) (lf 8855401012569777553438) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 846775148047990832) (lf 1548349) (lf 1548349)) (node (lf 1108016365787996386) (lf 9445795893325266255886) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3244321) (lf 1044957174105358428) (lf 3244321) (lf 3244321))) (node (node (lf 810742502202319010) (lf 9298167915131978907694) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 70922862469153) (lf 1071977665580089436) (lf 70922862469153) (lf 70922862469153)) (node (lf 1974385) (lf 936836693758312474) (lf 1974385) (lf 1974385)) (lf 3539303)))) (node (node (node (node (lf 9518673074317735018500) (lf 3219847) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11879653543) (lf 9298194940028278063156) (lf 11879653543) (lf 11879653543)) (node (lf 9445602264933595545760) (lf 1071986465699643500) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419314385) (lf 9445525683944693301274) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182836931263069331460) (lf 126455514972206) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 97318524477583) (lf 1112511163147206668) (lf 97318524477583) (lf 97318524477583)) (node (lf 991329) (lf 8191147079233580695564) (lf 991329) (lf 991329)) (node (lf 141304224768237) (lf 1044957170078826528) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 33537319477261) (lf 8486213928416270598172) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515671) (lf 999897533902471194) (lf 1515671) (lf 1515671)) (node (lf 70925010329693) (lf 9445453619753585475598) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224555201) (lf 8781650074967428808752) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1318945) (lf 9150368781461153497132) (lf 1318945) (lf 1318945)) (node (lf 95509714816837451367415836) (lf 114361827221564) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040943843) (lf 6936714443421567451156) (lf 16040943843) (lf 16040943843)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (node (lf 15772115117) (lf 9371981922920320254016) (lf 15772115117) (lf 15772115117)) (node (lf 15705260238) (lf 8190993956846249820172) (lf 15705260238) (lf 15705260238)) (node (lf 2056403) (lf 8707854079378573721626) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 131954281152576) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688745) (lf 806241099852414990) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569883) (lf 1071971069919608844) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634616894) (lf 8781442902787499622436) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121508719730843) (lf 9150395794262824747036) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 135803645984800) (lf 8120639541) (lf 8120639541)) (node (lf 123709890896033) (lf 8781442890692871716878) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 8707854098070271393852) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671624773784) (lf 8265105209906579554348) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401632412) (lf 120960239165532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16980484269) (lf 8191201126827155750932) (lf 16980484269) (lf 16980484269)) (lf 3408193))) (node (node (node (lf 1278093) (lf 136349911810076) (lf 1278093) (lf 1278093)) (node (lf 59926403915789) (lf 9372026971011221946454) (lf 59926403915789) (lf 59926403915789)) (node (lf 131956429430990) (lf 5903651734897633214476) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023639) (lf 8117306070738196004896) (lf 2023639) (lf 2023639))) (node (node (lf 828750302635278484) (lf 138553901154406) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080961229026328744) (lf 1112519959374577678) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101304989) (lf 9445804899425009385484) (lf 15101304989) (lf 15101304989)) (node (lf 70927023841401) (lf 1044956070835617828) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8117414157133615890572) (lf 9372026939125384740892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1531963) (lf 114361223118884) (lf 1531963) (lf 1531963)) (node (lf 1941731) (lf 1044956069359222798) (lf 1941731) (lf 1941731)) (node (lf 3227925) (lf 1071977671552778332) (lf 3227925) (lf 3227925))) (node (node (lf 29139809902597) (lf 7896017207143898185774) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819325087) (lf 140751448047667) (lf 12819325087) (lf 12819325087)) (node (lf 132507192058031) (lf 1044957169273520148) (lf 132507192058031) (lf 132507192058031)) (lf 3178845))) (node (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 806229005090111500) (lf 130304007577741) (lf 130304007577741)) (node (lf 1810581) (lf 1044923083875680268) (lf 1810581) (lf 1810581)) (node (lf 17114816747) (lf 8191201133424225517600) (lf 17114816747) (lf 17114816747))) (node (node (lf 981886983818403986) (lf 7895981166252251250712) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538661720085) (lf 1071938082557026324) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202833862875) (lf 936833394418073614) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926621089857) (lf 8707709976285125509168) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606352326807) (lf 6641611585233067819048) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311931) (lf 114361021423664) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145191) (lf 6936669407425293664276) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 1062977070173093980) (lf 3178789) (lf 3178789))) (node (node (lf 11745435815) (lf 9298276001523035996206) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 127558248456286) (lf 106115691421873) (lf 106115691421873)) (node (lf 70926084186161) (lf 8707583863400931000346) (lf 70926084186161) (lf 70926084186161)) (lf 3260781)))) (node (node (node (node (lf 10872832134) (lf 3539325) (lf 10872832134) (lf 10872832134)) (node (lf 128104984289445) (lf 9298023806540972556346) (lf 128104984289445) (lf 128104984289445)) (node (lf 712783) (lf 1153057310131617900) (lf 712783) (lf 712783)) (node (lf 9445818464107210014928) (lf 1044938477978222618) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147925139) (lf 102266661453876) (lf 12147925139) (lf 12147925139)) (node (lf 131403519221903) (lf 1112518859728715788) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794139) (lf 9445525676248111906828) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 1062977066146562080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 7084324429206577840156) (lf 51129237020685) (lf 51129237020685)) (node (lf 1466519) (lf 1071941381091909658) (lf 1466519) (lf 1466519)) (node (lf 70925010329633) (lf 8117306060842591354894) (lf 70925010329633) (lf 70925010329633)) (node (lf 141303419248833) (lf 1153049059767877680) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10625756967207516225564) (lf 7084360466799689891884) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399599773) (lf 1112510066856788028) (lf 103916399599773) (lf 103916399599773)) (node (lf 2056427) (lf 8707601874500905631764) (lf 2056427) (lf 2056427)) (lf 3424567))) (node (node (node (lf 1376390) (lf 136349643374616) (lf 1376390) (lf 1376390)) (node (lf 128655344124076) (lf 9298276011418640646208) (lf 128655344124076) (lf 128655344124076)) (node (lf 647183) (lf 9445372553860781031436) (lf 647183) (lf 647183)) (node (lf 1728691) (lf 8707863086577828479002) (lf 1728691) (lf 1728691))) (node (node (lf 14429642887) (lf 123159664394326) (lf 14429642887) (lf 14429642887)) (node (lf 91882494649641645491191848) (lf 135803645837326) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 68725987057755) (lf 8707854071681992327180) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304358887647) (lf 8191201135623248773156) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103914654638221) (lf 8265006121918684200988) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639529) (lf 1112511164489383968) (lf 8120639529) (lf 8120639529)) (node (lf 1013431976714698912) (lf 8191201123528620867598) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244301) (lf 8707863105269526151228) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 9371909854331165917228) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 122059750301790) (lf 4362592303) (lf 4362592303)) (node (lf 69826572574823) (lf 9445579723841686962196) (lf 69826572574823) (lf 69826572574823)) (lf 3211591))) (node (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (node (lf 11879686285) (lf 9298240000213807661152) (lf 11879686285) (lf 11879686285)) (node (lf 16107962577) (lf 936833394283855884) (lf 16107962577) (lf 16107962577)) (node (lf 140754200477928) (lf 8781388857392947822624) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 85232590831888008332066826) (lf 138555109113976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466419) (lf 806232304161914900) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 6493920524759159963662) (lf 1826911) (lf 1826911)) (node (lf 70927023808625) (lf 1044957170347261988) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 18144022421519) (lf 6420241643651337650206) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001528627387) (lf 127554355093540) (lf 138001528627387) (lf 138001528627387)) (node (lf 1908901) (lf 1044957168870866958) (lf 1908901) (lf 1908901)) (node (lf 3162395) (lf 1071978771064406110) (lf 3162395) (lf 3162395))) (node (node (lf 10773132750418740527108) (lf 9150422825756193669166) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325151) (lf 999920075568562268) (lf 17114325151) (lf 17114325151)) (node (lf 140203773452463) (lf 1071984264596013076) (lf 140203773452463) (lf 140203773452463)) (lf 3293533))) (node (node (node (lf 10134659219) (lf 105564659515436) (lf 10134659219) (lf 10134659219)) (node (lf 130304812884109) (lf 806234502648332300) (lf 130304812884109) (lf 130304812884109)) (node (lf 712727) (lf 6493992581253686394892) (lf 712727) (lf 712727)) (node (lf 9372081034554964132026) (lf 9445579730438756728864) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18143888236557) (lf 8265105198911463276568) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916265447589) (lf 806232304564568090) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202833862863) (lf 8707556835206096961550) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304359002361) (lf 999913478297468976) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 87421577519247) (lf 6862999535715749363752) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 999897535378866224) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175145129) (lf 8707556838504631844884) (lf 16175145129) (lf 16175145129)) (node (lf 3309861) (lf 9445804943405474496604) (lf 3309861) (lf 3309861))) (node (node (lf 15503515811) (lf 7896071253637961613364) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744801) (lf 1071978764487606323) (lf 141300197744801) (lf 141300197744801)) (node (lf 141303419363561) (lf 936838892781600794) (lf 141303419363561) (lf 141303419363561)) (lf 3211631)))) (node (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 9150548936441364922432) (lf 128105521225897) (lf 128105521225897)) (node (lf 745551) (lf 5460875833932270125068) (lf 745551) (lf 745551)) (node (lf 9445818464106941382832) (lf 990906277566316570) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12147990677) (lf 138550545711156) (lf 12147990677) (lf 12147990677)) (node (lf 16040583343) (lf 1153019920293822476) (lf 16040583343) (lf 16040583343)) (node (lf 6376087579) (lf 1044938477038698508) (lf 6376087579) (lf 6376087579)) (node (lf 1153060609606910172) (lf 9445795903220870905888) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88521223397517) (lf 9150359765465805717532) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 1112479278651703328) (lf 1368215) (lf 1368215)) (node (lf 8657838113) (lf 8781388847497343172622) (lf 8657838113) (lf 8657838113)) (node (lf 9482770506746634698944) (lf 990906279848017980) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 106113677910169) (lf 9297969755648862617644) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557073053) (lf 1062952878165819452) (lf 106115557073053) (lf 106115557073053)) (node (lf 1639371844329750572) (lf 8117360107336654782484) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3522875))) (node (node (node (lf 122891) (lf 95667980976156) (lf 122891) (lf 122891)) (node (lf 33538393350181) (lf 8855446079352376918102) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966989007) (lf 6493920523659648335884) (lf 14966989007) (lf 14966989007)) (node (lf 8389566517) (lf 1071984264998666266) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797333) (lf 138552827412566) (lf 2214797333) (lf 2214797333)) (node (lf 11216124835161333661736) (lf 1112511163281424398) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1567305453124927516) (lf 8707863078881247084556) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 140204578824383) (lf 9445579732637779984420) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 121506572181645) (lf 8265105201110486532124) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622837) (lf 1112518861070893088) (lf 16711622837) (lf 16711622837)) (node (lf 6913024035) (lf 9445579720543152078862) (lf 6913024035) (lf 6913024035)) (node (lf 3162383) (lf 1071984267280367676) (lf 3162383) (lf 3162383))) (node (node (lf 1351843) (lf 9150666019036560490540) (lf 1351843) (lf 1351843)) (node (lf 8523341883) (lf 129756331606067) (lf 8523341883) (lf 8523341883)) (node (lf 69826438324271) (lf 1062963871201722388) (lf 69826438324271) (lf 69826438324271)) (lf 3195211))) (node (node (node (lf 9961593105864873598986) (lf 136350046027806) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15906218149) (lf 9372081019704308629600) (lf 15906218149) (lf 15906218149)) (node (lf 1794259) (lf 8707556834106585333772) (lf 1794259) (lf 1794259)) (node (lf 1153058410315186360) (lf 8117360113933724549152) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 102815008792731) (lf 6346382606463792283672) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 846775146168942612) (lf 417811) (lf 417811)) (node (lf 69825498701855) (lf 8191020979543525720078) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023743041) (lf 1071984265669754916) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 34636696870927) (lf 7896017198347805163550) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325083) (lf 1062947929356861476) (lf 12819325083) (lf 12819325083)) (node (lf 7449927779) (lf 1062977064938602510) (lf 7449927779) (lf 7449927779)) (node (lf 3293467) (lf 140753059315840) (lf 3293467) (lf 3293467))) (node (node (lf 12148056227) (lf 8265105211006091182126) (lf 12148056227) (lf 12148056227)) (node (lf 35738222010401) (lf 1062970470351863900) (lf 35738222010401) (lf 35738222010401)) (node (lf 8855513644349823500462) (lf 9445804903823055896596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277151))) (node (node (node (lf 14161240211) (lf 136350985551916) (lf 14161240211) (lf 14161240211)) (node (lf 34637904994319) (lf 846775145632071692) (lf 34637904994319) (lf 34637904994319)) (node (lf 135254360342678) (lf 8191093036038052151308) (lf 135254360342678) (lf 135254360342678)) (node (lf 70926889492573) (lf 1062963872007028768) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025429) (lf 9150593950447406153752) (lf 33537051025429) (lf 33537051025429)) (node (lf 846777897163571364) (lf 1112485875318915098) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9371954918371161194702) (lf 6493974567954688507918) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358904033) (lf 1153035865628344368) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 122606218043535) (lf 9297996775047603634216) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 1062947930162167856) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925227) (lf 936836693355659284) (lf 1925227) (lf 1925227)) (node (lf 3522857) (lf 8781713150650979549278) (lf 3522857) (lf 3522857))) (node (node (lf 8486285992611741450374) (lf 9371810779537410097204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728433) (lf 1153057309192093790) (lf 141300197728433) (lf 141300197728433)) (node (lf 141303419363505) (lf 8781388854094412939290) (lf 141303419363505) (lf 141303419363505)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 1333096278779019300) (lf 9298122882434240004148) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 141300197630113) (lf 135805659840622) (lf 141300197630113) (lf 141300197630113)) (node (lf 141303419347153) (lf 1044931880908357658) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182836931263069331474) (lf 105564793733166) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12819243183) (lf 990890333708189708) (lf 12819243183) (lf 12819243183)) (node (lf 991319) (lf 6936768482219049484300) (lf 991319) (lf 991319)) (node (lf 68726792364093) (lf 8707854082677108604960) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143888187405) (lf 7084261378811794538524) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515699) (lf 135803645935642) (lf 1515699) (lf 1515699)) (node (lf 9371950412022486253726) (lf 1044923084009897998) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751809) (lf 9445723854422925869104) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8191210140627843104910) (lf 8265105207707556298792) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 1153019922709741616) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726115) (lf 8781370836397368541204) (lf 15906726115) (lf 15906726115)) (node (lf 3309873) (lf 9445804952201567518828) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 86871619387416) (lf 1237127) (lf 1237127)) (node (lf 12550791341) (lf 9298167925027583557696) (lf 12550791341) (lf 12550791341)) (node (lf 1794255) (lf 6936615359831718608908) (lf 1794255) (lf 1794255)) (node (lf 2023635) (lf 1153035864151949338) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 117660629778496) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 806232303759261710) (lf 1450033) (lf 1450033)) (node (lf 14967070931) (lf 999913475881549836) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 8191147092427720228900) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230805) (lf 7896017197248293535772) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543157) (lf 114359947124768) (lf 4362543157) (lf 4362543157)) (node (lf 123710025113761) (lf 8191147080333092323342) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227907) (lf 1153035866433650748) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454617) (lf 9150449846254446313516) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084401006900703232156) (lf 1153024870713393212) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16980517101) (lf 9445525680646158417940) (lf 16980517101) (lf 16980517101)) (lf 3326269))) (node (node (node (lf 1206988891270258698) (lf 123155772080156) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 9150621006130030886998) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714383) (lf 1044916486805815308) (lf 16040714383) (lf 16040714383)) (node (lf 2040055) (lf 6493992592248802672672) (lf 2040055) (lf 2040055))) (node (node (lf 101715631349909) (lf 138553498501216) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030833321) (lf 1062927585371848718) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980353243) (lf 1153049057351958540) (lf 16980353243) (lf 16980353243)) (node (lf 9445881518900173848766) (lf 1071971071530221604) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8117414157133615939732) (lf 9371954881531346681884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622825) (lf 806241101328810020) (lf 16711622825) (lf 16711622825)) (node (lf 15906709731) (lf 1071971070053826574) (lf 15906709731) (lf 15906709731)) (node (lf 3326223) (lf 999920077514719324) (lf 3326223) (lf 3326223))) (node (node (lf 29139809902627) (lf 9372080991117006307372) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575583) (lf 130855843815534) (lf 12953575583) (lf 12953575583)) (node (lf 132507192090855) (lf 8707854076080038838292) (lf 132507192090855) (lf 132507192090855)) (lf 3342675))) (node (node (node (lf 113261375774854) (lf 117659019165736) (lf 113261375774854) (lf 113261375774854)) (node (lf 97318390243469) (lf 135805658841139) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810643) (lf 936836692818788364) (lf 1810643) (lf 1810643)) (node (lf 16980599019) (lf 9445525687243228184608) (lf 16980599019) (lf 16980599019))) (node (node (lf 837756402579759250) (lf 8855139800492854706200) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 127555362521108) (lf 1482805) (lf 1482805)) (node (lf 105785658228184424664121374) (lf 5903651735997144842254) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889525313) (lf 8117414165925346115632) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 105014166282395) (lf 9150548917749667250206) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026805) (lf 1112492473865175088) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076870068535266394278) (lf 9445804900524521013262) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277089) (lf 8707863122861712195676) (lf 3277089) (lf 3277089))) (node (node (lf 3154452519) (lf 9371954891426951331886) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 1112519964609069148) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70926084202605) (lf 8117288053041151606810) (lf 70926084202605) (lf 70926084202605)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 9298276004821570879540) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595480224) (lf 1071986461673111660) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141303419314353) (lf 936852086921330714) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 99516071190675) (lf 131953073193006) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221927) (lf 127555362455564) (lf 131403519221927) (lf 131403519221927)) (node (lf 794649) (lf 1044931879968833548) (lf 794649) (lf 794649)) (node (lf 141304224768221) (lf 8707863089876363362336) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51129505521677) (lf 9297870667660967264284) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023609) (lf 127555362570266) (lf 2023609) (lf 2023609)) (node (lf 53332690051105) (lf 6493992582353198022670) (lf 53332690051105) (lf 53332690051105)) (node (lf 141303956250849) (lf 9445732861622180626480) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10625612834976808796184) (lf 9297942734051098345516) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899516968988) (lf 114361826730044) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16846282987) (lf 936838892378947604) (lf 16846282987) (lf 16846282987)) (lf 3473717))) (node (node (node (lf 11342651527) (lf 123155503644696) (lf 11342651527) (lf 11342651527)) (node (lf 12550791331) (lf 9150666030031676768320) (lf 12550791331) (lf 12550791331)) (node (lf 1695823) (lf 1044913188270882828) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 8781641055673546145818) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 136352327729216) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446959) (lf 1112485874513608718) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846119067) (lf 1153035863212425228) (lf 16846119067) (lf 16846119067)) (node (lf 141304358985967) (lf 9445525689442251440164) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521223348365) (lf 9297969746852769595420) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543145) (lf 990890335050367008) (lf 4362543145) (lf 4362543145)) (node (lf 141302345474209) (lf 9445525677347623534606) (lf 141302345474209) (lf 141302345474209)) (node (lf 3383707) (lf 8781641074365243818044) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079196) (lf 8855401020266358947884) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298010295745849426076) (lf 135804451684444) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135039063399415980) (lf 1044938477575569428) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440961))) (node (node (node (lf 1409165) (lf 138548935098396) (lf 1409165) (lf 1409165)) (node (lf 59927477723149) (lf 9372062999808240975958) (lf 59927477723149) (lf 59927477723149)) (node (lf 15034097870) (lf 6051225687487578062860) (lf 15034097870) (lf 15034097870)) (node (lf 2039929) (lf 8191093047033168429088) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880044) (lf 1153019920428040206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103322218653) (lf 5682263785514463297550) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841393) (lf 8707854084876131860516) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1302559) (lf 9298275991627431346204) (lf 1302559) (lf 1302559)) (node (lf 11585104751533025091634) (lf 135803646017572) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15906660517) (lf 8707854072781503954958) (lf 15906660517) (lf 15906660517)) (node (lf 3277077) (lf 1153042464845594716) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 9150395804158429397038) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 140751448465536) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735759) (lf 8707863083279293595668) (lf 140203907735759) (lf 140203907735759)) (lf 3195229))) (node (node (node (lf 1812111379) (lf 95669054717996) (lf 1812111379) (lf 1812111379)) (node (lf 103915460010125) (lf 1112473779751305228) (lf 103915460010125) (lf 103915460010125)) (node (lf 14765670548) (lf 8707583855704349605900) (lf 14765670548) (lf 14765670548)) (node (lf 17114816731) (lf 1044938478380875808) (lf 17114816731) (lf 17114816731))) (node (node (lf 981886983952621714) (lf 8855211858086892765208) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 64324987297813) (lf 1071955127537877012) (lf 64324987297813) (lf 64324987297813)) (node (lf 123710025195679) (lf 8117261024846317568014) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926620958785) (lf 8781496952580097933360) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 105014166282383) (lf 7084333443002902364200) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 135803646115888) (lf 33539064504365) (lf 33539064504365)) (node (lf 16712016103) (lf 936833394820726804) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 1071984269427851356) (lf 3195173) (lf 3195173))) (node (node (lf 11342766215) (lf 7084387492795500675124) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421857) (lf 135805257105502) (lf 106115691421857) (lf 106115691421857)) (node (lf 141303419363565) (lf 8781370839695903424538) (lf 141303419363565) (lf 141303419363565)) (lf 3309933)))) (node (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 12416524453) (lf 9371810782835944980538) (lf 12416524453) (lf 12416524453)) (node (lf 843863) (lf 1153052355081388083) (lf 843863) (lf 843863)) (node (lf 9445818464107210014896) (lf 8707709964190497603610) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745419407) (lf 1071933684510515212) (lf 11745419407) (lf 11745419407)) (node (lf 6376104027) (lf 936852085981806604) (lf 6376104027) (lf 6376104027)) (node (lf 141304224653501) (lf 1071984265401319456) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569877) (lf 7895981168451274506268) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564839) (lf 1071955127940530202) (lf 1564839) (lf 1564839)) (node (lf 8657838173) (lf 8191093037137563779086) (lf 8657838173) (lf 8657838173)) (node (lf 9482770506747171700960) (lf 8781713125362212110384) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10625756967207516225560) (lf 7896017206044386557996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100906021037) (lf 999902483382517820) (lf 139100906021037) (lf 139100906021037)) (node (lf 1941613) (lf 8781388850795878055956) (lf 1941613) (lf 1941613)) (lf 3522871))) (node (node (node (lf 11275534470) (lf 86871887822876) (lf 11275534470) (lf 11275534470)) (node (lf 128655344107682) (lf 9372062987713613070400) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449862223) (lf 5682263784414951669772) (lf 7449862223) (lf 7449862223)) (node (lf 1126035161941164210) (lf 8781650062872800903194) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7895918115861830975622) (lf 126458199326806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914795126824) (lf 990890333842407438) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725718605853) (lf 8781641047976964751372) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358887615) (lf 1044938478649311268) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506840682637) (lf 8486367050803601473564) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 127555362619424) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564941984) (lf 1044938477172916238) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260685) (lf 8781650081564498575420) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 8855446056262632734764) (lf 2617548835) (lf 2617548835)) (node (lf 4362592287) (lf 135804585902174) (lf 4362592287) (lf 4362592287)) (node (lf 62129856897071) (lf 990906277163663380) (lf 62129856897071) (lf 62129856897071)) (lf 3227975))) (node (node (node (lf 9961448981879698046982) (lf 123155906297886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906250925) (lf 9372026976508780085344) (lf 15906250925) (lf 15906250925)) (node (lf 1728595) (lf 8117261023746805940236) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186360) (lf 9445471644047699640352) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590957989897477251082) (lf 139654620758136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 434227) (lf 806234503185203220) (lf 434227) (lf 434227)) (node (lf 53332690034775) (lf 6936642382528994508814) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023808609) (lf 8707863092075386617892) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 34636831121423) (lf 7895981169550786134046) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685107355) (lf 127555362652196) (lf 12685107355) (lf 12685107355)) (node (lf 1941669) (lf 8707863079980758712334) (lf 1941669) (lf 1941669)) (node (lf 3195163) (lf 1153043564357222494) (lf 3195163) (lf 3195163))) (node (node (lf 10773132750418941878276) (lf 9297996778346138517550) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 9371810785588751483038) (lf 1112511168515915868) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143362735) (lf 1153049057888829460) (lf 131407143362735) (lf 131407143362735)) (lf 3342685))) (node (node (node (lf 10403094675) (lf 117659287601196) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 1112479277309526028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376054867) (lf 6936714439023520940044) (lf 6376054867) (lf 6376054867)) (node (lf 2072701) (lf 990906277968969760) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477275) (lf 8855401009271242670104) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916265447573) (lf 1112477079225761818) (lf 103916265447573) (lf 103916265447573)) (node (lf 140202833862815) (lf 8781343811501069385742) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304359002305) (lf 127557308907568) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 105014032031887) (lf 7084360464600666636328) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 1112511165563125808) (lf 68723570860077) (lf 68723570860077)) (node (lf 16712016041) (lf 8781343814799604269076) (lf 16712016041) (lf 16712016041)) (node (lf 3375401) (lf 1062977070307311710) (lf 3375401) (lf 3375401))) (node (node (lf 11745419399) (lf 8265006135112823734324) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171361) (lf 1071978769118249054) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507192074449) (lf 8117306067439661121562) (lf 132507192074449) (lf 132507192074449)) (lf 3285391)))) (node (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 15637815465) (lf 9298122889031309770816) (lf 15637815465) (lf 15637815465)) (node (lf 876623) (lf 5682236762817187397644) (lf 876623) (lf 876623)) (node (lf 9445818463007429755056) (lf 999913476821073946) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 810733705035423890) (lf 105565599039546) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040452239) (lf 1153057303689166860) (lf 16040452239) (lf 16040452239)) (node (lf 14967087323) (lf 8707709956493916209164) (lf 14967087323) (lf 14967087323)) (node (lf 1153060609606910140) (lf 9445804910420125663264) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103914654638235) (lf 9297933718055750565916) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023591) (lf 806241101060374560) (lf 2023591) (lf 2023591)) (node (lf 123710025212113) (lf 9445471634152094990350) (lf 123710025212113) (lf 123710025212113)) (node (lf 9482770504547611443392) (lf 999913479102775356) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 123705863954585) (lf 7084387488397454164012) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472877) (lf 1112518862949941308) (lf 139101174472877) (lf 139101174472877)) (node (lf 13429788193594314407980) (lf 8191147083631627206676) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178813))) (node (node (node (lf 221195) (lf 98966515908636) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 9150593984532266614870) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 6936642381429482881036) (lf 16040730831) (lf 16040730831)) (node (lf 991351) (lf 1153049058291482650) (lf 991351) (lf 991351))) (node (node (lf 88520954929301) (lf 139652339056726) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 127555362471950) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861148) (lf 8781650055176219508748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140203773386943) (lf 990906278237405220) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121508719730837) (lf 8855401011470265925660) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526441) (lf 1071944679626792992) (lf 12953526441) (lf 12953526441)) (node (lf 1892579) (lf 990906276761010190) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 1153049060573184060) (lf 3211535) (lf 3211535))) (node (node (lf 1368227) (lf 9298239971626505338924) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 129756332187756) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 1071971070456479764) (lf 69826438291503) (lf 69826438291503)) (lf 3260747))) (node (node (node (lf 81605370723245044522893318) (lf 138549069316126) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12684992653) (lf 9298276037806919712880) (lf 12684992653) (lf 12684992653)) (node (lf 1728659) (lf 8781343810401557757964) (lf 1728659) (lf 1728659)) (node (lf 8523849851) (lf 8191147090228696973344) (lf 8523849851) (lf 8523849851))) (node (node (lf 102814874558611) (lf 6641530511643681980440) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482931) (lf 1112492471986126868) (lf 1482931) (lf 1482931)) (node (lf 69825364451359) (lf 1044916486940033038) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023611969) (lf 1153049058962571300) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 52228882915343) (lf 7896071241543333707806) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845889723) (lf 1112518861339328548) (lf 16845889723) (lf 16845889723)) (node (lf 7449927719) (lf 1071984264193359886) (lf 7449927719) (lf 7449927719)) (node (lf 3326235) (lf 1071986467645800556) (lf 3326235) (lf 3326235))) (node (node (lf 99517413531813) (lf 8855401021365870575662) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 1112518865097424988) (lf 35738221944865) (lf 35738221944865)) (node (lf 9372026984762365821102) (lf 6051252716781923729434) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3293535))) (node (node (node (lf 7748434236364146507923) (lf 138550008840236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 1112492471449255948) (lf 61026184060943) (lf 61026184060943)) (node (lf 135254830145686) (lf 1044925282898968588) (lf 135254830145686) (lf 135254830145686)) (node (lf 70926889492541) (lf 1071971071261786144) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069845) (lf 9150666008041444212760) (lf 51129237069845) (lf 51129237069845)) (node (lf 846777897163571348) (lf 846775146571595802) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8265145767599913156766) (lf 6936696425724523053070) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358904001) (lf 8191345257408394657840) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 122608365592719) (lf 7896071247040891846696) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221912093) (lf 1112518862144634928) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449976939) (lf 8117288049742616723476) (lf 7449976939) (lf 7449976939)) (node (lf 3440943) (lf 9445795937305731367006) (lf 3440943) (lf 3440943))) (node (node (lf 1384489) (lf 8265105214304626065460) (lf 1384489) (lf 1384489)) (node (lf 141300197728417) (lf 129757942800492) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507191877809) (lf 6936768489915630878746) (lf 132507191877809) (lf 132507191877809)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p42047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45562c6842ca2a7127c29086b522a313f4820c64d208116362c7858d0c6d453e1ef8194a29b1f843f7859ca29708e4008806aa293421c19186530e41451e0b890c4a28b0d3411c51439f1e08e28a0c0b9006d44fe0a78194a27b42f435a904309f944ee0088238a05b127c85e902d0a0544e61a68236a26f12ac0755135838608e284ac529212944ce21791288d7f1afc28151318196085c01c512f8c561a8a896c531225717ec22a51298a5a113a893c591224b17ec891c6b50bbd44862fd86b5217a1c7428186690d45447e252842ca23b127c860511b837a07924bec11d009925e64be836712f144662e5842ca22f1fa42cf511586821022889c50d097d4446210841d0fce1fbc40587e10eaa1ce406a80030091443e2cf910d8fda1fdc3e984c0a21714c4830504b8842107482550e390161d5487180d6a21310bc2275107818a00ca882c42f220705c4858510184f20f6415c50ff802242b287ec527089d43ee095804ca1f310ac11c50f78476013a87ac509089d43ce12d804ea1e30ae413c90ef804a019a876c4ab01dd43ae2928452a1d305e48594f93804a3e4a873c7f70f4543963d4873aa157108485550e3869a0a7c2c882390022019a870c0f10099432635a849f0a42432427e50df84b6014a86ec5f50d5e177a3b3c7f70ecd436e3c182b8a1b310bc86bc02520f54356405875501ae0a7c1a690998b2208e484c8234a1a720343e750d18bea433e2c885dea19b127c865c42f21814326234847ca18f00ac23e50c5853e01a2861c7ed1fbe12fa860c591085942f624f86b5217942fe24f90bd8a42140a85dc29f2173164480741378a4604dc24f850309a61aec34f50b7885e42c285ac111097d42ce03b900ca163009403250af804a01aa856c591047142ae0868046a15301dc853c4ab01d1429632686490a0d428e326864909f942860de80148acf0c4c3198566a13f0a54033509d86ae03aa84dc0f520da01bc823475b8fee1d6a84cc1bd04ed425e0de8238a12b1ad42815093a1060112848c2650591423e343824f023242362cf8f99008d422e2cf90898a0a1f52843c3f5080a0c8a842c2e505c60052841cf990b3d42060658032a0ff07fc01b507d8e42174438d507b853e019a83cc7e10f0d41de0b884fea0eb41d47a7850b1ead41d628885171e8d41ce8388211064541c6110906f819200da836c03b002e041c021506b806a00cc1a280cca0d305ac0b78322a0cf005c02490659f321672282c7e10fdd140628284270a01173e214842b09fd17262e785c90859418e057847aa04b19241e790248d8b19243624397872e19ac34f409785be025c19d82fea0c317ec229505f827204c4237505d98c6040c72e505b861a0c240c550598a46134a3e1c7c30849415e39f9055901a1fa232cc6470cb11eb63d682f2a0a70d2432c4819821e380a40bc30d061206023d5c7ab1032205a1f3c7ad07cd414624e815f01a9413e18c8410a09b0694207504b80de0352824c69b09a5411e06a90459f3a1cc2821c0b32083116c23e503f863a06023ccc8190f3140f60f88568a077312c81cc0f51aed40de0c382f2a06b17b42f58f5e8caf191c32b50338b4e1a72818c3c7082140be1e985dc8f23045c62b472d8e5a1e42179c2d705e51ff632486650d811dee3fe877a8b5716ac352430385be0c0a816c6650d3d201616f833705fd1e362d3869e830f1e34402418383060c640c3502b832240a63998d6d901a1d8a3ffcd6d020636aa397c72f0ffe1882813c53f0ad11eb63d6878d90261e32812c6710d891e4e397879306091de640387789ad3043c6b450238c5e0c8a810c6650c6d407e2b18322a03b19241e986c50d8e18bc1478322a03702dc1915019820603d46bf501785c21924338863685fb0b7c17e430185be0c02330c661069f0b641a750158cca1b0a809c58b201d404609981b2a01f06f4119474f8fee1d3a806c4a501d1402e32680ab08b611ea804c6a3200f18ac2ac4feb8c8e3faa1f5c3b507d63ebe1828faf0f553fa63238fe8a00b192c0fa85450acd104e316846e881f104c184840ea00728a452b86ed14b540065178a5f0da629827ffcc2d1a96046469a4ffd82d23fee03b80e89ff304dc0264ff7825e01327fac09900993fce20183f3064509ce139804e9fe30c5c2054fef827a013232ec3430cb91dfe3bf88070f293fb632383470cb9099e133804e9fd70d1c32d4fe98692196a7f3c2b71fcb1ccc40687829fc70a2c2ee4fe18e6e3f7e3fb87d29fbb117431b4fdb8b1610b27ecc58508593f5e0e186369fab031404f4fd38c16114a7e8c7e10ee93f3e25386369f9b0d4c0b380e69f9709fc02d4fc9888211427e3c4ab08593f1621e85369f2f00647cb80449f8710fc2fb8450808b00ec0224fc184c6013a02dc03d00b53efe12a804e9f7b0a240334fbb80223ee610f80349f6f00d40198fb5868a088a3d9c80b0f653ece2f4859c9f630c143c58faf90321e4a7d6c21300693eae011805a9f53086401a4fa78be23e9621f84509f471cc47d0c80b0e793e7e06183229f3b202c3aa4f9b8eae203439f4f998fde1f8439c4f9783a63e5639a877190061dc27c9c44100cd3e46214844e9f1f0f3c33883629f1b111c0354f8b868206840664a4783f215aa10ec1f10acd083e10e820f064519163218645148d3e26193836707cd) (ReplayFast.packedGroup 6 0x1a1c2cf87ed0fee1f4c3bf81791bca0414260477f80e639dc499877e926f0a7c2c8914a926703c408281171bca42a46be477f80e639dc2e3c41d09811066343910e80e701cc49d853900e61dfc284843512920f7c20c8d450b8e03c407b81091c4643a46de45c7886a351421790b1029e05e47f78e23179a36f220cc49f086610d421784192182351a20cc0730efe252420c85c702f23fbc8d345c7821203dc078849f086610bc8608e25216636fa20cc0730efe24ec153840f12920f7c24f8433085e432c858814f02f213cc5158939126610b420c85c7126d28ae284842f027a133c825867f1462287c21684190b8e28aa825cdc1179a389a4a4c49f086610bc8608e7e927701cc3bf84310a4239e449d81091fde36e249dc4310a4239e41ef84351a822edc2198f55054e24ec0a78949098a412a4a4c5210e2a1c4c1e38409061a0d040c2847f025624fc473848b1291412e2908bb71766142421791571cf210bc6dc8bcd1c3e04ac49c842d0b9643ba5e6d04b017a1d548af8192927710c421a90b71a811dfe2848435054e24ec290840f0efe30a46a28d011a9204341ef88430cfe133c458477f8a1224ec290842f21e20f7c5e68cab048604343bf90aa979b10cc284893b0a4243c41ef8435054e10bc20f8245215e053c0bc8bcd0cfe167c3f487ef101a1f843b187392156453c07b8c54a15f103c857913d01e2043407b810918aa42cc620513d853e432e7b1861b0cfe2f0649c84cf146124ee21a8431085e329c7a98d411cf2091c08683df23421dfe39c87330fc220343c387630572065413c814f215d01ce2198435086210bc3bf80731a8244746a34283886210d46a0849f0866432c6a3407385060a9c2078431085e107c0398f571ea639e433f83e1048a167c3f3880b0eaa42c40a7893b01e203dc084915d1c3e36e4252807700a60e5c076493b886210cc7aa842f2182129470f904b1b7204f4263893a80e701cc5e04bd1847608f485d8ec4978310cc8668f5e950710cc7af8bc3177e10bc8be4073893e0a9c2078a8300e52ef62198e25209636fa541c3df054e22b4865861a877710cc217867f17a63d8c5e7917c80e70914217841f1d0219fc1f0859f0fce1fa43f6880b101a1fdc3aa87830f4642c40a781791bca2cac15e82b900e603f42368d7c850710d420f83bb050630a46a28d011a92091c33f908321550eee218841f194e3d5c7a982470cfe420c8d04283886610d4217849f21e20f7c1418bbd178232ac12190ab0e721f843c382b904f242bc0a781790666388a141c3df086610d420f8245227a053c0bc8bcd0cfe167c3f387e90fda1fbc405880d0fee1f843aa87830f461ce485582bd05722a0c62a80f700e7079c2198435084210741c5838f05b20ca41dd80d500e60a0a5e6ccaf17a22f341998e26a27b09141ef82a7086610bc20f90af0a0609e489e867f0b3e436e3f4880d21b544f62078f63179e17448c650f1883e39f47408c67048a19fc2cf87ef0fc21ce484d80f10202044c6f290e91af9426e21080468eff10cc218842f21363d4c88e8f5e866703dc1ef8421083a090c85587390e621ccc3f0880b101a1e1c3aa876305720af406a80d7031e079c1dd807306660a0e182877f0505426e2198435086210bc20f82452136167c3f387ed10161fdc3aa87a3227a43c455a8ab31a82351c680849f0d6a42f41ef84fd029e02cc8648cd90212412c1c58ced069a04ac076807d22a943c687891a2a34b11a48b350f1883e09142cf87e9101a1e0c3f3880b0eaa43c48d251a781ee04246b750f187be10bc87851a5886610bc5968e7f217a053c0bc817d1bca43246be80fd209544f620f82452136167c3f787e10e7210d48d0913d185242ac68051a18862329c8558e78a27b091420f909b0b3e1fbc3f0873922a61fa44068783054e10bc89e90bd0d1e053c0bf817923420f7c85582b9150209e41b19098a343319c6f281012221454e2198e7f215632b289ec2450866468284dc433086a10c4217913d213619dc8a991a3886210cc86c8f54a2bb03c407b84d3094a387a8a1c06b0bbe00448a15153848a10cc217849f22a6134c73f80f1027a04ac1ef8dbf22ba389284dc433086a10c4217909b227b2ad46a08d47093e44f284dc677048a10cc218842f2342329c73c83df21561ce43f08787057209e4857814f0862329c73c8bb7176610cc7aa842f084210748be84a51c3e11b484d8db8a34310bc24f84d322a632b4078842f1cfe0f7c85587390e661f8440687870ec60ae413c90af029e467e0c7848f032946762fd919b885e11428ccc5190979465e05e83e5232b20ac01290b12327029c835519182f242a2880c71d2202177a8c7c2790571454e85e817d22a546364d28277053e16440de8239215e177c0bc8f8e8e9720343a5518b909601a40bc8148a3130c642045187899a01328c2c4670b19460e2179060a3034194023517f8e6e1d9c0cc517d88ce45528bdc6b522f313f4821c64d208545de05e8084a2eb17dc2265173816611f28b8c48f031d45be401874ca18f429427f806508b6431a8b6c593085945962ca9164a2d718dc8b4c1c30029459e21691658b2618da8b1c60d089945863aa915f90161d828aec42f2162053c825875510161e04878515b853e433a82cc49f20b1456601280348ed31ea43b4515788d2)) (q (ReplayFast.packedGroup 6 0x445c86c8f7ca22f01cc218843306662f0412291170a1244f486c8f68a22f450c153915d081e1a941ef911707be449c7b5515d885e114c12285fb22963da28abc0250061452e28c913ca28710bc7418e911d1e091489e850908a617ec28b8e92978310c421983331782450c078842f009a452c08680f7224231628a8c4d30cd646928a5c42f178203c421884330666450c0268c6b020244846f4514381e23a440869125809a32fa5e0c33300e610cc21a8431054e2f34295840f224a450c6ab8d051ab60f7c33f8d550bee2f028a1c431086a10cc153852b081e4364892c52b085e107c6ac8e911efa3e041ef82450cfe167c3f787e10e72426c65f8fef1ba202f48ca50d1878e43440c4436385c20f341b15121894a43025e6d10900e511f614f859122850cce0398433086a10bc19980f108fa147c5e6804d01e2438c890914a88fb11f45e6912521c2452e8a5810d022230aa8a5cd0302323082892c0f122420134871d0e3021a03dc0888c56a24312ac0bc80e9001e3e3614f8f8ca1c7438c08c81051899438e63481011bcd2f36078804d179a3a2408c8c70979b04340888cb688fb03c424f84d308fa40b48bd869f0d7645e2279c6bb22a111f624f80f109e6043407b810908fa2b2c5668cf719c601dc23480ed0cd6459a23ec49f08fa2f347f781791aed11f662f847d189513ce24f8d0b09e631c45e68fef02f2361c07e8dee89e703c408081131bde361c23ec1791ff50cce0398435054e0ccc279914b08fa1424292840f0d4a438c1ef91211aca353c3408a310bee3572890c509086a0914864913d146217dc6a650e39a12340c122913c88fb452c2798073066610d4153842f22ae0f7c23e840f0d4a44846b28d4f0d02438a890c6a5054e103c1ef90c9116111f635a9121224a0f14204830d061e164423e8fc7030111f62818501094e11f2892d1210bf61ad4892842b0b1e140c1e3840906861a8c38b51218bf61ad489086470e3d455e8a584f3066610d46848d03048a44f48ab85171a19455e8c18072a24317ec35a91210e3a1a8c31684a922e613f28a5d0d9066544f620f841d0d0e24ea88cc42f146244642758c0ea24f19fc45851178d0e22c2830c52520c1444645988a90dae22ba881c51b097d43d688c8068a1e30b841b150e38a36289a868c30d0811432633f86871aa541ce326847c97cb0a7c89347e98cfe1a1c74544f3a19a0cce0398433086a0a9c21787e921520ccc2798c11181a358c0bf817902fa00940268147089e114401a852520e6185a279c433054e2f941ef9109086613cc292840f0d4a438c607c415143d2f96122842f083e107474486870b3e1fb43fb87d321ea12fa199c14f0666302c74d8d631992303c0bc90c88667053c210841f048a43c4199817921a230ca199c245083e107420c8be517c232dc1998e2ea1e3053c20f8d0b18e23a240bc86871bde44442cf50d5901a19dc88b50cb8ece063a864c3331c811fa60398433086a107c20e90a921aa1fa46858d631aa20914343859f21961fb23f4c433085e10740348279009e08ec3f48e9b1ee6435c3c1880d0f9e432421786811f0e43a6292844e8fd3013c11d841f083a4424284852521c6167c3f487ed101a1fdc3c187d3097e435c74450e38cfe1a1c7ba50d787be0ae286ad0a9086610d4210841f216e30cc6b190d1a11e3542865c7f70fa6432628c84bea15301cc2178bd18a3e113a5e6c49f0a3e431a141c5950c6d04de08181151c1e42a46d44073826e01cc21784351a6210c48818f1e826f01cc2198435086210bc5e68ab51a82351c6a2813702d205b4676828301e203f40828cd91a7e4324291849f09a611a434f847d0d7613f2141c435048a107c20e8283219504de2198435179a351c2188d4100e610bc5e880f121a230a409b8d3f020a045c67690a919b143460788101022604646768cd9216634fa5e8c435179a351412284331a8e10c46a08073085e107c20e8bd1185204dc865c4191a7d430e06281aaa15f0f841c550ab84b6412e0de8236826f42f409b4bd1848a108420f8bd1211e34fa5e8c42f0842107c85e904b1a912f360398431179a2f44855817102ca387c7fc81051e8d42ae2178073179a3fe42198bd112fa43147a681051c492f460398bcd086610c42178421083e1074855814f02e205947aa8f531c3e3fe45e88f470d0e167c87187e6a15701cc5e68433085e01a414f8ff9083e10747af8f4d048a10625e6c07308622f3485b814f02e2059470f8bd1194e04041538421083a011c86a8730a11b1dfc14f906f8b2208d23c4c7a90f11412e33f908c97a309145e84bcd886610bc21891031ea928ae22d863680e701cc2198f25086a43646984949842e41ba49dd0c30b3d24ce1238421083e46023bfc277053e164484b40738862107c20e80730efe3d1c7a98e790d0e0444122910e8eff1dfc2198f5f086a43646a247a38d6a43423bfc073086a107c20e82450efe1e8c69f86870222443a3d1c7a302f224cc07b81111c3924ce21790d7048a10cc20f841d08323d323d1c3df048a10cc21a842f083e107449990b7156a34fc6a386870b3e1fa43f6880d0fee1e0c3d187d3071612fc1a685090a36352435a85030856463c2f185df047217d40e181bf0ad124ce07880f70212044470e90a91b6d1dfe1228073086a107c20e8e771a02) (q (ReplayFast.packedGroup 6 0xd4065800f218e059c80650c7804e431a866c3f105260b4239ec73d1a61431e0148322a18b15fc2e150bf8886127c29184fe8e7b1cf47724d8d837a335a39ec73d0e9b3fe464b473d88da008c01e8f21043e155401c80350172003c6c680430e621cd440588030e7a1d3402c8da9029e02140378e0f213704848064d8d802e00646c64f8f843e00e266bc591051608ca0bfc687097d03760bf8f23085e03742f284331e4a17b4793843119ae3c7a6b6c02d0542019a5dec409066e0d0404f4a838672027a49dc45d09611cee39d87a90fae13023e9c175064505fe0bf91a28f3f128431b47879f1e456a20ac4a522f90eee21884331ea905fe882817e866714a435c86b10d4645220bfc0dd02fe0eec219841506660f7c153840f219a1a9445843bb81ba05fc84d8d6d093e0eec541417f885e03742f28cd702fd1cce84485a08833052441d417f883210cc7a68e7f02220f7c0bf90b688430884191417f886605e40be817f1eb62f1c5e5842f004a43bc14b8323044200c40648341028e210a20cc419085e03742f28cd6883310cc06e842f1cfe3d7c20c80f101ee24ec71244198866091473f83df0fa6053c0bc842108323fbc6df8bbd0eaa202c3cf804f071e096c1768ec6883310cc73f83df085e454c39c87330fc220343c38763031e02e401291570832019a210c4330fa605e4712814f1eb609142108fef1b7e2ef403787551016013c3a4825b1d8e006c3bac2ed011510862198e7f07be108420e91530e721cc439987e1101620343ba87550ec6035c06a818f06e6002c00180b903aa3b1c10c91568f2f0c143d887968fa7091424f842f00d242fc3e99153227a013a3e9c73b0f521f4a85fc4331eb610bc85f806907a601940158bc7179600b419186530a42179433b8721067e1fba854c6a30e39426e34086871ec135b67a585ed1e9d335e35a915a8eaf20343ab4c0f981e04140888de4981f39dc07b8e1c97cb164c89a47cf9ada1f3a3f7c57b0a7e15aa3e9c41f0fe216822e3c73909e71f843f785a0883309e40ff82b2882b40d47b143339cfa17b474040dd885e107c2188435086601cc19980dd1a7634d469c84151a66106461390f720c234f433e859f0fda1fdc3e990e10b8d106621a833301ba10546998d39086234d42198d3b00e610bc20f841d048e106467f852720c234f433e859f0fda1fdc3e984f30a2e12fa279c0f1020604546758cd702d2430a20cc247085e108420f810f008e1ce43f087ef0b3e19f48308d3c882b03741998435086234d421990cd1a7503761998073086610c421780dd01e2106479b804d193610548998f290206384c0b290c4882b10c45cb8b9901e20a9c2178e6d020e03d40878dad1c263ca403b84a5201a03b40ba91510a5611fc79c840f07ca1054453441981ba03c41998073086610bc87e804d01e224ec20c84f3126524ee255817922f113ce24f851f20c2134c22990f50d3e05f42794419994239cc20c80f5093e147c70c8179218d24ce4998c6518a603e464c4933926603d40878e10926739ac0818de288333284797810f1ce503761998073086610c4217841f083a106479a8f3701ba43dc4998f291276442c79c867d221d24ee7948f3521ee10bc20f841d17ca14248ce893a97cb39b47948f35054e114c2fd86a51e72103c60749338862037421782a7009a3fbc7fc8dad1cda4424295904d232e3ce206ec43308623cdc79a841f083a326c12389331e52037488485090a6224ee79c867d127503767948f351936091c153842f083e426c39c87e10fde167c33e8f390bf6212c43d81490efe0a7c06e8068926710bc8948932979b2034399493388623cd464d824708663cdc2178e6d21361ccc4068763221214242958f3907ca44fc8624419866601cc21790a91266451c0398419066642a4499919b0bee2f3479d90f70a1224cc153842f20c2103c3528be5004a42c48778035006605fc0be82a1068a3ffc86c83e50cfa446286ccba717560c8a7ffcb93172a0c8a607c3e50a3619f45134be5883e10747ff4933885e43f42198f2f1e820a9c73991090a4a103c7a286a507ca19f4458441980e610bc87e90a9066601cc153842f083224cc6328c99193e2f9420786a519460f9433e851b144e303c27590c0926701cc19990a9083210bc49990d90bee3cea7ffce6b1ffe24ea86cc29f23153ffe73a867d1cd51066219842f083e3d046508f2f048e426c39c87e10fde167c33e90e91e890cce0398433086a10c4217833321b2449c6ab8d5908323ffc7fb8cdd022e03f46a5912119e13ffe0788abd157630b47ff8101022614b46788cdd094a01dc8a880ec883309142188435083e107489984191a9544961708f8ea1b30ccc0398433086210bc86c80f121fa449402690c5085e05948949166a24b03c48af9124a2f303a48b9c00f00c9459e8b38cb1020a31628b3c101023238a28afc0f10202044c08c8e371ba23da40b290b2a1b301cc199912721b1450e33786c4a1b310c421990d922854576343859ea29714c422a5143883e10747be8245226610647b4513d845210b27f2cfe50571449e217807321fa0cca88bc29b06452f062938454866710d421883331782445c6a58d571a0a0914088914aa22f2f041998431222e03c4893810d02220134658512781e23a0c08c804d18d5445e19984330862) (ReplayFast.packedGroup 6 0x94213844700c63c9430d82790afe1aa483b85c30fea1e5424e8e0f201a03ac831902514991fee408847d0ff6011400b90c31b511fee0dc8d3110223c8c3fd91979e4a45ee22390b08ff71ce428287e58afe16720dcc811231606e42b0c14f0e623e8429ec02300b106e640881b90e7e2f348c541b99022462c3fd8f1f0e7a3c8c398873522b63e743d98fab22f63c9478f82a708fa010401d8b8b04f209ec2c890990d7e383c806801300da08cc13b81c5004611cc393841b0a7a15840dc87e4a32b1284251918f8aa218da35fc34d0d7e127402c800701b546362b181fca31701148bdc0170ea91fee791847d10221cf43fd8f2521ab110c88e47fb893e148c2bf827f21aa140c35388130fea1fec5e68747008a000402d50d5a28e416486a873ea2b71cc47d087390ff200ec2bf827f1026017426f8728a28f110c792910984fe3eaa86ec15f0fb2419e0038058902715fc13f85c28d7f053c067815f224a3c7c291849f0886140a23ecf230242383c409847d083a10bc35f85ed048e17a4793917b1e4a053c3d48f1f087241868588d308d7f04840998da91dca1afc21a8d30a0a308ec16946bf9c1e20348a3901888fb204c2f281331b520484707806f002e03c4791803b205a01243988f9d20a217b42f48f271e4a14bc23e86bf1a6111f67078b8d2032111c23e505181e23c8c0998da9002e204c81680490e623e740908e0f00de3b9483090511a61418607881211c1e3c8c0998da9002e204c81680490e623e7403787d91e3e127c2918ee5171a2e448339061033605cc0b690bd80724256106821b0645418683084fea0cf03c479181331b52005c409902d00921cc477287b308e217945c68b910046106c2ad8f21043e15ec01c80cb220a1962830cf23171a2e442218f250bce44247935051a0320a2403480630852111400882391e3e0d3424e80d8a05b179411d824d048e3ac477281bd19ae3c942f38f271e42101c10a82d29027204c772807301e23c8c0998da9002e204402487310242383c01d902d1a6240648588445088e3c7c792849d208f15fc394502d902603c40998da9002e204402487311f3a0484707806f0fb23c7c291803b1b52005c707806f01e201243988ee51f3a1afe3ec8f1f093e3e840118fab0e46016413c827f036a053c35f8f24a033053c0b88803093a3c7a7c4c34d1043111c49b46bf88861afc85685030ce243c2409c0f11e4604cc6d48811054e1cf420f8806901b10bc034829510192046791823b049a091c7588ee50e7a06f466b880d88663c92405c4432059201e01d90669007005c82347f784a21fda400c44320c11fce2c790dc8fc3110c84a46bf88861afa3ecc03f20a1194607d90188ac3190c2b0463f8c7e1942356c6410d591aae32086aa81b700fc06d40d3807e034a06cc03f01b1035e01f80d681ab00fc06a405d807a0172178c2d705e1015e01e805680bf00f402f4059807a01623e5c3b31f11010e01d8042808f00ec0234049807601223d8c44722b51ea622190bc83731ec40dc479d8f621e723bec7b10ef90c1640383048e571ea439547a78f521e9a3afc7a90ebd1d4e3d487528e8f1ea43a34795901a1e52392c80d0e491dbe406876e8f8f204c40847c58fc220823d2c7e10f491eee40187ba8e4f200c39347c190061f2a3dbc8030f6d1ca640587288e47202c39147bf90161fca3dec80b0fb11886400862088b31f1c22c47bb8f8a1162212c7bf08491e563de84248ed71f0421247298f761092182c795060906e63b581b8801b1ca400647258e4a0032395c72b00191c9e393800c8e471c8c0064fab886a00f47d550538c8e414a81ec64b2079418e2319062a02b192480a50278c96409a32ec6470cb91b0632486c08d93192436446c38c921b0a32dc6470cb5195632386548d8f1924363407f85ca01fa17fc2df05fd15a63258568948f192c523456b8c9615aa2b2c64b0ac90876325821c88f3193423c447b8c9a11ea23fc64d08fd35b62238d6c8acf18a42b35183888242c2809c25d202546062bb8fea8c8b18fc32247f7851205940348429201d1f763fb87dca08f00ec07d9046a2f700ec07881331b52005c823c06f208e01228bcc013045603b28b3c251201d457e5c6823b037a0bfc0f251538646031c17c809e8f3f128c3cf5151850e0d745f25149843608340b3913f82c60c8a893c25103c91d562368da88e7b3b945c88b8d1ff2325c39e8d31004a1d54078910b1b5203ec7078165201a018c03c8291051a0c8c065821b00611d567918ff9192e2e445c69127221636a43aa8b91171a059425280eb227e42c4806852f0a46111c03e90631e4e3c7c8128f2508e61aa44a0510b818a455c10d820d20d2442c0d451279e463fe464b8121026636a43aace0f004a449c758824d0076005c024873110161d54037906708460a2406a814f00c5451e12691211d6144fe0b2900d035e003c03c83f10802018c89ac28d06451fe63f087f8a24308ec89051338a9218da893c25122430a240de8231201e10a42ca836300d1446635485c2a0ef11c42398f1f088a127c2919076a21f111c84f510ba0d20fc415f83230056018a884cf21220b101c307821f05a200e401a80cb21eb0a1c86350e98802431a86cc66b046d1cf602a873d01e23b945c88b8d1ff2325c2368da901f6383c790821f0072)))) (q (q (ReplayFast.packedGroup 6 0x1cc47ce8fa10e7241e404b80c71e3a01040c68b8d17162e3c5c886770cfa3c9c0b084b704f2164484c8679023601dc7fd836106ba12b406281ad080a431c8b54679869a383c89280d702be3c7c8a3915f220101c625c8ee51e46091c39b8fdf0e7214140638f1d00e2167c06fc423098101c66d484b91dca3c8c12387311f3a3e8439c907921ca025c0638f1d008206345c58b8f0cfa19e43418f27096e430c2c0816104f242641a6918b1c1e037c1b0835d08b23c7c03882771236457e2fa8f2080e32e345c8807108ef01f48c7445989561f820b0c05d00b60adc15c8021003e0edc1978faf07d1037e79180c71e3a025c25b84b91dca091c3988fa121ca010484c835d01c2037c3f08f1f00e209dc79085f510f501c65c68b8b171e2e440de8015003a431c7d5807100b20c9413d827d0c4205843cb407188ee01c422c50c39e4612e4772824720c912e639887bd0e72141404b80c71e3a3c8c39e9065084615f414590c301e2040c08a81371c1e36a478f8ffb084e168c33e84b91e4e17f42ef86a708e6138a8adc56f0a7e1562861cf1d0e7a419421187371fbe201439e828b0e72141486185a2a1d31ad438e50c3971a2e4433b867d1e4e101c2fe871d03620b4435b8d8d81864252402c509097912de24a84970fc23c7a04bc0c71e3a3c8c01d8f250afe025c0a78d8d100a3b94123827f008e017439f90550f2a12dc2cf48058afe00ec40e87e7100a16726c6c57f00761cc440ed1a502d246a2402c57f171a2e4411d824d1d62084c2cd867d1e4e101c87490c30591025e7918f250afe031c78e803b17162e3c04b8ee5048e09fc4028045008e0004078805b026e1cfc78f880b892e1e52402c27f048e15fc39c873122b6141483c87f91f42167c15b82b91026170402d805d0cfa19e40f483b7065e1ab400f8215860a207204bcf231e4a031c78e8b8d1722025c10a880b100a040c08a8e0f1b5201dc06281a9013e0fc42008d8d04260bf2402cb8d172220140248017003236a475880c50426457a402cb8d172209347588213100a03148afc1a907e23632402c24d1d6206f411d81e522be201406581a890171cc42bf803b101604dc8d4cf1f092e1ca2405c7371fbe202a8d0c49b0979202e28491a11015469670791a389361ca28d0c5090a523c9c33e84c2a317126c408c06f01b1085679180f103460854874804900322042874c24d10233ac41098038842b03c42848f231e4a15fc0638f1d0e721cdc2828fdf042a167c33e8f270a52202e78f8787892e12f210ac7311e460934758823b034a3c942bf80c71e3a00ec394849b092e383c78f811b0a52085430a856384260b4a04bc0971e4911f606281ab842600c204bcf23018e3c7404b81ab035e03142038da91e4e1a9408a867d0a2e251204bcb8d172203c423e80970092005c00c8da91d6203141098562812f2e345c8823b049a3ac410981bd03ca025c2b1c1b1006214f61f890e888fb03c42bf803b0e621ca424d8e0f023636a47908807042b093475882152262457a063c0c708fa3b9421a80dd1a6111f623e80c7211a11f40a780c7083a3c8c21d84391e4a3c7c39e878688fb14f40638f2308fa3b942f685e91e4e3c943d4881088fb031c23e880d1a6210ec21c8f251e3e148c40590588a7b031c2b1853d211b34c4830c171102310c478f478782d2383c40187548ac7031c21790610a7b2044063841f08fa3c8c21c8f1f23161ce4282859f0cee41620dcc20f05a1031e79181b90a7a14bc79385ed1dca3c84063819f1f1d14f6791853d0ac6031c0dc847d1e46468c06381b90bca11f47918b8d17223c942f38f271e42101c8d0453d818e06e42f2847d1e4601045c687311f424694792853d1a62111c0b291a90f0e42328d4d1a523463c9229ec14f0a79468e2f2873d234606747c78f20a3472e345c881b3014e03140658da9235242548d151a9829e05cc0b38f1f1c1e469e24e8802a34b17942f385e91e4e3b947908407171a2e448d0c21f03660b44861c0a701960f442a5c2850645031e0dc85e508fa3c8c5c68b910a96031c2978f270bce17b47908f251dca087c8668d8d0196069c06191a29b1b06a48748030818f031c2b1cee5048e462a063c0c71e4a2e345c8873d035606bc06280cb01860fc46d490c70646425400b828f00923c8407d85631c1e07f4009900c8e7b08ec1268d8d1d61031e2f385e91e4e1cf477240bf817e031c191454b8372179423e8f230e621ef42a5852f1e4e179c2f68f211e4a3b9486185231e3e14245c68b912342383c806800f00f2087c01890cd0196069c8d1c323051e0b428d0c15f093a467623984e48ff7007402c454b83723c8c3fd85e91e4a152c35fd17b1a61152e0dc8f230ff617a479285ed1e4e1ea478f8f21054e11f43988fa100822e345c886bf1c1e403425280eb002601f42c883610a9609dc119919b84f23eaa2a5c54b0c6d1afe1538f9d1f421afc0af805d04f24262861cd31052b0a5483bc44700d11fee791847d03721fec7728b8d172241dc707900d001e004c03c81ab035e032c1f88323212a0a3c0fe85631e4141de39a916f035602e40628da9002e03ec80cc06f01091fee7728f250bce3c9c39ec407035d06e639e81b91a6220440b28e0f20321d5239ec1b91a621cf4153847d1e4600ec5c887fb0a5e148c7938f1f2162) (q (ReplayFast.packedGroup 6 0x2c400a409780e2325c026800d012e074c0a78071192e066c10182ef0663007401942ef829e0bae3ad874300b1080e078811d025e383c6d4820180de03520e9c49b092e383c0b48f1e839319f42f685a282c3003c019400d82c21afc0388c9721c201c464b800d009906de2218fc681430cc41f480a11f5d056e13c805a801b008c0388c97025e36a4027825b1d62006c0b08591012e0724772823b023a383c24d803d1e462e345c58b8f172211c40ad8279001a11f478f87d702bb142c25e415b8b061604037849b03a6056c06a8f9b00bd056e0db81b5003601bc24d815b02ba080406c875d0eb23e747e8916f0f9a080c0eb916f00360bac17787970c4212f404284850f75080e00d81c7011508061a6834f215a1e6c14e8299060a0c948638323018600ca0e9c583003601bc01e87230e4a1db439f805f02b60574101820103a500360388c9702c2164479184710b0604bc6d4804f04b63ac400d81c91dca08ec08e8e0f00de025c24d803d17162e3c13c827d04f611f43dc87d7100a41440da800d04061d6c0ad80d4a0a3110c2c890ad224a46ba101c01b00de1c8c006876d0eb6462c1a7879b060a0bac10181ce88e301c464b812f1b52013c0b0859103923b9411d811d1c1e01bc04b849b007a3c8c3ca87c30e521ed43af87e70f9a1f643a688051e3e3c9c35a850108e2110c20d855b0bb240b62f2859c8e9b19f42f6859e8e5701bc24d803d0e5609e402d873f0eae1c948c581b522711cae1198235036a0d34393875901b111f6037875f0e56462c0da914482c33c94791847d02c115860d880b9010905860388c97009a05840388c971e46158478e8f25023a383c01f849b0e992076042848f09791d362bf87290cf31f9c2ce456180e21d3223ec5e903923b9214ad0c70061083e3a987f0839301c47df8c9682c301c487b8c96817f022c0e4872a812f01c464b8ff91e3901c604b8071086a4232038cf2300e2025c05f8f25086a34c414a80c781ba3b9205fc5e908763b944068d30812f3c8c0638f1d012e058410782f91b5202fc5c68b912351083e05f814f018e3c7439885611039025e05f8071018e3c747918f250bd23b9433c8731041e34c404b816505f2383c6d4810308fa0122107cf250cf21cc40388f230bd23b942f38f27080e3c8405f85e5018e3c745c68b91205a040c08a8e0f1b52059c0b1820f216d40b68d2821f20a119e6791857f017e031c33c8f1c903b34c40b881651e3e383c24b909e8cf300ec40e40bf9e46031c78e8071205a2e345c880bf0cf104de20381a8817f3c8c0638f1d00e22e345c887371fbe02fc2118599236603c40818115026e383c6d48f1f1ff601dc25684af01ce0d7406284bb0c6e142428681c3035a3c9c00a8405218d46ce2cc80de8fef101c0d844b78aaa09da05fc03b1e46031c78e80bf0e621ce42828071205a1ca425b8f270cfa1682199c11b1ff502fe79180c71e3a01c4816803b171a2e4479285e70afe17a47938ee5080e0ccc3fb82f91b5211f402480f1020606a47078ffb084e0194034802d052202fa199c0711e463c942f48ee51e42031c78e902d06660be46d491b1843e42de0628038896b12b4257913286671ce428280711e463c942bf80c71e3a40b419985a10e6a1f0439885e91dca179c79384070afe179401d84b50e510cce85b80711e463c942f48ee50bce3c9c2038f21018e17945c68b910052009c22483330a521404854862d20e544861438322a16f01c47918f250bd23b947dc8f20896b19dc24a8497096a3c7c29484ff0e4206c4238864f0172124a3f2c21f05a101c60388d310fca41843f28071216e34c23f2cf2300e234c404b80c71e3a1f940a7817102ca3c7c70784970206427c3988046812f091c04b8ee4a13f031c78e81031e46010401d8f9d2346035c2bf834d1e4a0a7c85684472132004484f47e580e234c40638f1d1e46448477282470fca0be46d49197804a441a3f2cf23018e3c740388d310fca465a8d7c5e30a0246b62ad91ab88e2106a3f2c7390a0a34c48908ee5048e1f92890c03b052a3c9404b912105f236a423e804901e2040c7078ffb084e0a24034447d80323ac4012847ca24315fc3fbd0e5051201a42228f1f092e1f0a04bc24d1d621fdc8904071886a031c78e8f23171a2e4404b816100e2158417c8da923530114023801901e2040c7588e0f02ce058c03b9153005206ec00a51a585f236a4062814f00762e345c880490002000c00c8eb1042600c400780b10052469470781670236454a8d2c49b01aa1d6c3a1842500be15f413c9166a2d7126c06b515f8386207e23586368f3b07fc0e9473d880e17f416840719e46025c0b080c71e3a2e345c880710cf30be46d48045008e006407881031d62383c03b8ffb01ce19cc256918e89731e7440f42f9822a005c0244161848e1cf477240719e461ce428284b91dca091c2d18f230e7212e47728247018e3c7403881151b5203c40818e0f1ff610ac03b80e70ce612b41ae87311f4241e4020818d171a2e2c5c78b910cfa058413c80c5013e18dc0e18233002a09dc17c90c680e33c8c25c8ee5048e1cdc7ef87390a0a031c78e80710a1219e4880c59f2187108c25f467980e2142479187371fbe025c0638f1d0cfa3c9c25b84bc80e312e47728f23048e1ce428285a300e212e47728f23048e) (ReplayFast.packedGroup 6 0x43840064f1f80ee486278ec7470f8505d62c891b4801b031c0ba800d004a3ac67fa80329cd344d4707c17d00c934c62549140972314143b54b8d804610d402c400d9a6205d45c68f1f08da3c7424b800d1cd2144c0ac8439004611cc27287e30e8e47ba5c6c1751a62489c7078b8d172211ac8fe8eb0a44f0034734815102ea008c21a80590e7e434c9135237801e03b291ac27f00b948668bc80149f9710ec7e551eb8cfa146c2614f25865a18fa791c27904693b9626986670c6d36a6037920a992f19c41e786c28eab0f340764175818e00345c68b91192e3c746d48025009a013c0a38f211e3e00d401981e1068a1d542238d6d21624864111817502ee10823aac0c7009e0034734823b1e4a1d5477291eb04c63c8a8f5cfb321121e1a460c8b5082e2302790c44502f242c26d4cd31086a008c6d48c971e3a003473491eb1c1e48d49168f1f23ce3ac66988f250eaa3b9413f8fab0e7e41547588f20a46b003405e8e68a4670d8433a4eb18aa615547918eb1246309047d9522f88b611ba916c1590a1e47e2915c4af095a48a62a68636a44b3f7c212521d8e7e483682a8fb2a40f1e1c8f792058e8e1f5a8f5c06f2405451e3cf8637228316542164c97992e2e345c89141243a383a8a0cc971b520034734806f228234c4858814f228e3c7c218849d2416144c23990618eae41828c9d1930065451e063804f227b43bc24f913ca28301bc0068e69017a008c21a815100b21cfc3a59140992f031c64b90fb1c1d325e6d4800d1cd201bc05e87551dca325c3a49141810a481400d8eb0992f00347348fa11f3a482c78f8445228e34c23aacfbf018f325c0068e69018e043c08387551e393ef60129135212a4832063cc97240e00649128fbd1dca010c39b87670e62031c8f58d31004a00ec9148077002a11b478e8f210aa6450479180dd00d60a7c1178f2501de15fc24a8728a453325c9038019001a39a402187371fbe031c707922788da3c7424d9198a44b47ac69884451e3e031c64b920700320034734846d1e3a010c39b92239fbe1e1a910c17502ee425490fc323241b03248ab51ed816611fa7d9c57f1f653ef68f58d31004a3ef2063cc97240e006406391eca28347ac6988025171a2e440ba8177241a10848a05219804a019401a817502ee4252063c0c724322e345c8921d894a10b490dc54108ce0a0a063c0c71b5110861088420818f003473480bd2436031c791521ba3d634c42238f25192e481c00c8025049a15fc024873522de201c04285e900da3c847728fbb002948666d48e0f00de325c9038019001a39a405e808522de1cd464b800d20da39a290bc49f1fb5485621b8728a26b019489a80668ea70cec17f42a38ea61f5a150c2a105460c8a88bc297222d44d61e89134a42700947d6446388c641ca3c3c50f0f0d47b664b8f1d001a39a408780430e6e3f7c3b3873522de14646d480bd097a064424a849b029e47b47075211824e483e03b80eca41b0034734814f02f206442878f1e83bb077400a520b82a6127406a47d382ee1f4a904d1c10859458624d815101aa45840c851eb992e47ac00c92079d6248162aa8f20a407126c0a882eb01a947ae64b800d1cd247ac78e810f004610d48f980431c1e1cc439a8fa122de01648f7814f1e3e12ac8f680771ff603bc7908b8d17220d7404c8033218e088401c52018192431a8f6cc97001a39a478e810f029a47b46d451ff80da0212104c7930eee08228fec58d036d47b68f680e8a3f7056428991f9a3de47de0c891f58ece1d0a8f7c43902b201628f5cc9723d647ba8f9c023086a054407a91f180b23e8c02151ef804610d40068e6908da36a400b810720da1cc439a8fa122de01640a781511c1e40348f6c06d22ed47ae0788c97004610d40068e69171a2e442368da90286005c83684a50e621cd47d0916f00b2053c79080bd0a92119c042863700da0d8407751e98b0a06da8f3c591036d4796119823703da0f2c15251e38a1a12ea8f0c26300a5477e14d8062a3bb1d3c39b51dba2de1d628ecc23f0089475e0af8802a3ab009401951d3867e088a8e8c2850465473e21c815f00b9076603b809f03b200521b1c66b06c5473622f846e82e305c422290b0a397111c6b6906921614726012907b888e41ea8e3c52f09a5471619c82fca38706fc00a51c18b12161c31b51bf85fa027a8dec06f01f61f628ddc2ff03c946e603b91a8a36f43943e151b5853e08e28d9c7950fb546a6257836101d9423621c908ca34b0cf432c513b8b16095c11951398476011284fc4ad0c6d080607d8200a11b057c02c50618fb61392828c42d1f5f153422e84a90c6d3e7e12b821f0c0a0b325c7c04917173e8c7d5480d979a01220b5c025033605bc0b58805a12a00c23ddc73f179a011a136c26d009d1ee639880488f2f3e8c024475d8e421c7c33286c88d7f0f3c33886c88c43019401583228b031d6c212448581963e7a0aec49702b911f61e590f081c3038425684af1fae08da006c0c70019080e5e68042818f154c790400d801a080c6989061018e0032101c4350019031e40680c680e31ad427e400d80e2325c006804c812f01bc07f80d4801b003404b8d3102e23c7c0b28e0f093a01c464b814f1e46080c707803f0eb610942be857f1e4a111c14f842d00ce44ec238c67306c50bbe19181d3815a))) (q (ReplayFast.packedGroup 6 0x40486e4f25a3ea065256fc3e315bd2b9e28e819895bf0f847314ad39ce20f9477648df85da237a4d0c43d089d267e1248048933b121c45a499389961a72489c4f7070b0f54363437f8282014a048c09100290dd61bf838506ea27ba1bdc37b06d624441b3891486d70dec1b583711329036603780171e4a03621bdc91313260dec4cf498b94da2a2c0af8a6891fb4af447e4989920a32424aac9551312136c4c5493782720eb237fc6ff135226741b389a08dff1bfc4cf837313291bfe1b6837d132518a6053818a8bab026c18044c78152029400a42ff894a128417f80c5018601fc0658629202e132426386ff0e361c5c1ff85ef0ba91bfe32486b7126e431c00a45d5a02e4adc17f80c51ff218a425184a5093e125421592690baa09e414f92b920fa18942e683d90bca17d42ac81bd046e08ec56f8ad28c53129424f842b05c20c5417183110baa08dc13c828b053e062c2368ff9099206bc1ff862904ee155457346298c521bfa960c25f00194afe14c829d0645405e17f83490c8e128432d85f5257e04e41ff86990e3a15243cf901705be0eaa95fc2ff1ff20d2432d85f50c8e24dc252842b084e15bc2ee85d90516449411b8553096d4af61238904a5730a6414e8484a1bb3e747d0843921b949a689292690e354ade20385fd0e414ad676091bd1be94aae2f7926285ff132417f5267815e005249bc2e303861e7a2eacea10ba90bfe25184a5084e0bfc14f8ea124ce24dc23885d4a4cf0ffc0d94f258eb61cdc0244ea18856109c63ac64b0c92178a587cc75190d28fe127824d1d4124164828eed04923aaa482c243047e3ae247ec903193e21f611e8c80903721e443b848310f90bfe17f84a5093e206c47e83cd0456074c0c548fd90360bfc252849f161e062c19080b1015a1754112801490370bfc252849f0856206c2388237046a0b8c0e1829d03160c843cf481b894a127c1ff869907620eb416f83cd03160c8405880ad12091f1e1e883cd21591a2e32f92670d161f1c40d48f991fa28fc47a848d11f128fe248848f147d23f62408487091223f2587c31b07a21752580c2ab03ce0faa487c02300ad240e1238241048a31da17fc1ad094a128c1ff926905fe17bc2e685d504f2240a40ac63b1e491cb63968814920717bc2e686ff8942128c252849f0aa611b457392288b9b10ac21384058c9619242ec42ff898e06b41ff8407080a10ac21385cd121e17942fa86ff0bc609e423681ad094a128c93483d9161e4ad417f849f085601345808903255608ec11b81bd03861e7c5af823f16fd4aae95b92ab239e1cfc3a2875720f246f415c8da2a55734ac9558ce0a56f3c2c6e792aba5560ae2481ccbd1862327c4818c4896031284251849f092a10ac95b8adf0f3e070c580823695bf4ae415c87830f022f347d092bd24764aec56f52bd94d6473c54652bb8202011a95ccb7715b62abc8eb8a7aa56f10ac11d8237037a070c3cf92b7048a093c63ac24b18e94ade5b3824714fd4ad625084a3094a10ac569879f038608dc7fc8b01a31e09da569cafd15a62c045898245009a0ae453792ab8f062f3491d4b0f894a127c573490f835a173437d84c7094a128c1ff926907ea101421584270e2e1774324890f25564adc11b4ae797362c3c55f8bed256a2b9a95bc1ad0df61c5c32492b7094612840f0918f225615ec5dc52b7835a0ffc2038ff904ed243e37d87170c92128424f847b062a02d40578905a2d21e7a37dc42b084e1bec38885d88b9b06b420284c7094a128c1ff92690c9617542e6856f0cb5240e0af80fd121e240c1b98904a56b01bc07e92b0a5670ae49138faaa563473c957cf9b0fb117568568be505c61e7a2e6c5d50b9a1c5a956cfab15894aae0098011016e07ca954c48f0912124451f52a788e63232952c731008924de0d69269126d4a8e9498046a5431664394529f848e17a42cf529d829e13fa94dc06f252a123c0425299a0ce035294bc1030936035294ac11524ee4a4e7f084bca5230ae43c18781179a3e84022800100ad4a3e07a8247008d4a3605880a700654a2e019803503da3ed2944c441089d4a1e35484e684d30504028c26900a1420e8418048a50b0fec167528388e600ec0ae850b092e1f343d987bd0e52106c2dc84e2812f126c04b52818b1608da93fc7a70fad49f63af87d6880303141f883fb080246fc8638075100949ee06482f7013d49e60768013046d49de00b8115008549d603b927386ae03b2877c44721dd07ce00a908503e60c8a938c6670cd210b2937c3bf0d5549b67f5871ea47f006491f51678b22459a935c52d08a549a61e190f0a4cf197c35552659d2a3a6433e8e8487d31b4c1dc83e8a4c716142d75113892e444a930c03d02be127478e8058a4bf127c221842ca4bb110c860525b80320934022525987aa1b2292bc57d0cee16ba3c7c7290fce167a2e7c4290b9e13f41ea86c28ef71dec3c747558eaa3fea92ac06d2019494e09e8052a4a312ac0918ffaa49f043c021524d894a03b2038c44300e1468608191a0a4971094924cfdf09753ff608d8ffca44b057424b92248b0f16242c3924788ce18da922c40705a5490e0a88058a48341542ce523f8b3a3e64022523d89361e5291dc017008948e615b805d244f3e843c052198a42134a8dacfa1171944d60078036818f12ac0c4400d818e) (q (ReplayFast.packedGroup 6 0x42ca16cc2d917021db41288b608edb0b645c08255152e006411d82db05ae3e5416c8b8104aa2a5c00c913885b308ec601825f04c6096c5d08c0b16c21db400d8aed08da2f84870868705b20b5c1c687a521ce1f543f687738982108c2d0476d9806098c605825b16c208ec12f8ba1007a0b7416c82db05ae07543b687730e46439c00e933d0d0e2f847fc8b3f07be0e24078810901ee2bb458a84a51e3d4cf63b990e705b20b5c870838c98072a5c11d933d16c21554601533d80320b6c16b8f95008942f638290529f9b128c9144f43823e3f326c6cf430066363401a4f438052009c24290bc9e4f05a47934f3f84a60d4414382309e4f12ac08f80e89de3162c1a882349d7b09d40274e758fae439493b4e1b83c6471269ec24d009110962128f3e994747e40c880070ec61d2c0424ba78a2611cc21884e48bc3182c22844259e4e2e9c69e842526da3bc479385e11946154c2aa8f431c363af25d5c57508a12e9e7938bab174e00948c18f9307a24cf2212c4251ce94dbe2ad91ab09fd4db65d58f2726d7087c01c86111f72466401490530fdd4da697983228bc300342f08f3ea28b09e48a2408f811e00529b3c497097d45d621f91749b5303cc6d4536581e640629afd0d320aa12f4982c4230b393ff623384c522a93d162c885f91fc53ce624b84310e513cc62558ffc9b6b10f47ed4ba98b1608ca238c0e508e11ebe0ac84390a1e125c98244259f863d1487e8f390f5e3cc421285531e851ebe3d78ff919452e9628f844c8f5f11b46da8017174a2ea40c693610bca184430185f71de23d0c7a2827f26be4b3c2bf843b0e721cc428290790ff23e8494f93290572204c7e5805d07d20edc3d753618a5a1152212c473004615fc21d803d092e142c3e184250f2a1d1c3ee87b509c6106c2df805aa5b3138c20d85b50b3948e622d8478a42b00948c19289033e00ca8ecc497242946662ff8fa4a21f00948874e1b80324d7c5d58ba7031a476439c87350e6e14148b78fdf1f663d1421f936123323cc423684671b6a4b6408380bd1a7a021491c806f1e7247f470d5199821e46629b0cfb31e8a1254860535f848e08fc7a185571d794d7611f8048a473056421c810720da1cc47d090dd00ba386c13f84a521823d128fcc15923f117862f0803926be00ca2f0cfbf174e2eac02692391a7a3f0c7a2804f1de24d8479c935d006a4d8c0ff84550346178473a535da6c23ce405c8ba71756013491c8d3d01e200749ae91fb1ce94d867788ba71756013491c8d3d1f863d14027823b087a114496e85e51e864d849b1c57500694d862bf801d1f964906920873ea6bf4d7473a801d174e2eac02692391a7a3f0c7a2804f047607fc10f8ef104fe17847e58f390e8a10f483c84510bca0ada9aecba71756013491c8d3d1f863d140788ff7023a36d470d806f26be068c2938f8f26b94d7e7e18f45089e115421e861126bb3ce4778935984fe4ac291cc02523063e4c019819b267d1aae03792b08bc310ec13f823b02b248e42f482631e8512e61de8663069e12e435545db8bc210a42ed4187a6b2061c40a535b80ee039a8b3c6c7204a0f241d650e38516459a499c0fb01fe32d23ccd0e3126518fe19a863e8cc31e64330420583ce0812179c63d05e53fb62bc8feca6b318ec1785357866e0bf29aac70726a70d0c32c535182724d329a7c1a705a51ab61e986c68cbf1b4c32f86ac900b05b40b98804a5d303e402b47afa6961eba2e1c43b0b853e567ca81d4a08b126c9749045008d4d3634c84d2883b107406a534b803e00841825349867a196a9a3d0e70e6d49ae2ff926a883b107402c53458c124d0e34b85aea6831a6c2d750498272412299fc3d1006600d49469193019207b4191533d806a4a342105305a60a139299dc7470fc54ce628888b4a66f0d141915335873a103a999c05d2663489c15c46f387c21a04379532f892e4672996c10f008d4cae17a821703c94ca615b832f05714c9e0958052a64b00648ec5273894a49ca98ec49f087a4c72991c4a5025a4272990c323222e0d441185275824a49d298fc50925454c7628f8502a637048c02650fd887a43f298cd227056d4c5e0a0825f00a509be137804ea62b09bc02953138d1e18da988c5910bc54c3e05e81908b87170c02d530d804a01340cd8062a61702e40cc5309803e055402c45c38e8a1fe42e153078a7e1592982c7e30e8e0162981c231002603b2980c49b02a2035a97fc0ef002608c297ec025043608348348062a5f73f9c02352f98e7e4bde5e69276a5eb059c0d44051826a014202bc151032a1d8c3b087571f42017402b841d000e0352979c07902c603a2978c25f026a012a977c111229d4bb617d81e4a01f09648075191824a4642975c13107fe0ec20ddc20b03760792974c10301a94b9e7f08046a5cb09c42c592d08a9f153c31b52e38d0e15fc84152e1873e1a9296fc35704694b763018450a5b7097482552d9804a464c8c152d7893603e406a52d58222143c24b817ea5a7097c02752d1837a0d5c11b52cf848e0112966c541259734c431b4ae787ca2b9a964c41f049a1672963c4311ba210d46718dbf004a460c0b89192a58b02cc23d52c38a4a181c2265293a526012295ec58b20a14ae608792a2a56f004c03c8adf8f8e0622569cadf15a549a621e847aa0fb044c0838e70a02f) (ReplayFast.packedGroup 6 0x15fc2f3859aa8b714b42695459a04a0eaaa2bc6490bb549ae21f926aa8ab0a141439453890a3e3aa28c42708a1513e33f88d0a897179c2bf944aa89b3cc470e4b1584a617e458a544b8cfe044c84154498bce4f8aa23c113009151160788806a887191c324871ea883166425d543f82d2047c1ab9136a87b50f40d95433851650caa1ec0a7035d50ee309914aa8732f9431b5437a6ae03ba808c0c5202150d62428294a56f046495b543384a60b3aa18c23b162944ae295912aa85f043c881c67d220550b6252812d09a54ea617d93a89f5300947d4542b804a3e4c99f9182a85314ac8b1428384722f941415427a4724f429bfc0fb26fe1ee29eac51327a9509607a8190a6cf143c9b35423804a4dcc8e5542182424e92a0fc3ff023e06b2a0ec1150cfa420aa0dcdbb1ea2469c71054199f661fc487292cea82f17a47ad54158bca168aa09c3e50331504628a83e5032d2f862f68be0a81f129407745b38b66138a950d2a1097d3f9e7f392cea81b0cdc191540b85c20b8c85654098f9a13029bfc43726fd501e84485a2a80b00fc24d878ea80719343248500a803091434385a2a7ff10842428038a7fb1a1c08284bea7f71bdc80a53f98762089c1d553f788be00529b9c0cb26e54fd61f08e80a7e71a1c9e253f18afe10cc39453ef8afe10cc3ca4f89829e3e229d9c0bd27654fb612286870f1d1e163b38784a7d70f2436353e982a6127427353e780ea4c8290cc49f24314f961a6838aa7c715fc2cf5101848a1a1c0889100a7c31aec33a520f8246483a9efc6a30e314c4622386490c960a7c98853dd892e2e9a9edc03f093a46cc9d753d98a0a168a9ebc37d030d477e03c801482ef05dc8ef53c980064b5a105c21704160c8a4a4c12501d905f60be894927914f5623993aea7a71e4c3bbc777040d435e12290d6a5db06f497653d1818201d405b53cf80ce10a422280150472018c071c0ad01c54bb612c92eca79b054c9e353cb84b242ea9e4d301030905f6012817d2791252601289490fa54f264a48322a78f03dc8a7515d848a45728b9c44502f245cc07753bf89364efa9e2c1990f9e130a9e1c7d50a0a07223c7c57f0bd21e3a3d3c7a70fe14f06005808aa77f03e425e53bd821200329ddc0a700f240329dcc141001946360df918ca76f1f3496a53b1837a4ec29dac07901dd4ece0848198a7630d5c12c8230a75f054c24e84e4a75b00fc24e85811b51422e96a868721154eae12f812900a54ea603b8125013d4e9e09593a5894a03aa9bfc03f26fd41a62559068a7470d5c1d653a19dca10b29cfc3610d1e19d29cec12d01d54e6e1e3840881c70f340718184a733044428792d50f9e453a9cbc10d032948462529210a72b146c1f18194a72704340898d7c9ad3009484246518ca235a408381151bcd35a63288d691ae14e4608681191ced383e0a69069029100ae0158e0ea71f126c08184bea71b0fec1d8538ba716040408c8e2ea71738640818f2e9af74e2c08c81151af54e2e73581131afd4e2673981191d114e1e148816f00c5455e0629156a70b3a1408a8d82a70709ac9a05381821e1e1a9bfc49d0e514df624d84971c3d39a622280251cd14dee0a980d6a6f30b9417080eca6ef15f43945375894a49d29a3c049268e0e229b9c21700614d5e257909e88fb08dc23e8232a69f004c073533d888a01aa834c07701dd18868348620a6731a6c09c9058a23310dc88c52dd88824b72980c0c122ad4b8e05380cca56f093c9714b01865e2c02930c43924c1480e07c920281c310ac070516181f245828d1c03f2345459e3fe9166a08b040c8224375a56e060a1b5c37506d5475e24e91d681b303ec06c52f5849a48fa409c5e91025423e01d908e830f0cb40c352bb81f24c02778c24f257528fe1238a3e85ff14bc17f465f84c23bc21dcc3b90cbd4b0e21e92c2a5a30964968445982d211628c5c0ff23150e6e1cd9356a5b7162c96d45d586761752055c0ab2081418e3269062a27310a42d748d991ae22cc37188d8a05f0fec1694fd3814e062260bc43d0a4e3f4a605c4a50242134a601c16726452fd60cf909a97c30f9415c4bc5878a0a925d0c5e90b812e0624b84e496c3053c0774b3f8cfa15fc9254b1585160b3a576d107018a046c6c6853d25e92a5e14592de94cf40bc2ec43319f1e184410f934f08a90b660b383f1035d02265e28c03152e0b64044833117c211b42338aed14ce03c4083811301f62cfc5d08b150a5a129487e912909a64bcc5fa92690d32305c239933894cf300c54b82d901120cc45f0846d15da005c0214331a4ee2bb419880470086302c00c8b8116c2091c99e433194ce0b5407881030232043c58a8ba1167e01dc7a180c524f6431c0194089978a300c54b8a67007a0b7416a82db0e621cd439b916f1fbe02245f0833115da11ac011872300322d848c7937301e244e29b9c15d17ea4dc621e8d30843b14fc10e433185ba0b5c00b81150115022616e82db05ae11b4576801701121c8c05c8330843b15c410e536da2de022a605d27715da299c16a936d16c2006412682490086302c5d080f10206043c2c58b15167e4b7c03b83571e860a1493d913f26b54db6109936d17420bec88d536d849e4cf62ab8c0aa273040c08c810f162a2e8459f807705f63f52859c57d0b393c7e8b7876498070b64027476d824e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f3628993ccaa6304a498a533d804a4cf22a2c1f50a8a15a2a97c15117194f5e02387390e6e14147ef90c3a1861682388c7110ae6195a498c6e327ad248e178877b040d0dee2b9865486d70dec1b5893112460da4492493186f20dbc49846f1aa5e1bc451286dd14b51bc636d86f1146d54be37686eb0daa28a2054c0a701520192a96cc99187e03fc629552b8d9a22c2a94d4711191549e33e9092a087127c03890430f514e1603383d100c9198e331938518d9198e3318cb3020e3712331c10b021e311a1a7c663069d13b627a84ed0859549634a92aaaa47040c02155218202090c02454138a36504aa8fc44108a521ae4358865055e218aa8ec3c30ce903563ab80d4a93b0b7c17280c52939080e07d8202aa2f12ac17082e52a2d448e2219122aa370484a7955198b0a497aa83c3130622541a908c27904fe4842a8bc16901dd54562c59468a81709e4a0555078b160a94a34417585c60b840ba521185c60b848568c0c972729a40a8950695ff00bc00a4add85c2043c08380f517262b749088afeaa27489c159551184c24a0617182e125012b5617094f90232040456a8b2f24222bd2a87c31306220b8c1708231046e1644152489f85c20b7c44bc897113e0dcc458550da44e435aa85c2e105ca503a876c2e105ca2c448768bf0a1f343e407754e78036539aa84c01d210951f617182e128f9541e0a782e105ca29a4536815901de12ac54540c786220c5417082e501ce031c9bc5505a36a1cc2a81c14f20d1540617182e104ae4a02a7dc25129f553fe13c90aca9fb057c57a54fb84265202a7cc0f1022a03ec59794f315e945ce09594f28f9712ac8b947ad864e0d9c3d687caa9ef04b4a79427584ea014aa7ac06f240553ce2529378a9c3538463e54ed8ec206424a4c07706b62522802c1112009538e390871d0ca61ae41915449849e5122923c549248d534e12983dca91b3f84261545d888a10b2a13d1c10b5d4f3e33b84c2a75f0bb412b89109f9b12847e6538786ae0ea2981c1531b521274a7147a782120bb4125867f0f4d4bf62229216a4430d34077521382f241a2887c0771291440e24d80f92205442e33e945c8f4f51cc3d385a2a0c3045c802c68709850f76252812d260500ae909802a842b0f7410a4fbd802e5232015cfbd004a3ee40158625088217842ac4fbd804a3ee45dd802b804a42140128e691f7200ac8878f5a9cd34854a15475f8ebe36a2100c49d20c208022ddc11505f20a367f0815c80570094842802a82d710cc354851108e613a2015d2fd051a00ac012938722ae442c84a816b284d0a3697e802b004a3ee4a15828d1ea100ae222802b1cd20c247de428d851a50ac0128fb925fa39ec26a80250512018c8f68fb9221e4f3c80285baa43f00644cf45bb89aa11b429a84331c42144c239829127b616ec4ee42918a260a42146d2fd004a01dc146806323864882148c47314750a36012828d0522487ca699094a5fb53b414492fd22b12266176883188e622623f1c47305da280a3afd3af0ebe1f8a245c48b106153c68d187cca9df0bb44ff54ed851200948c98062a9d7006c08482ed010553a62398a3ca9cf0bb40ea4f9582260bb47ca8048a9cb1aa452654e38eae1f6c27354e18d523212a6fcc9d01ee31b2708c0fb1c21528608794a0a9bb03d47174c11981a3044191546b82ca51aaa6dc4070a5e06ca3ffc7ff020204646b853018d52232290fd301243d53660a2883aa9ab09aca6a54d7814e0612a6ac6092905534e0608032a9a31a6ca1654cf8d3250b2a66c57f100d532e3498636a99304b49dd54c7821e36daa62c2530465408e3119022a9870d04066505ba0b606a2a59d4b31a06043469952d7818e03b283ed07d1b0a04346d8506782a2419c96b54c1a982043408c8e86a98339c40878f2c948f06d43914605863a0c2c06645478c0a0b3489c8547217a291c2bd41f383e607dc191530386ae4c0aa5fc35701dd52f60a793228a7b053c29e54bb8206437286cd0d908f952e68299355036552de12b85aea96b087c302826b205d52ce087811919fd52c61a69068a95f04c41fd81b2a95b1a0488954ab82a633b2a54c473148714443548a4288030b1c1608232835703140d58400a94f1154a42852b1f8619643f754a5837e08e2a51c6810985528607a8e2ca93f01dca4ec11b013d526e74381031bd95266143865ea92f12ac93a54958206388a943c43b093a057c943549382b22e32900c035240200e2a48c3490199523e07680e9079a06229c9d393001952360838048a91704947fd54898a4a1152a43c029043e52141298cd705a61fbc1fe8658a90b192c323857aa9070ff4169548185be0b8c0f243ed850e0fb41644fe38b223f8a939c12d24e551fe1299476a81b0b7ca06547d851642b25d2c43d174951ee35a90cf8516433aa3cc0f101d50b2e30782caa8ef49d421592dea8eb04b480642cb87fa0b2a0c3c6cd030d51ce33f83e3071d51c635391110db21b7c462546f89a21a8aa36c2c9080e18523f2c4070c1e1f929efc6230c924f7aa35c11f035151a617082e30471519e08c81011c391d767f5875c938326944e086d91379512633f9448a1230fec84851b78afe46daa32c67d2891518e1298cd6a7b34f6439c54618bce3d72a2fc0110065160601d849d0b0246f229ec279121d06ae29e81aaa8bb) (q (ReplayFast.packedGroup 6 0x3ad42a992311e6939b61f2842497333ccca9c8b990082099c15382030b2e091c7748e6d26321a9425b887e9dd3099c1238b9904063ca4087932d0ee71ce439b85051fbe1dca709c57f253d2e661018f2904ce0a9c79985550aa63ad44828f35264a19f439c84250a0a4c647d98e6d1e6e043c21f91752182125498f4b9784fe2e2a133cee904ce3cd42a98f3284cf099c75a85551e65099e7df8c9b049a00641018f2904ce39b408780490e623e84709861317322e5c22884411a6a3eac13c8f331f72087c1688029004e3fca90dc029004e00e4a4887ee9c27165c1338e6d04063ca421286a50a3619f429b88c69b5b09342f3857f2a4d099e5cc943b26d63cca101c46d1b5a099c7368ff91936005c90d8e1317322e5c7348d35225210fc79b947b1dd24424101873ea8f7099c736852d08aa18447994069a0f6164414f8011085a01a423890aca46b10ec91a426788da486c709947b1a6a05446d680bd01e655140c8850900de113c21f8f372a5e1cfc5e690550e960214836801b19363ad4027855704ce08ec79a8fb31dd155160a89543a36a1d82865d0cb0e8551ee0c68b99172e50aa90dc4a528f610b45cc8b97243551ee799947b2a73154c79a547b88da36b42aa8eb5087e3cdca3d8e6d0afe43ec64d8107049a201c2f285e7084a14ac22a55358b4e1562a3dc121094a14b4269867728f62e645cb804d1936005c8948455087e17942d38f371e6a15fc2cd87f121ca54d49678ee8aa6b0b646c6547b88da36b254bc253152d4c66306914aa0970964825522396b6488a8aed15d0b75488e68c8a37090e28828aec24f04863c620d4c0c5026206a27cdc119243d3b5600c80448ba31a9c27143d38ba20f4c3614ecd84ee206a51fc00f0069241651f89049d87004401a4e5197164c926fcc23f048e3b3a6c9c3cb046d3466531900114cb298c5324b5b9a3240045318b5a9a331b5436e86cf146931fe1e882a494cb1b9c5324a638dda1b645314b5b8daa1b345184a638dc6298a5abc6cd0dae289a3fdd31900b51d6e289930e8ac3042c916401f8eb637e47cd8e510ac231fc761801f1daa2d6c5ab804d1cd243ec0788d1922ba3b323adc7fb1b263e6c7288ec3003e3b545ad8b571b52054c3ad87431cd22e3468c47fbaa6a3e6c728801f1daa51ec6fc815324461d0c2b08c7f1d8654e45ad8b571cd234643fd8eb0a4473e6c728947b244637e2a3dc561263631fa911c0f9003e488c76a515d8046481a7cdcf9b28f634627cdc56118fe3fdc6c9801f1daa3fe40268ecd023a37e476fc15f012e3e6c5c64edda4ee04541464561a2ba3b3400f8ed5092e51ec68c8ec3285e3944aa18d9324ee4a5439885090a1a3e842278edf087e50ec2b08edcaa87007c76a846b018a00e423c918108e654fe4169537892222ea8aed15d1d8654dc296801f1daa44a421f847308ce4c1c23c953d9182123424788bb1fd220b2a9bd47b1a3239442368d93020e11b46c9801f1daa328e0ac8513017a328aa99c441225151eea998ec2a85f4e0408792070fae0004872924e929312bc4a451c78d2a471aa13c24f27a7044c4035137a2da1562707ce0f226d4a5e22292bca2bb005ca9f4edb88ce509a75bc14104e93aa67d08fca8ac34424754401f9d6e1f2c00f8c7f08d600ec2b08edd16b62d5c761843d21fa39a4698842d1ca23464914849509563b6c9f78df90e7e54ba75bceb7252e3b3275bcb5b16ae1f2c75b8faf085a10f47614eb789662d662ac8b558c6211ba3e5c58b0b27164c2ac401fa5a6007a3b5c13b0099007e0278eb7252e007c68c8ecd0ac23b74a9c8fbf04c63aa476d857f0bd2457428287cb1bf200fc24d876a8f9711140bc87cb044e01a200fcecd0ac23b7400f9055009e09541318ea91db60f062bf85e922b9007e2b08edd0e7e51ec3fa87832a722d545ac942f00b6008400f8fbf009e3aa411d82631db617a44099329056e0f049e9542f8ac250bc76e547baa720174a17c27f1f7e3aa294bcec317a310f45e8525d82d2426a2b0c5611d52466476150518b0a110c8284821888651ea2b0c44316b62d5ca9e90d51d9a479c6fc849b0ac250bc728882118fe49741538edb048e011c41d92a30e6e09dc2848fdf098219dc33e8edf0d6a0ffc0d98fe90e35497608181151bf23cc46c94821809a158692e84a90956158463f942f1ca204d46fc8ff71b263adc253849501e24354766804f04c63b6c3439297054e5024a9c8fa11f3a462c04b834d029e20848568d1904f2016c00e928aa52f2d6c5ab8fd68ac349745ad8b570ac2091c7d78eda8ac34354766925d092a03c402387371fbe158433b84c08ac354dc07890d51d9a011c39a916f008249742558df9092a50bc72882a72a8604c46c98017100601bc0a792970a520ffc2b052979db63b7c33e8517252d43a629490e8aa873b6c75b954184ee1a1c43f5185a30a497aa9fc46d1b2550bea178ec2aa6f110ca9b553d8b0a4142a17c18d054e110c4008fa7089e3b7c76d851f07ca3b3433e874d18fe4b4c352840f11611d36123932d0e721cdc2828fdf0e9a108ca175539aa7210d468c553b889a13b42ef55398866472476e55378b0a2d6c5ab905088a717c42295297a71e1f343eb8f9d21ca548c00192971d862d6c5ab8e691a3205440af8e5121fa3b52a9ac46d1d9954ce5ad8b571cd1) (ReplayFast.packedGroup 6 0x11442f28509259a321c08793d7120a155477552cd809a013c078823b280e130a965d29d1a42056424b803d001a2e9c83187db0d563bac7e193ef1ddd4ac6844859ca53b00345b38db0a4fb149430b5209887a4b2a8d7cf390b324d9a8b1c52522c5467624d84c0a2ef145c33e938ea22719f488950ef887a430e966842ca16304ac8f0507d807a3e843948059092a4a72831c5531dd540de7d191ee9fb3056491a4d6d888e00946b68033006a4e1405493369f5f40942ed4a47948e08e278dc28b20dd3c660f580149e2b47b4831847908c203ba787c66d0d813c1e17680049dfb07b415241d7888e3f620e8c58b046900160eb800503a119ce339847c9417282c1b38a269d5f18c431584b09ccf434c82a90c29b4f49b41684b8982b2054471943b387660ed44424b87827609d24dad407097d160682a85a28523160478782911b4e2e1c5c48f151dfa10f423589b49c1b10f47d7846b241134be39b8fdf270127be0b290b08b030a446d38eaf192a16047f78f068b030a446d38eaf192a3fdc73385811e36013c98d876b1c1a109401f89ef092e4fc49db45819e321cfc5c38b890b02399ca498d2f22f643bc012933e9e5b009c2104f199d5e32547968e670522369c7f78f0721a6013409d842525aa3f0478c4f2d85223fdc6d34eaf9dfa160473382911b4e2e1c5c48e6908da34bca178f068b0311cc26a82911b4e441c0628027007211fc8c0953e85233c542a982911e5a3abc78384671dfa11e4296845506f623e40659129087e3c6c21792151a5e3c3c81b8c95170e2e2478c86170afe15d42c08035147e38348638167213508060af82009e5b0a4487e8efc9d5f41f47069037192a3cb4259829101023bf487e92151e1e34bc24b85bb0872142c0ae846f1d5e1f3422f845d0f7a03a40a7919ca0fb3bf4796829121fa3c3c83e927d02b940de77e829112fa38347fc8f0721fa48547878edf1a5d16fe24f8e1685233bf42df8f0717a23c3c7338291192a041c5c38b891cd234bc05e802323f516fe25985be9f8b053ca5f45bf852232548bb8e6685233bf40268fc5235e013c77e85a91e3217945c48b871cd234bc21a804d01e208ec7338f1b0c2e15b42ba8039015640dc78390fb17a213347068f0f052201bc28993030b7e4ac281bc57f007a14642ce87e70fda4fc47ef849b200a40da7e2c45508a213347e253d18b1a497a8bbcf0724ee1cdc7ef87670e6a45bc00b810b01022e1c5c49177017a1464237806d00de02342618191033218c4706814f06fa50dc1ab8424a63f05643ad5283887a11328c6c107231946be2fb8f14a31b0934403515d80de03f4042507d80de025c3ec814f230634ba81bce0d27561092800c0bd26c93d0611c8f3b802603ba757c4b301e22e1c5c48e691a5e50bc733815d0f9a3e748de8e0d023e109479d82490aae3aba79dcf0722ba1092796c0ff021604547068e6712fa32524f9c45f08ba03b24f7c2631e3126d6698913286ef0e1c1bb89ee92b70d841414959884e10a433a47018e021b1a40ac63b206e20521bcc379135a256427089b886f30de44ab84d912b50de626d84dd13690da61b4838106f227ca531cb5b2002298c5194eed8d56240c4828c869dcb34c49144e71821e041c6d54b5b8d4e2d6a5abc6d916ad114e21f845287db094c1f6429985324632409c43b1025385e21f90c08e230d0c388475580ee1d5256ec10d15b90ef608394f8869f0ef41a74ad5821a2b526d8cd691cd12a5e01393d088c7164454b40af815e118a395c0ff0e5534e622191ae993f10dc9414b9f88563b925cec66d085927864f086ad14ad220639f8bcd26491aae98f86ab0476013c64f89050aaa3cea355c00d1102327c02680f1173e2e747348d39263e3bb4011907d1e8209fc70b843d040611cc3558e7123f61ebc05e8f2d1fde36c2355c00d009a03c45cf8b9d1cd21aac69c4e17a63e3bb40068b9f173a39a469c8881193e41f47a0827f00460134078844f099a3cb4a93820308e61ebc73886ab92fa3fdc70b86ab1b61549e00684510bca113c98f8eed173e2e747348d3920fa3d0413f90fd0a4a39c421283e52662442283ec00d1f863cea440c8811e753ae628c92a291034c7c776800d173e2e747348d390082155413b8eb921fa4c641018fc3084a3d0413f86a910de1ab44404eb9801a155475c8019173e2e747348d391ce241f402487310e6a3e848b795271b6211b42358f2d226650bc9b88202aa4f00342aa8eb900324c7c7768b9f173a39a469c80bd010a4d940038e171f9647ec7a0936ba3ce080a98fd31f001a2e7c5ce91991e764dac3088fb9043e00a401380390fde3fcca4882d1050e4802a3dc46b22654c7e0068b9f28764dac79d529f9f4254ba83ed07d08da53028e5c439007a1ca20efc03902c246fc0ef809ea347149410150578876468c398924f0002000c9014f3782f60d748344f3584164802799c29f02f24cf2794c0252102472a774c10b22ed080e101800c80d3111c0344b918afe2e447d94eb59fee01340278035006607840d1826708aa11bc2ba8d358c62156264dcfb31733415c88442678b521152101cf3304063f0c79b420384ce154c79a8eb50fda3f7c10184250c1a1142101cb991936080c794867d089e013428480f10985099e1338441087e34d479b91090e7e415475ac2670aaa))) (q (ReplayFast.packedGroup 6 0x81e76a81e98e7207362828fb2838f3e44301860d0c5e071c05589930816233436988d881470c4431786c306260a940518370838f0c1c32c40a384fe00f416a82e105be221c01c8883111a22144498863065e0ecc1b3864303d20d3c3cd877926960c141038fcb039a071c39f8725014602ac4444371885230641b88b4107ca102e01c88ab082e02ac453437198320c4418a8313060e30443178635225241cc34e8be30cfa233219ac313062205d4152951510d90ade4c88313062205d4152897905c60b8415b8239066a301413f8abe866b0c44183860d082200e40d38f90856f061c4bc899106260c440ba82a5060e0adc30684110072069c7c89468856f0c4c1888175054a25e4319862f0ab21c4430385a70b5230243618974830f25e44c88313062205d415283070c6a52042d489e3030e301455f8617173609fc19a82b70e161c542048039089e03140d0842709a611ba19ac2e105be220c1b38884856f18bc17082df1396274c1b9837113b651bc4904187838a0c4c18882a50c5e0c1c17082df0c1a15cc205869f030e0adc4b789cb13a627644ed83290c7a202215bc2e105be0adc197833513a2275c4f689eb06ce18ec3be4335865e0b8416f833513d227544e781e906da18f4491433585c20b7c3718931084a0db44e442b792da25c44988972830f061c15582b7174609fc5584187862218bc36182e105be061c51b89fd1472285c5168985066a18e4404c3730efb07a44914187830e22c40f382e105be18fc4fc8a13065218f41b989228c7f18e445f86cd0efa202431f418785c20b7c4bb897b1302260c1b9818693c7264412c9480932315d4183831304460784a8746d18d9a1b444f1498f874a06ca4c6c0231d5125e65b58175178e2ee46b48553177e326c5594975931a2644366898e914b0b7c1728fd4913f10d413f87fa856f0b8416f897905c20b7c1b6837d12e905d64528bb9114a05d421f85f1009e18cc31a929d0ab2078401c8ff508dd05d64528bb9114a17fc5bc85fb0be217fc0ba88a50bca0adc44f81ff153a0c1c189822303fe0b8c17090ad2596096413c92fb15aa2b745914a9d85c60b8454e8a6914e20f9415e8781215a3e848cd489f8bca22940ba85ff0be217ec15b843f18260b8c16f889f03ca2b5c17182e1215a096413c8ae5168a1094a868faa95cb436c5918fab244e2f8256bc2e305c22b3c856825904f2436c558489f914a17c4436c6330ab10ade21f82b703fe4a4215bc43f18260b8c170889f10da44a415b8be921da2bca15bc62f087e44a434e82b70e7248ec76a8ad715ca4a4433e81e110fd0ade17182e120f253fc15b50ed822a43b2436d129153a0c1c31783130d3a2a1c33e886d10fe0784111489f8c5e0c4418382df05ca031404f80f1026604c434e840b24222a7444f8a7ca4230b8c17090eda9fe4bea609ca93158a304c90890ed16764a440ff82b70f023e8495652918c6a44a401c80c508dd43b690883e52522053c0a8815921d94b2e0ba950ea53b0134266844e914b155445250db8cfe0f8486d85a2914b17d42fb85f90bca4a746b488a496eb167c3f38f390e522dd424d951715f522965b582e305c242b4a87827904be2f3c559800d1f560f84998489d913a0d9c452489f87c2227a94ec5f90bee0b8c17090ad02ea09e45b58a81169a394455951c3805200d2887c5751d85427e18b8222a10312ac88748cd919a105c45e506396ca033264acc950cfa324278cc62708dd3bbe7d087489ddb5284a4d4d99802e3662775c3c7078a018a499cdc7126638b26fcd1c3037e07dc1184c7b9bf232d41208c7a9dcf443c4a4909e9cb31294250807e9c23531c6be4dff8a2e142c66041f583ea07ec00a4d99822a49dc690d1dd0119018e0128062929b1c3420748bf866a079c10344e1802608e226ec4e109ba218426c885489bb136c26e88be9297252c37086cd1299321e62d8c9d020a32ca3ffc11902022c2a3c8c791190e1ffc08a8e10990f1e44a964c37820204647154b65a12a4802270c8c9116a138442b495392a6537c62d495392a638540868dea92a7040407a8e6e929f191c32487169297252c4a786d512a52c96073818095070534a0781428f232a0c3c88c37020a310a3c8c0fd0f212a0e08987fe81cf4b5c0734a7f849e1a1c9eb49b1936229cc544811114fd26c64d88b95021a2cc24d8c10f02322c92016c02d00c523b6213844e83bb077417e41ef83de3c6210cc511260107ae5b28e5915062d9472c81eb11da366410c8425040614446908c870072030c23f8473001a3bac831855504ee3bb44d685bb0a5a3b9a476c1eb16ca42dc72c4219801a2d9472c93191dd507ae0f582191dd507ae0068b651cb207ac98c842511da080c69085531f8600cc2ba86ab04ee3bb4777900b0bce11cc4d741eb9a4226c40f681eb20c609dc2c98232936323b45b28e592102088a476c02f004e080c690847f08e6418c13b8eed11da124477585771361348694e8d2116ca39647fc8ee712fa37fc7fb8d991dbe080c541d0fd0019077e01c81611506077a5b3c15121ba53b25b2d2cb1dce06345b38b65001a3bac5e885550aa639a41018d210a2611cc0ac846708f24d9c643804d21f613349dbc18312c14d9e020890504ee21da99bcf9d0ec21d6a965d0630d564b2c101800d087a113c29284250cfa) (q (ReplayFast.packedGroup 6 0x4d4225fd0d30f2a495c25f48638bf2087c8668310909b091c7d987e70fe23e848728fcb00024b3a404c127094a1db43aa81888ff709040f545afa1b216ba3e4c12323c11f0e1ae828721f11e6e84d845f22651df621e842c81ab035439f47798c5e43dc637462f848e18bc11f8e530aaa3a52392c0b5152d1c46976807504151c2e2ca8359209518be11f85570c5d18ee01290a08c6710f4253842c8c5f154c00f454786ae08dc0e18ee6899f133c4a886df1285133e36c86ef128d11ee9468188882337ac26784111bc211ec6ef82410a8d170622e842c830b4e140c244cf9bd6133c2aa8dde8acf117423744cf899e151e2a98dec8a1b125c0e4867d0a1a49243f644cf9bca133c62684111bc22bdc57a942b1f86339c6f78023086a09fc2f4857f22121fec3a292d303fe41e43fc8de300720ae42e083e1082e37c4055860d1171133e2678def00322bdc57a8de51cd210fc2fb8ce7008a1cc42c890c11f4211747d5913304f219bc2ef44cf8822081c6f0441188223792245c4c7019911ee2aa8dea882310446f68af70056339c01e91991bde15fc23d846d1bce37ac308821f1f72115422880390052142421e80b90fde37a432791d908e61f24249447b95ee37ac8cc8611043e486c7dc44119bd61784208860b043e115401c82570a8d104621f85e0881b1fe488c440ba67e01921dbc46b24510b5e16b83b71f620dc20cec19d25c50ef61e4914285df0f4417743718c7a0df4178434f83de00da19ac33d060102d605a9266862702e401c4311862200a401393fe862300cc01a821109090c1620390e885ab01bc8b042c78afe10ec3e142898462028c12a802b05c60b1c8cc845108da10f41b8828905aa2b2c5fb942f16810b5601582c723320b8c051846d08a210f412a9085003a0dc414482e505c2514418a8311031203bc22a850905aa0c4c1a783050f9a3e8464f8abb2a5e2c32189c47316650b5617282e1058e028ca288451087a0c54015831105c646641b8818901de18bc364863520e60c4c319856b04d20b5455394fd16650b5618a82c701460b8c8cc8451087a00ac188825508da421400e837103120a2422a8509069e0c1416a8c9f0fae15542a98b5321ca496c5f84289862a0c440c4862f0d9218d483983130c6615ac0518b2f17c60a2419a826886e318cc06291b107790b565ec8bed193e3012163c2c704aa0b8c015846d175a00ec00c83711606040c24d950128fa2efc5e3824d05a90dc6559846d175a0b84a4e8b29249e1cc47d0840b171a540c5d942e386e22ee412a837115c2005c2aa8553043e2d345df824d00720b8c05c800d05da044c690804885c7028c18382e3290e3ee2205cfa12a1247ba1b8c255014618d418a919908a210a4934843d210a00742058370877b00e410995010ab10ece24d929486e318bc18886c9014611540158633060e18d418a865b08de14b429584cd0996033401c82130ab24e0c20683710766488c567437181460dc21d9c3bd014621344a58b4507662fea205c0a306260c1c31a821f294e11ba1d9c0bd23f50dc69118af2869f03c408783bd01ea031c584846d15a10cd619a815902a62adca858aa2866b2aec5ea81512a162c32182c10f05c20b949c084bd092a126c0778b0c85bf093495142d5a7e21ee2161c0f502a220da15bc8cb091622da144c47317a909567df80a315023f2412a8ba5151618cc3178313062218d418a919908aa11ec54c856b0d9214b4538818917260a2212acfbf1502028c319862f06260c4431a831523321144a288a990ad649a421e844115161b2412a93790316262c144c47304d325944b585b512c509567df863508de02647c78a8e846308c46b48aac846308c4189831105c60b8402a82a5047210a45b580a308a108c60518fa516d5061e5ad8d19147105d633e8290814705d4051823b1ad2543a0bac2550c22182c0ba8633038a15620bac2550c16028c11d82e305c205d415b8b5c82eb0954309860b0c5e09a434e80a304760954305861304d2061c0ba8611060e195c188862f0bfe1b0c171831505c20b7ca7b823105820b0c1449481074e2aac0c08b6316362be4267815128e22182134c0a304760b8c17082b704d2028c11d82e305c20b7c16a83a9058608c2134d0f701450956a8082550c6615645df8255014609a45a6824d150109a63078bbf04aa028c11d862f05c60b8416f8b4d0496003411882c3075209a434e42d585aa09341278b4a85ab29d41258a7c82eb0fec0ba4255814608ec17182e1056d061e317860b0c261a7a0bac62f05c20b7c1d483a702721a72051c0a30c6605d4308860b030d05d60518175150209540ba804f150105d60518175058f53ec5a64175814654045df81750afe179497a42b7a9020b04118417582ea2f1c05186110c1618cc0c3c2e305be061c8938558830f028c17182e105820b1c11840a39ad2028c4bc81870c1a2de20c3c2e105c60c4c1888175054a08e4214950f01462e0c0c38b7d0afe2ab401e843b12f2179414886170aaa2d1c15b8b710cfa51945ba87f1163e439428d925b259a29e215bcb7d08da4a7456c8a7904ee201ca7b80fb15f5061e0ba95068147061c05141c79116224436b8892830f05d42b6856681472644189831102ea0a944bc862f05c60b840c382b7066a183430186c30472028c56781c70071) (ReplayFast.packedGroup 6 0x1eeca974819969603d440c4b4ba0ba10420fec02903f92d1e398925a968b0d5c08f934f04712c8e27d9142963f10f44f6439384720e4c119463d86fa18f2586c3ff0e411fee12587fa95f7043c5164af987be45fa57bc4730e591ebe69b813b19bd1cb601187ae861b0c348c4463d8c7a0dc4396868895eb303c0064af3825209d2576c3ff0e350cfe19f840903c2427a40bc81725c52b961a884208ef309143bc49899dee505c7ac487d8d56241443e89888a0741cc05985028817102c0334add87964b6a56cc1ed17892b5e0f68c7e95ab31a43438c64955b006c55645cf8856173a0d5c8a50355107607a841c93c7162c4f1421982720862197c10f065d0c162fe830490db09ac9a243818a4221b21bbc38106ed299636e8a64954b10c49ea4701802e2a9227cc43d22c506761a0819c87930f24380446188c213e2568c3c927f505f68ab817c959f510ca714ab1802e4dfa556c2491f292aae00b941c8fdf52143f74a658bca2992133c267009d2a96127944a9547191c9ef4a9d82224e52194d49d15d9072e19481ca94fb057c2084a7984be449227bc4f7204929761ea901494b70c2c7f84371864e0dc251cc14f23e128b60ac91f0942f043c8d74a1389364fc20e7c00b039d107600580091f3a3e8420e49fd804e41ca497c30d209d1e8e22187a2925b129c237492b98aa310407f8ca485c70b8c84a479b925a24ac370892e85cb27f417280c5018605c487e8a1308864734057845f1ff201fc090816928424164a0185010ce219dc1e7879b0d86463c9148d8d10da007c50b8ef71ff243f411e8ca921fa28b476a941727b128b687e8f58942f1aac0f58c9d1a6e213479e4a1385ca031406191cd08be127c216807f21461504090896e93fb031429191cc93f3044c90f49ed893e119c86149eb8b160d5c13089e99e7608da4f1c35704c249e24edc4310046056402c89d9a3ea453a4ebc607229510760a8841c9357271c2b242f193560bc408681110212310a4e3c43f03f307e481385d88e0f39d426045698e0e19721d2c3a5138d07ee0fd856889c3138407649d5a80e13024e9c5e9048e227c13f80011fcd273e14e8591047208cc1a88276939340dc83649c789a21a824e2c0991f15270e1ec85e5056221aa4dac1bd04b24caa4d5cd7b05e230e408b8c688ef7085c01c8ec306760792178c2f11ce20cbc64c42f19af63192102c02723bd072e31e81cb05e21dec10245ad8b5a1a8a330c1a12229102619f82c508110aa619b83990811081615482048657127c26942f38cc20cac179478b802642b2330c6610f1526a6a978eef26c90ed640b939a83f317640fc85de865f042c0888c3e84130064124804483cf0ed40f3832f0411269e28d94a2919b01bc9ac48cb919a232a4c8c49b020a092c4da42718d2e0bec13892ea931712c470b4985a4e21a724c1c60b08a91e4617d825925d5160633b85808ba3294c52a86e314450866297934c81f7086407d8113001a2c1c5818791020e104407885d11c4e14bc4a88e2093034d2413083b08ba3086407d89831c02044c0068b0716061e440838411002e03c42e893391c464b3c39c850520b219dc2338e1327a238922e8c21901f6260c7008113001a2c1c5818791002e03c470f85111c4226042a989511c46119c26282470bda44cc2e894191c4917461238b07160616342398431259e1ce439885050f7a0d642ce8675084617424c0cb07160626024c1c113043200343c8810701f610441fd8b07160603c471089811f1e15546c685490baa119c31b835586aa0eaa4c0c4cb12a125ee46388c50dc622a24bcd0c7053125462a484670f3e532c26949338b920d644ac4791843203ec08a8e1c8663087c1f68d8c8433045410c80fb1266380c083841100820204715879104a60cc2499c115043203ec0838411008202045858b0912f2149c714921519de104c5aa863708b611cc0118e2b1f86154c4a88e2f126617a445c497992f208fc1238df70aae38b24bcd28919de48ec3988fa1089e10fc8848e2e92ef15d430b42198432041c07d84110a5a044c078897726323f0c94490fd08aa44a4308842728b652e43fe89791c8a386471b8e0b0a22091c43c839f2a5125e622a8611014625e42338549109a07ac57e94ca92f333ac5528693248d25de08380fb082225dc90a8cf292ef03c407d8107082208644bb85b10a5a044c22a9129109a109ca2d897912da07aa4bcc0f101f6041c2088bd112ee14b4894842728b6119c23c85b128761ff471994a91c7d25de08380fb0822044c078897724d638f24bbc52d08aa44a4213843f28b625b470c4219820e03ec208811301e2086471d89770d3638524bbc52d11da516a10cc10701f61044078852d26323f0c87e844f08aa109c301945b1c86390471a87fd043125d6301845492e7096485c49718b1609849a0496f8f3e4e824b6c69b0d32185a4b1c6771c25254608a801701f6020402086030bee24cc717894ba59e3e8c7e5494394b629743718a28926317cc93149238f3e45f2490c30d06120622466c8cd13521b344d348cd8db21b4c4e148cb938e26ac37189c4917f1a5c13092aa916f04ec98a48ab8a42410a40ac3c3078a42b2196c32d1029224e24b867d23c522460df8297175113e627c92c4911b0f1c0c4488587c208f415c4883892e10dc925486d893e)))) (q (q (ReplayFast.packedGroup 6 0x8c21a858528ae3e9c13a800d0aae007c13191e101e20474710872b1b7604bc73d83df2a5e054428c8f24a8af2ee45dd8023007a155c00f8019047e4c9439887371f423f7c7d5827928ae36eca36800d02320574a34546d97722eec011826128ee38845f09469a0a23d42a2bc5851dba291c7a891e91c41047607891e9023a3d44a2b8e7aa8bb392ca7a8df484eb2e1c13a8af31b7639eca7a8e208bdf350c6b485ee9d73043c75c54578a1e276a7d3cfa71951512e21f85850b831704237542ba3923e9c6a1541da45610b29fac00d227a4fd472d541988ca01fa533c317204e299aa07c2a70512501e2a88e70a7ff093c12381ea9b5f041c0868daea123084c848454b837a3cfc4da93b1040a152a9fed0c718114fee128911b0ea600e29efc2fb0262027a9eac42b1a714f060fa856aa15f19fc857539f821a4e7a9d4c10f020e37229d0c11301f64c8c355539f820e36ca9cdc10f021a3cba85dc0c527511c4617d81bd0b22096482589b5201e06ec1a892bf05de431c38884c7016a02da3bfc02b004a06f48bd93cb21760054071877ea72b1a0435552df89364ff245fc11f06b603aa166d46d059917be98888bf0bdd3b562c5826125bd12fe11d84be926316142f9828b04ae2ea449895250a8a070c76a526d8056347276dc16522f5253e34a852f129e3b6a7d7d26d24893b561458f1b1daa3eba9c1c6bd0bb51f0e0b387c28ce317cc145825719ae3c6c167854507e2101c7f185db088619c436240d581aa2e329c0c06f01fa022a9bfc52f0242129426984670d1e44ca9bcc5331185406e242901aa6d73634761854908ce18dc1af8595050e08e29b3d27b218d4d462a98d94a69f154c76b534d9bf63cc46ca528584d64a129a5c19901720a529a2c14d108d4d06a1f80faa67f04c40d653318d76177a98ac0b926154c362528218a6170bb4089808690c717e41538289043e5214431530186be0a0a97fc2ed0d554bee0378ce6a5eb0abc1c552d7892a49d206fc68701be423a966c311053605be0b78062a34f4c446074f89893a03647c491a6981f111c60751ad83fe0ac49858036a17f110c0118fa10f66016c5c68279029e17748d690bea5970464a5652c58b22448a523c49b01b201bc1a68a46a4cf12bc93342dd869a06d416e52af86c2207a0adc731179a3e840ad91af8f6a1f6c8d74d3980463e843d9805b1a722e328d7c41b235e138a956c27710f546be2ad91aea55700a415252918d6244ca93cc35b01d949ae24d89d4a4d34eac9b5526786c2427a931c2ff0431495e22190c10b2219ca928c34d03a1456603d918e9e0f08f47834275826a09d288bc0251ad24564019846f0442030c9868627222d01a69788068a48f183c9224ce78046339a91ec495085930462218c10a44f34c486084a7894e44ca911c6870849486e2c892d0a423338c0918cf6a40706f44da93b1040a445a8f1ccbb0aa632f28efc4ab1fb50606190831b030242928d7c6a70bb5462635384e8a2ff111c860517d8d5e4e7a791cfab06b23c8a8bcc4a5025a278a8b5c361274d458e4a894cb06b614e43578958a2c308ec1bf87faa2af45bc3b88ba2a29730e4027514387be4eca89ecded05220f8c0f550f98aa6357a87bc30b03e543b624f945ca1b71d2c04350d99dd6102285cc24b0d0e044473350b584a60d5c97f509f971a3eac0a782790f171e2c077507380da3ba282ec6530915413e08587869d433a8425a504388d62524899440b804a102a81fc5911bd7110c6988dea9fbb110c8608d311fb940562fa91229747006c11e8ba29fe3002ca734fe786c225627eac44908593f3e34387338e66401278ec4971e3a524a7e4c68721693ec61258ba382122e8a7cac4430b9a428a79dd10904fe5432777c0b91cd93b5622192711bd53aa62c5886c9ceb053c8bd4e7186ae3b9a6f8c2ed1be139b617680869be302f404349a78222269a6f7c01b200137a66f48f689bdb0f7c73649eb829e27aa6f5c443080a3f3c2164de9829e05449288e2e9bcf00fc91e4de5888634c26f1c35b12b137861329482902b0a4c40a82d09bbf0d4c0774d7b84a60b2a11ac359046934e60a782791a71348608184109a33053442548bf84c222fc2c2844703ae0a7c32f906f17520d640e185450c6e178c2538b788bdf1614012844703ae0a7c7c68471215a15142ee85e30bde0f5427d8b7888331e6420c4cef843e33ae7fa803899cf4abc84648218bfa208264fc70b231d1cae00d872a98ff0a8c0454c4d9f424232392c2ef0e49310e1e8903f054919ce339823685d70bac8b54c39804a00cc8359193098e08940314c19809e111489e4c138fa245bc04345af8b1616ba325c64b28ad304635a81f882ff04640bf4c0f8a92248a604c0770029301608d935a85bb162c11c42db85b60b74391457186720c020f8c1f10ae2409a5fdc04304061cd41768aad17d345bc9e04be182be10e408191f093231a1c4c84ba385da2e7e9e094e6973701dc0748755031245e40e94a1d973628942408a1c973712342438a1a97271b4c36c88d4811b133426583b0810f023400180869707008c21a9203000647ca5becc9723ce40925bcd143173a1b125bac44513d92dc600b80fb009124b624f892c8f7703d43dd4b6b892a385a5b1c43d0956430a5a9c43d0a3e10b48b690a3173d2d2e51f92728f77) (q (ReplayFast.packedGroup 6 0x3d547a38ca71dea39e47a98247265a1cc47d08f511eae1ec46a082eb97663eac175827906ae3a8484f47b19e8e39e4123932d0e6e1d9c0878e790a921ec48bd86af029e2edc5d9881f1b7214649874a61a32a086252bc01720011d1e3a382c6946721346a04a2f88461cea463c0c527bd1b7612c887a8da71644825456990e6154c2b446cf823a3d6a2e8c11d047e195a2b4c11d0d9617443fe85110dba15a436a46578aae3b1a2e8c5d10a22047432b45d1823a1b2c32a85110ba24fac36746578d96195c36986a70cba1b8a32bc6cb14ae4fac3fe86568da71b2c36986578cae1742367c8c90d9e231a328d22b0ca1226e517889b189528be07d8cb701fe317a4fbc40f227a288a0b7c6c70d5a05ba104c2091fc24b2a378c43b02be4a1c99d805e8ddf4cec94346d793ee3bda1b7c6f106de1b5c37786df14c11b5e1b786f114661b5c51749f78bd63d6a4e1c11f01d5228e83a853306dd226e6e481031aed21ae435889b138627da44dc8ad0556223a1b9c8a311a20dcc44d4add95ba3bf232bc6c70612195a36dc07527bd1b5636a86db119e1b5c46946d59192231436a88c296a70914857427581f209d21dec42b0779129e25484a695b3479c92b4a59893e2d4a40cc04110310cfe07a8b66858b0b1419f495b8c5a256a529d39b271128ae32490208ce719345154387885619ca0e5c3870395289e6b4942293e3163c4f842bf857e2b620bec3d102f9289601e9046935714fc4d541e78556079a16bc32705ad256e311895a85e70dcc179434f80520d3a163c03d058d28667fc8eb49423059ca1b4a0b834600e24fbc2ad110d0a7614e85da93cf40941e585da91af144477a48d59a463bd46448e011b36080621c8200912f29f4a558d0085eb085c17a83f701960d2a371ca53112e2952370c6e30dc21b9c37688d48dc322bc37088b091534444a3895290dde235a375c8cf11a61b3446846d394ae29543698a228dbb22a446186dd11911b6e37586db11ad0db645688a306da234244bc6cd14ad1b6644b86d90dda1b7446b49e5946e003236cc8cf0db2234a371c8d1119e1b8c45646e5861a530a2e8c5d10dca29643768a268dcb1b9c37286e11449236646c8b932a5622ba368c9e50da2279a4f8c4a927c1250e4a18b5714b21b4c512489d913a282c50c489d913a0df41b98a10913b27c41b689f6912f22b445786d51165225644b889d06da0df444a4a65990e30dc70a81031e55285650a800c94c70f541e885de946f28dc6528117188128de08c81131b6d2856a33945d19491bfe9ab80e886ef1ad4294871e86df1bc48018a530db2288a1b4c3690dfe0ddc4fd836f1429061e5ad818714c629943708a3686d30f641b486fe866f0ebc1d68337060121ce365853286cf21cc1b38874953b11b462042638d02098a1f1c681153a0f8c0a79221071552b608b94aca9db08fc2dd4185830a0192a71c49b1d71537e00c8aaca5331d8c3b087571f424a62a6ac00723e146b6a6a91810e310ace8d682b2a98f05648a754bf8a3202f416a54b987be4e5aa50d23911f1526e9468a96a90f350ca0dcf511c42057ca0d525184f24942688d4811a22090c6875483a9023a941218eb2839f0bb408981cea903092411f81ea9b4f0a4c35b83f31b4d51f608c828d243d2fa67988cec955b0bb44fc8aad17d21cd2a3bc49b19d900160ff8004a52707bc1114105820a1f62892c49b02064a4a87fc29f0f6241ec89290fe839f073c04541d7971a29f41758e78823b075c08e493188e646ba0ebc1d7054e0a242a9893084eb10d40118274a8db006400b8d8ea8d3339c86e80030f7151760828c5483af075ca2bcfc12857154c65453698bae15ea84dc40f10a529f60ac8a7c83af155c0eb44a181f604046b741d783ae154c6a1811d233a12849b48553213608fc00f509b88da50ac8bc800d21361cc46dd9447802e511a84dd51b1f422e34933814f21362eec03e9228a85711b47a8942b0e624c945b88d8ea857008c7d0908d1c410ef621383bd0bbd12862ab85531cf6154c00f93690aa6075c8ce8d4300463d4444091ee83af04740eb8553094612845dd8bb924514da6a8c811ca33b154c77b518b8206467205ac0b508fd41465718ae10c6d40be7988e009f4f1084900472b80ee046c8df451b87ca146c0ca4651823e278a08ec553023917ce00c91f2823b04747a4420d802e041c3cb91ee823b194408e82892856008c2c28ef70be6155c1068bbb003e388400c8b8317c239ec7a8844314ce3632338d523249e104216ece4b170637d2106c11d28560b743288ef70aae0a24011843523d22eec00f8f51003211cc57d8e7b0236083491c800d02322112328c65104da32a2328c11d1ded0b7608e942b0e5640bc338811d28561cac2ab8289004610d401e918b0ca23e9c00c80430e621cd47d08f9d1f5609e49b4905100320b7420850519f422e0c1758b0720a14da66be8b831add462ea15872b0aae008c21a91e923164a1676e8f50a317363c7088d7d1b720064516502f804600f46cd801724ee1cc439a8fa11f56462c8178e00a31709e47ce82dd80de462c16e8726a05f47a476e8ef49f4f51746c7420d8be609ac817811f250a083410d829324564da2792caf7194d1cae7e08fa68bdf2bdc77a42eb804647bca978e1e84eb054417542638a2e4e3a08ecf490bde) (ReplayFast.packedGroup 6 0xd7c4ac94cb21310a665ab91c92042008c156802905310abe050900316ae029405391c907760a740eb80c30842031406582af0a9207c42338637257e4e0a157d46d259e1cc43d98fa107762d5c16e41d781422d5c0529003014e47241dd829d03ae0abc236946d0a92119c49192cf0c6e10bc3988fa10f6600dc00e84730836156c2bd8037003a00444e782950ca635248468314855f02848018b57014a029c8e4829d0776075c01b8027005200741568037002211cc15789cf05290abe01b801d226a0abc3989325008e3afc078811924f60032157c4311f421ecc20d855b0af6194c19e8d49293e423471342ad96ae47241dd9239053a51b496784310e623e843d984732042106c02d855b055e0ab42bd897f210e4d4a1ddc64b169e2ad413c8e50853b2acc5a6940b1ca1075e0508b57014a48e480180a723920a74236946d0a92119c96786370e623e840eb8d491b82475c18ad2671c4d0a760508b57014a48e480180a7062a526c210857703e223e429986b705390c5605280a120062d5c05391c928da4b3c3988fa10f660b74013803285bb10c4210902108e6008c7d5841b04f2156c2ed86b71e9e16ec6e042b182ce0d741eb40a78bd20eec7638f6317962f1c00c9239014e03146df85bb1e9a14bc2a484670f3e18dc10c868f001a302c2508aac814f11cc2f48ec700322f1c5e591d51a8e008c96787311f423eac05382af055a00dc4bf8029004e421a053cec7003247546a392cf0e621ef45e38bcb03fe075c7a69047092e142c5f084e51c4a053c05341d78a5e44ba053c221152e1cac5728c04814b02848018b5703ae02e416e80a5290a029c23685491d86122c18383410692248c9b4886a854335a460740a78142400c5ab81d701720b740529485201614d405380351d86007401383150562273c1508b4d0032427a150d20105410c56433886909b62b7c42842a18a6a03341a083491439029e0eb80a1200602945ab80b905ba009405384471ad252142a4831520e20a8483b84c70b1e207a263c5dd14c6407a18ac0a101720b7401280a7088e14d4a3680cd259e0d041a4857b08de42bc22e871f0ba610b2053c0a71f190b762f48e7f1d8e4444289932505621cdc50b876708da06640838dbe814b2d5c0ff9111005e08840ff8b57014a11b4a36906b259e0c5419087311ada3e8424581b51f2e392ca498d12814b00bc805853520f64214052832109b90296805853516ae00bc83d822103fe15242bb81f1103602940668421257e4e0c40f40a5898e030405280a7036a08ac8108f97286e0b7475f41d796ae400c0509117006600e4a2f801d0052009c0ff8221222242e4236946d0a92119c96787311f42273c56f902303ae18dc59691ef1569075ea8581d7156542e6019802708fe00e4110945f0a6a42e447c864721b544be2bb88f8a22f2d5c6b48025006e07fc88891a7004a00dc29a9239230223e2888c5e91cfe3b1c00c93250e6a285c8b7846d1b7e041c05e808500163e5a86dc9cf218d137618d86490312137285ccab3165250bc5d64a178e6e3f7c398803b1cfe285c7a650af8e6200ec7a78dc11e7204542cc8772a13f2acc5948bad08722bea473c48911cd2d6e01d8d131a8e2d6c9925047a042274c812cf4d0b7636fa810ccd90b7634fa801c0a1247211cc45c500195ae06a277ec833091222e275ad00b119d3a86019802708fe233a70acbfb0141321e0508c37a4722fee23988f791ee1244524432d935e29245018277091a0d9409c8a3d065a24fc0cf932301f5233e46788b8976b026c2454bb19cee144ca7448cf890e233a2b8c5d50ae200da5c9c3571e292d6e21b91b696af09041238c789467142c2399239147924e60a893c691df044c55647b18a5e086413b8903136e123c24088ef201626ba3d0cff7222d0d9e7f894ea85d711b48a541cd939e1082050cf511eae3d4c05081cd1ff23d4c0e682eb1dea3d4c7aa85e91cf215542368ec11b7202f48a58d4104fe4c5c10190d702120bb486d878285d739e45db8bb30aaa47242368ec11a8236e42a48467003602f43cf858d0c6e26a4357868f2466387a0e6c5551d8207346538019176e2ecc2368db90a921e7c9bf821901f62fea0e6cef5194e091c2aa8ec1264a0bac39c81cd1ea90bae73c83671a824c943988fa1003211b41758db927262fea1b3cbb71766303a050cf511ea602841b38f531e8e15544be804d1fee3b0470f937d01e204d46dc8203003601bc1768687071f022c15184c086cf3d1c77a85551d8209042a48e79176e2ecc96982030d0e04441b38db9103e14647e790b90e7e0e3c2bf8f54871f2edc5d98d6d1a82499c0eb436787be0bb41c791570f4102867a38f5106ce02847aa8f531dea329c5db8bb3259a28ca050cef5194e3d448e48d411ea6091c2c880a104061a1c08c84198ee6011a050c0a10aaa3b02050cf5707fe0d940118435031a091c01d8bb1176a006499287310e6e3e847ef8fab171a09e413d827d029e2d1470f8103148e36e409880c5035a02849be85092541028649c80a111cd0d9e1b38f471ea63bd46538e79048e07a499643679ea23d5c7aa8b570f62155477a8e7904060f7c7a38ca7021e3d4c123932d0e721e94343838b069a0e3c5db8bb31d8209dc176841910fe0d9c6dc8077225e4344a1b47b19dea329c3d88f5296af))) (q (ReplayFast.packedGroup 6 0xb4a0b8f5d177601a45138d43062a32a47fb897d1ff236ec7108edf1e910c56a0b82471776289c5dc8f5d062a14bc2369487065b302c233868f231d0c565dd8bb91e92136c24b850b0e2200340adc119065901a6a0b815b009a3fdc4be806901e236ec71092fb1a85056e00f8ca900320904a0b815b1e9211b46dd801917762ee4794948711de0c520adc4730862505c24b850b0686388476d8d43259e008c0ad43438076040c02487310e6e3ce47ef8599271d00b61b680a5014200b40268ff9026a013c12d9239201211cc0068a4b0d0e3d22196d2e702fd05962978699161900b605080a506da00b40b2832d201603141a18ca9048e136a1a1cfe91eba14bc2398a49091a28f2196c55123aa00dc89a80110052009c05a8bfb1a86191c9a486550cb60d0c0f283070612174c1968ca88ba7119c3cf852f0c6e1a3c8b2871d085a1abc224432d84760cb49ef9153293e003407880470e721cc428290dd28023872196c23b04b200344f280470e721414a008f4882cb0594805802f03c2076c0f8832d048e4fdc327432d9376105c4d74165a302076c05a8bfa805b2d5c1b680a50142174c3188479195200b40658fe9018a0c046dd84730b760cb47a4402d814a00b465485d30c6211e41b680a123aa44d45fd8d432692195432d834306120594236852f16ae51b496787390a0a168c2edc6771816506a0b2c631200e2d54a4f809f20be51bc006827721e20da2016c5d30a7e150c31880a5200e164c1b6866108da192c061802f1f6a2bfc94583171cb201fc216802d0892176c3d886c4805b0594016464ba302174c318864a8cc3174c1b68661018a2d52330d181190d192e23c8e148ba702942ac44db9e9216ec6dd44d9804a4a2c033435382ce0d4c4e1436d8ba60294050836d282e013407884731cf6144c8e48d430e5a276c9dc8f4886e73bac330436d8ba6028491c804d009e192c45c84d1099a050487d88c3001a136c26c885b11a629e41ea837305520db2335c48711fd19a60ac93988c9714d432588c28c9f2a14540824516ae327c006464b8a26142c73b45d3814a02842e98ca908ce11b4123864b282e2ee45dd8e7b1b761634289843108e648ec083875f0e6e38843b384a50eb610b40ac84471a85192e91c846d1cf636ec2898473020e28f4266893e8ba702940508ca91e92125c1238eb91cf5163e76e8dba8aef409c0f891c289bb125c28586870975131e08488de8777125c75c4315894a086400642b1a4720c0c4cb40a7803215243cf80a6855b060c44b885683af3c7c04340a5814a155405081d7009a3fdc7fc8135009e0c0c0069239082616b4156868708e622f2157c2ed140d0ab66db88991d7d075e052855501420ac42f4923905fe0ab4259850b0a6a075c23582af08720c547408b2d165239fc72591330b1a090423986af135a0eec33b86870e2e1c74006915b07221bec33a43bb892e12ec52087cd0cd619a43de920f112e2e02157c46b096614d428592391a022acc55a847322660abc0068949112e4eda157c68707be04445208a1b127a4d5404c88f883af142c0eb82af1c9635f476f847308224eac006830329dd0abe01182ae855b028491c82ad08da14d473b837f88e6144c45a42ad814a028415882ff247217a4156837f014a119c17f85490aaa02841dd8e81165a2ca473f8e4b1afa44cc49184730d1e1abc4ac931706c20034181889703060bb44ae43bb82b22e3439f87430e961dbc3b387dd0775124e289875b017a03c40cb849309a60f6432787190a710eee98b800d077616441eb8ae115c637048288aa50f3e1a3c35792331add0f5e084875a877736fc5d18ec686ff14d473b8db708e6144c0ac80bd067b258447a82dd92424b8a156c5491a9234045598ab51a7e33642398d470a261e7c491843108ce1d7c214913322fa33b20ebcd011a2633640eb87d50f9a1f447e88f9d22de36a45d182ac8563028491c82dd0a6a0ac428594e8862b05643b5939900190bfe012804f1d6230e216ec0a5014248e42aa846d05d6119c17f82dd067a4c5c0068303062a392c3f18d7c867b119c2a48d491a022acc55a8cd908e6144c8998923086228f43af86af0d1e25642668ced127e0d6c9de42dd88920b7217fc23b048a0dfc00642dd85ba152417f4315804605648f7873f0e8641543ee9305174d0bfe98b800d05fe2cb4594914685ff008c8f78f3b0e7e3b1c6df874b0ede2e8a16ec54915662ad4899879f22810ac629a8bb0855f481c07881112582014a156c00d275633b20ebcd01209e3362052c5550149029e10c88ef001902965ab90030bd202840528c79195e32b423980a703ae329417f846d0432310414ec00d04ee0a66181923905da265a0ebc50b0bd232b48e48c29004611cc2188a851502075c62080c502c631540af908d04234cec5c041d78a16125c8e48c29004600f42398431150a2a0476f8c5502c6032c06192bf235e434ca20879482c700e4108822102c64afc84384210d6e0ac20b1c02702c601e491c80b6814f029405084730862400c2f48cad150a2a0463385131ada30a40ac872d171a329439f874308da1d5c3b387dd188236a427492392286315425c800d06ae2282052c2af014a075c06280c301422d5c80180a723920eec14e82990a92119c3cf86370186032c86092bf055a25e424242ad8d7a) (q (ReplayFast.packedGroup 6 0x3514884873f179a090c023811902263d2c2368dbc8ebb22843ae84d890a305a408f81ae8ebb05c43ae8851001a21f41c08d3e90fb0ffc294838111323d32428c17110a2237c080811310f923fe294816924ba048460580af035e1bdc28048df82e2351c123889783d2011a428c8510202225c236944c912f044c6df88972211214612380470e623e848848f4d17962f1c2368dbf1eb61554053c0a71d8d1d760b8841910a21d7408a810310fb2fa466c485187fe14a43ae8103287e2264712475d8a5205c4a1f8247008e0ffc43e88510eba053c062933e883300343438119048e106206fc119008e1cdc7ef80de9143136445088df11563d2a46fc8a109b2091c22c86b50a523e540b888df07fe43a434c8bad1a7e10d43f0859101f634e46db87310e22496c75f48df888605c446f911d1a7d237e006845911a612842368a1491a7091c3f048a189b211640b888a11a8a388c08187e1047e3b142c88555182122862948f95114222f4123845902e233b4081849b15660ffc87486770a523e5426087d721ca0be42c18cd90e22344a45ec24708b21ad429484350fc203ec0818b031ade16443888d39168e37d2450c00d0966116450a824702e21f84676873b89361a1c39d80468fc31ad42948435042a011c0a7873127aa1f8244cc27f0afe17a401191090b861cfc353905512c61c7244bc27f0bd2090c39f874520aa41e47098383057121a6a1f8e268ebb21a443592770e623e843ae887d8e721fe428287310076384c33b871d0d4e204c5098cec90d7005c01d8f5f1a8e38941238049086a126c27393770e6121a66b78dbf19b236f4433c49b0cc1214610a8d468f831f04023480d97320f023e0c7311f421ce428283c10ebb44246a244e785f21cc47d080170076351c712802309cd163e1488f61195e352471382470076005c17c80230e623e84273d19b148d13660108fc109b250ac01044d989ce00842a9811d17723d745dd84672452155c25191c71fb611248ea81a109b1139e01085531ea2008427385530b1e3d22273c0210aa63d448cb84e68b0700649ae44e78042154c7a484e7092e154c6a18e210046057c0818be100060352273c46b293a154c08e844917764704a0e44938072517c8f243bf80de03f49ac42ad9a8e38947a694bb1ea90856a828046804300840168ef882c711cc3af40a1825207aa010c02102c61d7417f40218eba00b414880a10042348c72d851302b210e45b78289171a11cc3a087430f821d9c3ee846d1dee2e9c27484671b36125435391330d1e124a010c75d02c600b40508b6d16d2396c7798d230a1e0084006853527560ab2010c4390a1e125c96a80210f9a15fc8e5402182b2125c96a81110f9a1f5c7d087bd23961da48f7930900ba139c2c18195004249bc1df82148ebb058c016875d01411b16700806f0d0e125c26087d50f9a14147ce85a1020a15fc69186c51df51d767fc8ef325e201347fb897d009e07ac0788d9b1c0201bc12d8ea300360bb463f815c89b300948ea84d9006a4a2c7db844700c60c5c0cf875c85331f340ae41658262031403b92391e8649ec1a790c7227e406a0b1c299005a02840b18e5b19120594289843108e611b46cd810720da02f400b875f0e6a1cdc700916f0ece04b43ad814f24aa02120b2ce5b19123bcc29a8edd1b36143c087843108e605947008aa527b61f6c519859921a6462a0b2c125247224f20b1c02d05320a440508b6f0512058c779852f027225440b24163892e32241ff850b252a11cc6cd80c50262058c69181a928d647b470081031089058e77b8555004632242858497252a366c062803b16de0a24751925b00321cc45f093f11c02058c77d42fb884e086214cc02d01420bec0f58c8927fe11cc77b855508da09dc75182991b350f562368d9a85f732249ff81eb1de6125c285815a831704e4297869907fe06bca1e871d07aa062a0ddc2fb004a06f412c89b5002a06ec9f347e3848e48ea3e3c7c703151d1e3a393228f63144c8a147a1a02e1cc4778479590fa4ab23a3c37524e51c7e28987198872127407b9299278d1c5e6dd92fb1c411bee01487ee8d8b25f497890fe8097031409781df00951ade7e49089280119863a3910889bf137c512464f82563fe4327835b246e15c2327c12b06b64e9c92683ab015a2232325c48d136d174e24b92a289bf204c26f9234853b0c2c152402d814200b45e18bbf1ec20a742e98e7d0862144c239864b1eb20bac2a4846d1a8a1e7c6de846702b22e3489987410e861a3c3e087670fba4624249464b88e639f47a582ff0e5a35122e9c29d005a02847fb897d1ff236f47118f4b1eb21e8476f8d44853b00b40508cab0ba63b1411f8019053a39f4218864b08da36f42898473020e02f43af80491c461ce439a87371fa245bc3b38ba3010a1d6c355806d029e51d2325c0a1005a174c14e8cab1cfa3b1411f83bb1e950a760168cab0ba63b1411f8f61177e2f0c050864b1e9611cc7ac846d1b7a15243cf821905390596297813907fe05947f481b28c9732ac7628019047e2efc5e18f590b7636f406291971a8a4c940118be10e62388c7d0816322123d7a318d143002e20343b145d3805a0db62aa8f588687046408a81030d5636f485d8e22862b3b746de407f80fe07ba052d16523c901a6297944314c100b61b680a50142) (ReplayFast.packedGroup 6 0x1c5c03a8b57009617b446f855b017201d475f804b0bda2d5c46f93250e621cd47d0916f175e2eb400b8f49259a34fc4268fab171a3d3413c814f0b222d1470e80fb2031156e00b804b0bda475469f92cf0e6221347a687b31f4234fc00b803b004610d47d58b8d0b2209e40a78b451c3a03ec8eb806f1e8e1c8c22181b50bba08e4119855b072a239c20d471780ea1c5c3c7ca9d19491c5e02585ed16ae1b2c38b846d1b1e2b84571946d08ce1e3c829864b0272219c66c92cf109a1ce43988dbf0a0a3e849e8858d259236e402e8d6f00464232433c46d15c62b8436581711e5248e46dc8dbf02de22aa325c00d04ee19fc4df89bd0996192a3c7c46708da2b8c57085ed23aa3364967884d0e721cc46df85051f424f442c685a3259236e433f800d027201746b7908d0012007483f8f968e2f01d45ab804b0bda237c5d68baf1d7e36dc00c91971a7e4b3c3988fa1109a3d3438b867700463eac5c685911e9209e40a78549168a207c70e8359211a27c47a3471780324f64967407580ea012c2f68b570966237c1d185170966020433e85ed0d961c5c49593c309851c5ea1f83570a66329c78a94e8874717b443e407596ae012c03a80c5074501d65ab804b00ea0e8e6c78c410737145c4a74075809617b45ab84b311be04c445286cb0cfa1c5c8ea8867150a30a462a803d086a126c3c78ca9195a15244b1807524f6027c32c846b14560e8c1cd89c092c72404248848914be292c8d280af013d219e2598517129e37d439d8866929f19f42f68019264a424c39b84232491237e365800d0cfe226613b8898915711cca7248a1a57e25ca44cc6a5137d21f608a867d05f228bc55548698d960034352944e80bb129402e932290cf4b9c8bb47179e62252483a85330d3a295202ec14f06ae1c5c02e481d9e8e38748eb8db68ee70d44825475da1320d345a9471784f213820e6c7171ea101d60098075039a44d226cd49519550fd600e8fca80e3040c822800329a9012e26c807107ea0a447e092f10096366c7fc8ef31df20034343811712fa013c700849b00de096c751801b05da0e3a025c529018a04bc0d983ff00950fd60388fc100e23fe426c817107ea3d845e98bcf1a923d3c01e897d25e2389c006849b086a4fb47b184432182129c7ae43f580e213641fa8721809e096c39043f5a5e23fdc2948ff91e32104c23786a30c6a0c4418c831707ea2b3a390cff91fee2d62080ce2301fe36f2038c071233a0404a158070820301c426c810101e21c8499c849f001a471c44c4721820201c426c87410e423d3c08188688e431d0407885290d2e0ffc390855313011cee75f81031be9040603884d902021cec99c800d0a46127c0b88695238e302c09985531c4236ec00b952100de005c39887351f4245bc04582ed0eba44245598d1304ba253a3aec11d0cad040603881010e77154c7ae410180e213640b881010aa63d242a98d430deb154c08e8f5b22124be46dd410189b2040403886970a520ffc390855326920984975410189b201c40b88553001a1b3c1218d4301a32e5c023407189b201c41488c8901a21c74779810107020032080c10102261bd238ec11502061bd68178d9a81a31364038829119123be4068871d07024ffc006829108da366c00b94470e6a45bc37a8e0100de022c1768ea30e53155477b46f5802e14a40b4925d181601b40578501010a1bd4954471d8e3a3be22e3c5c7288d1c7677981711a463bec21d857f007614a438e83ff0e76366c00b82e51c02126c03787290e921f3440e42e58a523c9c0b482e5283d1cee0b88d231e62380424d80d48e3b05c46918ef31df610ec2bf803b001a4ffc34387071c023cc46cd8773288d1c1e343849b0e525022068c0d111563bca068c4591c02126c644852902e2348c06883ff21d219dc06a87071b35035621a8023018a04c40d6814f01aa000c8f840d188b238046448ef9001a4ffc39d407189b21d746558caf0e3a01c46568171185209fc2bf85e901e214a45428a81004632a4433887d18aa03444a8800c81a3034407e8c4090fb14a40b4925d015e140435385c281a309140b88c2904fe10ec2bf85e91e623154330910901a21cfc99990550706167a433cca50e82219ca1f892a90cf05c46148f3110ce31523a0ca151e62279238eccab02e230a421a80230a5221f465685e90afe09fc88485c30e7e1d14353905520f21d0400683ff0e3a1a646528de7287e31523a0c5e90e8121f60b88c29086a14a435a845918aa22ac652849b10fa00341ff859121d234e433b940890fb10d43dbc49b0d0e13042c88d390f991d0612282b907b21c7433b93e280e305c46148435004614a45428a8108861ad42c891230bb209e42ad8fab19521d0425387b7235601c23aec4d90eba21f44508dc11e62389c081846d1e9d228644c93410019226608081131c4e3cc46e0487d90fa13643ae81711a923d8412380470e623e844268f6308862f3c5e984351f561644a1f8279217e177c7a786bb0b1e3d74a3d8dc090fb1d7426c8171001a35247b08247008e1ce43988fa1109a3d8c3d284351f56164413c90bf21323d3c1a680df0d0e4bd23aec4d911421d741a1cf5f178605c46a28bbf0a52442439f8f59179a21f4006889901e20d0c4a88f4a868749dc1a18103264a4d3244cc047047e1554762487d82e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb666c867f048a073469f83a3185225f4158d47713a9037e2a98d45048a3fdc2368c290e4634fa03ac00d00e6154c02580a3065a01d42598ff90aaa23f413b857308ce0c0c06f878f150a31e42c682ed1336121c92f82b081bf0c0c13b88fd001a17d42f280df1b7a3b14176887081bf51b402287390a0a168c33f8dc111de3b2203ac32d00e601d402585f50146037c02685750a9215b478c841314163f7433990751181037e2a98ca50aaa1baa03ac32d001a073402580730aa61b6402387371fbe1cc47d087390f4a010400685f51f5609e43778041001a179406f83f71b7a52b428b80751ea51c8e28b8717a11e108c0ad432d809601cc2fa846d1fee0cb46528caf0a2e00347fb804b0bea32bc1f08553195619fc122846d194a2a1405185e5256609e42a49099069a4abc50a8c55071649fc96f432d80e611b47fb800d009617d42a986d90e2e285402387390e621cdc28287a51f423f7c7d582790dde1794a00832c8e2f0314798949f247214cc8d288f88ddf3d2c3ae8f4e865b0fdc1318e2280e7012c03986190c3a00343778ff90d2a14bc605846d1b76350c6548243002e03ec19680488ddf350c02580730c321bbc7e08ca88ddf3d2400682430232011c196c7311f4244247ad4073865a01cc2edcff9195101ce08e8f59001a176c0e680731a850736078804d146d01ce02585e5065a00342ed811d00e618747a48ca912fa073471085290d6a1eda2edc32d1fee32a2196c04b0c3a1bbc236811d1eb214bc006811d0db2179405187170bb6044c2508ae30659176e6a180470a5e234c2ed87390a0a505238bc00d023a1b646a18717022636ea38bd46d008a1ce4282852f11a6168c33b8c0b290d1bbe7a4811d001a1b6402585e50232011c39c8505280204747ac46eb801a199435295411955163e2c78dc08dc3005c47746dd8cfe1a0478146d98486091c35546d585da044c04146cf82423902366c039147e2fd2362cb5706da32aa35ed0c91a65199611e82451d89187e37791ce8c3b187c08e861c87ef04742fa8f6086db2d5c11f8ec482df090c7f2804680eb00343a094a28097012c8ce8074809701d42ab80750aa60fdc02586cb0caa0db408e86d71a8600940b8816f0daa1bac36c869b14b6069c8e9803087ef0db403a811d0096154c36b86cb07ee12fe2a98d4287ef05c483a937886db01d42ab80750aa60fdc0258ff9023a1b5c7ad827f12e200341b6898d0f010fde03a855700ea012c7e085531952154c36783f7097e192e884873f179a15a6a36932500863afc08a8d8e897f10cc01e85531e623d2471081030936442428b80d1097e1cfa1fbc5691ea10db61f088850572090c63c4307a64a1cea03ac0751df201d45df804b0d962f0c18390351eb20db42a484670f3e44cc2c6831106121af432c86d50db2132ca8e436d80ea3d642aa80751e96012c18390351eb247246a28bc3177e0db44be8ff71c4636f42a48fdd1dbe3d4a1b6c075177e012c1838f5917860c447629035195608fc00c9325139e1ce40da8ec31fa21e72183c07506da01d41fb8bc3177e012c365864b0272199423689510622148c265830907de0c1c0c3830128b1192e03a83f71ff21e521fbc07500961b2c7a583f7009a4bc435586a50d020f84518904d0a2e29521fbc07506da01d46558f4b17862efc02586cb1d8a08fc1fb85170cca0c4418483ef0cb2012c37086770d96230c46888cf0c9613c4299466580ea3d6220fc49b25450fde36586ab0d02226203ac07521e601d42aa8ef7009601d41fb8555195219fc20f800c8c9721ec1cf86d887ef01d42aa8ca9009601d41fb841f848e17b436e43f787ee012c2f688d1083e17b426588c2883f012c36580750aaa1954284841f0d3e199436a441f8d8a012a1fbc0750aaa3bdc02580750c96107c02580750d960fdc362c5ed11a1192e33e85551e91156e123887a883f012c2f6886887ef1c2c34e407580961b2c03a8ff925e21a94027823b009a03c49788ff712fa3fe4025800d0cfe0fdc1188ef31c02366c24d89d50bce3bec77b85910a921b146f58ef487ef012c978800d0cfe01342f683e1146206840d28901091e295203ac07519123a8c00c8b6f0462012c1fb841f0bce3bec77b846d239215246cd846711de003409c94cb12a241642848ef508e623546018310883f01d46448ea324b60fdc03a8ea3191200642368d9b11de003409c824d00961b2c39c87310a0a1ef496485a30b3a19dc2119059060e48e477a88d708e6138c3668a4887ef01d46448ea31de6012c28b867d049a496c39c87310e6e2f342828fa11fbe51948bb8efb1c023b6c69184350046016c13c83f71dea1c7426143f7892e24c203ac075009617b41fb8a81150a3294325841f0baa32a41aac13908ce15244a891332996069c1aa8310883f04e42338a851502012c3658ca90a922544a658523060e30dc65343f78ab6012c36583f720a617b45ab87170c9604e400b92cf0e7214142d1867720b23ad21fbc55b009617b45ab87170c9604e400b86cb23aa4b3c1fb87390e622d3c6898b4d0a0a3e847ce884d0b3a3b1c20f857d230a017495a43f782724c9439c85050b4619dc82c8ea1060f04e423386470caa469432c8549060e0fdc31b8359075519ae47b84890cd5192e5ab85ed001a09dc32583e10cfe26fc9aa89a48ab7) (q (ReplayFast.packedGroup 6 0x12c05386c501b2186c22180a3150a489a06cc17125e230a421a803d0aa632ac65285f505ca32b462a849b1721035603a855501aa029c0b880750aa601cc02585e51d463be47798d230032093438e80490e72439428285a30cfa0a442fa82e51df6380424d82c681ab01d42aa80750aa600ec053817100e64bc402586c501b2035406c80750aa6029c0b88073009615a43988fa12212037c30d8f4d1b7e0b9408a886a81bf01d42a980d90ad21cc47d08fab04f21cd47ce87390a0a51b4011807325e21b1401d80a70096179406f8f4b1b6e50fc07d8e1d00de1c9c0da90ad069a4c1440840df809601d42fa855300e6037c1fb8dbd0a2e4a54a1f849b1c45037e0b880750aa601cc978804b0bca07242ce857d287e163a06cc0750aa600ec053817100963cc406c8d451a2634fc67681030936160c398873727e23f7c6a391770bea352206cc075014e012c05180d90886037c5d7922681b301cc09880c500ea154c02580a30c3603641ff8529035a05b40b98421052a44d493d40df814e3cc403980750aa64bc4362804b01be0fdc26c8e230a2e107a06fc04b00ea17d4053844300e6154c97886c50146037c253846b22a9037e5e9839b169d03566a28d3f01aa33642fa82e505f2351c6768a130e61029e03a855500ea029c02581010aa601cc97880df191232ac6528ca7185232b424b866081bf012c03a8553014e040401d80df1df23a8c7798efb1dea15fc00c824d1e724a92080c02526c5037e03a855300e64bc436280a701be047c2b48731131a040208fd0211a8104068128f5481bf01d42a980730096029c05180df1a82351469f849716b5037e97886c501b2059406f8731060e011a06fcfa122120ab206ccbcb109a2f0a053c04b00ea17d42a9807325e2029c6578c891956329465386c50a19029e02580750bea14cc8e4855300e6029c77c8ea31de63bd412692390b76366c062813101b1029e83a92f10d8a037c06a8569014e1cdc40e8fdf26fa4a546de8dc122ee35ba06fc533018a04c491c80d991f23fb48d29135013d035666c8d451a7e0e8c6a4407580e64bc46548ef700ea035402585570c310356025807300ea186406a802504c222447db40d59dee037c039804b00ea186406a93391ea103566a1804b00ea186406c861d00e6035413886f51e91035606a864b0ba23d346df858b09cd035634b83ff1c423d24081849b01aa162c130852902023f5206cc0df0096187403982e501b23bd206fcef701be012c30e8073014601d430c811f043238842368dbb01f601bc6738ab51f99047e025861d00e601d430c869701be0ffc2ab8f4909aa11242c58261085a04046a1946d00462f843258e24820304c41d68359127501d6039804b0c3a498c03a40df9dee0366039804b0c3a4c3408f83ff00ea186434b8261274501d68e4811d00e6012c30e807501be0ac490d80d90a521ad40808d451a7e33b466c82470936200c0a7922f0a01040608e8101048e3d62080c3150fc2040408a8ae281b304747a98db91e8e387c123937d01b20d3436942b1823a01041b68f51062a350c22c8529023a01041b682b10202053ca01431588b234fc6db80fb0fc1040622c811d0fc222f408040df80ea047426d8247062a3d2a053c5690e623e845c68fab029e09e42c88b4480eb01cc025861d07fe0314098807501be3d4429481ad029e029c46380af0f221c0c47c40a7823a01041b680a685630474020836d0fc22e34440873a814f350c21a80a681bf0b947a8407580e60474025861d00ea037c3848791086201041b68d431e9238840af807081bf135403a80730262012c30e80c5023a0ffc0d6814f01be231c36d80130f8d037e218804106da029e6a18f4900e2388203ac0730096028c26a8bbb02c901ce0258073004a4d8c03a407f88e653ba03ac04b00ea18642ab80a70096187429780750c321a54605807308da00948ea80351f6e030c233807e814f01cc012804b26c601cc02580750c32029c01291d5006a155c7da91cd03dd029e8cb807280eb4724039c07303d6037c03a807303d6029c2a98d231de63be477d803d086a15fc1588c89009a25f407887071c010ac62a98ef90afe012c2f2908e80eb01cc0f5807501bf3fe4053855508da32246cd86e11d4501d608e80730096029c2fa829103d6012c2f28ef31df2145c03a897d0aaa38044c88ea280eb145c77c81eb0096179403a8c88814f01cc77b4075a7fe1c5a039c073001a01d40538d3f1ff215542368c291a2651b44778cd8814f0034039855300ea3514122804b0bca1a1c053804d12fa03c415840a780e6154c03a8d45083230a203ac00d00e6154c03a832d01be3fe42aa88fd04ee0c0c2a985551ff2012c30d852f0ae60f3c05180a7068636f47628f53247219961768473132d0f3e6208c7905da266c0e6c48d1331029e4268bcb014e36fa06fc32d001a012c039855300ea186c05185e5039a037c026897d0aaa199418185750ae63c64209803914160c4435181a10e361ae41e7889d0dde1bac2858f528ddf3d346db8e1d119a3d1a375c68726fa275206fc0df00e50cb6039846d1fee037e03a8553001a037c6568ca5101a32aa06fc00d0db2037c7a58f5f02321f0206fc419109a3d3203ac04b00e617d42f28553001a01d46a28d4901be33641968ff90aaa30a4689946d11dd) (ReplayFast.packedGroup 6 0x48e426884550c1a0dec8878575081e00e405c848b06121b1c39386df9286287424086e90dbe2942393ce57084a3a4c6c4801b01f9176e2c0837d070718448c3845486fb3efc2a98e5b1cfa17a4680827f08da15546be8e4b0482006c88492b30e7e41543a5876f262e168c006838306fa2e7a2c0c55318de16c4633846d06be318c2f48c2104fe29cc538846722661554630824117a231ac91c84730b02114422a89df135e14ac26586ad044e25622c0cc6717a231ac2d8846d06be318c610827f14e629c4233913300461834887857518e600e451f85110de210442458361235249cc4908a8286bf087c3088fb9007200a401394910fdd066e7fc81350bb614b41af897503350d7e2ed852d263230d45e88c2d0a2211cc91c88b4833704d42ed85550a5a11542ba80390baa00d400e910f17a248e4233846d0c22028c2f28f9111da4c642d88727033604e41aa875d153e52a4546419b84ee1e540cd8a95062244cc1af8236833710ec2d883770f6e09fc3e0814f0336017c26985810e7d1f064aa86ad06f11ede14892a70f3b14444d64795988a323465e820304820bb44cc8481132d1c9e3938c7d190a29dc288835508e609dc1bb89ac835706ac27f475d8a5a516c52e8ad1035d03f603780fd22ba476c3ec45db8096087c7fc8a81150a4daa1ebc46707ad04d63ca8e850f2a176c6598ff7009a25f487e81350eba35346e28e2b1eca0efc795475d8eba1e562ed879518da013487d8fef17a203c42088d071b064bec74647959ff21e5230fc5110c3d1e562ed852d0b622f4465d9239260e11cca9e47918a2223022edc5db1cee1e2402545db8bb639ea362c43b0a221b123c7c46914b11e267df8ca48357297427e4133826606aa3c0c04d099a099a3aecfbf1e011d6687e8c688ea7012c72d408f837a023c88d41ab835640423a0c14f29611cf630492448e7751547cf472b847e49cc6fd47279ca63fe4640450fa626143a391c6251b191b760f586dd05211c760c78f1f01051bbe00e80348d8b127436245d785161cf22bdd113084913c60de8297136a0bba242c24126bd0d9e05e8366871f126c037838e816f0fec1538289162a02da1bbc903161d0d0610982510ea6446a0b9c1bd04b62b620b6c3fb035204c4062817302da2012147c5fd07f60ddc7f4828e860b0544a12407182a201c217ac107263d0b266d38d8c851f0a3c1fd83050a52263a0b6c00f26cd02de1458591088631d422183fb0b22094c14594631e360b2400980110a8a06fc1a890950bc612140b680b709e206c2158c2ed017a0ac2149d14906ba3d02147c5fd080e1ad42948fae80d3084c2aa909100d20a4c147865505ea50d20dcc21f0bf252142a4846d10c63ee47dd8039004e122c491830906920d042bd85d7037113660a7916a823f047c7c743b184d61a6c1fd893702720ec426c802b08da1bba38bc46713da18dc347895887af44cc1eb94528e07087c7dc8fbb0072521401485d50fde0d5482e90528deb02e43fb46ef87f604e49c690590baa416c180405d825a01721ebc2872601075e08483d705da075a375c2871b191b8e06285570e560c3c19446dba8be3cfa201c2870fc90fce1ec83f308064d2a369c6a71bc5079e0f38f9689bf3e8426f44198832008234bc2792589190e2fa80208c83070c9ab429d853a46ea2e2c6410c8617122d9c7bd0b6506e62fc81b888ef09ac23b86970c1246b2362c03d0afe46cc943418b8bfa062a2d9c4970b66476235cc27912b5192e12794468c3b01bc00d82ed01fa1f649b68758841f083c043406987f617f403445d185da23aa2c7c4a522fd15a634a86090735143e30785211fe62b3a273d0a313d9136e126824f1d7502b69919273050e02b226cc46d06b6119c180830f245111de35f91670d2e0eb2056c0ad03111166148867d192a040c70443a180421b2c29a88a30dc6103c97083a100a5107e0c38290883321cc46143ff829e04021fbcbcd0eae4f2492743cf82f241cc853439b8b1652da1b9c2f11a310db60e1823286674d5c19943438e7e4bdc6e9432d8cfa488a18ac24f0e2d0c1e871801e858f22fc23b415b849e056a151d3bf05464d92158c10b18264012156c4972395074612b81d0852b4b44215927484e30d5c03b812526b649ec3e941adaa2209842c58ed506ae08dc00981bf03860a9418d83d1286d05c601290d906e600c20b2c5e9078209fc3f8878921ad04061b0943680e70444287807281bf090c1228caa81b317a479d40d587860f1c83440758956383a039c15913b23f62025c04b00e601d40538553014615242b980d50c360364148846701be47242ba846d02724bc477a8b6f08e614444a886cd11a90366051854908ce036406fc139093e416429184432146532a06cc4670a924bc405180df150a1e7ca6580d881bf037c080411f8baa0d52080d1c90aea11b409c855301460fdc6a28bc31b7a3d4c288895108e608043668e2281bf1554236946d0aa64bc436291c908ce152405185e5008a1ce428285a30cee040455a80de8203154c2aa92f10d8a1794236946d008a1ce4282859d0afa168c33b87311f42008c7d58b8d04f2053c0808bb7211a2d14583410188ce152405180df8f3e036631b8933218103561ff8699043214bc38d86490f3d029e03992f101aa322403a855500e64bc406a80750aa6))) (q (ReplayFast.packedGroup 6 0xc0c263810905da0f7c26c89248eb301340a08bd1031a461c91c84550c1a15cc89e840f1439131e095800d0606131a38ec02f0e3a029a0b1c51302c51c76004807e891f0f7c13f848f0eb113669dd94c2891f123c02b4009831a0024026804f17a23efc8c38141247211543068573227a034e99a8a1c8013119c2a4846d0aa63efc0698008836b056470f40d3a62e00341ef80d917862efc6de8637017a04243ac871d09b2388a004c46708da154c21d8d9b1df202f475191611b362dbc144931722ca00341768109010e1d443a48fd11f423e74a738009001606d406990fb1c01034e0a8805f228a034a03fd0f300fd1d661ef815101ee1c7686592348e0b144c5b3407f8e0a007c6a1804d08da2f440a0830319be48e46aa91871a6e144c03f47059f7e17462e887810ba23adc006801f1dee0f7c2368dbb017a006c08482ed0e0a42c4710470582a201bc38e45d18ba22f4487d8b89230e06340c1923910aa120442b45d19dee3d6406c858088f702f42e840a7814e155438240a7814e30ac017847b19161d642a98cb28eb332d463d87590ede32c23acccb5196631ec2f4827f194a13e43ca8cb88e0b029c65946f9887a178223dc0a7196611ec053802f194a18445438a89031a16c410f8fb906be114422a8029004e152490085371fe61fbc40f82d10df21ac638283cb12b111ee652843d062f184422840a7805e029c23d831686d31a7c0c38369084911ee2aa847a8a7b14aca67447b88f630ba19ec159067911ee29e847a816714ac21e849f2146119c8c786b1016613f229ec213031a11b41bfc0391d86122c4da8340867b054462c4317814e00bc18b853d0aa60cf46128c310bd2308c5358a690a7a06342d8843308da307423380bd22660dfc61692390a2611cc3af8c1f0cea30d435487a7184e04b41ad8951274a244c49092e311f519d6306852b14790dfe5358a69163d0cf629e8553067a14f4233854906fe50a433a87590bd617a466547598eb22a5454991468eb350a413f82410ede1d64660879587ca4aca3acc49f0a3e4a0c85180a3218519d613f8a7714ea3204011857f0bd2170c4f694e086ff119c236843d24721d6433a85eb0bd2332c8f1852b06fd19d621e8429084e19d48f184730a2622e422588b48ceb090433a876fa43a3f6233ac57f04fe2a2c546802301b218dc2e182030d260d6435386748eb309fc21d8a7714ea320461d8c7d0046036431b857f0bd2144c239875f18ee1a4c2e186d3189d0cf6648818d08da30f405e87590bca179c5d28291191a4a9c91c852b02b2144c19e47598a7a29ec11885490f3e119c89991410a7a29ec11885490f3e119c899846d187a10ec2d88429087a3234953923902b2144c3af8c5106c21c9c2ba83bf08aa259433a852b12251c9e7618a3f046e49cc13b453d985e11ee0c68bd12472323c65d827f02b211cc444885507a211ea18bc0a7005e06342d882a7051214f45358c2f0c22087c01c86bd063a0c2c18b90628a7b11b429e46e98a3e0caa29ec0a7005e06342d8853d0c22087c01c86050d7b1fbc1a494a68a7b029c29e86b98c160efc1cd453d804600bc053853d188e327405e810923f62f4465d453d84a606342d88bd10b26156491c900703863cfc11b86c906ae32ec0c181590a2611cc4b589610d5214ac66343bf89961152053c02f1952029c2aa846d195231e4620801b017a30a4644827f15022a142a98cab0a9215fc2f4846701b2008c3cf85c3135244cc8b2800d0d4e31543498de30859029e05383af8aaa32a2053c02f195230a42368553014d075e991853d29a5029e0538caa834f02f40eb40a7950215242338a850c6e31e4620801b017a26a462a81a7001a532c12980a6834f092c08482ed010e1d443a48fd11f42539c7d581b50d7104d60c6800d07be042441e8887061a3e2a053c357025a4c8ca699273075e0eb41e3828500f25032017c1350336069c053802f1a063efc72e827f0aa63a1c2f4804f0d7a35fc96983bf1d0d1af67fa846b1d6200e44fe85db8aea460433543bf9cd615242aa8e4d165e0204176841308de0c0c2d68673077e3a0c2398a03140e18343f443bf9cd6397427c86331d16103c11483e1139500be09a819b034e029c2ed90f3005e349468a8ff719b62adc2a9804d25e243f46a785490606104ca378d331a9617a433982ed08e6280c503860d0d7900be8798ff725e243f44be8303077e3fdc237845b0c6a4bc40268553082651bc78c897d21fa16c498c8a1906221b0400e802f1b3a370c6b88dcb04fe1444378402f86121964013801b0dd21c9c017857511f206940c38e310c3a1092393ca0b007202e44e286df1c6203f421246e99dfe3d9c1018f6b04fe0bb41f0867f13a20f144fd43bf9d4a36447658eb3077e37da2edcfbf034d0df6308804d043e282c22a40a79cee3efc05341a7826a154c0cd8c69026a329498c8cb9185632d42f381a71916155465a8ca518f60df43ac8cb086fb09fc2f3857f223248343fa41a7994a4c6465c8f8f0c22087c06180cb1782115423f8cb1034e11cc35482d1203a29320cdc13503360df22c0d31700190df62c085db0dd20df45e88d0508e63fbc668804d028233fc2aa8303230e33ec91c845505da18341bd89ff091a2812059d04101664c72374c37d17a243ec208804d02823fbc2d88555230e) (q (ReplayFast.packedGroup 6 0x16dc1c5838d08360ba423a83ea80bf017c02540bf9de621347a5405f81ae073c05f80bb011a0a9c144805f02620fec21d803d0b6203148d881a903662eec0a7850902da3d442998497265e11dc3ed93ef1eb1017e1538289001a3e6c39b8fdf0e62008c0068119087603148d88bbb08063d6412b86e31c42126c131805f02be3d740d88f50880710ec01e857f0e0e47647108f311ea1073e05d808d23623d2206bc04b039e02ea02fcfa11f3a017c92880d68363095c20385290c1206c42d780111009073e8d88ca8817f02ec02591b1003d02ee046843b0b6202fc7258d7d1cee319c08a808b0176396c11f884d1cfa09840d694d8817702fc73d8553017e02347258c670876022c73d821f1cee35f41298e7d049a0be439c87310a0a3e84a328e8123360b2a045cd7d1cee319c08a8019164e2cac0068615029a092417687390e621cd42dd8fd10f4a3e848b78e79039e133c9c0808b017610440368007095603b4853834d029e0e349a3805f0d022c0205fc0bf00950cc624d929a817f135c05f808d054e0a242018d8f0c4652d419846239b6e2b8c006861504921ce428286230e7636f2311cae328ca44146e04403854e0a2426b80bf011a100c2a986c506630fec10f833104a6188c32386491786491c34e824d11962f4a362c6150e6a45bc32684ce88072d3c39d84028d7b162c12b8ba923a24482201c21f169e0c441f68ec5001a1c042018ec889af02fc046804b09ae029a279c57f001a133c125868709e61d4226bc4d70aa632aa326c0b91f1d135e5408a85066215fc10f8a81150a10ec01e89e5001a3eec51f83110e0e1f0c62a40bf809602341538289195251b400f84d71e92095c326858b1b7604545dd803d0ca221b47108f5d0046126c0378517097a1f443eb916f21ca02fc17c464d9b760454006861504920bb439c87350b763f443d2916f1ea2073c9c0808b03fe38840368169095603bc1a6873d071a1a047ae461593ca487c0064523822a537c00644d7803e3d2401e8dbb1eb209342dd82f91ea21ce439887350a0a4fc48b7946509363d7471084070a5250fc0b481b10172133e4f28e6d001911fe3088fb9043e00a435e803887af2204884408d88da02320f9c24913f21ce439a8fd122de071e7f881f281fb044c3ba408d81fa12cc0cd808d07ae071c23f8d79109a154c6c2447f8a5a115430180a321fa4c642ba8573247200e42ea847f099e08fc426881b15d60d5413b44cf95b60a446cf8da306aa11cc288824d04ee26b223fcd8b109a36520e3c4b30336023407e83d7038e154c22484670b62005c5e8923908fe133c13f862f109a2cec59e8e8f221211cc39f888910ee2f34113804922ca03ec9d08ad70e4d133e2a485530462398c5908e5f0afe0934899879f15621044096835b01d603b4007919288ff1124a408277060611fc42692ff10e111fe00b88ef03d51126723884d1ca5071e224852d08aa180c05188ed21fa4c642d885750ae648e401c80350baa00a423f813906aa1d7418d82a5099e09fc42681c71829133e14894a916ed11fea408ecc889314b422a8603014643f42ba8573247200e42ea844906aa2d7c4268b488893241476643d78ea6012c42683b18aa639f2046c0fd0b620a9c14483d7011a35f457183b087af087c224408d81fa154c1eb82a7051203f4259819b011a39f4259819b003223bc00682a705122cb4233913324b61cc47d0825322ca3c8a046c21f08fe0fec26780390baa094c04644cf88fe087c5a583fb027216c407d870312a2133c2b9864d1439133e38189510c1e15cc32484cf17a511fe370800c87af03f410f85b107ae1126308803908aa1af4296860487af0a9c1448b4f1c960ec67dc801100520f5a0f9c0190da90736296898281fb12cc0cd80fd003e00640e681f31cc22ce46c18b3704fe18bc7d5884d0e7e3a545e6854d00921e7c07889e301f507ce259819b01fa007c0e68019290239846c18e6f04fe044c5c741cd8b62012c29688ed08aa07cc09c81cc83e752040258bd1247214b422a81f30b52181c32a881a83e7012c2968455014616c47c888ed04ee156480386250a8611f411b823323ca0484979835d007228fc06581f2839b25b4a2d40fd81fa07348bc812d094a0a9c14483b11cf62f442ac8543040a41ac007948e876312941a98722839b03f400f84b3033607341d886b91cf50ec618181210c5600341248dbb02264eba0e6c019039a0c0c252803d02424bcc315800d1eb236ec380864b02260bb47ae87310a5e23fc9f889291ea211fc26b892681fb007c259819b01fa0a9c14484490d3609ac1d88e7b09431784305913888930a9c1448449082239ec6c18e9517a209348eb8e8c889311246e98dbb1ae62f44a1d8dcd0d8a375a224c13907f6112407d81390b6238847ac824d23ae3d441c082530c2a518448d44498a5a1c8c0d785590b260f442a194c481fb007c15382890966066c07e8019039b360c4778e6e81fb073429680190b622f44315943b0caa115491c84d111f2182c05c81a1200e1b0436f84251c7e3dec07e8dd6839b003412485b1060612845dd8dbb05da15a412b8655133615343cf8fdb0892148c0e644a1894200647108dbb1eb20bb43b7873522de4e02391c7230ab118ae29688ed08aa50eca2d878d0c5654d23b7c24f00911366095818d001a) (ReplayFast.packedGroup 6 0x366a163d2851b75059e02c855500b2155c153828902ce016214cc5bd09c5059e5dd85b10426094437582cc81af016406b855702cd0996463800f220d05b662d84b302da32720b3c1670aaa029c87e8cc30aaa10ec01e857f1976125c285847327de492c89887db0cee19f432d84e3198e1a9c2988aec82cf059c2aa80a721fa330c647843b007a32ec24b93ed1939059e2ab80a702ce082610990b682db299438341678966059c87e855507f6099412a82131f5a26d484885632876195478c84132472431c1e983cb198e1a741d68a0b0dbd059e10993fa81af0ebc02c408d89560b1c793405982ce154c046805901ae05b40b381b104120da42d883b1071a0a641eb8e62853351f401e857f049a21342dd828903d62c846bc90431e72206414c438da47215241538611062e087c1af8fb905121154a4d948507190ec691c85490b623a3c5998b35109a397c3088317043e0d7c7dc845529360e36900881f005214dc7f986b30fde1ac416842098aa608247418b31165e11cc30885b11f76087c1af854924723ee4a2884552936480401c881f005214dc7f9830901321acc2b582d105de1d5453e826886d339341b485531ca50da6727850b092e2c6c58e843b007a16c49f793f10e7e1f6c3e69109265e05fc7238a7d1c92410c1af41b181ae029c0b3816d011a31ac285849714e229cc21d803d0aa631bc2bf93ef27e2220c3ed87cd15aa4cbc0ae814f14fa03c425a909c82cf05b406b8059011a059c0d8801f1d0a3a34a3e8e6f03be0f5c73041df8c16178422a842910da14da0d8c01f1d0a10ec01e8e8d1d2a125c285857f049a008c23993ef1e7206c20b6c08d00b2035c0b681df09f210f42a9831708920064104836904fe18bc5c5804486d300641448b211cc60a442bf824d0bce19f443e9083256e35e440c8333a08607aa104ce87109a39720efc05902da035c04680a709f231cc28b84f918e629c4539843d0aa6129c2a48c6f0cfa442c3f68fdf098612ec078849b1a62430c208881f13e60d5c178416d82ce016406b808d02d906a693e844e82db10f40b68e61109a2ce459b92bd1d2905b621e85e1089e164c28485251d0a10ec01e8e9524ca15fc91e924a82cf31b406bc0d700b202340b681a903be082413f93190a9221341eb8553269e3b3c5af8b5d1dc2187c76e83111bf64d440b38332841301640ef808d01ae05b40d48289007a154c98c829106d20e341d8820903d6125c14886a90a2210ec01e847309c61f6c86993ef02ba12ec5bf811508b2410c6d143b19e0615fc12685e7247d0e3600c8eff16ee3c2c2bf824d0bce19f443e92b72106367c0f58103208638121b4cea51d4e3aac02fc50b00bd077e046805901ae05b40d4826303bd0ba6225842c84c70f5c00f41df811a016406b816d051206a478085b1039e15344eb82910a2e007c78482090d5207ac24b843b08e6138c5bd87db21a6057408a81031b4239c470341a9814e06a40ef803d0aa64c642a48dff04c60ba42f5827f0aa610ec0118369092e11cc35486f109c61f6c3ef90d30f8a224c3798a93152a3174355831126ae0d4a1b4c43b007a2a2c54691e30622090433e910b17221fb424a849b1fbe3164261835d02ce51e2174c43b007a332c6608241092e2e42135c943178a1b42131cc8d192232542bf888283bf323c13f85b12472323c05381cf03be14c466385eb04c6169422585a90b8203142494263998e16c465d84730d52293435689de83bf11547c880a30c0e0dec2d488f9018a032c78c846f08be4a4c7618035218e37fc6c9888a839f48e45ac9007018a441c0b0803900524a4c8c091d306120ce447c86c9013e527c298813121e2185c13b83688353029c63e850b092e10ec01e801f0aa64c646408b3f190905b687e805881af035c153828900b202340b691b1035106c63f387b50fb64b620d4c1b10351017e2bf805e836306c430590fd24720314a1d865511f2142401c821b0066009ca2f843b007a073c24b84730cd616cc3e684bb02ba19dc07884a104d6077a0e7cbef0d7906c687e9239018a50ec32a88f908d616c43918593200e0c6c1f886c113260ca4258842d0896061c47c8509087600f400f80191ef611cc33585b31f0a38fc398824d020601220d4d1b1018a00cca2f8039004e086c0d48bdb0d7906a6a1d8655018a43f491c88f908d616c43918593200e0c6c1f886c10d3a0ca4258842d0896061c7b8416d8b6205b42a980ba82db0a9c14485b1017643f4305943b0caa3c6420992391b1a1b041f8801f035211cc0b680191bae23bca4c8424835316c43608f7b030e526435040d7854e0a2402c808d01ae06a42a980c50066517c01c802704362a4435e41a98b6246c406290fd0b261c8ca1d85590caa401c91c831b07e21a7436088f906523abc216844b030e331a06bc05901ae023415382890c16305c2cb85b10aa650ec32a8f19082648e46c686c107e2478c663847302db1aa45278a210dda293206bc08d00b216c405dcb5928763e3c7dc8611043e414c37d405f8cfa220a02cc05f18ce016472d884d076239ea02cc05f1cf6154c02f808d0176319c73b8e4b1cfa09342bf82a700322c9c595843b007a008c92d87390e6214143d28fa10f664fc48ec94651f56016424a849b1cf209e4140814f08223fec83490b501e20d3400692b70d0e)))) (q (q (ReplayFast.packedGroup 6 0x15fc1568f51095612046dd84d7a4ea1286802800c8903146405e90611dd2064419bc00d00da3f12135c76705e9001e003833704d50f76011903724b50cde2d8847e84d7001c35c85b1087602d40b6809b000e0f7402a826b094a0cdc9ba876d00ee049c3aa94f30f1e3f4c49091be866f09ac00c805517a2156419b85431b5e0814835801d145a373410183ed817a07ca135c46d00aa2f4491c8b890306215424084870912215c135852b0ca90f762d8800708fe007a1e5c01723e5001e0b6809b0876001c1e5855308da00646dd80bd23e638848bc81f300190f2e21d816d0136001c1e580f5020e0434006846d1ade36f40eb8fa324b50f2e0b6843b0136001c236816d013602d402a85b107960fb419b8019054e0a242d8804309261ce42bf824d0a0a16742f28702866f094c1ab932324e60f740968337002601e405782870d26132c34c82370b9e0622249d1f31c450fb67ac824d042a52f41d843cb82da00641538289013602d4006837f04921ce439887350a0a3f447d0916f08ce0d9c6de8ae31b76008ca978fab171a51248b28549226647bc6b78279029e37043cf83611b7252949da850e87631eec7104007854e0a245a7801f08da51b46c7854908ce041c05e879f0c6e010c39a916f26ca02146fa806d000e0d845b091f086ff00349c9899e84d720d440b885c813705b4020805500b2026c0b6804100aa09ac02c436b8aae016219ac41b001909ce2aa8e7a84ab468c21241dda75600320b6c16d03ba026e10980391d86026c89341b1a4024d5c3aa416d83ba06c4139816d096602d42d8825505090c2e01e8f1c850b15243088317043e3ee422a843d007252140148027103e14dc90087ef0d663fcc85e828512b105b60ee827302da06c2171c43d0c663b92167d4f1277d05b612a8fbf096602d40b6821b0ab21784305843d0736115429b868d1522207a10dc6250a8608148a88b6482db11ac12a8fbf096602d40b685e10c1610f41cd84550a6e1a34548922882db1f2c12a85590c4a150c0b68253059e3cfca6283b104361c9484a416d887600f4661857f02d909ce0d8827303b90a161e582d084e701541398cef00b231e46778553195615fc54282a7051210ec011828505a6410c62a42d39bce1cfc92142cf87da4802142ccef0aa632ac006857f0d0e092c28c873284e73efc65441dd83ba09ae05a821306fd07760d881dd04d509b621d803d0afe0ac4912820283bb12cc05a80550b62077478c8b5508de01641af855908be11742f0860b087a11540ef801f0a6e0534181832f0a32095c1cd86770e1a130c16782d30fa20a1c171916f004e4a3400a80e9045e0dac61f8def18a509ae0d8826b04da50aa135cfbf19563efc02a805918f2310425980bd04ba32bc279810b003614642d889a918aa32a41ab821f03ed097608581e58afe179c0f241f784a6183c6bd83fd04f20a147d587ef0e7e0cd486993cf0751079633e91eb0faa14142cd41b180aa06c20eec26d06be2d620d8cfbf014d02d60c68055092602d204ac25d25b6404c0de83cb15ba0a9497681e5061607dc04a81dc816b06c4135818d00aa02d20d8c1b104d502d613980b48363063402a8fc10361124e02080b4853b162c12e92db202606f48f283cb053909ae26b84df0ac63fe424992f126321a941be86ab009a25f402a818d008200bc7fb84a10b6228642aa83031e3248e4209801d005211bc360863506220c2432c826b0a1615ac13f859f1aea1bc46ed459f88e63b7c6fd8e4305da1a04503456b9b463b7c704426b894201542d88dcf1e163b5c7bf827f05da145c1f0868104d606944fd45638e42135a273d0f316b1137e24984d7009e08ec02680f125e225f402a818d008200bc25084df26320df42bf84e702ba1f5428294651f660a42273c2030d0e16843f68fdf0986130428b849b1c71137e02a818d09ae0104017804f009a4bc47fc8ff71f7e15fc11d80f1092612842d88b5903c2104c8988a0b0cb61a8c01c84550342179430b859d0e361f9c3f686a70f7e3f7c409815d1e110fa62f2903500590ee61e0868722190ae613f857f0bd2204c2cf932905720fa43d583b889af063402a80b4897715fc5d044a1a1fa124e0c68055016a11de7df804a88eb12bc32744598a264efa1cec43b09bd05c61ce817088a706344fb444982462e6a20fc0191b59106e08b8df0880710c499743e39ad2480a0ddcd6903750f1615388fc805b0a9c01643b1837e47420f1c453023905f62f8811c82cf04441f140d79ad205f205ac05901ae059c1d883c521fa155c05a400fa472003a05ac1bd016a078c007d107018a003c01c88c703c21b64414848910ed078e2d881e287d70a540f541e38aaa06f405a9107018a44c400780390cb6231c0f181e111f2027c8f28531034a165478786170d3e107a1e2d0fd0aae15540de80b52262196c2018f19082611bc31a845f002a106c00e90c7078a21341a18fca878b16c41f585311326185c14886c108a2061c21483c50786425a1f5cf9108aa17943b983ea88373c044268f6c880714b41d6848d090222ea1f5c1eb1e2236842bf93ff27a50f4e24f84e68763059c02c8369854e0a241b443ad933a23121c6d0fd06810da687e82090683084c01c8a3f06820fec1f68d8d0c4e3c6482f852d24e618a40d7416782ce012a166cdbd109a) (q (ReplayFast.packedGroup 6 0x155415641f1817e0104049859b03e23d2c06c855a83e3001c05a85190c5207c4313812300a608ec2ad827f07be4aca0f8c1f10c5305242adc76b0019052613f814883e311ac02a8123018e01dc091876b235200348998165178505261ef816525d2388a05fc093000e01540a480a708da02fa0a4c00700aa02d413f85b1096607c42aa86190c4e223c156860f1886212c42d814902a20964711855b18a9189e2d88988855b0a54156800c83e307c430ac60f221216de2db873e8c1f03e40878c548b6f434c5e68519277e158e6fa858318a90cce02a85350306215c0dac151036907c62d880070a3212cc0f88619055a003493a84ab07d21062156c1651eb107c60038055016a146425981f1001a049493a894906ae031c25684ab1e2a44cc29a8647075907c613f85b100aa0d9403980df07be059413b8f5317862efc43788751e6e0afc9004093855a3f0415683330126001c11880b500aa11b45b9804d024611ac7fa8eb11c0600e401389fd02a207c48c088f91e0215d4899842126e23bfc0c182690a6d024e1998093055909a623986b304d10ade2bf8fce8127024c04ec04f03c233aa049c4b3000e0134091813b08d63fd404e80931d6207ac01c834f003a27f40f89181056e158c80390090446474c18490f11129158e01c8519000e10ec2ba84511dfa10f42db85b500b61cfc3a190d30fba401470493e91e150cce1568563000e0cca2b1c0071df214642bf843b1dee2dbc1188549103e0b3c700812323710ab615685630aa6183a2b1c2ad000e158c2a98c8e8ac70ab42b186148c4710f47e34563800e50bc2b1861f846218247068b8315f91826a178b831c09158e2a986090ac5185615683eb800e4672156c00700aa0ab4053833307d61554307c00708da3c021f5c23108da11ac7818b731d4a3c0492d91330e624dc47d094931dfd0cce2368ef2855b1464003823108760ab46488c8914f615fc23582cf18a22d8c003843b06163232156c007055a0ccc30f85550afe415c7034333800e0ab4394810f0a32001c118833316fe15442358637285e4dc4785433394fe0faa156c2ad000e0ccc235942f0c1e4dc430a861f9706382230ac2310afe415c57e91331c0d183e7858e050afe415a199c2ad0a32001c087823108d650bc199843d0956430c93a8b7f09af29fc0f5433384623c2c5bb8a7f06663c22156c519000e08c45b78ef91d4615fc92d90571dee1cc439b8e01055a3f7c77a84a709ad083e0f587fb0d0e045c176820f0b41182621e91de8b370154259871c8ac7001c78441a9887a06a422844a18c1a15cc29b9239075a144c28e85191ed50fce083906d02b21cdc3b3875a8737155c2aa8f6c850f07cc1014237824a031c11b40ad825a49cc056807d14b102b605694d284af152478c846f08be50da128c3f31d8908de129807724ea51fc4a4812506ae10ac256828701ce08dc1908fd6846b147428c8f4e83bf094c11a4007800e02d40e8c2131d8600e4128911b0ef62ed204dc46d1b75001e0e880070ac6026a0b6c253270d026e0b6809b016a16c40ef8519021e0a1400f942f0f96006492787371fbe130c25e8677092a10b421e8f770c160e6a0efc16d016a16c425082a705120a145ed8f6d0f96095c17181df1eca48e47958473049221da2b1c00703a202d42d8828502da026c2bf85b1016a158c82b801f24b6093420f87390e621414156859a8be3184ca44459b854e0a242cb8b590ab2086c2ce8e3f1c661794a44456389420a1400c82a70512165c5ac8559043647cc71544a1803e0a161538289050a0d7a0fbc4ab090107460b6800703a2158c00c809b0876154c0fb8f4b249e1cc47d08f9d20ce388c1f985530032493c3988fa11f3a419c7118bc3043e0a9c144802315f63d4c79b920087e700647a5924f0e6e1d9c39a916f0a32043c0208dbd017a3ba494a8191099e01b424a8fc483ef0744003856303ee05b404d925b0e6e3f7c3b387311f4209342bf8553043e0a9c14480b5007a16c425080770b3614d42d7810f0a32107c1568f57176e183c1f9821527e2053c24a948b01de0d8435f90a88b5f524c7a3459b813612ac79b9275001a166c28c90048b37087c1538289175e4802250c16d0136496c3988fa12a5e1cdc7ef8e1d0a32107c7d58e2704f235ec25041f78ac6087c2d780b502da026c2de925b0e6a45bc398824d0afe01042d8859b0b82107c1568f571b72146405e84cf06ae07da2e0cf4702b208522d7c563016a05b404d85bd043e16bc2cd45bd820e38422d7c92d24b61cdc7ef87311f4209342cf8db70a3208547d5814f04f242d4250459fa4b61cd48b787311f42093402080bd042a3eac0a78279216a00340a694eb00da429a2cdc16d0136496c3988fa12a5e1cd48b780411c3a35bc20f8fab017a389c26782791af5158e75f816d01361464087843b0aa63b142bf90571bea158c2cd830b1d81166e255927514fe00322b1c519021e51b46c7850fa49e4a54279c7350e6e125426fd16f0ece3f7c24041d1800e3d240b6809b003e006492787311f4210ec7ce90671c422eec153828909be3d642798fab04f2074489d836122bd13ce00c8f49249e1cdc3b3873522de146408780411b760b1c05e84ab032227ac26744df82da026c00c924f0e623e8421d8f9d20ce388439b8fdf0ece1cd48b78519021e) (ReplayFast.packedGroup 6 0x12cc2ab801f188e32ec331801b194502ce02a85b1000e01cc2a985570166442400f873f003208fc5e68049020e36bc07a81ad1ae502ce00380730aa6098a039c04300aa01cc0a4843d125a02cc05384b31e3211bc31a845b08be0a041858cc300aa029c28c827f087615fc2f48165059e008c2e18c9d18b61a9c0de8259136a0d5c9d885071bf20bba140c04300aa02cc053814900e6155427c82811892332c88480bd021647d4a09428180aa029c884873f20aa3ecc8858241190902ce0a4804300e6001c2d8884d05020bd41858f6d17fe02ca185c92d087a44da17ac04300e60524140884d0aaa442439f8bcd0e960bd400b80bd020e47cc042804900da0f143958c7a85eb2ba45758b1f1b8d0a06426828106864422140c55522121cfc5e692770501084605e90292825052603980550292029c42691090e7e1d0c5e6876704223ddc17a8dd28423008c2aa821113920a0699293508423373c76b8017020e4d720a4c0730a320524140821119750a06039814908761554140857f22120c2c39f8c7d20aa48c2166c4a104d90a0628c91e3042311cc108426d911e02fc77e4149a85e21341eb8ed70aaa3dda039c073000e08c402185b1029209b421e892d085a164c14080b3974a02cc30b4281800e3c02136c0550292029c039800704c7368405e8107004647ec784414980e6001c11880430b6212cc0a4843d16b21544209892d08de1594339842d08be06f42be8015003a323c0e2843d0a3210ec0878263002e02f493b8d9923e21cc439b81551f4241f43b38fdf00b6149432a819909860a0432282d684c7001c6d04149800e323ca178f0880e7010c2aa80070462015403980a7029210f427c892d085a0a442be82630a3e0f4a131cf031b3a3a942f3918c829315540038231087605242338263002e02f4083802323e647ec7028f0b16ee3a9c899925b03e6165439881eb00bb3e8402e42639b46367c1ee8d8a83e3541492d414982923672039c043000e152411884b3082611bc339845d00e613e431982910afa07c461e825d192107c627c82910aaa043c82b802303e2368c20f8d8a83e313e4148843d096608c421d85b1002e49dc8f88739029e1414283910b192e095c7044073800e024c00385190aaa10eca17810f1e163a9c6cf807304d9052605e8107004647ec77f407380e6024e953872d191901ce2598555046250bc08786091d4e0d5c01180191472095a021c055008601cc2a98093014e36ec08380bd002e001c2d880550292155c0d691090e7e2f343a59365009208fc6fa4149800e02d42d88055053a00349c9824303e1024e0398149008501ce021827f000e015405a85b100e61864313888f012602fe30282a5013b0c6418480cc80e7015403980a7000e010c2aa946d059a041c4268ec5221208fc3cb4073800e010c2d880b5096601cc30c862706e602fc0de89b50916024e41980bd1b7501ce0218073125a155430a84b3012631046558c790036042c884873f0e86434c3a587670901024e128946d13a6252c0ff86ee80e7001c0218519096616c405a83e90a6a0ccc20c861b00e60d5c78a83ad0af2194c01c8ec3091501ce4f293448087001c6448d9b0086467477c4043817a005c083800700861cc47d080731de647cc5c68e011dee053c2aa93231d4607cc0f54073820e005c02187371fbe1d9c39a916f000e15fc28c9057252a380424a848080af02747e08093013a015c039855700aa098c05340738aa6027202bc093013a01cc02b439d82b24f72108c43b02b208447ec42b3821e0f7c121816f265a1ce439b90790ece0aca039c0070b62015404a854d0aa601cc1318c9d15222a3c40f910912921d0c62d87dd154a4dc465d40738aa601cc1318a91151e383465d4057813a024c1ce80410aa6155c2cd8f49170e003408883df04fe146402b85530f9238821cec09d012605242a982ad88da3d220f8c01f221200643cb41498aa6155c05fcca9003e44240878fa30b05027605f809d017e0104049859b029207c402680f1024604ec716848f0d5507c605f80930bd2013c026823b01323ac401c801d03fe227a0a4c27f0a320524027804d047604ec04c8eb10d5600e400e83df03fe544c7e541498bd2013c026823b01e23ac49af801d0e7e3f2a05fc0bf012601540a480a703e2155415641f180aa052405380b503e20ab6426846d1ed907c62368c7b08d621345ee8ecf17be44cc0f894c120863bb20f8c01900921cc49b88fa11fb23d9a0a4c1490aaa154423581f10a32001c05a85b100aa06f4073825925da1c2ca8791e5231e15f4600843b109a0b3c53741f183e21aac0398c011eee2ffc90441f182ca213464e4149800e052480385930ab2150c0f882ad04c6330a156c519087615fc42682cf18b60c2ca4b8cba83e316c402a8277046611f46c992ab1811052628c814903e215242358519016a015407382ad15262a54899937115ee478a156d42f055a05449df920524690ab65888b131c6a4dc489940e780ee04941ab80c71dce0c8418d80e683e305241e286ab07be01cc13f910925661cfc2f58bcd265a478c27c8cca829310ec2bf82cf0292213423581f1189e29b4537824122663ecc9b887e718b21efc1ce41f1a4ea12543304149878a326a05fc0bf012607c445b800d029211b406c8f4a829322dc00685190292))) (q (ReplayFast.packedGroup 6 0x1cc41268081000e015428c810f27ae29fc33e8683001a04a411b8e248253043c7ce801902a24aec20e81950f5a075202cc289000e01647af8ef90aaa11b47a58b831c4601dc0878023086a17e45e18ec50032493c57d91f10e721cc439b8f53029e1e947d08767094e522c7d5800d04f209240b392c51ec101662aa828900b22dbc751846d00323bcc8f984350046043c7008afb23e202d477a814f03d6129ca4540598512001c02c40d1846e003205ac10d012b146453f4059843e0c4c10f846d1f723eec00e802700b217e440a948516c901665e58f4d2402043c5c1922d1c4a3cdc7aa40099dd201b42598519029a06441ca8b60800f00240038055012a00bc020836a800f02d40048055012a00bc02080590aaa001c4268e94800f02d4003800900aa025401780410252016204ac0d11f8202520b2c55509cd025604a90f301a104667c88622812b02540688165009a12cc05a92d3028e013c01e843b000e002408c827f0b6201545ac85490606104c78c86a308de18d422d845f035a394c6c286ab05da07dc7478473139a02fc113803915ae50da0fbc62309f208a474e868113a106b604a84b308de117422f86351e32034402680b525a6051c027823b01e209fc0048fb30fce1fac3f68fa122de3f7c0ae890f029e03bc115835d045a081421086330072393c6c08eef0405059601e843b016a001c004809501a2046473e81ad1c9504662598e5b1af2398c02692d30afe03c48798e47244a397c21e8b5908a2083c2ba831281a3015400480590aae02d408c80090822059402a80d100b10466004805500b202d404a8165037a12cc2aa85511e3211bc31a845f002a007401481f702320d5c4da93b105de50da08cc11918c907de00480b506ca04646364095812a3f0400480b5012a0a0402681230822126c027823b03ee12cc21d803d08d63fd47588039004e27f45c8918111f216c410e8009016a015459d8b3d1d2a44cc2ba842126e23a3c0c1853714fa09a2140c281001202d414ac5531cf50a0605a8009012a07dc73e85e9165a2ca4259876b001a1de41e086870fce3e84140841115ea49aa140c12300ee46a47e5881f04db00748b440958012015402c80070b62025405a800903ee015402c828108220346136862f02060342140c0b5001207dc02a8059037a0a54604801d023209b62aa8c6c823312cc21d803d0c5e3f2c39f8745179a415483c87f9008e0464a6082b90afe202a0fbc009000e02d40b281f71f82398a0fbc009016a0594003804d0246104409d81eb01e210ec01e857f0e0d0596004805500b202d400380090253155473040d981ea041c6b5405780ae222c292913c80e74454154809e80af222c4438525081d010e03b8f37054a0c7487b400980ae010c7e080088003042c05e85610002328a004c00900ae010c02a81290086013407880b500e609fc00385b100aa15543ac816501b207dc2f285e908a23b3c21e801b19463d9a0fbc46f08b60134027826d059a1834319933504524b4c89e888681b3371c06c92d31b55059600380430eb20134078804f047601cc28c816503ee44243a187672286098e96986aa84bf450c78f841a83ef010c039804f0476013407880070eb2059428c846f0aaa02d4884873f0e86434c3ee84c3073a19dc6e792d309f218cc18186ab266a08b444a41658a3211bc22f845b04fe001c05a85b100aa17a4136935f221e1cfc1fa801480e7010c02a8073025301fc27340738086013c11d804d000e08c42aa87590a92104c339807302ca3a947818129087a13e4228829125a617943d381ea8253001c75280bd016a10ec02a8eff0a260564239875f1c0604a40f5830305da257416e88f082cb010c026804f0476001c3ac80730826155405a81651d5607dc785843d09f2113c1488993266a4b4c56986ab06061b7417689fa83ef15ac1ce81290fb61aac3a5841a82cb001c021804f0476146415b92d303d501ce02180070876368c6ce857f0a320adc16781eb025235aa004c0570086001c02a800907d6154c6dd85570ba23d2405e851905aa442400f8e210e7e2bcc3a58334801301cc02b804300aa05940048dbb03ee01fc7a441f7887607dc01194f51eb2388406c9531001907de085843b00464424a7a8f59003e1cfc3a18e210036434c3a5876703ed002602b81650086155400485491e3211bc31a845f04be442439f874b04c63d2c75f80d91bde00349d58e1c84c744243a187670e8a1fe439f874b20aa434c01180bd04fe10ec28c810b29ea450c26181910332021c006814f02aa098c71181290dfd098e2f484bb1f6617142af824105ad097e6de8d8f035b15fc2f49109048249020b2c043000e366c77c8ef70afe02f4003843b0aaa3a8c0048ef30a32083c1678149a7563802039c05700e6154c2ab8dbb017a010c00380550ba23d2428c810b004647e47a8407380ae010c00380b50b6201cc13f83e90292186401686cb07ca147429c89e11446114c353865d262e0e820a4c05700e616c41f48043016a1554004853508de116c01191090e7e02cc0a48f4b1d7e3d1c06c82410a2611cc006825f1359052605e8519021615847a984851d8102ce6dc8af71b6d01ce02180071b363bd477b80070aaa3a8c004801b1de6042c6514043808601cc059843d125a3f6a059c073016a01542a980b3014e) (q (ReplayFast.packedGroup 6 0x3e940ba844e843f11bc027823b009a03c421e8633089e11442be85250bca0a4410f8f171f863c4210fc59d043742248f54093815a00240038c930436024c21f823114f611ac2c6842d094e323a10dc0071926075623780d988ba385a056c009015a1e240038fbf233232da056c009000e02b406c8fbf195503667df9199199102b67df8009015a002465480d900122a140038cad0512087c2fc8fbb0435036600480d9000e438c65641d1a3ee2e3206cc0091882001c656851918f20ac400680bd05aa118c62a40ad9f7e001c8cc82851989002e343867d04a90026004800b015a3c0c0038f1716fe08c423691851b460fcc78540ad801600240038f17285e3c2c5c191e71c1100260058009015a03640d8cfc308fd02b6005800901b202b400440d9a332001c7c140ada3320a12005c009001610fc0568289233203640ea81b10aaa15440e8892307962b6a0d8c009015a002c06c815101ea466421f8055036244ac148851d04fe164c92f842d03061314264890a84ff45d40fdc4c51c2d07568cc846d036215540e8cb831e0106c68cc8b830be63a9206cd19905122bf40d880d91ad641b41f987371c0a3f7c4009185052247ac70141b1a3322bf4144843f08da11ac70188190b1a1464a17842d1c0a125425492a3231e09346f941758bf614da005c0ad0012001c0d88175001612cc13f80bd002e07444d48e0a80170714020800700aa4ea40a281d502a207ec6d2800b1e0907ee1098837102e00e20eac0071aee002c7174175836200240038175050209fc05e801720da0fcc39a916f26ca2f4471b41b180120a24003846d08d606c40ea80f503f62e14782918f26e218220fdc5510aaa11ac7d6821303f627f401c8099108a105c42441d58aaa38f20d8c00908da001c0d88e0b10323c14756851909360b7a0d8c46d000e015414285930ab2150c0d8815103aa060c91c826910aa144c244833e83ab10f422784510a12075405c8401007107560a880f503aa08741268ed084d32e0c7b441b1800e37f4717824d285e3ae471b84950ef902b600481b1015a466415682690aaa0944780426984a20ab48cc843f05123a946ce8f1916aa2d64126925b017a041c1f9935722ea1ce439b8eff085a14242828767100215f42ce819904d20a42156c28909663c645aa8287a6ae385a056c1b1000e02b42aa81d11e2502b60048289000e01540ba827f017a41b41f987390e6a3f448b78281050e164c3118f0d015a083a143c467051211fc2a48b851d5a3c3431b824d038e10f428f9271285a07aa140cb59050a3c1213fc0071b4a3724136c47f1ba905d6004800709661464087942f16b20a147568f0d049a13e40ba93d684d31b9c2d04251894a385a10ed02b008d083e6e882871db106c600481b1043a083a11bc4951d7108768cc846d0aaa3c042a882890a32043c53f81eb16f639c2107c20f0361086e40a9200841f002421f828900ee4664236846b041e3a945b9925b23fa16343988eff085a3e849ab826d23dd083e004919900aa14640878a7f285e07ac0fb85930c463c220fbc54901cd06c600381f7051211b42a881b1170a3c147388519021e135a0d8c5550aa2084c01c8099180e06c20fbc2890012001c23681f71d5a3c141268519021e29fc75c92d703d507de23682850436156202cc10f089a50bc8f5900504a9002602c80091b7a005c2498dbd020e02f40038f5f004647ec0f9d1e71ea5079e25982508013002439490e3007b1554094400b821e146405e906d1b321cdc3b38fdf0332064483091eb09860c9c1b8815707cd002602c946d0512001c0048efb1b362dbc083906d0e621cd439b802323e63e848b787671fbe47bc7008ef5095612048c28ef280130164a3682890012002c8f98e20801751b4003821f001606542fc9485007a041c83687310e6e3e843b3931f23e63eac70e8e1f04f2110c2a484670c6e1634998403da3e635ba005d46d007a1464087924f0e621cd439b8fa122de1d9c21a802317063eac16d93091ade2c146fa80bd1dd209340cc800b03cd075e0038b831c49002602c828903e6075c231800903ae51b40069393049e1dbc39c87310e6a3f447d0916f004647bc7a4859103ee497c1b38ec083ef36dc92f8db883af001c6df8ec71e9a02f4836824d0e721cc439a8fd11f4245bc0e381d7001907ce1448059001204a405a81df88c60032094c0071eb500260048128835b51b4022873522de1cc47d08041001a008c8f781ad230a3afc6db80bd099d04a610f81290bf25214a36859108c600349c9876f0e623e8401191ef035a129c92f8ebf0b3e36da0d6cdb907da3b02094d46d000e36fc7638f4d017a041c836824d042a1cd40a781f322de0034042812d24a9002610f946d016a0034231924f0e6e3f7c3b3873522de1cc47d0810f0a3201040038dbf017a3b7494a8ee9171a3eac7aa91eb092a01b40a782791ec6429c00482ca80b301647ac805902523bdc87181ac83ab05441fb8763060906b600381d51c4a2e0c0d641d5800e2f2ca07800d016a06b2094c0591dee0ab40948289021e075492d8047169e08ec1278cd71e3600340e18359103d075609482890e623e7402a8591051602d40069463046e094c0ef81c31e360d3495d8b07103d04a60038ec7025206b62368f4c832b47cc7124129a4b61cdc3b387391fa2) (ReplayFast.packedGroup 6 0x1464259805300ae002416d810f05960bdc5c18b111626385c38884951bf608fc9514305970638d217bc24705eb2dac75c42db80a604ec28c84b305960bd416785f70a920b6c536903e85eb146462d82dba77e4a7c3e642cf8a320cf416782d7a77e46d43e642cf95ee3162165d1e702e908862c8904b05c21c420fbc0f922061f3c28d413b80a6015c004846d027607dc65a8bdf17ba38b4776952f0e7e2f343888c7b1d9e006402441f78012015c029813b08da07dc10685f70a9208840da8b09207d0886029800900ae11b409d81f7041a15248ba824708d610fc02a818308f214dc54b82210f762c2c584881f257e1fca106c2470f7638aa0fbc46d18ae2a24543952f0e861f745528cb11c2e129c659413b88d611b4153805500ee049406381f724f6196c4a4812500ee10fc2278fa50a1217ec81985372102429c8fe903102762faa102c6871ccd014e10680570012014c102800d15ea0b2c28c82cf1c460b560a8849b127210d494c42cf801a0ccc2218de5218212547e487d70ed224e45818b0728f63882165c3df1c3a054415cd52f0e861d9c8b893c6840b015c3b58053041a002410282b919562e0c71142b98012014c1068057040a1464199860f057216441658c550ac61d343988e271f423eac13c91230bea091c1d842cb8c1e16dca9742b9854e015412c950f0e222a140da8b06840b32947a581b51c39014e02b820d00120a9c02a82050246014c06382b9001a479c1ef853503e6112425786a30596044449a894521a21a1c48581591ea50b2e5d7947b1e910ae602b876b040b015c00482b9001a0f7c06f82cb0a3204441028cab17862efc99687371a5e1d9c7a9819901723cdc90080331e5a3d62102c00d01be0f7c1538687059a09dc006866901be15540de82051ea23cdc167874d265a0c5439885e51f423d7434b8faa859f2a145408f34859b21d443c894d10fd0b2e00482b9001a037c1ef82a7041a015c6528bad175e04347a485550b8209dc79b8875061a3e9a15cc057041a015409280c70572146493a84ab0a6a211c0878f24857332945d78f4b280e3afc92d87311f4249d425585ae856f4b7c3e7893884430324329822105ee0fe41a542ad87be210a106c46d00ad06d612387ba8277236427b897a81671b2c02a81b50306215c38787090e2a1bf442e885f10a6218431c83df07b61a2a02bc009016604ec10685bf00ad0836059813b035b10fc94e8174827702cc0d6813b041a31246e782ad285e371a156c13b041a02cc13f8dd2841b02cc0ea80b3027600241288e17098a45d462382470f7635ca059c13b016636ec2218ae115c6489a059c13b016604ec6dc8009087205642898ae11b7a2b8c2398b8d1b761cfc3a185550a9241543ee84671b1e248c5528ba709d241441208d6f08461a9c2d086771fcd079e0858519017a4a546cc927703ce126439b81c50ece3f7ca0981990c7a130a02bcde508860a9c026804f1f86113c4008655266a0e945ac850903c224b47d281c504de10b42e485cb1bda015c45988af116218fc43241ad925a385a09dc13b088624b486041a78216005c0d387e2827704ec0d681d51e9600047a941f38a2614647a341ad827602f400481ad02ea07cc289815903a203c4029823b041907ce05e8f470a32042c050926905aa387a0d6c13b03aa06b400083f3194906b67a38ca70a32043c94a801724ee13cc19941a78e6a137c39b413b834e10fc94e81a7087e04ec12881ad050245d20d6ccc3079638ea0d3c13b035a43540118435177e2f0c05e80551ea6144c23991fb1eb21d7c08485550a92388c0068467034e18da0d6c0bd1956005c083802323e647ec0f98e22827704ec21f929d027610fc88e813b04fe06b20dbc15908e6255a0d6c13b001209445c48b8d0e7e2f343ab87e318b636a465d413ba1aa002409d81ad0aaa06dc0da8b8d0e7e1d2c1568ec11bde387a156c1b5171a1cfc3ab80bd054e08346d491611be906de2aa8467017a01548b99327047608345db8ec1036e44ca106c023086a144c0ac847323de1cfc3a190550ece1f74a0884e5005a108c81641ad817a10d40118f510a2611cc8fd875f02120774710413ba1aa02f491c8023041a15541568ca717662edc00b8247027612cc02a874703590ab602a815908e6215416e882c841b32a47a8824704190a0626290c0843f2a2c546918e836f13640d3c69308e904ee8f98e1e81430f7c9f9409387ca19f49e2400981260284004813b000e3bec3ac8f128277024c004813b087e4a7209dc09321aa02840498ef507aa11cc011843902b2144c5b78231017a1d7c7008b8d23f63bdc3a181090a921f740068467124613a489994cb0da5002604980a1001232240038c9304fe323a056c4c71d8d02867df80a1012600240038cad03623312050cfbf012611b48cc8009188202f40498a85051232a42a484670aaa44cc2c68c79003626a462a81b71246329c0ac8ca3034e03c48b1800c8127001c05680931de63c147e18f00812702b404985ef1dee001c77d844316de08c49134093815a024c027823b009a03c428c8007014204ec23580991d6207ac01c89fd230223e410f81751e2e3c343438e670fb60e7210fd3710a4a51bc99a913d0dba28d42438a1e8143013428c8007043e05d46d281651e1a3ab476f8f17056202847054175887e))))) (q (q (q (ReplayFast.packedGroup 6 0x74009819702aa00b4004800701aa02f425582a700aa188c209846f06ae117c22d834f01de053c0bd82a527622d6427c8188832f0554255802d087a004c00e8009000e02e40cb8dc91bb2312c28c810f0e9a091c10e8ddd029e0d5c29280ef015e13fa0cbc15500aa007400482a7017e02e42558013005a001c06a8623082611bc1ab93b108be116c69a80ef09f2053c0c4c5cf0a1207420aad3ab000e0074009800900e6035405e80e11e322d54237863508be07440a78357286d04d601c9239230220b4243883481c3144c28c8f6881ab4ea40858cb680e7001c6e48dd91896374412383ba80274c5c236801d0012001c00983d900e6035409a8dd881ab01cc00e800701aa33241e58e4081ab001c00e807300f202f400983d9005a002402a80e080e7004c016801d00120a9c29e80730a7a04b425294f7087a147c31186e9214606ac22d854112dd01ce4978055111a4c8a009c02d003a002400380131992376400b807323e63902039cdd91992041c29e807307ca3e1a009c02d003a0024003801301aa2bbc5788d77189603d4947873121ba2c7c6e840d5805a007402a80bd02aa10f424f8181031241b400b873522de4d9400380d483130154016843d093e060400e80b282ab001c00e8079001201f409d8247042904ee0038079017a317c3828cbe826b35dc625815101ea4a3c39b8767233d0386044843d093e0604059906d0e6e1d9c0c7815101ab2c5c58f40b3800e02b654c8b1e811301e403e818f0ec61d845e687e318be437465f407d82a2056471b4079820e03cc62f4013805a0074004800729ee12940968013017a02241f2853d199a306c1f9906d002e3e0439a843d0a3e188c374916f0356199c22d8637020e02144fe806d22d1004e09694f700aa2bc4991835724e6004c03c807d14b206241e88282811304b4a7b802d003a00241538007017a01cc0838a9b0112147c3748699199a14742f68a2312a225b2044c01d000e32fc28981592a86065a039c12d108500b600e8009054e001c7af802d07b201cc7a680b30a32003433481571eaa36fc04481b700ee03540918bbc81133d7c0068687048a14641538cad062a04d41664073805a007400482a7000e0154044800d081e0c3407080ad027a494c0398e25076a0bdc7aa852124321bdc820850080e7129403b875500e502b60708007003a3d7c0048089001a091401682a7061a36fca6180bd021204ec712812b11ba096c05640e1800e00747af800901120034122802d054e32b408680e1027e1eec712413f894a049c03b875500e620ea070c007003a3d7c0048089001a0914153802d061a36fc05e94c3105209dc2aa82a70c32505c4194089a62e00b41ec8007003a3d7c00482a700aa32b412380891b7e04fc9ba8e2502a203d494782c310761cdc62183c705520e7c1c88767107a20fc4278841031e09f41794089800e007401683d9001202f483681070e6e1d9c573818f1ec605440708e24805b001c00e8f5f001200b400683df01123d3428c86690d0e3d540aa88b102ae36fc0da81b7856e38920dac4ab241e0d8435141578222146405e80a082ab00b40068007003a3d7c0448f4d0a32002412283df054e32b418a8875026b12dca0b4089800e00747af8009005a00341ef82a70112186c7b1851d206a19fc22984cb146102260448009005a00341ef8007003a2f1c5e582a700aa04d4712815101ee0bdc7aa8521027636fc09e89070656310c347836308d250e209dc0f702a20f7c05e9543031d04d60448fef011204ac003801d001200b400683df1b7e04244214089800e00747af8009005a003412283df195a043402388430e6e1d9c04481271c4a05448b8893881130024016800d07be0a9c02a8007003a3d7c122887504ee06f40e28cad021a011c39b8767179202246df80bd031e20ac0ab8155017e04d4245827b064a0d143c9877710c900b600e8009054e001c059802d0c363d8c1f29035115902ce003801d1e9a04ec71280b3297e1dac6df40b3800e0074059413b800e00747a693ab000e00747af8009195a091c1dd8f550956525c0d38dbe805b1a64016813b0282486209dc01d000e038471280b39ebe00240da8cac805b038425986cb000e00740048f55005a144c05940e18d3204b490c9375000e00747aa8dbf000e0fcc9d58cac80a7002c9ca401d803a04ec0298009054e20042078ded087e3f0c22786551c2e22bc2758487114d015e2fb85cd2265007602981ad00120a9c09d801d04ee0f14029805708da11ac0db80e1197a0bd47b340e1840610fc0f88519022229fc16782cb15162a342c680e1085907c66588bd717aa1eec7148e17096a3d920dbc009027648e4153801d04ee0f140f881b70d5507c60048057027648e423682a7003a09dc1e281f1036f0f7c02a81b708e643444d141f182b22bdc64c81f11d65007602981ad00a6007402b846d0aa20e6c57b8cbd17e22fcc1438304803b015c09d8053087e0c2c09d805300ae00242aa846d08d6385c0de8495003a083436c8eb8841b0b3c2578af7043d00762a8801d17ae2f546589357041900762898159003a38ac1068719193100760ac8495181200748f787430fba2e9a185c25b037a437c8608123070d0bde0a8871e85b74cb4697820285970a9c1ef86870222245448f894d123104ee02b876b0276) (q (ReplayFast.packedGroup 6 0x113c22880390a4a25da050c519014102ae1ef80071c5e37a415c4093805a010c02680f1003a0024009807100020224003807d01c2550c8a74089800e3cbc70c86ab02a207dc28c8007086a008c13a8af705a612e410182550afa232421e885709f610b2039c00100e2010c009814700990006004807300e200b40218013054e013409180010c46013c026816509ce0c0c209946f09f208b42078894800301c400e800701123dcc6ec80011ef90226038801d0012001c0448dc90cd23742044c07100860074004800702ae05540ac8f6880e701c40098007003a3cbc28c86ab008600b4004804d01e2048c6d980bd000207440498203029e095421e84ab09fe02ac4174071805a2f44004801d005a004c02190fb009a03c409e807307be0a9c0038055030601f442980710dca144c41380bd1ba101ce0038e191b6601bc6738bd10405010e009801d0012001c021807301121b6405880b31ee6390428c815107ee1d8c49c40b38012001c00e8013008601cc04486d901621e6402387370ece02cc28c81b48167001c49c8a7f1c5d02c679794e31c3102260038cc9196e317c6508519056d01ce23680730086004c016801d00120a9c0038055028602249cf80b107be02cc0608dd91c8202f40a888db076a2382060c009003a00b4009804300e6022436c8007273e050c3748677008e1ce42829415174902ce28f849f087a205c05584fe816336cc70c86ab015b02f43f1801701331cd48b793648113147c24f843d214602ca039c04300260074004808908da01ca044c0070d56390417b8f7c80e7010c009801d0012001c0398513040637441ef80bd01110166003813b1895010e009802d003a00240038043013210f425580ad016201dc06086d914a601647b98c0d0d56146499687390e6e1e943b38167229e3e1c0a7852520d213fc1b0845b13fa30240e1867280b3001c06086d9008e1ce439b85050f4a3f7c02c83df0192053c10a40c9895610f40039069214a0b841a68b5307161a1c7ba83610a4a13fc22d89fd22be302202cc43d000e3cbc28c80590c46179485940c1999232dc65085190d0e091408884c302220f7c3ea87d70f4a1da41c5874125dd02c605886d901823dcc6ec86ab0a324cb4814914281830bc40a684d5008e1ce439b87a50ece03041ef80c90a3a14647ba8dc9017a2374470818f09f20b140a79135214d03261ef82f12286453c6e4814f0d0e4f9403a40c19e5e36cc28c874d017a095447240b1999232dc6508157189502b6016809900aa02b4093820c815b00240098007003a00b404c80ad0db2188c28f84ab087a4e7c0588dd9181a1aac05e801707be012439b8767031e053c98e84ff0cda150433940b1800e004c00e8009005a0264056939f0db2188c2be80470e7214148168ba4815b10f4255851f214602b204cc013003a0024003809901621b6452980c101923dcc1dd8f7c8193001c07080470e6e1d9c7ef914f02b240147b440c1800e0b6c79740b19992030465b40998086004c02a809900ee049c3b68809013e248405882fd03b200da04cc01d000e02646648dd91efa02f428981f08133004c00e8009000e01cc2898dd1040632fc5fc8bf7017a04243f1801707be1cd439b916f0ece063c0a78467041e02148c7855100da0402039c013003a002400380730db24e7c0db8047017a1cdc6d98dd10ece531a039c013003a00240038c4b194232fc08489da8087004c00e8009000e02e402184b30a3201cc064809919921aaca6086d915f24cb204cc0770a3212cc05c80e70db2294c10e814f0132429a073c5191942044405040c98026007400480070192030466440c98a3212cc009801d0012001c36c932d07761cdc101876707be294c0cc40c1994219a465f40738a3212cc009802d003a002415386e5065e05340398847108614946f640738966001c03980010406055c7be40438172004c016801d00120a9c003805501ce01dc06080c9043e2f8c65b8be703123cbc52983df008e1cdc3b38199031e03840a7804320d20d7419181bf03de07d40fe421f824e2024106c0c70f1d039e009801d00120a9c00386e501ce3cbc0a682f1055907c6009801d00121b640dbc007273e087402381590e6e374410187672285039e0168013003a002400380e717a2144c15386e504063df41ef824510ea09dc0de900b0916229c1a48483115d039e0168bd1002600b400e8009000e015416e807102b237441018cbf1efa0f7c9d990290c9501c615388570a5637b484d401380e21dac0738071002600b400e8009000e06d40db8b83000e2c5c7208b19048e0eec71b843d08d608dc86141b7800e002400e801301ce06d462f81510a320b5a0daccb703121eec71741ab835603e40878c5e8357537465b4197821e0872073c071024a01dc00e8009054e01541ab935b032e2f94073419787a22c9418e82a481ab01dc092927b018e0d5c073935b0c4a070c5f283d127f901c600980d525a601c20aac007003a038405e804d01e20742038c01d0012001c0aa8dc9258e37646258d77048e01c20aac01d000e226c0a2802d00aa02f40aa8825013b10f440b8413125a11bc22d850709fe149404e86c282ab0074003889b017a01f407081d081ab4eac0aa8013005a0074004800701aa37246ec8c4b0e9a377427c8dd483133dcc1238cb681ab) (ReplayFast.packedGroup 6 0x3c4022947b0ed6048c9b88e7308223a44343850b02be399c3ed8402808b000400380131d2e008c638804f0a9200242aa8e551d362d047448d87082619cc9698e73060616b434382ed140e121c20b8a0f0ade2832011c001000e004c74d8e971cfe155472a8009050a39941208b4116863a2400c92cf0e721cc428281c91d3e13e4748947d297616ec73984112086361a009c0130002164470b80230aa62cdc21f817d080a154c22e92290cde07e2011c0090026385c22e846f092a16448cc843f0002008c0ba8fc3009a013c969844f1fea135440084ed01e211442bb823b0072178c0ff82791d0a179428480451cc2130c4ea87d51d3a41e456982b4804700240098e17092a164421f800100aa014c02c805b004618bc02b85f722ea101428492a301e2040c20880c70969015e317843f0ab2007c74a853f264a1ce439885051f4207247d58e9904f217ec2ee40238002004c70b845d087e01545398a7118de31b401185f7094e015c25a9239030631ac938841108e6057c93089690b32259202dcb31165e31a47438e851c9a496c25384b500461cc47418c4d0821016624a919905122c846318e631cba391c730824d22ea12d428488192545014e00480131c2e117423780010aaa15440298c6d16722cdc31782211fba4d5c4a98e8d28d21042029c01323320004730404580a6002c74e4043916e0c2a016c9b51141004e00480011cee004c016811d1cfa15547258e5b048215245968b291fba39e428686431d0100b67df8043005a00040048e7718ce047473e8b2d1652011472d80130aaa392c99287310e6e16447d08fdf1f5609e402c841122ee405474040598a92499c40f4045805a110c000800918ce047473e8b2d1652004c25385551c9610d4011925b0e623e843d98b8d029e20847a2853b26dd010e00080091cee35f46338115002e00b45968b290086396c93b862f0e621cd410a843500463e848b7814f00b609e473d8555094e392c045804506621042022c3570f15010e00080091cee319c6be8115005a047473e80130aaa392c21a824d0116208423182531d0214ec0a28517123100b600080091cee39e40168d7d092e142c29a8c67023a39f4596815b001a08847258019004611cc5f088b517261042016cedd18cd00260008007005a39fc5a18b41163e11b40168001000e3a440168001000e361c00490fb009a10440a08e730c3a3a5c2aa8e54805b43542368009035a00b4004800100aa2ca45968e791afa155472584672266010c208861d0b01010e09591a906c20dd49d3402d801200040d68e7a8013001c00080091cfe2d045a18b1f000e00040048c7116822d0c7488439005a3994317846d08ce361c00b8e970aaa395402286e123ae1cc4739841122ca0172016c0070002002473f81b11d2d002600080090aa611b42aa802d04fe10445948c67165a39f46be8e4b049a475c8c28e78805b119c2a4855508da09fc5948c67165a35f472593d10c6e248c370800d025a458a004c009005a004c21f911d00aa060c895865508da000491c8e8d0002104453e847312ce12341008d82805b0944009c0011cf50026636800180023f0402180010aa600b402c8009000e06ac044855708d601f4009843d258601cc0a8809300e2187c1fb849b0ec63ae428d823f1dc5024e0038a9b15323832039cb1716323b92009c007002601cc1348e3680fb00b4000800900b2010c044846b0aa6001c02a85e1087a15dc0c1807d08f2216420b88548113001c65681d71e9901e611f946880b3000402c8553012501660218001023a10fc0be8585005a0024044855308d607e435784b12181010e236802d805a3f04000402d8002002403c8145005a01542a980b108ce1324021843d174a06040518ee48087001c02c80431c6e0f2c6e8407980024784004802d000e01e405080c1000201542378553260e116c05580b32586195404e8dc9170635da04ec079017a0274064c8e9090e238a060c0071b7e3d34a5f8e2480f301e481d40a1816200040168009000e154c98380c100b2028405940c18dd2169c5d240b3805a00240038055030601f491c890d082e2422058c02d0012001c6568dbf002e0652055c00718be312ca5f8cb6814301e481c402d805a0004a25811c812704740be858503c610fc27689ab0bb1022629b81e2805b000408e843f0502078a004c0011f82002200ec46d1b7d00260008009003a12ac6da802c80e32f8c5f38e0c803b007400085530012001c2ab854d002601c403b8435004601cc5fc8bf71ed23b6440f810f00320ffc8f84073800e50bc7b74071801200042a9800700863de200ec001003a11b403886230b4a2e92038c009000e000400e80711b7e485c0398657001a005c1bf82490e721cd47e8916f06cd01ce5e38bcb29a21a6c27a84671bc648a2038ccad15362a642c38622803b00042a98009000e00742ab846d0086374405e9179041d010e0038159171a37541358742805b154c094401d8002154c0048013800e3312004c0010b0a047421f842d095a129400487c908dd0026000801323d200242a98a8f285e2fb2009c0010aa6161408e843f085a12945ec80098b0a047421f817d080a5072000c009003a00b4009804300e200040398089000e0134078809309aa02ac28c80a105aa3902050c43d009a03c415380a10172))) (q (ReplayFast.packedGroup 6 0x7400090fd0026001c0398cc91ee63b747be4073803a00f4040846f08be18d45aa8f1900e2000400990fd2472001c039808b0aaa4c64188830304ee0c2403e865927fe022444d814b122e121c48e408b80e6007401e808108de117c31a8b551e3201c4000801321fa001c0e79131198a4ffc0de8015218e02240458f7881130d745084073803a00f4040846f08ba18d42098f1900e2000487e8013000e01cc0e7931906221a7418483ef06a60c040448351075208ec5b887390a0a022c7b48f0d03923e02045c013000e16ec8eb8e2e8113004c0038cbf196e3b7c62f4073803a00f4040846f08be18d478c8071000244c4044853100e6113a044c555000244c4040846f08be18d478c80130c2e1144039c429037a403c12c80151b26431a038c03d003a0004009800700aa01c40398dd923623e0a039c055000e0004009801d007a0a9c144943b21fa48e403986a506d202ec8d880c50b261954391900711f20c6c1f886c10a120ca449d842d0896061c6668f751f023b8c2128497001101ce02a80010026007401e82a705120da405d91b1018a1b6c3914071854e0a2487e8081068202ea01ec0010026007487e9239000e11b4296846708aa028c01e8c4b1bb22bc46e8847304da01c46d993ff10ee1e8413b81e11aee463c51f8121235100f60008013003a43f491c8007007a33247be847300e601c478b86ab0db2044ca3486cf108901ce0d88f82807b000400e852d08aa11b400990fd2472001c01e807100e60c0c13b807d27fe02242b9881a8113001c009801f0dc23cf203eccbf190632841bb866480e70004296801321fa48e4003855522624c1c32d8f7908e6230424688ba80e3000400e852d08aa028c894801321fa48e4003813905f6185c4a8856d18361e445fc403d803a0004296801321fa48e40038055036250ec32a88f9018600f466280710c56401c26d812109a2271436086df1f02475c7224071800243f42968455014611b402a8340807b43f491c852d287606c432a88f908aa028c2f29129084e0fec09c81af28b619dc01e87230baa300c1e683a70476168c3f890e516e2331201ec52d08aa028c236838c803b004c0008007009600746df91b11eb500760038013195a00f476380191ebe093400e8f4d00020be439887350e6e3e748b78fdf00e63894038852280e70454025849b00de45dc04b84bd010a3d8c0a785090de901c602583fb0b763d5442882e50a123d8c33e8056803b004c003801d0026001c000804b1ebe00f4763824d00e2003432587390e6a3f448b781c70c9a3d6a038c00700260204000804b178e2f2c6c68f5b06123e3c1808354807b004c01e40599e0a17b47ba40138026078c009811d000214c4293817d0b0a154c21f81f914ce2de2009c00100b243f4009800100b23f0c7fc807112fa34d4803898a80e343cc00940698bca17b4010405d90c6012a02cc013004711dc00040138002004c87e8001009601647ac80010096008c02cc8630001015e08a948d05f1014e0b482a705120232011c0010096008c65480131042014c02b800d1e923d747108517093600241834057816e0002029c001002620847988053001a2794871946d0ede1cdc7ef8f491eba36ec28b906080a712ac2218169214a0a9c14483531b19008e86a80138026008c0298fc31eed014e0118fc30026008c8cc8cc300a610fc000805b1e22003c7b68edd1ba5014e21f91290001008e00980010096218c7ac40138026008c0008fc30095008e0098001009610fc029801300463c24000805900b5008e0098023087e000402b805ba2522d642c98559018a441c01c8029044610b419c949f1d5d015e009805300ae008c02cc001087e44a400781d480af014c0098023000244b41488511087e44a422885e51e0219f444987d50f9a14143de85a327fe0934201815f003e486c703405380a63f0c65d80570966014c0098c8f00b214341228241003e2a4464e8e170442159a02cc001225a331a02bc0531f86014c000843f225232ca029c0130047012c00040138002008c2598013225a3f0c2ff843f0b220a2c0298fe3219e15145be8238802700044318012808b50cc00640139ea2008c28580130966000402b8533008a01646dd80c5295e003412790e300b9016608a815d0f9a3e748de8e20808b12cc2998001008a031432a94a0808b36ec02285ba80af17f400084070a1612cc02b805900b650cc02ec4970966003450a817f0f9a1f5c7ce90e50092487c00181051be9016e2fe8407054e0a241098de1219a2a8c6c640598002015c2dd8dbb1776031408d8137054e0a248a485d680af17f4203943080a73f0c2ff843f1c2e0a2c7f18eaf077a40f41684023a332000401188631e91008e009800110c6008a022c24f03bd008e011809b00020a9c14480451ea2014c0068bbb00d201642888ec900ae389a02cc4730402388202bc24d23ad014e12791d71c410116022800102420b645dd8001054e0a246c64045808a2eec2528001054e0a2487186cd0b2636341608292808b2eec0008121094a0a9c14486cd1b1a15dc8a489e701d5008e000852f0bfa101ca2182a705120b22009d1990002218c65440099f363f840bf40018002001c00980090aa63a5a004c0130002001c74b8e7f0aaa395474d8b411686002474482851cca09040118c71009a) (q (ReplayFast.packedGroup 6 0x476412680190f7102563b58e5b0a32322424d80f916de06ec16f8ea2807b012c046803d2756012c01e808d0126025404f809b016632b40558dbe8167012c0498095011a027c01e809b0bd215fc28c83570166042c0558a8507c631e4120801b0186057425e8ca7092a05e4077806d1dd245343a840c3848217a42bf92b08157146405592948167026c2f4857f1882043c1239065008d026e04d8dbc815712540d3403d811a4b4c0468093012a027c28c803d195a36fc1d98e24807b024c04a808d013e02ac2f4857f028a00f428c80b3017a030c62a8017048e2dc494a8d99043a420c39b937d05ce053c33b8767267a06641ec93f881871464060c03f093602de9df93f10f9902ce2f4857f188235bc058c24720ca4a3a055c5191b7a388c1d98caa813f39fc73e8d7d0afe17a49698c670c5e0454403403d821600f204dc1e719550256049808d1ad2025404f8f5f0ed632b45e580250142026c71240a5837e09c2050c10f048e011c39b8fdf0a324efa04fc08d0ed6025428c80931ad2009404f9191024a0d5c93a8c090a6a4d6c0df846104e22a145db810f08e624f204fc76b013e02840dd8555177502863078519014237d42b1824103d1028624d80a118f2091c95140a18482126c01f85e90afe4fc433c409f8ed614645e18cab1c4606ec7628019013b08fc8924095812635a40468e7f1cfa2cb401280950822026e13881bf181102563b58c67165a06ec72580190c5e040c0f480488127467404680931d7a50aa049c0930aa635a45dd9297058d024e0468093170e50aa049c08d052a154c13085570b1600948428bbb0a8e4a5c710801f264a1cdc7ef84591ea10236046809305fe3222049c093011a003404a809b0a320bfc6558cad18820f048449060813739fc73e809b1afa1fb408b8fdf0772137424d8e791e42104204ac093011a003404a851905fe04446558cad01be0f042bf85e90fda422c8738fdf194e004c96f834d2426315204ac00d18ce39fc73e87790d0e4c6c06e94050821024ea2b808d801a4e44049800d011a396c04a8ef8811b1b6400680470e721cc439b85050ece026c28c92ef029e037404680b51ebd023601283df0a320f0404e808d267902763de803b07d23d4c0b784971e7211cc14c409b9cfe0f0473e40938082024c0a6809b1cb6366c00b851920da3b7494a87351dea126c8b783cf1c01026e006824301264e4402387370ece0a5428c9143012f154c6dd4093a33a0094842800d2722090c02387370ece0a5428c94b9029e154c0498c0903862eec03b92af286d024e0498445046e3f6a049d37d1d71023613c82b2811701b48504089a2f2003203ec3e507be1a2203cc43f0b220a2c2ff953a80b710fc87e8fc300b501ce2c88233215a09dc1ac8357127501c61298f1a80b3090402ad3c323d500f607c8d6e8047043c690401d848e0e8a009c3df0d0e0e2a007d13d1161001e096835709c10006007801d000e154c00090fd018a275c91c81350caa124424488ba800f003c2a9803d0046007400780130002001c2ab90fd00aa3dbc7898dd5003e53b47bc4055803a000400790fd0026155c01180070a5a23b422a85a71816516c0788f13003e3de403c8e3c807b003c2a9803d003a003c3058001054e0a2460b80230026001c9b08f1908de363422f8f6f1baa007c7bc8edf28fa38f47a18f3c807b155c0074023801e004c000800700463fdc2a98cc48047008c25980070002004c00e800f21fa154c4eb865508261b0466292f1009a25f402782670d4206942d481871f02377476f8e448047001c0008013001e008c2a980588047154c7fc8cc4803b001c009800f0aa63d6a007c013003a001c000800f1ebe3fe47b9897d1c823fdc6ec90fd1dbe3df200ec001003a43f4011800e803b003c0098001000e3fe400e8ff725e225f40388555007a37446bb8dc91b66365c98c837d0a1637746d285ed132100f600380010026003c00e807125e21554027823b009a03c44be8ff9007a0154039807d1db2080c71b801b05da1a1c1c7407d80260004003850d1dbe4c6472240738026001c7b48e2f1e5e18747684071801e1c8400040598026001c7b740558026001c7868f051dbe382a01ecfbf001d007600380010026003c7fc8f551e9a3fdc4be8dbf1dbe3892007c0130002001c00e90fd247201cc0078f7d1bb211cc0628039026a4604a9b400f80e601c401e80010026007487e9239000e015403e808b00b237447868bf917ee0314235803928be003c13b80a480b301c403e80070002004c00e90fd247200f4039808b27fe022498c808d018a00e48c08e1b0aea23e4a4f80590a124e2c2e9408980e201f400380010026007487e9239007a01cc04593ff039e022489880c50cb600e40b088f91c361424298809f0c2e03c42e98058811732fc6258ca1192632dc06282450a1a00e466691810a6223e203ec07300e20004009801d21fa48e4003808b263201f46e88f0d1f0203142f685db007101f6000801d000e004c01e807100e601f4045931900aa0234062813100720584a2f809f0aea114421491e507260e6480040598026001c02c8efc811b37246d28ddd048e1432045c07300e200f40008013003a43f40e782650113004c0038dd480fb43f465f8c4b192632dc062816127be073c6419319048214346664073807a) (ReplayFast.packedGroup 6 0x119c0689132807f0004693803f052234a498c8cfd0a2611cc91c8674807f000469385110d5210dc23980c3015e33a401f849d09c61f6c69480d719fa14b44ba93ef1a55035e0008d2708e61d7c2368cd48187000469384730d521b2c2d8838523da2934521852d1a52248423692e30aea00e2057c00121f630942528d270a221aa436585b10eda335405781eb0226030c36386bf06320c240779421019a0582061c0c30a5a04844a340c38002349c2398cfd081e02f489e88f320162882057c0010eda335425284730d521b2c2d8812d273a403464b80af14862504296810719f902ee012844123063e4c5e89129251211440a782790a5617941488db106422ddc0c2816b223e1f7c2be840c8063000401880bb1a4a3bcc5b98db0817716c4000802b1a7e030c6a68597050a1554054d1b10175024e30884548063000415385b1018617a4018809301c202a487980db015203840739183037a074c7c98297004a11049c28d69112e035c9b989ef0c421ffc7ff40e79f523e4c8c18d6917b613c206bd183037a074c7c9829721e6009422093851ad226c4178820b01ad0386054855501c902a600082a70b62024c2d885e9015203840738025088203ae5d5803481cf000468a82071855038600082a701ce34fc55b8ab9009e4b4c0268d3301d60044014802701c2040430685ab0aea432401c88b10342103a080c04d25a6114422a88ad0852069420787130fde03e421040e1800234fc1f083df01c103e61e182bf047103ae0008d3f009a03c46998035006607fc05c857508aa14240d18d0307be0af43c2819881cf009484280e708823e4c027845125a64e141138e69242a00d430685ab08122e548e2889481cf000404940a9800202a46a640e580023532070cd532632340a061c0010186353c2a98d4c818735a4054855317be39a47a540a99e922f6c6d8408f817a2b9a018c031047602a404780a90476013c06180e081b72a1c5448e68818708ec0548243047e030c0758ebe818716c4448858b25b6030c0068441230611c421640c380020f641538093136a1c2c9728025037a005480992db0b1635a42209183018610b41778c9717d6119425884ef0c8e22a2054c001047602a2018c001047600c4054c04f1856091c11f8d4f0aae3452018c23b0062023e03d804f23063e4c63d8d69011e1b641238bdf09e1023e11d807b009e31ec6b48f93230632d4544824509e2326203dc23b1e96091c0278ca48063009411d80e7048608fc0188bad175e003475f870b136a22440de9321002a01ec2a7403181ce08fc012823b0882460c06d80eb006202a42c581bd25b6023c216801501ca5062075cb511b61036e7c98279004a11049c2918325ba039c11f823b054e07fc0f682bb0b164a043c1842d0eae036ca41822323a6030c1a38b231da622cc45486a909de3b2a06dc4410b1610b424a8f9303da460c0a78217037a4b6c31d82ef069a039403680db1615039e11d804f01c32a246d88ca481bb3f0413140d18c5a12a4068850309f903462548b9c8187181c2c58261268503068b2836d0c6d02de0238f991c2502d630c8020815715ec1014095880e0a9c14481390a5e536c1c082190d3206bc4a88fe90946496438d405780023572029c0531f7e024a029c093007a2acc55a8d3f1a8e30a40558cd9002e02d40298d010a3202f41518ced012a351402b854b1a25015e00b8519017a0a8c676811504ba09346a482f900ae0ff439a867722de021c173816c80a702d401e80ab19b230a40498ab51a7e351c0608d450186125c24d8d4119da014c05b8d128187030c063cd130aaa350a061c03b049a0be49f887308183024c05a803d1a7e30a40558cd915662ad406083b30ca233b2060c5171d52352205bc24d0b7650fc6a040b5807a02ac6a3800d1852336469f84bf1a8a15fc343824f0b8d02ae01e8093015602dc068803d1a7e30a405580951a8a02d468040b7807a34fc61480ab1a02146467680951a86351469f85551a2602ce00c824d224902ae049803d2362350a049c03d1a7e351c69180930182012c6808519016e02cc66c804b1a02348c57980aa816f00f469f804b1a0214646a38ced007e126c04a80b71a8903066918d3f1a8e012c6808519018233b43e48d450ed6027c00640c19a7e012c68085191a46351c24d84bf1a8a156c1e090891f9102ce6a2809f03b902ae00680ab01630a7468940ab8a32097a04fd00521120f02049c03d1a4634fc6a38c290076024c0258d01013e12fc6a285e9048e15fc847932d001a1cc4a4b8f391a8102962ab8d12813f00f46a38d3f00963404614803b1a4633b424d80951a8a4fc4398928e812b00f425f4093807a34fc6148d2319b2045400b804b1a02146405e9277252a0a8c39a8737092a33b48b787671dd206448a18336807b00ac01e408d817a005c28c82a2807b012c01e82ff1cee3bcc7a68ca5012636dc2de808d1e9615fc2f48247100d024e7798ca5175e3d345d68093004a30240468f4b012a02940064095848e4e4444b40939de639dc6528f4d1c3a02347a5857f0bd202c2046c5531e9100f6025808d012600f472d8ef90a3202546cd809f0292030477d409f9cb6322404dc519017a005c1518e010216143a04ac0931df23bec04680951c021dac8c88ef51cb615fc5b78231191200ec08794071d46)))) (q (q (ReplayFast.packedGroup 6 0x48420f4c0010f5d079e00094b283c7000456341df80022b0a0eec001158907660008ac883af000460e41d1800230820e7c0011575071e0008cf88387000469541bf800234220ddc001155d06e60008c2a836f000467241b5800233820d9c00119b906be0008cce835b000466841ab800233520d3c001154106960008d3a8347000460f41a1800233da0ccc00119d106560008cf2831f0004678418b800234a20c4c0011581061e0008c2683030004687417f8002334a0bac0011a1905ce0008cfc82df0004619416d800230ba0b5c001186905a60008c2482cf00045354165800233d20afc0011aa5056e0008cde82b300046714157800230c20aac001185905460008d588297000469641498002359a09fc0011a1504f60008d508277000469b4137800233fa09ac0011a0104ce0008d2682630004682412f80023502095c0011aa904a60008d56824f00046ad41238002358a08fc0011abd046e0008d60822f000468341058002344a080c001184503f60008d1c81ef000468d40f5800233ea079c0011a3d03be0008d6481cf000468b40e180022ae206bc001159903460008abc819f000455440cd80022ada063c001185102c60008a68814b000455f409980022b2a04ac001154d023612185130c6101d606d8071a3920022034d3cb0019014e6cd808d1c0100de8c08fe9006d014636b811d1eb217b477b402d805a319c07d8d7c805b00b462a80f3188100b607d80f51add004e004802b1ded002600080090096348c680802d1852014469f80530a3204746a28247265a1cdc7ef8013277e33b2009c0011a0234fc28c8053023a004c614810f00d2350429a8edd108e049466c4069800230a46918d450956525c0d38cd88027000469f8c291a02348c6a28247265a1cdc7ef87670e721e94087800d062a4bbc00992df00d2053c1a6807519d901460008009009600b46148d011a46014400683df048604340388ced012a000404c811d0012012c680802d18520144006810d1a46090c66c8017017a012439a916f261602c204cc00100e233b4004804b1a0200b46148051001a0434691824307be351402387390e6e14143b3809519b202f49d9818f15ce144c0a78d491a821ea47d98d46812b049c09f884280e30024025802d00a2033c23680011a0230a4006810d1a460f7c66c8143017a2094372884280a30004004804b005a30a4680805119da03d42368cd9002e01c405e809880e30004004802d1852348c9678583014a3512028c0010012012c0168c2926ea00040968d011a46336405e8107104a532406694c306760d14421883907ca0aac6a4883d0d324fe2016c001005a34fc98b80010012012c0168d3f00a201c46768d011a4611b40008d1319b202f426c4071800201c46a08009009634040a9802d1a7e11b466c80f3266e36a2038c001005a34fc2c08001005a34fc23680010012012c680805101ee344c66c80bd00360bb403780830ea21e946a1800100a2344c66c82ed0012348c11e804b1a020f7c1c4834d005a34fc55a8ab31f823514a398d490a92119c948871680a315540008d42805b0004004804b1a0200b46898051001a4eac676806d0ed63362036c519017a006c15140518002350c0008009009634042598053023a351469182410a320ac466c8ab5156651ec7e78de5084601a435b402d800212cc0298591023a3514004804b1a02146469190ab069a00b4006805102e601a2016c001037a12cc0298ab5156600b4385802722b20052028c2450222004c3d290e70faa1fb488040098002002402840458d5210dc28a93028013000406380011f7e30a400c824d0012011469f846d19b202f40838fbd0e6a1b848b7800d26ca0214676805d80da49ca022c0011f7e30a400c824d0012043c02487371fbe011400692d51a8201746a38821134e352202ec001096616c40294045800212cc02980011f7e30a412680190012043c02487371fbe1cc47ce8463008a33b48818d48808b00042318071104233b49be834d26f63502004c0011a86000400485551a2500260008d01001200040228051897e3512022c0450002350c02e8052808b00046a48ab31ff230a4022800d08da33643808d470372350a022c001038a2ad4559811f1a8500260008d01156a01140708d4500120e04986818b012900260068001008a3fe4614800919b2192c39a916f00a233b4090931529b50146325873522de006c03780fc808b000400480d11a8a0114006824b00a23efc6144051800234fc66c80530b7620846a040458002002466c80d11a8a0144614824d000201446148d3f00a6218c2dd828f1a8100260008407156a039c69f80d70a1214a40298d41023a17f46a280450002125c0048ff71851035e0008ab501ce34fc0628407295e06cc00680f1025e30a400c824900a6208406b8d4081cf14bc09940e18ad20342001c00100a604740018e1d194a3d1c75f8f4b24b61cc43de8aa4800707cc9be860f097a1f343eb8f9d0f7a43940018c55154a329a001c671000600646fa920b1d81036e000805281af0a3402440d18002047402940b7848e02da057c03f006217940578454818700042a98d06817700042a98d54815f00042f485eb0a5635842a98d64807f000401880bb007e179422a852b0522179c69585531a5100fe0008aaf051200fc694843d0a3e) (q (ReplayFast.packedGroup 6 0x45bc02680f1006e12cc2cb8b5900e213e40798425174606da036cfbf009e08ec0c085191f9e07ac9d5876b033201b40d54071809a03c4027823b1f661fac3f6916f0ee23f7c3c380e703662e8c969820280d700bc34384c302ba14244d0813080d3002402680f1009e08ec2cb804125e23fdc87e8ff912fa2d64017931901561a1c4ea849b092e063a031c07f006101761e087eb0ee23c1c0ad8ff7022e146404f405582da15540b680c700ba05bc05384b30aa601540b480a9050901562a98157018e015491c815500ba05bc053849708e610c408082410bd22e4428688230c1a05aa02ecfc3018d015606380b102ce10f40b68055244e05ba02ac10100ba05a4063816d0aa6055c12084f902d6015421e80b102ce029ca3285170cfa1fb47ef8d3128f6075c261810b01fe0744a1f81a280bb031c02e8069018e16c405384b3050a05b202ac0c7087a01540dc80a7093e43040b7405d80f205ba02ac0c721fa061c02e816903a201540ab855302d901560888101047a031c02a816d09f205aa02ec05d02ae031c21e806903a2018c0b5861321d501a687e80c680c7040412580c7022200dc8cc816e80bb1be4063405382e61e1c0994049885a45b42ca881e806f086ca324013a6ae49e2001c009000601a401b80530b1e00240298013023a01246db8dbd048e0eec7998db8809306342de80530026047400480490e6e1d9c05e805d029e05e40f9819080bb45ec00440538026047402e8053023a018c6db8d6f014236f2031c18d008200b4004811d017a005c024873522de4d947118e1d048e146473a81968093012493b807a80bb2f0c57180ad160d014e004811d1ad24614150818d008200b403b80470e621cd43de916f00a635bc5528db880a702f400b93651c41004e004802b16de01740298ef30542004a02ec0090056366c08e8ef916de35a4223841501363bca01bc03701b601ac03480030012018c006846700ba041c042405d80e601a403880db08ce01ac01b80090006018c006805d010b2b8c030405d88ce018c00680bd002e021c39a916f00ba0212043c00900c600343f18bc300c101ce06d806b00c60222038c0db08ce00dc03580090056018c0068b6f00c353cc2528357264645942708061223d01ae004802b01b601a40208003031a00b46b4806b16de38046cd806f017a005c04287491f3a36a45ba8ef480d706340348041000600b4038800300d201ac05e818d008200b42a98557002e388400f936523ba160a035c18d008200b403580971b7900de001806901e2018c00680db025a13340388009005600940c685570aa600dc0398445247223e43028fb680e713247ed4071801235a401580db00e201ac5b78efb1c02366c5ba857f08664eb477a4071801235a45e18f5f1b7a388c5ba843302c63d4a035c247008e1ce439a850522de3ecc6df8a571c4901a6031800d00e2036c98b8069075e31e2034cca900120094001807101b6119c5408a8500c600340c69133094601a4016835b23264e72034ca8100e2036c5428467226600240128003038a15c4034807101b6018c00686930006310405e8cad194e144c21b923908e61d7c62a812d06b64e94471819d075501a65408a8516e9000e0048063001a01ac9e5800900c60034034806b023a1dac2368ca5195600ac644917b029e000c8c8808718aa07dc6574003831a018c006806900d60024012876b150a11b4842800300e649d2043c009053e018c006876b0f4632a2039c009053e0474015818d000619040394069801200948428063001a01a411d846d08d6036c14f906f06b24c4406040779eb2091c009406980d211b406d846b08da002401290850a3207cc11a8baf0d6a16340048447053e177c2fa8f4880d301a4035c46d01b501a60048063001a11b4034919100d62ebc583849b257101ae0c68009088e0094842840a80d30634004846d088e0104012908500c600340348003024a01dc604894924f601ac98887d30382207a035c025181201ac117935a80d3018c034800880c7018c004802b00ea021c6b490f30116038c06f855508da32a40868109177607d43188dbd1b7e02dc33f817083eb14740b8cb75016904260c68009262235a48c2877e81c7155c043408b8aae43cc004802b191204340128ef908da366c00b80bd0c961cd48b7808b0109021e004802b1d46021c63c810d169a2d3c2368b751b1e0234760408780120634175404980924cb400b8db680c701d40c680090056021c7f7804d09a2013c0b88c1906ca07141818009031a225401280e3044e018a071c0e304560052043c46d001200ac0fa80871912366c103874f0e6e3ef2043c1c5001200ac1b281f904ee4bf40fa809702120bb400d80bd010e1d3c8b787370eca01243d88ca683f30d940e28303001200ac0fa81fd021a006410081f90ede1ce439a85051fa245bc1038fb11f6636ec57182a11b7d081e004802b040e366a100c10d06ca0714181811d25fa162c1008d9b1dea0bb42898911099a2662100c019021a012439a873722de1d9c1008207817a4c2a100c3df021a36e428993cd272e35bc0a784a513d21afc91c847306f2133448b41f986ca06346de81f91df107f60fa8365031a310464481f985da11ec1ef86e5132907d61b29481047a3222000c0011a2107c6000926c83df000487c41ed8002) (ReplayFast.packedGroup 6 0x12402a802f007e002421e8085062e024c00e8172809300fc04280091f823f0c024813f006e06fa024c04f0476002401f843d08a2184405185e5089e14942848fc31f8200bc0358085000224b4039842d1e32012401c822d275602e412b913d029e064c3b190d326be130c077868101b900be01f8085035a002421e855509f2154c18b817f036e06d40d5802f00f2016201fc001007e00c4000803f01c20334004841316aa036431b403f807e018e004800103a900fe01f815100c601540d9806b001202ec094857f02561554073824d100e179c2f4807f026650ec1af403f807e01a40da855302b501a6034803f0a160004237845f16aa3b7402a93c108e63f04004923900ae3efc0e1855501ee078c0ef800108de115c20980dd25a60bb418186a313fe2804503855d0d021a1433d807b0e5e14c4306880f037e280c03e85b513ea0f24504406d82ba1f343de84370a16125c23980710b66138c2be85b9148a0ba451d4069807e07bc091403f892e0004237845f0c6a48e42098f19007e0564239806b02ba1f5c872806d00aa00ec00b85bb0c9601c4034823b048e06942be81bd201e4cac0a590f5002901b60ac8597009a4b4c879946f0606069407e8687055d01ae0788115008b013402a403f8a16125c000846f08be117401b8055007600fc0788115020606bc9f780e90fb6053c201403f806e015401d857f086e489201ec2471f6500be3a6801d0359001e284803d089d00060008007001245d40fd8008800f0024000843f013e056c894812b08e610c40c480a5001210fc08b85130ebe10540ca4001813e48e40008006802708fca6640078012004c259815b0aaa06c42a9817f007e02bc0da8241006e15fc02a801920ca4b3a000c0130866027c259800100aa066c7e08063006e43ec28984730ebe0592000c013086600242338001013e12cc0178473000e14242898511019e0254061811702ea44cc0df855503621a3c251857f01ea05cc05784d3047e5112017c009096604c409580bb0252041c2aa81b10afe039c01f80af047e201a003c00908ce004c000809f096600bc06780950262030c08b9133037e15540d884a30afe03d40b980af284e08fc33a8137100e16740ba80fb0fce1aa43df90c504f2001a017c0090002027c25980bd005e133426888f508aa29040228555036202842b985750baa00fc05f898713fe27740e582ab01a626b2022c107001204ac3af8195025a04ec046818b012e182c022402f820e2112009c001013e002409f815901ae02640a88467086211cc05e85130ebe068487d8055020e005c08f85550362152489980fd0296160c3708735034a45bc09691ff0025000625980a7031a066c004852d013e00040e780d1036604ac2aa912926c202ec1889319247215cc2ba8129061200bc47c83010e020d54101400188e612cc053818d0336026c004852d013e4d8491c88ed015601ac2a989d70aae16a4036811b00021e72035c0090a5a23b49b09129096600fc239804100d6015c36c80a88157002429688ed013612cc05380af26c244a401f84730082165c2bf824700d602ac054c555263215d413b879d005d01ae296813900d60bec3ae8575295200ba053c0090a5a063404f815901ae0264053805524724d8408f85550ae603f447c86e10baa0d540d2409b801206c408f8009036202a402b800926c217940d88ff900aa027c2bf809b0157056ca13813a8137002429688ed287648e40d881390eba026a054c1cd0011029e7fc813e81430024295860d08a90116083811f00ae04ac08d8515008a1aa43808195027604b4a1687fd128d00fe004803f0295027e5e88008811f062c047811a808f011c9518739092e141409481511f6604ca018c0310279026e09594a90235025e309860d0315024e042813502ea13e408b408b820a039c07984f9003d001e8b2800681131aa428889b8810f11042164085a1fa012a034c03b0f9a1f5c03490e51a7901fe7ab812717fa36c203dc0371f8203ba03cd0e100a900be21e802f201600e2017c441087a049c213818d00f2142401e815f005e00e451f80cb018a06dc08d8975012603bc14882470afe2ac40e38121181603b432c8397103501e6220843d024e11cc45a8441007203140db8a3f087a049c213842f0a5a112c505819f02be01340748055038e03ec01d91a1127e16cc3e640778006012c7404049809a1834051853700ee10ac9698049028d01de2168633095244ca038c431244901b62969048807b142c01e844100da145c0938071263204aa038c03d088201b42858519026100f62598071088e00f2038c06d0a1604ba036c4b3087a110c06d40639f8200dc094404b80c6012a035c52d0c2e23b410c4069a7e203f2031c02b001100de7df92d300120134078804f047615fc01b803f03d61a1c2d087ed1fbe1304261849b092e14240cc8119026500de87980370bd24b4c004804d01e2013c11d80411f661fb47ef806900d604da02ec5e7023500de0c68009009a013c01b803100c613342338bd102820e0c22a8479007e18341bd93351bda287201bc009009a03c4027823b0b6215fc2cb80371f7e01b42f48fb30fda3f7c3c392d300e23fd4758846b007227f40ff918100e6039c09382030cd6183402e4073887a2eac0d44071a5a6013c11d80090afe01b47d987eb0ee2))) (q (ReplayFast.packedGroup 6 0x4007804b000300047e08037003e05f4003802304c2009401c80031cfe18bc73c802b0c0201dc29c86c7011100ae0018e7a804b00040119179000e007400a803b0031000600e8fc1003e001c0008025002a0064015803a804b0114001802d028639e473d8601004a00c403b85390a2224d2000c007003a007c0be84a50002010c0018e7f1cf239ec30080250d8e00c403b85390d5214445144037802200da01dd4d7006500de654801f0c06012c024401f92e20144008804b00b2004400680451f8200ec01b85570606154c73d8ca900ae007c297811305da3d7432a84cd0f3500ee2a9803b008a003402b85570606007c17684d508ce11e441840378d2a0efc01b804b004900de1df811d09961a543488553006d01660038e78806f003432a807700720f8401b836f14461b0428e80851cf500a600a801d005101060968040804f009c7fe4047808e00e2016c045005900ce00e8032806b007401a40238046197a02bc0451b7501560228d7c80a7000c73e4039802200e4028c0110005010e2c580428093000c63340478c5e319a022c46d00e900060bb80008087021c000404180c2000201fcf89000100f687680008077547c0004009801202d201cc0090ea500860048020806f0024028403180124fd2017c185000100ae9c280008053019c0004027888e0002012c009081d008e14d8000803b0094000401980ca000200ac441000100460008441004a485401a80eb0021004e5ba8000802300040048d69004a39a4187831f00663edc0ed80910915003ea99800080174a24000400980560002003d2fd0003003c00580071f82015400480010312029407280110c16181c0c5811b0aae145c2d283b7003e006411f9125032a188c4a4812b28fa04ea008c0071f82015407280a5031200ec00480010022047c2ab9307076e007c0098427087a04ac91c947d00da04ec08189490329004e0038fc100aa00242ab801f003200040528189076e16242f0941d089a062c0ca8509013900460038585001210fc00080a503120edc4e38a670d5e1aec5bc400f8aa6001e000846d0012001c0188fc301c9002e2368000800f0004004800700aa3fdc7df800b03ba07640e181bf00ae51ec3168fc325a63ac4355931b1fea004401389fd07be05942ca937100723e9c094818301f2054c239895e8017002c004800700aa00dc0008ff71f7e020400980150296026409f80d725a60134007947b048214640d281ed26e208140a887db02a64f7200acfc30011004e0058009000e015401b80011fee020408b811f0a3210fc0098195009a07a400484510bca2642009c00700aa4c6c000400b8012001c02a80370002002c08f801f087e010a005c009006e15547e180fc800f00240098001018a002c8d8801d010a12cc1049199000e50ec91c85590b26195431288f906523abc00a842d00ba112c750401d8016004c00091b100ad004e0098009001612cc8cc828500ad004e004800b0966466414281170012002c8cc84b3050a00ec0878012802b07c405981a08027002408f857f03ca01c408d85f10255002e00a800b0aaa015a005c015000211ac009800b037e0214094850b03b2077407b801928fa449435581652086015a009c1c3048600fc0094015801612cc00080150cfa145c01181730c5e07243f68fdf003a130a011c0090076000404280c5007248e4011813300be052c7e1818a8047460412385ed0a1a19ac2ba812a802b0024000800b007612cc00a829102ea091c04280c500fe00e40b09239092e10c42398b91029210fc02d898527be078419689b2802b002c00a817301260054098850b0262125c317800109664a8c00ec1e701aa008a00ac0010012021406293190a6200e491c8feb11f1002e00a810f031a0004004801d0462070c0dd81810016496c39b8fdf08d63ae40148052803b00540c68001005e00f400986ab1d72035400e403d800211ac28c810f0012091c9968eb90e7212542828e17007a011c04c80d721dd005628c8001001200542aa846b005e00fc123932d1d721ce424a85051c2e00f408f403f83ba076464f86aa805f00042358519021e00241218a7f07763ae40ee81d9025200a624a90ee802b043c0e181bb046200042358c9f09ad004e0e1823f01ed002e123824d03010006005800100c600c2005c00b001200fc21e84508017028c01f80850012002c00980cf0029004e0058009014600fc00981a7002b162c1714013801600243058607001e004c7e0805524ee1cdc3b3808e8017002c004803f0a4a2682007c0f1021e0112005c01302b600fc04280130002045c5ac800b03b63b0a005c0bd001200fc496843d010a01ac0098655014600045aa84130ce6113c216857d08de117c8198b591e3200bc2f284d5002a009c0148049008201540278fbf04de4cd4005800e8083028c2f280850082201c0a6814504764cac191817b1bbd012601f8085009a0154403823b0ef6122c064402f8026015a00ec49b02c9004e004803f09f2004c0248055005e00fc004806b087a02142aa8553062e03dc0df80ef038608442c14013805e012402a800900d600fc21e84d5003a155427c8317002611342849277252a1ce439b849b0a0a3f7c8f5808b0522071c11f8fb30c4616440a44013801217942fb80130e9a07940a5401381160a440098148803b) (q (ReplayFast.packedGroup 2 0x4b3c39c85050026119c3708e791f66003473f8041007e1042002d317009e013487d823b04b603c40048003001a392c02a841105da006c03780330172020c3a88fd1000a00d2004d0fb009e007400a8029003208a4112803d03a600ba003c0110002000c5968b290026009c29c86cb001200842ba80348003) (ReplayFast.packedGroup 1 0x4403a80110096001c005800304e600040018055000a012400b8b2d1652014c02380391c96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42047 : (runProg 6 (evenMask 217) (s42047,get4 s42047 0) p42047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h68 h72 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u44 (R u36 (R u35 Z1823 35) 36) 44)
  have u52 := (R u44 (R u36 (R u35 Z1826 35) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have good : Claims4 f s42047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,Z5627,Z990,Z990⟩,⟨Z1649,(R Z6692 u52 52),Z1649,Z1649⟩,⟨Z2896,(R Z7335 u40 40),Z2896,Z2896⟩⟩,⟨⟨Z459,(R (R Z4812 u8 8) u72 72),Z459,Z459⟩,⟨Z1167,(R Z6070 u40 40),Z1167,Z1167⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6956,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z3174,(R Z7467 u40 40),Z3174,Z3174⟩⟩,⟨⟨Z679,Z5052,Z679,Z679⟩,⟨(R Z1357 u122 122),Z6252,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨Z2431,(R Z7074 u40 40),Z2431,Z2431⟩,⟨Z3300,(R Z7674 u52 52),Z3300,Z3300⟩⟩,⟨⟨Z771,Z5370,Z771,Z771⟩,⟨Z1515,Z6485,Z1515,Z1515⟩,⟨(R u37 Z2706 37),Z7197,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3545,Z7848,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3891,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u68 Z1035 68),Z5731,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1881 37),Z6886,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2929 57),(R (R Z7373 u40 40) u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4841 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1193,Z6104,Z1193,Z1193⟩,⟨(R u101 Z2307 101),Z6990,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3207 u122 122),Z7501,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z701,Z5104,Z701,Z701⟩,⟨(R u91 Z1392 91),Z6304,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2464,Z7107,Z2464,Z2464⟩,⟨Z3316,(R (R Z7708 u40 40) u52 52),Z3316,Z3316⟩⟩,⟨⟨Z815,Z5452,Z815,Z815⟩,⟨Z1542,Z6525,Z1542,Z1542⟩,⟨(R (R Z2778 u38 38) u50 50),(R Z7234 u52 52),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,Z3601⟩⟩,⟨⟨⟨Z247,(R (R Z4756 u8 8) u72 72),Z247,Z247⟩,⟨Z1108,Z5821,Z1108,Z1108⟩,⟨(R u101 Z1988 101),(R Z6909 u40 40),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7395,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4884 u8 8) u72 72),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1234,(R Z6156 u52 52),Z1234,Z1234⟩,⟨(R (R Z2354 u38 38) u42 42),Z7030,(R (R Z2354 u38 38) u42 42),(R (R Z2354 u38 38) u42 42)⟩,⟨Z3258,(R Z7541 u40 40),Z3258,Z3258⟩⟩,⟨⟨Z717,Z5171,Z717,Z717⟩,⟨(R u91 Z1426 91),Z6342,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 (R u114 Z2519 114) 121),(R Z7147 u40 40),(R u121 (R u114 Z2519 114) 121),(R u121 (R u114 Z2519 114) 121)⟩,⟨Z3385,Z7730,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z872 65),Z5505,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1572 27),(R Z6619 u40 40),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2829,(R Z7271 u40 40),Z2829,Z2829⟩,Z3668⟩⟩,⟨⟨⟨Z346,(R (R Z4783 u8 8) u72 72),Z346,Z346⟩,⟨(R u85 Z1130 85),Z5870,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2102 121),Z6932,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3112 57),(R Z7430 u52 52),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z654,Z4910,Z654,Z654⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6202 u40 40),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2401,Z7050,Z2401,Z2401⟩,⟨Z3275,Z7565,Z3275,Z3275⟩⟩,⟨⟨Z742,Z5285,Z742,Z742⟩,⟨(R u85 Z1493 85),Z6393,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2616 u52 52),(R Z7169 u52 52),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3469,(R Z7816 u40 40),Z3469,Z3469⟩⟩,⟨⟨(R u114 Z922 114),Z5568,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1621,Z6665,Z1621,Z1621⟩,⟨Z2857,Z7295,Z2857,Z2857⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3864,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z5631,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1653,(R Z6698 u52 52),Z1653,Z1653⟩,⟨Z2900,Z7340,Z2900,Z2900⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4818 u8 8) u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u85 Z1177 85),Z6080,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6974 u40 40),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z3180,Z7477,Z3180,Z3180⟩⟩,⟨⟨Z683,Z5065,Z683,Z683⟩,⟨(R u91 Z1379 91),Z6270,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2435,Z7079,Z2435,Z2435⟩,⟨Z3304,(R Z7678 u52 52),Z3304,Z3304⟩⟩,⟨⟨Z775,Z5423,Z775,Z775⟩,⟨Z1521,Z6492,Z1521,Z1521⟩,⟨(R u101 Z2734 101),Z7201,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4736 u8 8) u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u85 Z1072 85),Z5737,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1896 101),(R Z6893 u40 40),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2938 121),Z7383,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4852 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1202,Z6112,Z1202,Z1202⟩,⟨(R u101 Z2316 101),(R (R Z7012 u40 40) u52 52),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3219,(R Z7508 u52 52),Z3219,Z3219⟩⟩,⟨⟨Z705,Z5120,Z705,Z705⟩,⟨(R u27 Z1396 27),(R Z6318 u40 40),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2471,(R Z7114 u52 52),Z2471,Z2471⟩,⟨Z3323,Z7718,Z3323,Z3323⟩⟩,⟨⟨(R Z824 u72 72),Z5462,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1548,Z6531,Z1548,Z1548⟩,⟨(R u114 Z2792 114),(R Z7240 u40 40),(R u114 Z2792 114),(R u114 Z2792 114)⟩,Z3613⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4763 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,Z5832,Z1112,Z1112⟩,⟨(R Z2009 u99 99),Z6914,(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7400,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4888 u8 8) u72 72),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1248 u72 72),Z6160,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u106 Z2362 106),Z7034,(R u106 Z2362 106),(R u106 Z2362 106)⟩,⟨Z3263,(R Z7545 u40 40),Z3263,Z3263⟩⟩,⟨⟨Z721,Z5187,Z721,Z721⟩,⟨(R u91 Z1430 91),Z6356,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u114 (R u98 Z2570 98) 114),(R Z7151 u40 40),(R u114 (R u98 Z2570 98) 114),(R u114 (R u98 Z2570 98) 114)⟩,⟨Z3412,(R (R Z7804 u40 40) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z888,Z5509,Z888,Z888⟩,⟨(R u91 Z1586 91),(R Z6623 u40 40),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2834,Z7281,Z2834,Z2834⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4792 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1135,Z6030,Z1135,Z1135⟩,⟨(R u106 Z2150 106),Z6940,(R u106 Z2150 106),(R u106 Z2150 106)⟩,⟨(R u121 Z3137 121),(R Z7436 u40 40),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4918,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1318,Z6222,Z1318,Z1318⟩,⟨Z2407,Z7056,Z2407,Z2407⟩,⟨Z3280,Z7638,Z3280,Z3280⟩⟩,⟨⟨Z754,Z5290,Z754,Z754⟩,⟨Z1502,(R Z6461 u40 40),Z1502,Z1502⟩,⟨(R Z2644 u99 99),Z7173,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3475,Z7835,Z3475,Z3475⟩⟩,⟨⟨(R u27 Z945 27),Z5578,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,Z6670,Z1629,Z1629⟩,⟨Z2863,Z7302,Z2863,Z2863⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1025 68),Z5656,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1657,Z6704,Z1657,Z1657⟩,⟨Z2904,Z7347,Z2904,Z2904⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4823 u8 8) u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1182,(R Z6088 u52 52),Z1182,Z1182⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6979,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3192,Z7481,Z3192,Z3192⟩⟩,⟨⟨Z687,Z5089,Z687,Z687⟩,⟨(R u91 Z1383 91),Z6282,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2441 44),Z7084,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3308,(R Z7682 u52 52),Z3308,Z3308⟩⟩,⟨⟨(R Z799 u8 8),Z5430,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1528,(R Z6504 u40 40),Z1528,Z1528⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7209,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3570⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R Z4746 u8 8) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5748,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6898,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u121 Z2942 121),Z7387,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4857 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1219,Z6126,Z1219,Z1219⟩,⟨Z2325,Z7022,Z2325,Z2325⟩,⟨Z3240,(R Z7514 u40 40),Z3240,Z3240⟩⟩,⟨⟨Z709,Z5127,Z709,Z709⟩,⟨(R u27 Z1400 27),Z6328,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2481,(R Z7120 u40 40),Z2481,Z2481⟩,⟨Z3372,Z7722,Z3372,Z3372⟩⟩,⟨⟨(R Z828 u72 72),Z5485,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1552,(R Z6609 u40 40),Z1552,Z1552⟩,⟨Z2806,Z7245,Z2806,Z2806⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4768 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1122 85),Z5837,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2060 u72 72) u100 100) u102 102),Z6920,(R (R (R Z2060 u72 72) u100 100) u102 102),(R (R (R Z2060 u72 72) u100 100) u102 102)⟩,⟨(R Z3074 u52 52),(R Z7407 u52 52),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z622,(R (R Z4899 u8 8) u72 72),Z622,Z622⟩,⟨(R Z1252 u72 72),Z6170,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u106 Z2374 106),Z7038,(R u106 Z2374 106),(R u106 Z2374 106)⟩,⟨Z3267,Z7555,Z3267,Z3267⟩⟩,⟨⟨Z726,Z5191,Z726,Z726⟩,⟨(R u85 Z1475 85),Z6380,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u114 (R u98 Z2577 98) 114),Z7161,(R u114 (R u98 Z2577 98) 114),(R u114 (R u98 Z2577 98) 114)⟩,⟨Z3418,(R (R Z7808 u40 40) u52 52),Z3418,Z3418⟩⟩,⟨⟨(R Z905 u50 50),Z5519,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u91 Z1596 91),(R Z6627 u40 40),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2841,Z7285,Z2841,Z2841⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z4800 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1139,Z6042,Z1139,Z1139⟩,⟨Z2170,Z6944,Z2170,Z2170⟩,⟨(R u121 Z3144 121),Z7441,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z671,Z4983,Z671,Z671⟩,⟨Z1329,Z6228,Z1329,Z1329⟩,⟨Z2414,Z7063,Z2414,Z2414⟩,⟨Z3284,Z7642,Z3284,Z3284⟩⟩,⟨⟨Z759,Z5337,Z759,Z759⟩,⟨Z1506,Z6470,Z1506,Z1506⟩,⟨(R u114 Z2677 114),Z7182,(R u114 Z2677 114),(R u114 Z2677 114)⟩,⟨Z3491,(R Z7839 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u91 Z971 91),Z5591,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,Z6678,Z1640,Z1640⟩,⟨Z2888,Z7306,Z2888,Z2888⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1031 68),Z5691,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u35 Z1782 35),Z6710,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨Z2908,Z7351,Z2908,Z2908⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4830 u8 8) u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u85 Z1187 85),Z6094,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z2284 37),Z6986,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3200,(R Z7485 u52 52),Z3200,Z3200⟩⟩,⟨⟨Z691,Z5095,Z691,Z691⟩,⟨(R u91 Z1388 91),Z6288,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2448 44),(R Z7091 u52 52),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3312,Z7686,Z3312,Z3312⟩⟩,⟨⟨(R Z803 u8 8),Z5436,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1537,Z6516,Z1537,Z1537⟩,⟨Z2755,Z7227,Z2755,Z2755⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),(R (R Z4752 u8 8) u72 72),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5752,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6902,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2947 57),Z7391,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,(R (R Z4879 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1225 u8 8),Z6148,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2345,Z7026,Z2345,Z2345⟩,⟨Z3247,Z7519,Z3247,Z3247⟩⟩,⟨⟨Z713,Z5144,Z713,Z713⟩,⟨(R u91 Z1422 91),(R Z6336 u52 52),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2486 u108 108),Z7125,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3378,Z7726,Z3378,Z3378⟩⟩,⟨⟨(R Z852 u21 21),Z5493,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1560 27),(R (R Z6614 u40 40) u52 52),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2817,(R Z7267 u40 40),Z2817,Z2817⟩,Z3651⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4779 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1126 85),Z5850,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2086 u33 33) u42 42),Z6927,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨(R (R Z3101 u108 108) u122 122),Z7423,(R (R Z3101 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨Z643,(R (R Z4903 u8 8) u72 72),Z643,Z643⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6186,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2388,(R Z7045 u40 40),Z2388,Z2388⟩,⟨Z3271,Z7559,Z3271,Z3271⟩⟩,⟨⟨Z733,Z5215,Z733,Z733⟩,⟨(R u85 Z1482 85),(R Z6387 u52 52),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R u114 Z2589 114) u122 122),Z7165,(R (R u114 Z2589 114) u122 122),(R (R u114 Z2589 114) u122 122)⟩,⟨Z3445,(R (R Z7812 u40 40) u52 52),Z3445,Z3445⟩⟩,⟨⟨Z911,Z5537,Z911,Z911⟩,⟨Z1606,(R Z6658 u52 52),Z1606,Z1606⟩,⟨Z2853,Z7290,Z2853,Z2853⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z4806 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,Z6054,Z1148,Z1148⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6951 u40 40),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨Z3166,(R Z7463 u40 40),Z3166,Z3166⟩⟩,⟨⟨Z675,Z5033,Z675,Z675⟩,⟨Z1347,Z6238,Z1347,Z1347⟩,⟨Z2421,Z7067,Z2421,Z2421⟩,⟨Z3296,(R Z7664 u40 40),Z3296,Z3296⟩⟩,⟨⟨Z765,Z5350,Z765,Z765⟩,⟨Z1511,(R Z6478 u52 52),Z1511,Z1511⟩,⟨Z2691,Z7190,Z2691,Z2691⟩,⟨Z3510,(R Z7844 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u91 Z980 91),Z5605,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1645,Z6684,Z1645,Z1645⟩,⟨Z2892,(R Z7316 u52 52),Z2892,Z2892⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1000,Z5628,Z1000,Z1000⟩,⟨Z1650,(R Z6693 u52 52),Z1650,Z1650⟩,⟨Z2897,Z7337,Z2897,Z2897⟩⟩,⟨⟨Z480,(R (R Z4813 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1174 u21 21),(R Z6071 u40 40),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 Z2229 44),Z6957,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3175,Z7474,Z3175,Z3175⟩⟩,⟨⟨Z680,Z5060,Z680,Z680⟩,⟨(R Z1358 u122 122),(R Z6262 u40 40),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2432,Z7076,Z2432,Z2432⟩,⟨Z3301,Z7675,Z3301,Z3301⟩⟩,⟨⟨Z772,Z5371,Z772,Z772⟩,⟨Z1516,Z6486,Z1516,Z1516⟩,⟨(R u37 Z2708 37),(R Z7198 u52 52),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3546,(R Z7849 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4633,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1037,Z5734,Z1037,Z1037⟩,⟨(R u37 Z1885 37),Z6887,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2935 121),(R Z7374 u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4845 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1194,Z6106,Z1194,Z1194⟩,⟨(R u101 Z2310 101),Z6991,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3209 u122 122),(R Z7504 u40 40),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z702,Z5115,Z702,Z702⟩,⟨(R u91 Z1393 91),Z6306,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2465,(R Z7110 u40 40),Z2465,Z2465⟩,⟨Z3317,(R Z7709 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z816,Z5456,Z816,Z816⟩,⟨Z1544,Z6526,Z1544,Z1544⟩,⟨(R (R Z2779 u38 38) u50 50),Z7235,(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4757 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1109,Z5822,Z1109,Z1109⟩,⟨(R u101 Z1998 101),Z6911,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7396,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u68 Z596 68),(R (R Z4885 u8 8) u72 72),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1236,Z6157,Z1236,Z1236⟩,⟨(R (R Z2355 u38 38) u42 42),(R Z7031 u52 52),(R (R Z2355 u38 38) u42 42),(R (R Z2355 u38 38) u42 42)⟩,⟨Z3259,(R (R Z7542 u40 40) u52 52),Z3259,Z3259⟩⟩,⟨⟨Z718,Z5175,Z718,Z718⟩,⟨(R u91 Z1427 91),Z6344,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 (R u114 Z2523 114) 121),(R (R Z7148 u40 40) u52 52),(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,⟨Z3386,Z7731,Z3386,Z3386⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5506,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),(R Z6620 u40 40),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2830,Z7278,Z2830,Z2830⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4785 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),Z5871,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2106 121),Z6934,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3118 57),Z7431,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z656,Z4913,Z656,Z656⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6204 u40 40),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2403,Z7051,Z2403,Z2403⟩,⟨Z3277,Z7566,Z3277,Z3277⟩⟩,⟨⟨Z751,Z5287,Z751,Z751⟩,⟨Z1496,Z6398,Z1496,Z1496⟩,⟨Z2627,Z7170,Z2627,Z2627⟩,⟨Z3470,(R Z7817 u40 40),Z3470,Z3470⟩⟩,⟨⟨(R u114 Z924 114),Z5569,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1622,Z6666,Z1622,Z1622⟩,⟨Z2858,Z7296,Z2858,Z2858⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1018 68),Z5636,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1654,Z6701,Z1654,Z1654⟩,⟨Z2901,Z7341,Z2901,Z2901⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4819 u8 8) u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u85 Z1178 85),Z6082,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2233 44),Z6976,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3181,Z7478,Z3181,Z3181⟩⟩,⟨⟨Z684,Z5066,Z684,Z684⟩,⟨(R u91 Z1380 91),Z6272,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2436 44),Z7080,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3305,Z7679,Z3305,Z3305⟩⟩,⟨⟨Z776,Z5424,Z776,Z776⟩,⟨Z1524,(R Z6501 u40 40),Z1524,Z1524⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7203,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4740 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1073 85),Z5745,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1901 101),Z6895,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2939 121),(R Z7384 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4854 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,Z6114,Z1206,Z1206⟩,⟨(R u101 Z2317 101),(R Z7013 u40 40),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3233,Z7509,Z3233,Z3233⟩⟩,⟨⟨Z706,Z5123,Z706,Z706⟩,⟨(R u27 Z1397 27),(R Z6319 u40 40),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2475,Z7115,Z2475,Z2475⟩,⟨Z3327,(R Z7719 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R Z825 u72 72),Z5463,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1549,Z6532,Z1549,Z1549⟩,⟨Z2794,Z7242,Z2794,Z2794⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R Z4764 u8 8) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1113,Z5833,Z1113,Z1113⟩,⟨Z2045,Z6915,Z2045,Z2045⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7403 u40 40),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z4895 u8 8) u72 72),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1249,Z6162,Z1249,Z1249⟩,⟨(R u106 Z2367 106),Z7035,(R u106 Z2367 106),(R u106 Z2367 106)⟩,⟨Z3264,Z7552,Z3264,Z3264⟩⟩,⟨⟨Z722,Z5188,Z722,Z722⟩,⟨Z1446,Z6358,Z1446,Z1446⟩,⟨(R u114 Z2571 114),Z7158,(R u114 Z2571 114),(R u114 Z2571 114)⟩,⟨Z3413,(R Z7805 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z894,Z5510,Z894,Z894⟩,⟨(R u91 Z1590 91),(R Z6624 u40 40),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2836,Z7282,Z2836,Z2836⟩,Z3727⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R Z4795 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1136,Z6032,Z1136,Z1136⟩,⟨(R u106 (R u98 Z2152 98) 106),Z6941,(R u106 (R u98 Z2152 98) 106),(R u106 (R u98 Z2152 98) 106)⟩,⟨(R u121 Z3138 121),Z7438,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4953,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1321,Z6224,Z1321,Z1321⟩,⟨Z2409,Z7057,Z2409,Z2409⟩,⟨Z3281,(R Z7639 u52 52),Z3281,Z3281⟩⟩,⟨⟨Z755,Z5291,Z755,Z755⟩,⟨Z1503,(R Z6462 u40 40),Z1503,Z1503⟩,⟨(R Z2646 u99 99),Z7176,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3486,Z7836,Z3486,Z3486⟩⟩,⟨⟨(R u91 Z964 91),Z5579,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1631,Z6672,Z1631,Z1631⟩,⟨Z2868,(R Z7303 u52 52),Z2868,Z2868⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1027 68),Z5660,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1658,Z6706,Z1658,Z1658⟩,⟨Z2905,Z7348,Z2905,Z2905⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4825 u8 8) u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1183,Z6090,Z1183,Z1183⟩,⟨(R u44 (R Z2246 u42 42) 44),Z6980,(R u44 (R Z2246 u42 42) 44),(R u44 (R Z2246 u42 42) 44)⟩,⟨Z3194,Z7482,Z3194,Z3194⟩⟩,⟨⟨Z688,Z5090,Z688,Z688⟩,⟨(R u91 Z1384 91),Z6284,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2442 44),(R Z7087 u40 40),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3309,(R Z7683 u52 52),Z3309,Z3309⟩⟩,⟨⟨Z800,Z5431,Z800,Z800⟩,⟨Z1531,Z6510,Z1531,Z1531⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7211 u52 52),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3572⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),(R (R Z4747 u8 8) u72 72),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5749,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6899,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u121 Z2943 121),(R Z7388 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4858 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1222 u8 8),(R Z6138 u40 40),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2329,(R Z7023 u52 52),Z2329,Z2329⟩,⟨Z3241,Z7516,Z3241,Z3241⟩⟩,⟨⟨Z710,Z5140,Z710,Z710⟩,⟨(R u27 Z1402 27),Z6330,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2482 u108 108),Z7122,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3373,(R Z7723 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z829 u72 72),Z5486,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1554 27),(R Z6610 u40 40),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2808,Z7246,Z2808,Z2808⟩,Z3642⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R (R Z4773 u8 8) u72 72),(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u85 Z1123 85),Z5847,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z2061 u72 72) u102 102),Z6921,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z3096,Z7408,Z3096,Z3096⟩⟩,⟨⟨Z639,(R (R Z4900 u8 8) u72 72),Z639,Z639⟩,⟨(R Z1253 u72 72),Z6172,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2379 u102 102),Z7039,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3268,Z7556,Z3268,Z3268⟩⟩,⟨⟨Z728,Z5192,Z728,Z728⟩,⟨Z1476,Z6382,Z1476,Z1476⟩,⟨(R u114 (R u98 Z2579 98) 114),Z7162,(R u114 (R u98 Z2579 98) 114),(R u114 (R u98 Z2579 98) 114)⟩,⟨Z3420,(R Z7809 u40 40),Z3420,Z3420⟩⟩,⟨⟨(R Z906 u50 50),Z5521,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u91 Z1597 91),(R Z6628 u40 40),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2843,(R Z7287 u52 52),Z2843,Z2843⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z4801 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1140,Z6044,Z1140,Z1140⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6945,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z3150 121),Z7442,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z672,Z5011,Z672,Z672⟩,⟨Z1330,Z6230,Z1330,Z1330⟩,⟨Z2415,(R Z7064 u52 52),Z2415,Z2415⟩,⟨Z3288,(R Z7661 u40 40),Z3288,Z3288⟩⟩,⟨⟨Z760,Z5338,Z760,Z760⟩,⟨Z1507,Z6472,Z1507,Z1507⟩,⟨(R u114 Z2684 114),(R Z7184 u52 52),(R u114 Z2684 114),(R u114 Z2684 114)⟩,⟨Z3493,Z7840,Z3493,Z3493⟩⟩,⟨⟨(R u91 Z973 91),Z5596,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1641,Z6680,Z1641,Z1641⟩,⟨Z2889,Z7308,Z2889,Z2889⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u68 Z1032 68),Z5725,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6712,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2909,Z7352,Z2909,Z2909⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4834 u8 8) u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u85 Z1188 85),Z6096,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2285 37),Z6987,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3204,Z7486,Z3204,Z3204⟩⟩,⟨⟨Z698,Z5098,Z698,Z698⟩,⟨(R u91 Z1389 91),Z6294,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2451,Z7092,Z2451,Z2451⟩,⟨Z3313,Z7687,Z3313,Z3313⟩⟩,⟨⟨Z804,Z5440,Z804,Z804⟩,⟨Z1539,(R Z6518 u52 52),Z1539,Z1539⟩,⟨(R (R Z2774 u38 38) u50 50),(R Z7230 u40 40),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,Z3593⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4753 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,Z5818,Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z6903,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2950 57),(R Z7392 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4880 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1226 u8 8),Z6150,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2350 u38 38) u42 42),(R Z7027 u52 52),(R (R Z2350 u38 38) u42 42),(R (R Z2350 u38 38) u42 42)⟩,⟨Z3251,Z7520,Z3251,Z3251⟩⟩,⟨⟨Z714,Z5146,Z714,Z714⟩,⟨(R u91 Z1423 91),Z6338,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2487 u108 108),Z7126,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3380,(R Z7727 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z859 65),Z5499,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),(R (R Z6616 u40 40) u52 52),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2819,(R (R Z7268 u40 40) u52 52),Z2819,Z2819⟩,Z3661⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4780 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1127 85),Z5851,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 (R u106 Z2093 106) 121),(R Z6928 u52 52),(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,⟨(R (R Z3102 u108 108) u122 122),(R Z7426 u40 40),(R (R Z3102 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨Z644,Z4904,Z644,Z644⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6188,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2389,Z7047,Z2389,Z2389⟩,⟨Z3272,(R Z7561 u52 52),Z3272,Z3272⟩⟩,⟨⟨Z735,Z5221,Z735,Z735⟩,⟨Z1483,(R Z6388 u52 52),Z1483,Z1483⟩,⟨Z2594,Z7166,Z2594,Z2594⟩,⟨Z3446,(R (R Z7813 u40 40) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u114 Z913 114),Z5540,(R u114 Z913 114),(R u114 Z913 114)⟩,⟨Z1614,(R Z6660 u52 52),Z1614,Z1614⟩,⟨Z2854,Z7291,Z2854,Z2854⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z4809 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1154,Z6056,Z1154,Z1154⟩,⟨(R Z2219 u108 108),Z6953,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3168,(R (R Z7464 u40 40) u52 52),Z3168,Z3168⟩⟩,⟨⟨Z676,Z5035,Z676,Z676⟩,⟨Z1350,Z6246,Z1350,Z1350⟩,⟨Z2424,Z7068,Z2424,Z2424⟩,⟨Z3297,(R Z7665 u40 40),Z3297,Z3297⟩⟩,⟨⟨Z766,Z5352,Z766,Z766⟩,⟨Z1512,(R Z6480 u52 52),Z1512,Z1512⟩,⟨(R Z2698 u100 100),Z7191,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3512,(R Z7845 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u91 Z982 91),Z5606,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1646,Z6686,Z1646,Z1646⟩,⟨Z2893,Z7317,Z2893,Z2893⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1011 u52 52),Z5629,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1651,(R Z6694 u52 52),Z1651,Z1651⟩,⟨Z2898,Z7338,Z2898,Z2898⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4814 u8 8) u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u85 Z1175 85),(R Z6072 u40 40),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2230 44),Z6958,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3177,(R Z7475 u52 52),Z3177,Z3177⟩⟩,⟨⟨Z681,Z5061,Z681,Z681⟩,⟨(R u27 Z1377 27),(R Z6263 u40 40),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2433,Z7077,Z2433,Z2433⟩,⟨Z3302,Z7676,Z3302,Z3302⟩⟩,⟨⟨Z773,Z5372,Z773,Z773⟩,⟨Z1517,Z6488,Z1517,Z1517⟩,⟨(R u101 Z2729 101),Z7199,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3548,(R Z7850 u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4733 u8 8) u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u85 Z1069 85),Z5735,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6889,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2936 121),(R Z7375 u40 40),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4847 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1199,Z6108,Z1199,Z1199⟩,⟨(R u101 Z2311 101),(R Z7010 u40 40),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3210 u122 122),Z7506,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z703,Z5116,Z703,Z703⟩,⟨Z1394,Z6308,Z1394,Z1394⟩,⟨Z2469,Z7112,Z2469,Z2469⟩,⟨Z3319,(R Z7710 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z819,Z5460,Z819,Z819⟩,⟨Z1546,Z6529,Z1546,Z1546⟩,⟨(R u114 Z2780 114),Z7236,(R u114 Z2780 114),(R u114 Z2780 114)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4760 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1110,Z5828,Z1110,Z1110⟩,⟨(R u101 Z1999 101),Z6912,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7397,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4886 u8 8) u72 72),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1238,Z6158,Z1238,Z1238⟩,⟨(R u106 Z2356 106),(R Z7032 u52 52),(R u106 Z2356 106),(R u106 Z2356 106)⟩,⟨Z3260,(R Z7543 u40 40),Z3260,Z3260⟩⟩,⟨⟨Z719,Z5176,Z719,Z719⟩,⟨(R u91 Z1428 91),Z6346,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R Z7149 u40 40),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3388,Z7732,Z3388,Z3388⟩⟩,⟨⟨Z883,Z5507,Z883,Z883⟩,⟨(R u91 Z1584 91),(R Z6621 u40 40),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2831,(R Z7279 u52 52),Z2831,Z2831⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4788 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1132,Z5872,Z1132,Z1132⟩,⟨(R u121 Z2109 121),Z6935,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3132 121),Z7432,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z660,Z4914,Z660,Z660⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6210,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2404,Z7052,Z2404,Z2404⟩,⟨Z3278,(R Z7635 u40 40),Z3278,Z3278⟩⟩,⟨⟨Z752,Z5288,Z752,Z752⟩,⟨Z1500,Z6450,Z1500,Z1500⟩,⟨(R Z2641 u99 99),Z7171,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3471,(R Z7833 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R Z930 u66 66),Z5570,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1626,Z6667,Z1626,Z1626⟩,⟨Z2859,(R Z7299 u40 40),Z2859,Z2859⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3868,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u68 Z1021 68),Z5645,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1655,Z6702,Z1655,Z1655⟩,⟨Z2902,Z7342,Z2902,Z2902⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4821 u8 8) u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1180,Z6084,Z1180,Z1180⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6977,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z3186,(R Z7479 u52 52),Z3186,Z3186⟩⟩,⟨⟨Z685,Z5068,Z685,Z685⟩,⟨(R u91 Z1381 91),Z6274,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2438,Z7081,Z2438,Z2438⟩,⟨Z3306,Z7680,Z3306,Z3306⟩⟩,⟨⟨Z777,Z5428,Z777,Z777⟩,⟨Z1525,(R Z6502 u40 40),Z1525,Z1525⟩,⟨(R u101 Z2738 101),Z7204,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4743 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1077 85),Z5746,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6896,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨(R u121 Z2940 121),Z7385,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4855 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1208,Z6122,Z1208,Z1208⟩,⟨(R u101 Z2320 101),(R Z7014 u40 40),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3234,Z7510,Z3234,Z3234⟩⟩,⟨⟨Z707,Z5124,Z707,Z707⟩,⟨(R u27 Z1398 27),(R Z6320 u40 40),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2476,Z7116,Z2476,Z2476⟩,⟨Z3339,Z7720,Z3339,Z3339⟩⟩,⟨⟨Z826,Z5481,Z826,Z826⟩,⟨Z1550,(R Z6606 u40 40),Z1550,Z1550⟩,⟨(R u114 Z2797 114),Z7243,(R u114 Z2797 114),(R u114 Z2797 114)⟩,Z3615⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),(R (R Z4765 u8 8) u72 72),(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102)⟩,⟨Z1114,Z5834,Z1114,Z1114⟩,⟨(R (R Z2058 u100 100) u102 102),Z6917,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7405,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4896 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1250 u72 72),Z6164,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u106 Z2368 106),Z7036,(R u106 Z2368 106),(R u106 Z2368 106)⟩,⟨Z3265,(R Z7553 u52 52),Z3265,Z3265⟩⟩,⟨⟨Z723,Z5189,Z723,Z723⟩,⟨Z1447,(R Z6370 u40 40),Z1447,Z1447⟩,⟨(R u114 (R u98 Z2573 98) 114),(R Z7159 u52 52),(R u114 (R u98 Z2573 98) 114),(R u114 (R u98 Z2573 98) 114)⟩,⟨Z3415,(R Z7806 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z897,Z5513,Z897,Z897⟩,⟨(R u91 Z1591 91),(R Z6625 u40 40),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2839,(R Z7283 u52 52),Z2839,Z2839⟩,Z3742⟩⟩,⟨⟨⟨Z406,(R (R Z4797 u8 8) u72 72),Z406,Z406⟩,⟨Z1137,Z6038,Z1137,Z1137⟩,⟨(R u106 (R u98 Z2161 98) 106),(R Z6942 u52 52),(R u106 (R u98 Z2161 98) 106),(R u106 (R u98 Z2161 98) 106)⟩,⟨(R u121 Z3142 121),Z7439,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4958,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1324,Z6225,Z1324,Z1324⟩,⟨Z2411,(R Z7060 u40 40),Z2411,Z2411⟩,⟨Z3282,Z7640,Z3282,Z3282⟩⟩,⟨⟨Z757,Z5327,Z757,Z757⟩,⟨Z1504,(R Z6463 u40 40),Z1504,Z1504⟩,⟨(R u114 Z2674 114),Z7177,(R u114 Z2674 114),(R u114 Z2674 114)⟩,⟨Z3488,(R Z7837 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u91 Z967 91),Z5584,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,(R Z6674 u52 52),Z1634,Z1634⟩,⟨Z2874,Z7304,Z2874,Z2874⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3879,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1028,Z5661,Z1028,Z1028⟩,⟨(R u36 (R u35 Z1770 35) 36),Z6708,(R u36 (R u35 Z1770 35) 36),(R u36 (R u35 Z1770 35) 36)⟩,⟨Z2906,(R Z7349 u52 52),Z2906,Z2906⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4826 u8 8) u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1184,Z6092,Z1184,Z1184⟩,⟨Z2276,Z6981,Z2276,Z2276⟩,⟨Z3198,(R Z7483 u52 52),Z3198,Z3198⟩⟩,⟨⟨Z689,Z5091,Z689,Z689⟩,⟨(R u91 Z1385 91),Z6285,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2445,Z7089,Z2445,Z2445⟩,⟨Z3310,(R Z7684 u52 52),Z3310,Z3310⟩⟩,⟨⟨(R Z801 u8 8),Z5432,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1534,Z6512,Z1534,Z1534⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7212,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3575⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),(R (R Z4748 u8 8) u72 72),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5750,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6900,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2944 121),Z7389,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4876 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1223,(R Z6140 u40 40),Z1223,Z1223⟩,⟨Z2332,Z7024,Z2332,Z2332⟩,⟨Z3245,Z7517,Z3245,Z3245⟩⟩,⟨⟨Z711,Z5141,Z711,Z711⟩,⟨(R u27 Z1403 27),Z6332,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2483 u108 108),Z7123,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3375,Z7724,Z3375,Z3375⟩⟩,⟨⟨Z830,Z5487,Z830,Z830⟩,⟨(R u27 Z1558 27),(R Z6611 u40 40),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2811,Z7247,Z2811,Z2811⟩,Z3644⟩⟩,⟨⟨⟨Z300,(R (R Z4776 u8 8) u72 72),Z300,Z300⟩,⟨(R u85 Z1124 85),Z5848,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),(R Z6924 u40 40),(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨(R (R Z3099 u108 108) u122 122),Z7409,(R (R Z3099 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨Z640,(R (R Z4901 u8 8) u72 72),Z640,Z640⟩,⟨Z1254,Z6174,Z1254,Z1254⟩,⟨Z2382,Z7041,Z2382,Z2382⟩,⟨Z3269,(R Z7557 u52 52),Z3269,Z3269⟩⟩,⟨⟨Z729,Z5208,Z729,Z729⟩,⟨Z1477,(R Z6385 u52 52),Z1477,Z1477⟩,⟨(R u114 (R u98 Z2583 98) 114),(R Z7163 u52 52),(R u114 (R u98 Z2583 98) 114),(R u114 (R u98 Z2583 98) 114)⟩,⟨Z3441,(R Z7810 u40 40),Z3441,Z3441⟩⟩,⟨⟨(R Z908 u50 50),Z5529,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u91 Z1598 91),Z6654,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2850,(R Z7288 u52 52),Z2850,Z2850⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4802 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1141,Z6046,Z1141,Z1141⟩,⟨(R u44 (R u35 Z2179 35) 44),Z6947,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨Z3155,Z7443,Z3155,Z3155⟩⟩,⟨⟨Z673,Z5029,Z673,Z673⟩,⟨Z1344,Z6234,Z1344,Z1344⟩,⟨Z2416,Z7065,Z2416,Z2416⟩,⟨Z3291,(R Z7662 u40 40),Z3291,Z3291⟩⟩,⟨⟨Z761,Z5340,Z761,Z761⟩,⟨Z1508,Z6474,Z1508,Z1508⟩,⟨(R u114 Z2686 114),Z7185,(R u114 Z2686 114),(R u114 Z2686 114)⟩,⟨Z3495,Z7842,Z3495,Z3495⟩⟩,⟨⟨(R u91 Z977 91),Z5600,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1642,Z6681,Z1642,Z1642⟩,⟨Z2890,(R Z7312 u40 40),Z2890,Z2890⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1033,Z5729,Z1033,Z1033⟩,⟨(R u37 Z1879 37),Z6884,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2910,(R Z7371 u40 40),Z2910,Z2910⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4836 u8 8) u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u85 Z1189 85),Z6098,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2291 37),(R Z6988 u52 52),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3205 u122 122),Z7487,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z699,Z5099,Z699,Z699⟩,⟨(R u91 Z1390 91),Z6296,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2454 44),Z7093,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3314,(R Z7706 u40 40),Z3314,Z3314⟩⟩,⟨⟨Z809,Z5441,Z809,Z809⟩,⟨Z1540,Z6522,Z1540,Z1540⟩,⟨(R (R Z2776 u38 38) u50 50),Z7232,(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4754 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1106,Z5819,Z1106,Z1106⟩,⟨(R u101 Z1986 101),Z6905,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2953 57),(R Z7393 u52 52),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4881 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1227 u8 8),Z6152,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2351 u38 38) u42 42),Z7028,(R (R Z2351 u38 38) u42 42),(R (R Z2351 u38 38) u42 42)⟩,⟨Z3252,Z7521,Z3252,Z3252⟩⟩,⟨⟨Z715,Z5165,Z715,Z715⟩,⟨(R u91 Z1424 91),Z6340,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2503 57),Z7127,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3382,(R Z7728 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5503,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1566 27),(R Z6617 u40 40),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2821,(R Z7269 u40 40),Z2821,Z2821⟩,Z3663⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z4781 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1128 85),Z5852,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 (R u106 Z2096 106) 121),Z6929,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,⟨(R Z3103 u108 108),Z7428,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z647,Z4906,Z647,Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6190,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2392,Z7048,Z2392,Z2392⟩,⟨Z3273,(R Z7562 u52 52),Z3273,Z3273⟩⟩,⟨⟨Z738,Z5239,Z738,Z738⟩,⟨(R u85 Z1487 85),Z6390,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u35 Z2606 35),(R Z7167 u52 52),(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3447,(R (R Z7814 u40 40) u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u114 Z918 114),Z5559,(R u114 Z918 114),(R u114 Z918 114)⟩,⟨Z1618,Z6662,Z1618,Z1618⟩,⟨Z2855,Z7292,Z2855,Z2855⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z4810 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1156,Z6058,Z1156,Z1156⟩,⟨(R (R Z2220 u99 99) u108 108),Z6954,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3172,(R Z7465 u40 40),Z3172,Z3172⟩⟩,⟨⟨Z677,Z5039,Z677,Z677⟩,⟨(R Z1355 u122 122),Z6248,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2429,Z7070,Z2429,Z2429⟩,⟨Z3298,(R Z7666 u40 40),Z3298,Z3298⟩⟩,⟨⟨Z768,Z5361,Z768,Z768⟩,⟨Z1513,Z6482,Z1513,Z1513⟩,⟨Z2700,(R Z7194 u40 40),Z2700,Z2700⟩,⟨Z3515,Z7846,Z3515,Z3515⟩⟩,⟨⟨Z985,Z5607,Z985,Z985⟩,⟨Z1647,Z6688,Z1647,Z1647⟩,⟨Z2894,Z7318,Z2894,Z2894⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z5630,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1652,(R Z6696 u52 52),Z1652,Z1652⟩,⟨Z2899,(R Z7339 u52 52),Z2899,Z2899⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4815 u8 8) u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u85 Z1176 85),Z6078,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6971,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z3178,Z7476,Z3178,Z3178⟩⟩,⟨⟨Z682,Z5062,Z682,Z682⟩,⟨(R u91 Z1378 91),(R Z6264 u40 40),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2434,(R Z7078 u52 52),Z2434,Z2434⟩,⟨Z3303,Z7677,Z3303,Z3303⟩⟩,⟨⟨Z774,Z5390,Z774,Z774⟩,⟨Z1518,Z6490,Z1518,Z1518⟩,⟨(R u101 Z2732 101),Z7200,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3550,Z7852,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4734 u8 8) u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u85 Z1070 85),Z5736,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1895 101),Z6890,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2937 121),(R Z7376 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4851 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z6110,Z1201,Z1201⟩,⟨(R u101 Z2313 101),(R Z7011 u40 40),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3211,Z7507,Z3211,Z3211⟩⟩,⟨⟨Z704,Z5119,Z704,Z704⟩,⟨(R u27 Z1395 27),(R Z6317 u40 40),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2470,Z7113,Z2470,Z2470⟩,⟨Z3321,(R Z7711 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z822,Z5461,Z822,Z822⟩,⟨Z1547,Z6530,Z1547,Z1547⟩,⟨(R u114 Z2790 114),Z7237,(R u114 Z2790 114),(R u114 Z2790 114)⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4761 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,Z5829,Z1111,Z1111⟩,⟨(R u101 Z2000 101),(R Z6913 u52 52),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7399,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z603,(R (R Z4887 u8 8) u72 72),Z603,Z603⟩,⟨Z1240,Z6159,Z1240,Z1240⟩,⟨(R u106 Z2361 106),(R Z7033 u52 52),(R u106 Z2361 106),(R u106 Z2361 106)⟩,⟨Z3262,(R Z7544 u40 40),Z3262,Z3262⟩⟩,⟨⟨Z720,Z5177,Z720,Z720⟩,⟨(R u91 Z1429 91),Z6354,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u114 Z2568 114),(R Z7150 u40 40),(R u114 Z2568 114),(R u114 Z2568 114)⟩,⟨Z3390,(R Z7803 u40 40),Z3390,Z3390⟩⟩,⟨⟨Z885,Z5508,Z885,Z885⟩,⟨(R u91 Z1585 91),(R Z6622 u40 40),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2833,Z7280,Z2833,Z2833⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4791 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1133,Z5946,Z1133,Z1133⟩,⟨(R u106 (R u98 Z2148 98) 106),(R Z6938 u40 40),(R u106 (R u98 Z2148 98) 106),(R u106 (R u98 Z2148 98) 106)⟩,⟨(R u121 Z3136 121),Z7433,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4917,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,(R Z6218 u52 52),Z1307,Z1307⟩,⟨Z2406,Z7053,Z2406,Z2406⟩,⟨Z3279,Z7637,Z3279,Z3279⟩⟩,⟨⟨Z753,Z5289,Z753,Z753⟩,⟨Z1501,Z6452,Z1501,Z1501⟩,⟨Z2642,Z7172,Z2642,Z2642⟩,⟨Z3472,Z7834,Z3472,Z3472⟩⟩,⟨⟨(R u27 Z941 27),Z5571,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,Z6668,Z1628,Z1628⟩,⟨Z2861,Z7301,Z2861,Z2861⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z5650,Z1022,Z1022⟩,⟨Z1656,Z6703,Z1656,Z1656⟩,⟨Z2903,(R Z7345 u40 40),Z2903,Z2903⟩⟩,⟨⟨Z488,(R (R Z4822 u8 8) u72 72),Z488,Z488⟩,⟨Z1181,(R Z6086 u52 52),Z1181,Z1181⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6978 u52 52),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z3187,Z7480,Z3187,Z3187⟩⟩,⟨⟨Z686,Z5071,Z686,Z686⟩,⟨(R u91 Z1382 91),(R Z6278 u52 52),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2439,Z7083,Z2439,Z2439⟩,⟨Z3307,Z7681,Z3307,Z3307⟩⟩,⟨⟨(R Z798 u8 8),Z5429,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1526,(R Z6503 u40 40),Z1526,Z1526⟩,⟨(R u101 Z2740 101),(R Z7207 u40 40),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R Z4744 u8 8) u72 72),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u85 Z1079 85),Z5747,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1958,(R Z6897 u52 52),Z1958,Z1958⟩,⟨(R u121 Z2941 121),Z7386,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4856 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1210,Z6124,Z1210,Z1210⟩,⟨(R u101 Z2322 101),(R Z7015 u40 40),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3239,Z7511,Z3239,Z3239⟩⟩,⟨⟨Z708,Z5125,Z708,Z708⟩,⟨(R u27 Z1399 27),Z6326,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2477,Z7117,Z2477,Z2477⟩,⟨Z3341,Z7721,Z3341,Z3341⟩⟩,⟨⟨(R Z827 u72 72),Z5484,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1551,(R Z6608 u40 40),Z1551,Z1551⟩,⟨(R Z2803 u102 102),(R Z7244 u52 52),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R (R Z4766 u8 8) u72 72),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102)⟩,⟨Z1115,Z5836,Z1115,Z1115⟩,⟨(R (R (R Z2059 u72 72) u100 100) u102 102),Z6918,(R (R (R Z2059 u72 72) u100 100) u102 102),(R (R (R Z2059 u72 72) u100 100) u102 102)⟩,⟨Z3052,Z7406,Z3052,Z3052⟩⟩,⟨⟨Z618,(R (R Z4898 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1251 u72 72),Z6166,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2371,Z7037,Z2371,Z2371⟩,⟨Z3266,Z7554,Z3266,Z3266⟩⟩,⟨⟨Z724,Z5190,Z724,Z724⟩,⟨(R Z1469 u21 21),(R Z6372 u40 40),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u114 Z2574 114),Z7160,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3417,(R Z7807 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z904,Z5518,Z904,Z904⟩,⟨(R u91 Z1592 91),(R Z6626 u40 40),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2840,Z7284,Z2840,Z2840⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z4799 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1138,Z6040,Z1138,Z1138⟩,⟨(R (R (R u106 Z2166 106) u108 108) u122 122),Z6943,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,⟨(R u121 Z3143 121),(R Z7440 u52 52),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4962,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1327,Z6226,Z1327,Z1327⟩,⟨Z2412,Z7062,Z2412,Z2412⟩,⟨Z3283,Z7641,Z3283,Z3283⟩⟩,⟨⟨Z758,Z5329,Z758,Z758⟩,⟨Z1505,(R Z6464 u40 40),Z1505,Z1505⟩,⟨(R u114 Z2675 114),(R Z7180 u40 40),(R u114 Z2675 114),(R u114 Z2675 114)⟩,⟨Z3489,(R Z7838 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z970 91),Z5587,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1635,(R Z6676 u52 52),Z1635,Z1635⟩,⟨Z2887,Z7305,Z2887,Z2887⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u68 Z1029 68),Z5662,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u36 (R u35 Z1773 35) 36),Z6709,(R u36 (R u35 Z1773 35) 36),(R u36 (R u35 Z1773 35) 36)⟩,⟨Z2907,Z7350,Z2907,Z2907⟩⟩,⟨⟨Z497,(R (R Z4827 u8 8) u72 72),Z497,Z497⟩,⟨(R u85 Z1186 85),Z6093,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2278 37),(R Z6984 u40 40),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3199,(R Z7484 u52 52),Z3199,Z3199⟩⟩,⟨⟨Z690,Z5094,Z690,Z690⟩,⟨(R u91 Z1387 91),Z6286,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2447 44),Z7090,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3311,Z7685,Z3311,Z3311⟩⟩,⟨⟨(R Z802 u8 8),Z5435,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1535,Z6514,Z1535,Z1535⟩,⟨Z2753,Z7213,Z2753,Z2753⟩,Z3579⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R Z4751 u8 8) u72 72),(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5751,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z6901,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7390,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z560,(R (R Z4878 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1224 u8 8),Z6146,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2339,Z7025,Z2339,Z2339⟩,⟨Z3246,(R Z7518 u52 52),Z3246,Z3246⟩⟩,⟨⟨Z712,Z5143,Z712,Z712⟩,⟨(R u91 Z1421 91),(R Z6334 u52 52),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2484 u108 108),(R Z7124 u52 52),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3376,Z7725,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z833 1),Z5490,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1559 27),(R Z6612 u40 40),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2813,(R Z7266 u40 40),Z2813,Z2813⟩,Z3645⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4777 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1125 85),Z5849,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2064,Z6926,Z2064,Z2064⟩,⟨(R Z3100 u122 122),Z7410,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z642,(R (R Z4902 u8 8) u72 72),Z642,Z642⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6178,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2383,Z7042,Z2383,Z2383⟩,⟨Z3270,Z7558,Z3270,Z3270⟩⟩,⟨⟨Z732,Z5214,Z732,Z732⟩,⟨(R u85 Z1481 85),(R Z6386 u52 52),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u114 (R u98 Z2586 98) 114),Z7164,(R u114 (R u98 Z2586 98) 114),(R u114 (R u98 Z2586 98) 114)⟩,⟨Z3443,(R Z7811 u40 40),Z3443,Z3443⟩⟩,⟨⟨(R Z909 u50 50),Z5530,(R Z909 u50 50),(R Z909 u50 50)⟩,⟨Z1603,Z6656,Z1603,Z1603⟩,⟨Z2851,(R Z7289 u52 52),Z2851,Z2851⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z4805 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1147,Z6048,Z1147,Z1147⟩,⟨(R u35 Z2181 35),Z6948,(R u35 Z2181 35),(R u35 Z2181 35)⟩,⟨Z3158,(R Z7462 u40 40),Z3158,Z3158⟩⟩,⟨⟨Z674,Z5032,Z674,Z674⟩,⟨Z1345,Z6236,Z1345,Z1345⟩,⟨Z2418,Z7066,Z2418,Z2418⟩,⟨Z3294,(R (R Z7663 u40 40) u52 52),Z3294,Z3294⟩⟩,⟨⟨Z764,Z5341,Z764,Z764⟩,⟨Z1509,Z6476,Z1509,Z1509⟩,⟨(R u114 Z2688 114),Z7186,(R u114 Z2688 114),(R u114 Z2688 114)⟩,⟨Z3508,(R Z7843 u52 52),Z3508,Z3508⟩⟩,⟨⟨(R u91 Z979 91),Z5601,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1644,Z6682,Z1644,Z1644⟩,⟨Z2891,Z7314,Z2891,Z2891⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u68 Z1034 68),Z5730,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1880 37),Z6885,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2911,(R Z7372 u40 40),Z2911,Z2911⟩⟩,⟨⟨(R Z506 u66 66),(R (R Z4838 u8 8) u72 72),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u85 Z1190 85),Z6100,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2304 101),Z6989,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3206 u122 122),Z7488,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z700,Z5100,Z700,Z700⟩,⟨(R u91 Z1391 91),Z6302,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2463,Z7094,Z2463,Z2463⟩,⟨Z3315,(R Z7707 u40 40),Z3315,Z3315⟩⟩,⟨⟨Z810,Z5443,Z810,Z810⟩,⟨Z1541,Z6524,Z1541,Z1541⟩,⟨(R Z2777 u38 38),Z7233,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3598⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4755 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1107,Z5820,Z1107,Z1107⟩,⟨(R u101 Z1987 101),Z6906,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7394 u52 52),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z592,(R (R Z4882 u8 8) u72 72),Z592,Z592⟩,⟨Z1232,(R Z6154 u52 52),Z1232,Z1232⟩,⟨(R Z2353 u38 38),Z7029,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3257,(R Z7540 u40 40),Z3257,Z3257⟩⟩,⟨⟨Z716,Z5168,Z716,Z716⟩,⟨(R u91 Z1425 91),Z6341,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 (R u114 Z2516 114) 121),(R Z7146 u40 40),(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,⟨Z3384,(R Z7729 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5504,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1571 27),(R Z6618 u40 40),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,(R Z7270 u40 40),Z2824,Z2824⟩,Z3666⟩⟩,⟨⟨⟨Z326,(R (R Z4782 u8 8) u72 72),Z326,Z326⟩,⟨(R u85 Z1129 85),Z5869,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 (R u106 Z2100 106) 121),Z6930,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩,⟨(R u57 Z3106 57),Z7429,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z650,Z4908,Z650,Z650⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6192,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2398,(R Z7049 u52 52),Z2398,Z2398⟩,⟨Z3274,(R Z7563 u52 52),Z3274,Z3274⟩⟩,⟨⟨Z739,Z5260,Z739,Z739⟩,⟨(R u85 Z1488 85),Z6392,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u35 Z2613 35),(R Z7168 u52 52),(R u35 Z2613 35),(R u35 Z2613 35)⟩,⟨Z3449,(R Z7815 u40 40),Z3449,Z3449⟩⟩,⟨⟨Z920,Z5562,Z920,Z920⟩,⟨Z1620,Z6664,Z1620,Z1620⟩,⟨Z2856,Z7293,Z2856,Z2856⟩,Z3755⟩⟩,⟨⟨⟨Z455,(R (R Z4811 u8 8) u72 72),Z455,Z455⟩,⟨Z1158,Z6060,Z1158,Z1158⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6955 u52 52),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨Z3173,(R Z7466 u40 40),Z3173,Z3173⟩⟩,⟨⟨Z678,Z5051,Z678,Z678⟩,⟨(R Z1356 u122 122),Z6250,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2430,Z7071,Z2430,Z2430⟩,⟨Z3299,Z7673,Z3299,Z3299⟩⟩,⟨⟨Z770,Z5365,Z770,Z770⟩,⟨Z1514,Z6484,Z1514,Z1514⟩,⟨(R u37 Z2703 37),Z7196,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3539,Z7847,Z3539,Z3539⟩⟩,⟨⟨Z989,Z5625,Z989,Z989⟩,⟨Z1648,(R Z6690 u52 52),Z1648,Z1648⟩,⟨Z2895,Z7332,Z2895,Z2895⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42047 ok42047)
