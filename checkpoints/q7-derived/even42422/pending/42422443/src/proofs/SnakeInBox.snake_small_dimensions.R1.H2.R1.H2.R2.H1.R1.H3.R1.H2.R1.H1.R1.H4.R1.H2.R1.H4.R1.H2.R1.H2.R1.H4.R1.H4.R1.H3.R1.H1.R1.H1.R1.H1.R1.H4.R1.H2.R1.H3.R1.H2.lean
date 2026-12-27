import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s27020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 16040583343) (lf 1135032460892930148) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 103358656905228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 1062971565098647632) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812111379) (lf 1008913529518686238) (lf 1812111379) (lf 1812111379)) (node (lf 3825541145) (lf 1035953266137808996) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 693635711039127572) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180253)) (node (node (lf 103364630364308) (lf 1008908580441292858) (lf 103364630364308) (lf 103364630364308)) (node (lf 9298010295745849426076) (lf 12013142048) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008067021611234) (lf 999902477677985824) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358772929)) (node (node (lf 3154452519) (lf 954848893110747160) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 1044943972181000243) (lf 876635) (lf 876635)) (node (lf 62129722662957) (lf 129749620490282) (lf 62129722662957) (lf 62129722662957)) (lf 3359035))) (node (node (node (lf 1138823) (lf 963877532842246168) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 9372080983420424912926) (lf 417827) (lf 417827)) (node (lf 8120868889) (lf 129749620490252) (lf 8120868889) (lf 8120868889)) (lf 9298276040562678857908)) (node (node (lf 99516071190675) (lf 1026913083346157608) (lf 99516071190675) (lf 99516071190675)) (node (lf 105016045559963) (lf 12013043724) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371950412022486253726) (lf 1071938082557165588) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513899808129212)) (node (node (lf 104464276209814) (lf 1135014321366990912) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819325087) (lf 12013043754) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 999920069864292384) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178765)) (node (node (lf 1333122667058085924) (lf 9150593950447406153752) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8634058124478226382986) (lf 1044956071842349148) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826572574827) (lf 891816085681651772) (lf 69826572574827) (lf 69826572574827)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 102265051504698) (lf 4630683653) (lf 4630683653)) (node (lf 134702859460773) (lf 8412724198492798189612) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 84667764260878) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284664)) (node (node (lf 10671562903) (lf 1035935128222482476) (lf 10671562903) (lf 10671562903)) (node (lf 35738221977645) (lf 12012830734) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 8707601877799440515098) (lf 53332555735073) (lf 53332555735073)) (lf 140203773386943)) (node (node (lf 2886000675) (lf 1117010368419266646) (lf 2886000675) (lf 2886000675)) (node (lf 17248559293) (lf 891816085010481203) (lf 17248559293) (lf 17248559293)) (node (lf 62129454227497) (lf 1044925280483311652) (lf 62129454227497) (lf 62129454227497)) (lf 3162395)) (node (node (lf 1908905) (lf 837764099160358956) (lf 1908905) (lf 1908905)) (node (lf 16040845519) (lf 738675003700232204) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712428351662) (lf 127550328799300) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3293533))) (node (node (node (lf 92369178378372) (lf 136352529350776) (lf 92369178378372) (lf 92369178378372)) (node (lf 1466535) (lf 1135012667536048192) (lf 1466535) (lf 1466535)) (node (lf 1567320846489067604) (lf 5369266190) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 9372081034554964132026)) (node (node (lf 1269787) (lf 1144021519413788718) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 81369229582356) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772442787) (lf 1071941381092147226) (lf 15772442787) (lf 15772442787)) (lf 70927023611969)) (node (node (lf 99517145063587) (lf 1117018061242564708) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035941177349128326) (lf 122057803939908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080077480) (lf 103359462211626) (lf 136355080077480) (lf 136355080077480)) (lf 3522857)) (node (node (lf 59926403964941) (lf 1026922980091658298) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206549) (lf 846766893925957644) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023669) (lf 1153051255569743940) (lf 2023669) (lf 2023669)) (lf 3441009)))) (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 1433773) (lf 1135043456009207928) (lf 1433773) (lf 1433773)) (node (lf 5839167513) (lf 108856349327372) (lf 5839167513) (lf 5839167513)) (node (lf 7852564533) (lf 1071984262045827152) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 1116999920575774750) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 1135043453861691504) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 738671708118220820) (lf 123710025195735) (lf 123710025195735)) (lf 141304224719069)) (node (node (lf 1302559) (lf 107214866874426) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 98417296883748) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611172) (lf 5369266208) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141303956119745)) (node (node (lf 11342766215) (lf 6862963498122637312024) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 135804584968272) (lf 1794253) (lf 1794253)) (node (lf 13429788193594314407980) (lf 1062977062656868394) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375425))) (node (node (node (lf 1204363) (lf 107212585173016) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1026913081534218280) (lf 1466531) (lf 1466531)) (node (lf 991257) (lf 1062970465587003404) (lf 991257) (lf 991257)) (lf 2040055)) (node (node (lf 117108525703317) (lf 1116999921246863400) (lf 117108525703317) (lf 117108525703317)) (node (lf 855787295844221082) (lf 12013142028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329693) (lf 1044916484390387732) (lf 70925010329693) (lf 70925010329693)) (lf 70927023726687)) (node (node (lf 122058542669974) (lf 1026937272601968724) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325151) (lf 12013142058) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 891802890870800420) (lf 62129454243941) (lf 62129454243941)) (lf 3293453)) (node (node (lf 11342766245) (lf 963857192145567774) (lf 11342766245) (lf 11342766245)) (node (lf 5436465223) (lf 1062971569863491678) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 1062952873400860732) (lf 69826572574799) (lf 69826572574799)) (lf 3293515))) (node (node (node (lf 11074183301) (lf 116558702665812) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 9371954890327439704108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 90162772344846) (lf 14967070931) (lf 14967070931)) (lf 8523849851)) (node (node (lf 14429642899) (lf 1144021519279570988) (lf 14429642899) (lf 14429642899)) (node (lf 11658630518499585720364) (lf 16576446478) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8657838113) (lf 846761396904886298) (lf 8657838113) (lf 8657838113)) (lf 9445881518900173848766)) (node (node (lf 15235080355) (lf 1026943873429831776) (lf 15235080355) (lf 15235080355)) (node (lf 565315) (lf 990895278289027123) (lf 565315) (lf 565315)) (node (lf 8121098345) (lf 891802891542118436) (lf 8121098345) (lf 8121098345)) (lf 3293467)) (node (node (lf 58827831877675) (lf 1008900885000749100) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 1071941381091704844) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913489) (lf 999920069864292420) (lf 62129856913489) (lf 62129856913489)) (lf 3318163))) (node (node (node (lf 352267) (lf 878294296917508126) (lf 352267) (lf 352267)) (node (lf 2023615) (lf 9372081002112122585152) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 129749620391950) (lf 139103053717661) (lf 139103053717661)) (lf 70926889361469)) (node (node (lf 10404369013426299748362) (lf 963877534721294388) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139101174472885) (lf 98416625795098) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430971973) (lf 90164517175328) (lf 59930430971973) (lf 59930430971973)) (lf 70926889525345)) (node (node (lf 125905692598437) (lf 1144039659006836836) (lf 125905692598437) (lf 125905692598437)) (node (lf 581701) (lf 129754385449028) (lf 581701) (lf 581701)) (node (lf 8255299691) (lf 5369266218) (lf 8255299691) (lf 8255299691)) (lf 3260715)) (node (node (lf 12684992677) (lf 1135012669683630144) (lf 12684992677) (lf 12684992677)) (node (lf 134154714497172) (lf 990882084149297164) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007219) (lf 1044943972181082182) (lf 2007219) (lf 2007219)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 12953428137) (lf 774706004842872862) (lf 12953428137) (lf 12953428137)) (node (lf 991319) (lf 127550328700940) (lf 991319) (lf 991319)) (node (lf 16712114389) (lf 1153052355081388112) (lf 16712114389) (lf 16712114389))) (node (node (lf 46732801155093) (lf 878296496611885096) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 135800692301860) (lf 16711622825) (lf 16711622825)) (node (lf 123710025097375) (lf 846758099175309332) (lf 123710025097375) (lf 123710025097375)) (lf 141304224522429)) (node (node (lf 52229017165851) (lf 954870336271843392) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 891802890870874148) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 129749620391968) (lf 128108608643271) (lf 128108608643271)) (lf 1157564758855778496)) (node (node (lf 11745419399) (lf 7084360455804573614104) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 135805256138832) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 891816085010546748) (lf 139104127590573) (lf 139104127590573)) (lf 3522881))) (node (node (node (lf 1597587) (lf 107212988186654) (lf 1597587) (lf 1597587)) (node (lf 33538661720085) (lf 1116985074618597416) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869907) (lf 1071978764487606284) (lf 6241869907) (lf 6241869907)) (lf 2039929)) (node (node (lf 6641530511650192507012) (lf 878300894926897196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004372998078618) (lf 122057803939852) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338081) (lf 8781650059574266019860) (lf 6510338081) (lf 6510338081)) (lf 141304358985967)) (node (node (lf 53330676293657) (lf 1117009268907638868) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222010401) (lf 120958292295722) (lf 35738222010401) (lf 35738222010401)) (node (lf 66528037642343) (lf 846766894463025188) (lf 66528037642343) (lf 66528037642343)) (lf 3260687)) (node (node (lf 12416524453) (lf 837761900137103400) (lf 12416524453) (lf 12416524453)) (node (lf 6375989319) (lf 5368823820) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 990900775847247940) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3244369))) (node (node (node (lf 1237127) (lf 123155772080195) (lf 1237127) (lf 1237127)) (node (lf 466983) (lf 7896071256936496496698) (lf 466983) (lf 466983)) (node (lf 16846119067) (lf 4563746830) (lf 16846119067) (lf 16846119067)) (lf 17114833147)) (node (node (lf 1253401) (lf 954870335063883822) (lf 1253401) (lf 1253401)) (node (lf 11658900736126696718380) (lf 12013142030) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 140752589668572) (lf 999883785980379162) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841393)) (node (node (lf 55528357437477) (lf 123158389456992) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 108863664209988) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 1044925280483409956) (lf 136904835916005) (lf 136904835916005)) (lf 3277089)) (node (node (lf 90068884532266470469812234) (lf 1008901984512376878) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 4563664908) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 1153042459476590660) (lf 70926084186193) (lf 70926084186193)) (lf 3178861))) (node (node (node (lf 147337511018506) (lf 878297595452440606) (lf 147337511018506) (lf 147337511018506)) (node (lf 1515577) (lf 9150593984532266614870) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 120952453726222) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 114852675792889672658419804)) (node (node (lf 8043492070650799079562) (lf 1035935128759353396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103915996946589) (lf 84667764465690) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328208785445) (lf 103358119886880) (lf 64328208785445) (lf 64328208785445)) (lf 70926621089857)) (node (node (lf 125906229436549) (lf 1135033563021803622) (lf 125906229436549) (lf 125906229436549)) (node (lf 663621) (lf 135805658841156) (lf 663621) (lf 663621)) (node (lf 16040960235) (lf 129749620391978) (lf 16040960235) (lf 16040960235)) (lf 3375413)) (node (node (lf 129754989961380) (lf 1144031963566293078) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376054855) (lf 1153011673150554124) (lf 6376054855) (lf 6376054855)) (node (lf 2056419) (lf 8781650087062056714310) (lf 2056419) (lf 2056419)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 85772108652568) (lf 1138821) (lf 1138821)) (node (lf 105564794618024) (lf 864777997390446622) (lf 105564794618024) (lf 105564794618024)) (node (lf 8120967253) (lf 108857020432396) (lf 8120967253) (lf 8120967253)) (node (lf 16980549813) (lf 9445804952201567518828) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840614172431630340) (lf 878307491728326696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 98417296834572) (lf 33539064422427) (lf 33539064422427)) (node (lf 8265145767599913156766) (lf 990873288056537108) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104127525053)) (node (node (lf 52229017165839) (lf 1026927930309902400) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575599) (lf 135800692539428) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 122052099571744) (lf 131407143526599) (lf 131407143526599)) (lf 3293443)) (node (node (lf 1384489) (lf 8265096191712208519192) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 130853897093200) (lf 1925315) (lf 1925315)) (node (lf 1135037413930401964) (lf 1044938474622844988) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 107213927710764) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447589) (lf 8265006130714777223212) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255168603) (lf 1153051255569743884) (lf 8255168603) (lf 8255168603)) (lf 141303956283577)) (node (node (lf 5838675991) (lf 954870334929666092) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 140749501890572) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 1044919782924877850) (lf 6510321745) (lf 6510321745)) (lf 141304358887615)) (node (node (lf 10625756967207516225560) (lf 1026938372113596502) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575613) (lf 140746078707754) (lf 12953575613) (lf 12953575613)) (node (lf 66527500754985) (lf 891802890871013412) (lf 66527500754985) (lf 66527500754985)) (lf 3195157)) (node (node (lf 128105521160357) (lf 92369446633512) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989263) (lf 81369229328396) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696983758) (lf 1071965570347876420) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3178845))) (node (node (node (lf 13356032135) (lf 126456924700774) (lf 13356032135) (lf 13356032135)) (node (lf 1515687) (lf 9150593972437638709312) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 103359462211598) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816731)) (node (node (lf 2214797333) (lf 1035935128356700206) (lf 2214797333) (lf 2214797333)) (node (lf 103916399665325) (lf 122057803939854) (lf 103916399665325) (lf 103916399665325)) (node (lf 106993846205060452603936802) (lf 891797393983979546) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70927023808609)) (node (node (lf 88255274414894044227608610) (lf 1035953267949748324) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 12013142084) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 8781713118765142343716) (lf 136355080093924) (lf 136355080093924)) (lf 3375401)) (node (node (lf 24741897609229) (lf 1008905283047260212) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241820693) (lf 122052099178508) (lf 6241820693) (lf 6241820693)) (node (lf 13577380161132323209296) (lf 1062977062656868420) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3285391))) (node (node (node (lf 9961593097067773902854) (lf 878307491057238046) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8120639541) (lf 1144037459111051360) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 130849266335758) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792886373586534460)) (node (node (lf 103914386186389) (lf 1144021519816441908) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084401006900703232156) (lf 90163376324640) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081112293) (lf 127550328487968) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002337)) (node (node (lf 8412526037914533249156) (lf 139651063988336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 135802974240838) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 1062958370958917674) (lf 16846282987) (lf 16846282987)) (lf 3522869)) (node (node (lf 34637770743823) (lf 1135030261869674592) (lf 34637770743823) (lf 34637770743823)) (node (lf 1108007568553951430) (lf 5369053196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859763) (lf 1062970465587003472) (lf 1859763) (lf 1859763)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 130854635823270) (lf 136349911810160) (lf 130854635823270) (lf 130854635823270)) (node (lf 6510272597) (lf 891816085010481164) (lf 6510272597) (lf 6510272597)) (node (lf 8121131061) (lf 1071978764487606352) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 1026907585788018718) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 9150621013826612281444) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 693635711844433940) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067180221)) (node (node (lf 120956816408724) (lf 1008913531397734458) (lf 120956816408724) (lf 120956816408724)) (node (lf 9298023808193998979228) (lf 16576544800) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1062977070778040484) (lf 1044938474622779424) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304224751841)) (node (node (lf 6912548903) (lf 1008892088639291416) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063621130) (lf 1112516664597741638) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68727060930605) (lf 130849266335786) (lf 68727060930605) (lf 68727060930605)) (lf 3522875))) (node (node (node (lf 1204359) (lf 1008913529116033048) (lf 1204359) (lf 1204359)) (node (lf 417811) (lf 8264916056523206393896) (lf 417811) (lf 417811)) (node (lf 991329) (lf 130849266335756) (lf 991329) (lf 991329)) (lf 991351)) (node (node (lf 99516339626131) (lf 1026927928699289640) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001528627387) (lf 16576446476) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843297) (lf 891794095449096212) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 122056462254230) (lf 1144021520621748288) (lf 122056462254230) (lf 122056462254230)) (node (lf 17114325179) (lf 16576446506) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 1071978764487606304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195149)) (node (node (lf 10920940896786378440740) (lf 774706007795662878) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906611405) (lf 1112516666074136668) (lf 15906611405) (lf 15906611405)) (node (lf 62129856929839) (lf 990895278289190972) (lf 62129856929839) (lf 62129856929839)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 107214867234874) (lf 4630814725) (lf 4630814725)) (node (lf 134702859460757) (lf 1008900882047959084) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 103358119804942) (lf 14832853203) (lf 14832853203)) (lf 1121531563521933496)) (node (node (lf 10268893319) (lf 107213927350316) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311925) (lf 4563820558) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313249) (lf 84666959085594) (lf 70925010313249) (lf 70925010313249)) (lf 9445881521099734106334)) (node (node (lf 6644129827) (lf 1135024766928781398) (lf 6644129827) (lf 6644129827)) (node (lf 17248559289) (lf 891816092325429308) (lf 17248559289) (lf 17248559289)) (node (lf 8121032805) (lf 1062939679261229092) (lf 8121032805) (lf 8121032805)) (lf 3195163)) (node (node (lf 15637881001) (lf 864785696924631084) (lf 15637881001) (lf 15637881001)) (node (lf 7584096337) (lf 84666958954508) (lf 7584096337) (lf 7584096337)) (node (lf 70926084202605) (lf 129749620490308) (lf 70926084202605) (lf 70926084202605)) (lf 3342685))) (node (node (node (lf 106507) (lf 138548935221372) (lf 106507) (lf 106507)) (node (lf 1466519) (lf 1144019866925006912) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 120952453627918) (lf 139103322218709) (lf 139103322218709)) (lf 2072701)) (node (node (lf 10404224882845061103626) (lf 878304193998700596) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139100906021021) (lf 738675004706947098) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 8560289133987883630618) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590897)) (node (node (lf 125905424130211) (lf 1117018065000661092) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575395639430) (lf 135804584968260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1062952873400696874) (lf 1925227) (lf 1925227)) (lf 3162411)) (node (node (lf 33538124849165) (lf 102265051283514) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283858) (lf 90164517175308) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056437) (lf 1153052355081388100) (lf 2056437) (lf 2056437)) (lf 3457393)))) (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 12953444521) (lf 1144050655263965304) (lf 12953444521) (lf 12953444521)) (node (lf 794711) (lf 5369266188) (lf 794711) (lf 794711)) (node (lf 7852433461) (lf 1153049056546455632) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161240211) (lf 1135014319085289502) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1144050653250650224) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162959) (lf 81368424202260) (lf 123710025162959) (lf 123710025162959)) (lf 141304224719037)) (node (node (lf 18144022454295) (lf 1116999922454822970) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362592287) (lf 846775147242684452) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 120952453627936) (lf 1892455) (lf 1892455)) (lf 1157564759124410592)) (node (node (lf 15503532199) (lf 7084324427007554584600) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 127550328799283) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845590572) (lf 1153049056546455594) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408193))) (node (node (node (lf 1335435) (lf 1116999920173121560) (lf 1335435) (lf 1335435)) (node (lf 1466515) (lf 9150611973642008690728) (lf 1466515) (lf 1466515)) (node (lf 12691900407449786155032) (lf 1071977664975962124) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 2089207)) (node (node (lf 99516071190661) (lf 1135014319756378152) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004373065261234) (lf 7986610188) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051105) (lf 1062930883168305172) (lf 53332690051105) (lf 53332690051105)) (lf 115457138711704186634747966)) (node (node (lf 999903581552459926) (lf 1026937276360065108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751483038) (lf 7986610218) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500755045) (lf 90165322530852) (lf 66527500755045) (lf 66527500755045)) (lf 3326221)) (node (node (lf 128104447402149) (lf 1008893188419354654) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 1112519964743286878) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574767) (lf 1071960072789819452) (lf 69826572574767) (lf 69826572574767)) (lf 3342667))) (node (node (node (lf 1105927) (lf 116561320050772) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759956) (lf 1116987273641852972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 90164517175310) (lf 16846151899) (lf 16846151899)) (lf 8389615707)) (node (node (lf 14429708439) (lf 878300895061114926) (lf 14429708439) (lf 14429708439)) (node (lf 95509714830349899919687724) (lf 108863664209934) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010214945) (lf 846761397710192666) (lf 70925010214945) (lf 70925010214945)) (lf 9408965512754617893054)) (node (node (lf 1017911383462019235) (lf 1035951072684589152) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 581699) (lf 1044938479656304700) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 8707755005684329529380) (lf 66528037642281) (lf 66528037642281)) (lf 3326235)) (node (node (lf 90067113590792198824411146) (lf 1026915283510263852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 90162369658892) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202577) (lf 1044956066809086020) (lf 70926084202577) (lf 70926084202577)) (lf 3342687))) (node (node (node (lf 1269899) (lf 774706006654812190) (lf 1269899) (lf 1269899)) (node (lf 1368215) (lf 8265105231896812109908) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 130849266237454) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 68727329366109)) (node (node (lf 102815008792731) (lf 1008913530995081268) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557073053) (lf 846761396367941658) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430971941) (lf 891802890870751264) (lf 59930430971941) (lf 59930430971941)) (lf 70926889525313)) (node (node (lf 125906229469349) (lf 1144039662764933220) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047012421) (lf 135805524607044) (lf 7047012421) (lf 7047012421)) (node (lf 7449960491) (lf 120952453627946) (lf 7449960491) (lf 7449960491)) (lf 3309867)) (node (node (lf 15906218149) (lf 1008922875233304660) (lf 15906218149) (lf 15906218149)) (node (lf 1098999269653364884) (lf 999889283538255884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056439) (lf 1062958370958999622) (lf 2056439) (lf 2056439)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 1417385) (lf 9371720695450234617886) (lf 1417385) (lf 1417385)) (node (lf 712729) (lf 129749620391948) (lf 712729) (lf 712729)) (node (lf 16712114357) (lf 8560289170271767347292) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182836929063844724740) (lf 878297596123529256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 16576307242) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 8117414150532183326740) (lf 140202833862815) (lf 140202833862815)) (lf 139104664527069)) (node (node (lf 18144022421519) (lf 963877535526600768) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 891811143516471332) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 130849266237472) (lf 131407277777095) (lf 131407277777095)) (lf 1157563659344150720)) (node (node (lf 15503581351) (lf 7084387477402337886232) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 129754385449040) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598604) (lf 103359462277180) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3547567))) (node (node (node (lf 1597603) (lf 92369446854696) (lf 1597603) (lf 1597603)) (node (lf 64324987297813) (lf 9372080988917983051816) (lf 64324987297813) (lf 64324987297813)) (node (lf 8255152219) (lf 1062977062656868364) (lf 8255152219) (lf 8255152219)) (lf 8658034793)) (node (node (lf 7822122132367603810436) (lf 837764098019508268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 135805256138764) (lf 1548349) (lf 1548349)) (node (lf 70925010329681) (lf 846761396367786010) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985951)) (node (node (lf 1297071879269629976) (lf 1135023667417153620) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 70922862567457) (lf 127550328561706) (lf 70922862567457) (lf 70922862567457)) (node (lf 7584161895) (lf 7305757420083579682852) (lf 7584161895) (lf 7584161895)) (lf 3293455)) (node (node (lf 1384613) (lf 954855490448949288) (lf 1384613) (lf 1384613)) (node (lf 7449731143) (lf 122052099031052) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 999907975236206660) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293521))) (node (node (node (lf 1368199) (lf 123158389817440) (lf 1368199) (lf 1368199)) (node (lf 93696104730989123072213014) (lf 9150449853951027707962) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 5369053198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 18143619768341) (lf 1008913530592428078) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115557187765) (lf 7986610190) (lf 106115557187765) (lf 106115557187765)) (node (lf 17181712606) (lf 1044919782925172762) (lf 17181712606) (lf 17181712606)) (lf 70927023841377)) (node (node (lf 55528894308389) (lf 1117015865977405536) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 108859637678148) (lf 1859779) (lf 1859779)) (node (lf 128108608659625) (lf 1062939679261327396) (lf 128108608659625) (lf 128108608659625)) (lf 3326241)) (node (node (lf 90068884532267569981440010) (lf 837768497206870068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241820755) (lf 108856349032460) (lf 6241820755) (lf 6241820755)) (node (lf 70926084153425) (lf 1044957166320730180) (lf 70926084153425) (lf 70926084153425)) (lf 3195245))) (node (node (node (lf 1206988890263601156) (lf 878300893987373086) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362543157) (lf 1026943867859796064) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 122052099571726) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852675792889672658419772)) (node (node (lf 8043618172539944263818) (lf 107214464221236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100905971885) (lf 1044919782925033498) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132963) (lf 4563746848) (lf 130307766132963) (lf 130307766132963)) (lf 70926620958785)) (node (node (lf 6641602578041397330052) (lf 1144040762276560998) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094341) (lf 108857020432435) (lf 7047094341) (lf 7047094341)) (node (lf 15906726115) (lf 130849266237482) (lf 15906726115) (lf 15906726115)) (lf 3391797)) (node (node (lf 1433647) (lf 1026943870812586080) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 103358119886860) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 8781713137456840015942) (lf 2056403) (lf 2056403)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 107212853936152) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1008893185466564638) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 120952453726220) (lf 6510256153) (lf 6510256153)) (lf 16443547861)) (node (node (lf 10182981059645083369476) (lf 954870334661230632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576050203) (lf 12012830732) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161194654) (lf 999880487445495828) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131228)) (node (node (lf 52228882915343) (lf 1035935129564659776) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 990882084149420068) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 127550328799264) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 57727112241189) (lf 9150539907251877609496) (lf 57727112241189) (lf 57727112241189)) (node (lf 1925339) (lf 135805658841168) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 1062952873400762428) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 107214061928494) (lf 2483134469) (lf 2483134469)) (node (lf 103916265447573) (lf 8265096202707324796972) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 81368424022030) (lf 6376087579) (lf 6376087579)) (lf 141303956185273)) (node (node (lf 2080563219) (lf 1008913530458210348) (lf 2080563219) (lf 2080563219)) (node (lf 33539064504365) (lf 98416222961678) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838173) (lf 738675004102967322) (lf 8657838173) (lf 8657838173)) (lf 141304358756543)) (node (node (lf 1297089473536073752) (lf 1026938375871692886) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 17248559295) (lf 103358656905267) (lf 17248559295) (lf 17248559295)) (node (lf 7047274537) (lf 90165322743844) (lf 7047274537) (lf 7047274537)) (lf 3227925)) (node (node (lf 15637749925) (lf 1116985077034582056) (lf 15637749925) (lf 15637749925)) (node (lf 7449731087) (lf 990873288056143884) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 1153030364848504900) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3195229))) (node (node (node (lf 1253511) (lf 10470121584) (lf 1253511) (lf 1253511)) (node (lf 1515671) (lf 9298167925027583557696) (lf 1515671) (lf 1515671)) (node (lf 1567305453124927572) (lf 1044938474622779406) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 17114816699)) (node (node (lf 10268893333) (lf 107214061568046) (lf 10268893333) (lf 10268893333)) (node (lf 103916399665309) (lf 135805256138766) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 999883785980477466) (lf 15504023779) (lf 15504023779)) (lf 70927023808577)) (node (node (lf 88255274378863047984037892) (lf 1035953271707844708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912925767) (lf 7986610244) (lf 6912925767) (lf 6912925767)) (node (lf 1117020816129425576) (lf 9445795905419894161444) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408169)) (node (node (lf 59926403964965) (lf 1135006072613863476) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704818709) (lf 127550328406028) (lf 5704818709) (lf 5704818709)) (node (lf 13577380161132188991568) (lf 1071984262045827140) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3309935))) (node (node (node (lf 9961593105863866925062) (lf 954870333990141982) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543145) (lf 9298276029010826690656) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 140746078945294) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768237)) (node (node (lf 121506572230805) (lf 864793392365174842) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697964) (lf 3422896160) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307766132901) (lf 129749620178976) (lf 130307766132901) (lf 130307766132901)) (lf 141304359002305)) (node (node (lf 8412526040113556504708) (lf 1135043458626453624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876623) (lf 990900775847247923) (lf 876623) (lf 876623)) (node (lf 1126030764565946594) (lf 120952453726250) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3359031)) (node (node (lf 61026049810447) (lf 1144037461124431968) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951382) (lf 122052099260428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 1071977664975962192) (lf 1728691) (lf 1728691)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 11745468585) (lf 138548935098480) (lf 11745468585) (lf 11745468585)) (node (lf 712789) (lf 103359462211596) (lf 712789) (lf 712789)) (node (lf 8389566549) (lf 1153043558988234832) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403094675) (lf 1026927928028200990) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 1117018059967430756) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 81369229426708) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067049149)) (node (node (lf 120958896808090) (lf 1026922978950807610) (lf 120958896808090) (lf 120958896808090)) (node (lf 1564735) (lf 135805256138784) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 1062952873400696864) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304224751809)) (node (node (lf 6912598055) (lf 1026906487148806168) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 1153030364848504883) (lf 1695949) (lf 1695949)) (node (lf 68726792429613) (lf 140746078945322) (lf 68726792429613) (lf 68726792429613)) (lf 3309885))) (node (node (node (lf 1335431) (lf 1026904287253135384) (lf 1335431) (lf 1335431)) (node (lf 1482931) (lf 1008898683024703528) (lf 1482931) (lf 1482931)) (node (lf 794649) (lf 140746078945292) (lf 794649) (lf 794649)) (lf 1040503)) (node (node (lf 86321931657349) (lf 1035935127954047016) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001394393243) (lf 108863664209932) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 990873288056635412) (lf 6510338141) (lf 6510338141)) (lf 9445872510601273245884)) (node (node (lf 999903581552459926) (lf 963886881576763476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 108856349188138) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 846766893926006820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244301)) (node (node (lf 1333122668064743462) (lf 810734804814692382) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 15839494349) (lf 1071977669606621276) (lf 15839494349) (lf 15839494349)) (node (lf 69826572574823) (lf 999902477678149692) (lf 69826572574823) (lf 69826572574823)) (lf 3195211))) (node (node (node (lf 1220741) (lf 105563586388032) (lf 1220741) (lf 1220741)) (node (lf 134702322458773) (lf 9150593961442522431532) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846135515) (lf 4563664910) (lf 16846135515) (lf 16846135515)) (lf 1153058410315186360)) (node (node (lf 14429659287) (lf 1116999921515298860) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 12013043726) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838161) (lf 84667764391962) (lf 8657838161) (lf 8657838161)) (lf 9445881521099734106302)) (node (node (lf 11208532131) (lf 1144031966183538774) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151800) (lf 103366106153020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500738601) (lf 1071946878650187812) (lf 66527500738601) (lf 66527500738601)) (lf 3244315)) (node (node (lf 32438747504683) (lf 954857689472204844) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890756686) (lf 84667764260876) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946257) (lf 130849266335812) (lf 62129856946257) (lf 62129856946257)) (lf 3162463))) (node (node (node (lf 122891) (lf 138551552606332) (lf 122891) (lf 122891)) (node (lf 1564839) (lf 9298276011418640646208) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 122052099473422) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492573)) (node (node (lf 10404368998033136959498) (lf 878307492533633076) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557138605) (lf 806234503587856410) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 8781650062872800903194) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 125906229436579) (lf 1135032459752079460) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 127555362160708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1153024867290284074) (lf 7449976939) (lf 7449976939)) (lf 3195179)) (node (node (lf 59926403915789) (lf 1135009371148746810) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960574963860) (lf 891802890870751244) (lf 120960574963860) (lf 120960574963860)) (node (lf 2007267) (lf 990900775847329862) (lf 2007267) (lf 2007267)) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 1433769) (lf 1144052854287220860) (lf 1433769) (lf 1433769)) (node (lf 8120967255) (lf 120952453627916) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 1071986461069115472) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 1144001176099864606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 1144052852273938544) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 81369229508628) (lf 140202833862871) (lf 140202833862871)) (lf 141304224653533)) (node (node (lf 18144022454287) (lf 1135014320964337722) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523358271) (lf 98417297096740) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 122052099473440) (lf 61029942616135) (lf 61029942616135)) (lf 1157564759124410560)) (node (node (lf 11745419427) (lf 774702706307989528) (lf 11745419427) (lf 11745419427)) (node (lf 1679499) (lf 127555362160720) (lf 1679499) (lf 1679499)) (node (lf 13429788193594314358828) (lf 1071986461069115434) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440961))) (node (node (node (lf 1597579) (lf 1135014318682636312) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 1035920280788975656) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1153042459476590604) (lf 1794139) (lf 1794139)) (lf 2023655)) (node (node (lf 117110136316053) (lf 1144021519011135528) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029082) (lf 16576544780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338129) (lf 1071938082557263892) (lf 6510338129) (lf 6510338129)) (lf 115457138711704186634616894)) (node (node (lf 35736342749209) (lf 1035944475614822484) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 16576544810) (lf 1581121) (lf 1581121)) (node (lf 7047274597) (lf 1062939679261016100) (lf 7047274597) (lf 7047274597)) (lf 3162383)) (node (node (lf 1384615) (lf 1134993977985957918) (lf 1384615) (lf 1384615)) (node (lf 7449747535) (lf 90162369511436) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324271) (lf 1153024867290447932) (lf 69826438324271) (lf 69826438324271)) (lf 3178833))) (node (node (node (lf 1543626759) (lf 117660831678550) (lf 1543626759) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 1144008871808729132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070875) (lf 90165322481678) (lf 14967070875) (lf 14967070875)) (lf 8389615675)) (node (node (lf 14429642887) (lf 878304193596047406) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696767532) (lf 135802974158862) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 141302345490653) (lf 891797393312874522) (lf 141302345490653) (lf 141302345490653)) (lf 2105473)) (node (node (lf 1351717) (lf 123152819290123) (lf 1351717) (lf 1351717)) (node (lf 811075) (lf 1071960077420576828) (lf 811075) (lf 811075)) (node (lf 7584161833) (lf 990882084149657636) (lf 7584161833) (lf 7584161833)) (lf 3178785)) (node (node (lf 90068884478223274941366282) (lf 94568469889068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 2818834444) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186217) (lf 1062970465587003460) (lf 70926084186217) (lf 70926084186217)) (lf 3309923))) (node (node (node (lf 147335430619140) (lf 878296495940796446) (lf 147335430619140) (lf 147335430619140)) (node (lf 2023575) (lf 9150548947436481200212) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 140746078846990) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 68727329366077)) (node (node (lf 102815008776339) (lf 1026919680415924276) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472877) (lf 98416626008090) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731139018789) (lf 90165322481696) (lf 57731139018789) (lf 57731139018789)) (lf 70926889394241)) (node (node (lf 125905424130181) (lf 126456924340326) (lf 125905424130181) (lf 125905424130181)) (node (lf 663623) (lf 130849266237491) (lf 663623) (lf 663623)) (node (lf 7181459499) (lf 122052099473450) (lf 7181459499) (lf 7181459499)) (lf 3326251)) (node (node (lf 15906349229) (lf 1026937273742819412) (lf 15906349229) (lf 15906349229)) (node (lf 134155184283796) (lf 1044925280483049484) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023651) (lf 1071965570347958342) (lf 2023651) (lf 2023651)) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581229) (lf 9371783745845017919518) (lf 1581229) (lf 1581229)) (node (lf 8120885273) (lf 130849266237452) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 9445732885811436437596) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981044251920580612) (lf 878300894658461736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9150449853405299277976) (lf 12012601356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 891794094777991188) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527037)) (node (node (lf 52229017165847) (lf 1008913531800387648) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523341871) (lf 90165322604580) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 108857020432416) (lf 131407277777063) (lf 131407277777063)) (lf 3162371)) (node (node (lf 15503515783) (lf 8412580072309605793816) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 135805524607056) (lf 1695883) (lf 1695883)) (node (lf 1135037413930598572) (lf 990895278289092668) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 107213659275304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337380) (lf 8264952087519248678956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 1153049056546455564) (lf 6241869851) (lf 6241869851)) (lf 113643749955258445950943288)) (node (node (lf 7822230218758660702340) (lf 878304193461829676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738222026805) (lf 130853897093132) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332689952801) (lf 84666959003674) (lf 53332689952801) (lf 53332689952801)) (lf 141304358985919)) (node (node (lf 1297089471455674392) (lf 1144030866671910996) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11806492703664705601592) (lf 135805256138794) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454243881) (lf 846766895268331556) (lf 62129454243881) (lf 62129454243881)) (lf 3326223)) (node (node (lf 15637749925) (lf 1008898685977493544) (lf 15637749925) (lf 15637749925)) (node (lf 5302181903) (lf 130849265795084) (lf 5302181903) (lf 5302181903)) (node (lf 110621361574202983892762670) (lf 1044943972181000260) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3342673))) (node (node (node (lf 1630343) (lf 125354795688036) (lf 1630343) (lf 1630343)) (node (lf 1515699) (lf 1008908578629353530) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 129749620178958) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 2214797335) (lf 1026916381881040942) (lf 2214797335) (lf 2214797335)) (node (lf 106115557187757) (lf 16576544782) (lf 106115557187757) (lf 106115557187757)) (node (lf 17181712604) (lf 1062934181703090202) (lf 17181712604) (lf 17181712604)) (lf 70927023841345)) (node (node (lf 55528894341157) (lf 1135030264486920288) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778691653) (lf 135802974158916) (lf 6778691653) (lf 6778691653)) (node (lf 136904835915945) (lf 1071946878650286116) (lf 136904835915945) (lf 136904835915945)) (lf 3227941)) (node (node (lf 1417261) (lf 864790094971142196) (lf 1417261) (lf 1417261)) (node (lf 6241820741) (lf 5368971276) (lf 6241820741) (lf 6241820741)) (node (lf 13577380161132323242088) (lf 1062971565098647620) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309933))) (node (node (node (lf 25840603750407) (lf 837756401438113822) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825639465) (lf 1117015860944175200) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 127550328799246) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 114852675792889672658288700)) (node (node (lf 8043618171440365453450) (lf 1116999922052169780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 1112516661644951578) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474425509) (lf 108856349114400) (lf 128108474425509) (lf 128108474425509)) (lf 70926084087873)) (node (node (lf 8412526040113757855906) (lf 136352529055856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 860229) (lf 108863664291910) (lf 860229) (lf 860229)) (node (lf 16846266603) (lf 140746078847018) (lf 16846266603) (lf 16846266603)) (lf 3424565)) (node (node (lf 25841409253391) (lf 123155772211296) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 4563746828) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 999920069864292432) (lf 2056371) (lf 2056371)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 878307490654584856) (lf 1335429) (lf 1335429)) (node (lf 434227) (lf 9371954882630858309662) (lf 434227) (lf 434227)) (node (lf 991317) (lf 122052099571724) (lf 991317) (lf 991317)) (lf 16443547829)) (node (node (lf 10182981059645284720644) (lf 963877533915988008) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178124558541550665770) (lf 16576233484) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161129118) (lf 1044916484390289428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196)) (node (node (lf 122606218076311) (lf 107215269527616) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114341567) (lf 1062947929356861476) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 129749620490272) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 57728185999397) (lf 8265105198911463276568) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794187) (lf 999920075568562268) (lf 1794187) (lf 1794187)) (node (lf 1135037413527748780) (lf 1071960072789721148) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 98966516621364) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 954857686519414828) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586587) (lf 81369229328398) (lf 6107586587) (lf 6107586587)) (lf 1153058410315284712)) (node (node (lf 84023517438318590189256710) (lf 1026915282369413164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860085) (lf 98416625664014) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 738675005847797786) (lf 6510321697) (lf 6510321697)) (lf 140204578824415)) (node (node (lf 1335331) (lf 1035945575126450262) (lf 1335331) (lf 1335331)) (node (lf 12953559225) (lf 103366106054716) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642341) (lf 990882084149559332) (lf 66528037642341) (lf 66528037642341)) (lf 3277077)) (node (node (lf 1515689) (lf 1134999475544096808) (lf 1515689) (lf 1515689)) (node (lf 14966972615) (lf 999880487445102604) (lf 14966972615) (lf 14966972615)) (node (lf 1076488969238724782) (lf 120952453726276) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3244381))) (node (node (node (lf 11342651527) (lf 13087506544) (lf 11342651527) (lf 11342651527)) (node (lf 2023609) (lf 9371954901322555981888) (lf 2023609) (lf 2023609)) (node (lf 1567320846489067610) (lf 1153024867290284046) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 16846250171)) (node (node (lf 12416393365) (lf 1116999921649516590) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 806234503185203220) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789603) (lf 1044919782925271066) (lf 15369789603) (lf 15369789603)) (lf 70927023743073)) (node (node (lf 88255274414894044026257412) (lf 125353654616164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768159698950) (lf 16576544836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108541542568) (lf 103358656905258) (lf 128108541542568) (lf 128108541542568)) (lf 3424553)) (node (node (lf 33538124898317) (lf 864793393506025530) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 129749620097036) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007733) (lf 1153049056546455620) (lf 1007733) (lf 1007733)) (lf 3342703))) (node (node (node (lf 9961593105864873598986) (lf 963877533244899358) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362543129) (lf 9372063005305799114848) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 1044957166320730126) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768221)) (node (node (lf 121508719730843) (lf 878307492936286266) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 12013043744) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705812644005) (lf 103358656905248) (lf 134705812644005) (lf 134705812644005)) (lf 141304358969569)) (node (node (lf 8412526040113757855876) (lf 1144050657881211000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745539) (lf 990900781685899334) (lf 745539) (lf 745539)) (node (lf 1941613) (lf 122052099571754) (lf 1941613) (lf 1941613)) (lf 3424567)) (node (node (lf 11142328850567594819598) (lf 125354795466852) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108003719927611542) (lf 130849266024460) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 1153042459476590672) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 12953444525) (lf 139648446742640) (lf 12953444525) (lf 12953444525)) (node (lf 8120885333) (lf 1071960072789655564) (lf 8120885333) (lf 8120885333)) (node (lf 8389566517) (lf 1062977062656868432) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 107212987826206) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 1117019159479058534) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 738671707312914452) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224719085)) (node (node (lf 120958896808084) (lf 1026927929907249210) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592315) (lf 90163376373796) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 108856349327392) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224555201)) (node (node (lf 11342766243) (lf 1116978479696379928) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 120952453726259) (lf 1679555) (lf 1679555)) (node (lf 13429734148749317144620) (lf 1044957166320730154) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3350935))) (node (node (node (lf 1597575) (lf 1026927927625547800) (lf 1597575) (lf 1597575)) (node (lf 1532083) (lf 8486529186987256873000) (lf 1532083) (lf 1532083)) (node (lf 8120967193) (lf 999920069864292364) (lf 8120967193) (lf 8120967193)) (lf 974951)) (node (node (lf 99516339658901) (lf 107213658914856) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001528610971) (lf 5369126924) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690051153) (lf 999880487445594132) (lf 53332690051153) (lf 53332690051153)) (lf 2089087)) (node (node (lf 122058542669978) (lf 1008922877850550356) (lf 122058542669978) (lf 122058542669978)) (node (lf 17114325167) (lf 5369126954) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 90164517224484) (lf 1908841) (lf 1908841)) (lf 3260685)) (node (node (lf 1333122668064743460) (lf 837756402578964510) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1695823) (lf 1112516666208354398) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 1044938474622943292) (lf 62129856897071) (lf 62129856897071)) (lf 3260747))) (node (node (node (lf 1351813) (lf 107215269888064) (lf 1351813) (lf 1351813)) (node (lf 6936804533563976614036) (lf 9298167914032467279916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853147) (lf 5368971278) (lf 14832853147) (lf 14832853147)) (lf 2056315)) (node (node (lf 10671546515) (lf 1135014320024813612) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810925) (lf 7986511886) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 1062934181702877210) (lf 6510223393) (lf 6510223393)) (lf 9445881521099733975230)) (node (node (lf 15235063971) (lf 1026943869671735392) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 135802303152188) (lf 1597507) (lf 1597507)) (node (lf 7047258153) (lf 1153011673150816292) (lf 7047258153) (lf 7047258153)) (lf 3277083)) (node (node (lf 58827026571307) (lf 963864888726962220) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430150867) (lf 999883785980035084) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202601) (lf 140746078945348) (lf 70926084202601) (lf 70926084202601)) (lf 3211615))) (node (node (node (lf 221195) (lf 139651064234110) (lf 221195) (lf 221195)) (node (lf 1564823) (lf 9372062987713613070400) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 127550328700942) (lf 139103322218653) (lf 139103322218653)) (lf 70926889492541)) (node (node (lf 10404369013426501148682) (lf 954870335466537012) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115557138589) (lf 84665818234906) (lf 106115557138589) (lf 106115557138589)) (node (lf 55531981545509) (lf 90162772344864) (lf 55531981545509) (lf 55531981545509)) (lf 70926889590849)) (node (node (lf 99517413531813) (lf 1135032463510175844) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436399685) (lf 135805256138820) (lf 5436399685) (lf 5436399685)) (node (lf 7315742763) (lf 108856349327402) (lf 7315742763) (lf 7315742763)) (lf 3244331)) (node (node (lf 59927477723149) (lf 1008911880117026880) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098999269653364884) (lf 90165322481676) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007251) (lf 999907975236288582) (lf 2007251) (lf 2007251)) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 1581231) (lf 6862963501421172195358) (lf 1581231) (lf 1581231)) (node (lf 6510272537) (lf 122052099473420) (lf 6510272537) (lf 6510272537)) (node (lf 16712114405) (lf 1153051255569743952) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 9372081032898448162936) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 846758098370002964) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653501)) (node (node (lf 34636831121435) (lf 1144021520219095098) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228341807) (lf 135800692441124) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 127550328700960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157564759124213952)) (node (node (lf 15503515811) (lf 9297933715856727310360) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 127551335628880) (lf 1695939) (lf 1695939)) (node (lf 139104127590605) (lf 1153051255569743914) (lf 139104127590605) (lf 139104127590605)) (lf 3473729))) (node (node (node (lf 1335443) (lf 86871888715806) (lf 1335443) (lf 1335443)) (node (lf 31339638464533) (lf 9150620980841263448104) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376104027) (lf 1044957166320730124) (lf 6376104027) (lf 6376104027)) (lf 2023639)) (node (node (lf 117110136348821) (lf 810742500255236140) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126003273486450842) (lf 120958292295692) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838175) (lf 1153002877057892372) (lf 8657838175) (lf 8657838175)) (lf 115457138711701987074490430)) (node (node (lf 53330676293663) (lf 116561319690324) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862583841) (lf 120952453488682) (lf 70922862583841) (lf 70922862583841)) (node (lf 57731273498665) (lf 1153011673150603300) (lf 57731273498665) (lf 57731273498665)) (lf 3211535)) (node (node (lf 15637749927) (lf 1144001177240715294) (lf 15637749927) (lf 15637749927)) (node (lf 5436465167) (lf 4563517452) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 108857020432452) (lf 69826438291503) (lf 69826438291503)) (lf 3211601))) (node (node (node (lf 4764852231) (lf 123155772432480) (lf 4764852231) (lf 4764852231)) (node (lf 9002857884217955877012) (lf 1008905280094470196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 1062939679260966926) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 7895918115861830975622) (lf 878307492130979886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11658900734477227950124) (lf 5369126926) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101313244) (lf 84667764604954) (lf 15101313244) (lf 15101313244)) (lf 70927023841401)) (node (node (lf 29140078370853) (lf 123152819290179) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 108856349327411) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 999889283538616356) (lf 8121032745) (lf 8121032745)) (lf 3211553)) (node (node (lf 90068884532267570048622602) (lf 1135001674567352364) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043744303020015894674) (lf 103358119804940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695761) (lf 1071977664975962180) (lf 62129722695761) (lf 62129722695761)) (lf 3424615))) (node (node (node (lf 1206988890263601156) (lf 783713205909569566) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9076653869361316282518) (lf 9150593983432754987092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 108857020432398) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 68726792364093)) (node (node (lf 6862900449933387776138) (lf 1026927929504596020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472861) (lf 891797393312735258) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162274341) (lf 1062939679260966944) (lf 59930162274341) (lf 59930162274341)) (lf 70926621089889)) (node (node (lf 125906229502117) (lf 1117019164512288870) (lf 125906229502117) (lf 125906229502117)) (node (lf 860231) (lf 130853897093188) (lf 860231) (lf 860231)) (node (lf 8255266859) (lf 127550328700970) (lf 8255266859) (lf 8255266859)) (lf 3359023)) (node (node (lf 130304812884133) (lf 1008923974744932438) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 1062939679260966924) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1153030364848586822) (lf 2023635) (lf 2023635)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 1581225) (lf 8265006123018195828766) (lf 1581225) (lf 1581225)) (node (lf 794709) (lf 140746078846988) (lf 794709) (lf 794709)) (node (lf 16980549845) (lf 8781695136252470034526) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981059645284720658) (lf 878304193193394216) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1531963) (lf 98416625664012) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 81369229721620) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664395965)) (node (node (lf 34636831121423) (lf 1026926277485690944) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575611) (lf 98417297195044) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 120952453726240) (lf 128108608413863) (lf 128108608413863)) (lf 3227907)) (node (node (lf 8486285992611741450374) (lf 7896161310237346398232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 130849266335795) (lf 1794243) (lf 1794243)) (node (lf 1067481769849749676) (lf 999902477678051388) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3195205))) (node (node (node (lf 1089541) (lf 94568470110252) (lf 1089541) (lf 1089541)) (node (lf 93091568025198314593337364) (lf 810742498443296812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087635) (lf 1071986461069115404) (lf 6376087635) (lf 6376087635)) (lf 141303956283625)) (node (node (lf 7822230220957683957892) (lf 878307491996762156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026797) (lf 135805658841100) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329633) (lf 84667764310042) (lf 70925010329633) (lf 70925010329633)) (lf 141304358887647)) (node (node (lf 1297089473536073758) (lf 1008923977362178134) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 11806492703664705568800) (lf 129754385449002) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121032807) (lf 8707709969688055742500) (lf 8121032807) (lf 8121032807)) (lf 3178773)) (node (node (lf 12416524453) (lf 1026913084487008296) (lf 12416524453) (lf 12416524453)) (node (lf 7449862223) (lf 81368424022028) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 1062958370958917700) (lf 140203773452463) (lf 140203773452463)) (lf 3227993))) (node (node (node (lf 13355901063) (lf 125357413072996) (lf 13355901063) (lf 13355901063)) (node (lf 1564857) (lf 1008911877164236864) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 103358656905230) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747)) (node (node (lf 31338296188949) (lf 1026927929101942830) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115557187741) (lf 120958292295694) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 1071941381092048922) (lf 6913040483) (lf 6913040483)) (lf 70927023808625)) (node (node (lf 88253503491431971867082756) (lf 1144037463741677664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 5369266227) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899561) (lf 8707908128071660404772) (lf 136904835899561) (lf 136904835899561)) (lf 3309861)) (node (node (lf 33538124898341) (lf 954862087518715956) (lf 33538124898341) (lf 33538124898341)) (node (lf 7852499029) (lf 120952453333004) (lf 7852499029) (lf 7852499029)) (node (lf 13577312605488510992464) (lf 1071978764487606340) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3342701))) (node (node (node (lf 9961448981879698046982) (lf 837756396606275614) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3825639449) (lf 1135030259722092640) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 129749620490254) (lf 1826911) (lf 1826911)) (lf 114852675792889672121417788)) (node (node (lf 8043618172539877081226) (lf 1135014320561684532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905906333) (lf 1062947928685772826) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 5369053216) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002361)) (node (node (lf 8412490009117514285188) (lf 138551552344176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 860241) (lf 108859637760070) (lf 860241) (lf 860241)) (node (lf 16040943843) (lf 108857020432426) (lf 16040943843) (lf 16040943843)) (lf 3473717)) (node (node (lf 61026049810471) (lf 1117015863360159840) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609976533143) (lf 108856349114380) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 1044956066809086032) (lf 1859795) (lf 1859795)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 954870333587488792) (lf 1597573) (lf 1597573)) (node (lf 483379) (lf 1144001175227334686) (lf 483379) (lf 483379)) (node (lf 696345) (lf 127550328799244) (lf 696345) (lf 696345)) (lf 16443416757)) (node (node (lf 86321931657363) (lf 1008913530189774888) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 103366105989132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918370892693662) (lf 1062930883168206868) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124)) (node (node (lf 122608365592731) (lf 1116999922857476160) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 103358119960618) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 130849266335776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)) (node (node (lf 10920940896786378440740) (lf 9150548914451132366872) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925259) (lf 1044956066809086003) (lf 1925259) (lf 1925259)) (node (lf 1957999) (lf 1153024867290349628) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 107214464581684) (lf 2483200005) (lf 2483200005)) (node (lf 103915996881045) (lf 963864885774172204) (lf 103915996881045) (lf 103915996881045)) (node (lf 8255135771) (lf 84666958954510) (lf 8255135771) (lf 8255135771)) (lf 9445854497302812360888)) (node (node (lf 10268893331) (lf 1026927928967725100) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 98417296834574) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313297) (lf 738675006653104154) (lf 70925010313297) (lf 70925010313297)) (lf 140204578824383)) (node (node (lf 2885984291) (lf 117660831318102) (lf 2885984291) (lf 2885984291)) (node (lf 141300197728441) (lf 103362079522876) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161893) (lf 999889283538518052) (lf 7584161893) (lf 7584161893)) (lf 3277079)) (node (node (lf 15637881001) (lf 810742501396086828) (lf 15637881001) (lf 15637881001)) (node (lf 16040714439) (lf 1071938082556772364) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696787118) (lf 122052099571780) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3277149))) (node (node (node (lf 1384601) (lf 136349911965816) (lf 1384601) (lf 1384601)) (node (lf 1564851) (lf 1116998268758130752) (lf 1564851) (lf 1564851)) (node (lf 1567320846287716436) (lf 108856349327374) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 16846119099)) (node (node (lf 101165338640532) (lf 1135014320159031342) (lf 101165338640532) (lf 101165338640532)) (node (lf 103916399599773) (lf 98416223354900) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 1062934181703188506) (lf 15504007331) (lf 15504007331)) (lf 70927023743041)) (node (node (lf 88255274414894044227608580) (lf 125357412712548) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 963883583311200390) (lf 120958292295748) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093864) (lf 891816085010481194) (lf 136355080093864) (lf 136355080093864)) (lf 3457321)) (node (node (lf 59927477723179) (lf 1008908581582143546) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785941) (lf 130849265942540) (lf 121510330785941) (lf 121510330785941)) (node (lf 111830139851395718072385586) (lf 1071986461069115460) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375473))) (node (node (node (lf 1204243) (lf 1008893184392585246) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 9372081019704308629600) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 1071978764487606286) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768189)) (node (node (lf 121508719730837) (lf 954870335869190202) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401632412) (lf 5369126944) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081079461) (lf 103359462211616) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969537)) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 876611) (lf 999907975236206643) (lf 876611) (lf 876611)) (node (lf 68727060930661) (lf 127550328799274) (lf 68727060930661) (lf 68727060930661)) (lf 3522871)) (node (node (lf 16040452263) (lf 1117018062383415396) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 140746078633996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389599349) (lf 1044957166320730192) (lf 8389599349) (lf 8389599349)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p27020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147270ec62d1c39147e316851e86c70d3c1b1435f869e0d7a271c35309c5052e114814a9c3718bc70d43f98c5e0fe2200c62f08010fee31783fa87ff18bc1ff488d86162232039c06301023abc0394f318a36065a797c5110bf911161df83a0876711141d94f2d870a0e4423647db8f921f6a795c0630ace07847684f29809205da793c05100a609ba792c1e11ab93c8e1b48d929dff07940f08d24838701140e1417d837209ba0bac17d003a05d21d9c4430bf90ec677f83b10766380a743c71b0e911dfe12987930efd1a8e38786a30e211d0e3ff87428f773a1c3dd4f218ac2157c26d85249e3f18dc38947238ffe1c8a78ec35107413c6e6ca86651b3d0ab611382ac8f7f1efc3ec879a8b1319bc2c447cf8fee1f3a78cc3c70bf93c5e28a8f158c7609ba3f4c7e90bbd3c4e060832502413c4601281769e1f1a742394f0d897a116a3e9c7d30ffe1eba785c3711b211ce63ff87388c4318842fe4eab8c5e3aaa784c0d901291e5604d873b8fde1cea3a0c7410ffa1e52155c22705553c1e3a087fd0e993c16149826e9e071ed43a9c7870ea53c062bc85770bf93bfe6f88ded076e379a6f8c3ad075637c277ec03107413bee35b85be8d4718343514ef98caa0aaa77bc3530bf912a6254845c9deb1d8c3e84ef381ba09ba395c7870e553bc635885be8ea31f643a84eef8ffe1eea1fec62f07f93bb6724845c9dd3110435b8ee89dd71104774c4cd09393b9e1b88c5e9dcb01ac0428e609dc718bc31584a09dc3144c2de4edf836e018276ec22d02f13b6e76980811d5d1d1e3ec87468d17131c5e8467f8cfe1a2c2fe4ed980aa0d8270ace1500dd38c633781e70b1238c40384ed7870e0e3476ac22b045200d270ace310b111f563e487d50b11348625c84c71a4138162898360897712ec70284ad09723852702c4bb1bfa129470244bb895e131425d8df48387070c06e80609da7018c01c806c9da300e40398e310b0d127e3e487d48937127c1c8849a9d9f03241fd477b8c560c8c3bd46c78c561b1a766c08500693b2e32486250da216ac3554ec9844a029c144824a9d8f01ac154c22705511eae3d583829d8b1e5c3d74ec18e561e1c3da42a986420aa2320c6290c8121be760886e8c8b18a43224ec390820afc41b4ec190d6071443a4ebf816e037a720c6291c8139de73b82369d7b0a4c720499d805a00ac00c8021072a03144ce429f843e0a7a75dc06b1d73096c12b8120911b0c1c18688750ef2223275bc789101b203c4064eb59cee0cd2759c629052218fa758c43b023603923cbc7ff0f2d3abe0728ead9c6e1c82755c0cb078e0ff2754c72b0f0e1e7a753c7c50ffa1eb23bac7f70ee93a9604882368f03203c3c042dd80d60b7472f4ea383161482750c4f30bf93a7e09382369ce718a41488e729d3b18a42ab863e9d370c9c2de4e95838a34923bcc3231d291c7638e8778846f087411b4e998c5619443614bd397a62f441b38bd48fcb089417482850c32092a3afc7e50ebd3a5e035849302453a5603582270cb60ac2749c78d0feb1fdc3fa4e918c2a1a7a127c225049d39fe03582271cfd3a3e328869c8ff31d7c3f287f89d1b0894142824a824f1dcc3f941238246099c0934e8b826a3a263918e878ffe1d3a095c32902553a1630c869e9d071864328869e8f231c743c84e8189b6140273fc317055104ae03580cb025539f6314860f1cf2096431f4e7b8c52184c145863e9cf3136c2904e778f161dce40287728ef7196c363471f8e3e1dec1294e758f1a1d763fb875c9ce7183431f47e38fca1f8a738c5f504dd39be30e824c9cdb194434d81ed0d3d39ae0b98506825712540954e69844e18ac32d85fc9ccf07846b348af915e05440a788ec915f22f40a988ae84930894124424d844a093214ec21f053939960f085670b111cf63ec873c9cc70f1c1f44e61888e03c2352c227055617ac1374247844a091a350c6a50bc61a8272fc2270caa0aba72ec62f018a0f1c1fd4e5b844e0aa2544c6291511394630b86a2951718a472845098c5a063c26f851e87cf178c2f983e68a07140c2f2850895130a44308864294bf297c54486d51515396630d85009caf1c0418e86c693430d0c19d826e8f331fbc3cc45e7851e19121b0c34f06c10fb631482910c890f961f285e707d9267e2f185f307c5148e0c58522933b030405f8499073a00d24cdc99d1336267c20189a09cab02b41f44e5385261912728c2930c8526764cb899d080e26624cbc40d0832265a727c60f0c79073603481cc8ec71ff43b14e4d850a0d12725c7271c931f643df476b831e06342de471b8e361daa3abc7c90ead391e22485fc9c8b15c42cb47658ffe1d92719ce330ec9390e22683a09c5f00ec717806f80c601ba720c60d0c8101ee032807a8f431ff43d04e3f84a61dc4407877a9c7b1d8c3fe87209c77013c03d40a5865219440524e398e421cb63fe872c9c6f1ff43a04e358e8638ce3ff872e9c631f543e487289c5f056c716c7250eab1fbc3aa4e2b88ae181433a4e29860e087c0e282b70539029631584930df21b1a04fc09f014a00d2713c3c10b813896316818b04dd0ab6191865b055905b60b1816d0069388e31585b71c43064c2924e1f9c3e2a1c2a08a2e9c3f14a42978a309c3b062c28f4e1b818a0fea0d7c1bf035e09ba287c273056a0cd226bc4d70a1d) (q (ReplayFast.packedGroup 6 0x5960b280348fdb044421d80e48c4315ac0e641bd980a20146028cff0fda368c5a28b4700da1c9439387990f4e392425e8f231b4201546c983d5094a0d5c22d84611b4a0dd4272842d086a198c1de8da719960d7c1b08c9107de0fcc1fb85110a2e011404281bd1f8a09bc068811f085637c407b86310152029c15386209f8b07040304fa98ffa03da784c435021a03947838134837b011406e81bd00c1324660287ed1b4633fc03687271c921d44392873b097a32441ec80d908b604d421681091e113e9e21a810d1e7a0392784ccff1b46041c7848c909f4300940bc471f8e3e1d640d24f999e02390a7cbc56703c2074471e80709e1303c403f8dab87b23c2269ace3300f91fb63f683a31e4636841a78cff180a364c01e806d0e521c8439287270e361cb471b87990ea23e5c6488f991b56012c0048f9f1a6a3e9a7cfc3571ef3105c7b3c41f026936ae1d1834f1ef201e41dd8fa11b5600847b34f97807a33fc03687250f321cec390872d0e521c6c1d1834f07b63efc1ab800901023de4665805500d634d47d0807a9e8b0d3c7cb4d3589ca3ea47cf8da71a6a1e8c7a24fc3823204d27e0c11909623e8e7db8da9826a35863a887308fdb3c8c6d08c051b52364c6b08009009600f467f806d06ea1c843928da70e5a1cec3d18dab07763efc6488f990fda01f27ccccff021a3e647d14fbf87b63c227cdc047036601827b6c0db04dd35866b08c91007a33fc03687210e5a0dd46d380550f4636ac1dd80791f363db27dec05904dd358601e8cff1da61ca4392871b0e761e641ed80d906ae027404a837509ca13bc116800f00aa369c69a87a3037636ac0ba8d610aca1fb40ea81cc9f6f0ee47db4fbb810202527dcc5c30ce93ede08c80789f6b0c841554fb380d60e8c2b883c11c860d4c7b84fb1809e0ed40868faf80f238e671c806c9f5b01fc07b4fab87461a4c1f084729f5313942768f9f1a693e9e03e837907760ee40728dab1b4a332c7d2c5711c8701ac7214fa399fe04240868ee519953e861d383bb074215c46d54f9f8fda3dac6d54f9d86421f127b6ccff1ef201e4084810d1ed93e6e0868f9981f6332a7cbc57108893e567548ed09f271cf43934f918a2e0d8a7bbc6131eed01ce08d807282c3058401a4f8f8162187c0594f8d8aea3e2e2b985fc9f1302c4059861f04913d167a28daa9f0f02043e44f8582e605dc27f824a9f071a342cc4f8183b23cca7a2cf451ac23cce2b5813f1e653dfe1d985fd0aea0e827bec54313753dee3be87c6932f15c44cb4f798882111c6d28ccb1ed30ee47b44f77851619027bac087079d3dce01781769e533ca4125444f889e17f27b8c3a30b263c76349868107663c742fe4f6f863e1f127b6cdf119953dae2b881eb0b2d3da608d80789ecf0efc1b0851306ea369a7b2c6870bf93d8e1d18f618d1a164a3f5c7290e421c6c39687ea9ebf1cbc39180709ebb1c547adc72100dd1b2e191865b0d953a8627c8ea09eb31bdc34f4f57870a0e4c2cb4f559c7a07327a9c7550e4a01ba7a8c74707053d3e217845a9e9b0fdc06744a5885e12923cfc79f1e971cac0364f4989f6165a7a3c6170d3d3d160ec8d609deb13bc09f858b1dea07327a1c00503993d0635b84969e7f1cb403c4f3d8e8e1cc403c4f3b827e0732252c4a508b5390e1e08e429e73015401a4f37839a1db43d54f358be60ff2799c1fb03993be61f7835c9de3051401a4ee9886a039a770c03900dd3b6e1c0845c9da30f741ab4eb18d6e1c3a72ace37086a039400887189c0b02040744df1810a03c24cbc3bf1dc1203e1df835e900b00f46c9480380de1ffe000807a8ffb196c19182aa8fef046c3e487ef801201e20d6c1ad037a09ba3f6c1fb1ac11fae03d800b03991fa60338eda8fb3018c7684073807201ca3e6c5791de11f260338eb08d5b187c72a4635884e265a0e5c0690395074603481d089af189c26b41d380d2074a0e7c069039d0d5e1a483568c47188c31a46258c4a1ab2357c6250d5d1aae31286aa86bb0d2c1ae40e380ce038a074c06701d1039e03380e681cb019c072407d80ca01f211ac21d046901de032807680f3019403c450f860e143a036c06300d901c603180708f8b089c77c43b187620ea46f847a3877e38123c9c3c11dd11e0e3c987828ec31e4c3b047878fee1e8a129c7f704a51db63c3876c8e971e1c3a547358f0e1cd23bec7ff0ef91ede40287e88f532014401476f901e1dba26cc7c909b11e163e48784817b1f6405e47178fde1c5a3d3c7ef0f6d1c663fe87188e2b1ff438a47a58ffa1f122efc7ed0bbd1e8e3f585de89b31f3426c43838f4e0e0a3bec7a507051cfe3d483828e331e8c1c142538efa094a05ec73f0179005638c80148e2f1c5c00a47158e2a0052767c06b024538ee1da80651c753af63148ebc9d970c547654ea38c5a3a8a757c3cd1d9d3a761488e9c9cfb154473e4e798c5a39e272bc62b1cad39860358e609ca718a47294e4f8c52393a2f3c6290bcd148e316852281e701ac07940ef80d603ba07ac06b01e903de03580f686cb0d3c1b246c38c561b0a158c22705610abe11382ae8d9718ac36546c58c561b12078c06b01e10f3e1a883ce8c8718a4321463f8c5218fa31ec6290c791b2631586c8811b08ac046424b844a092a290c62d0a4138863168e208a4b18b4292451d8c5a) (ReplayFast.packedGroup 6 0x105c4b08a89125144460f281e11a55443e0158019221b06cc0bb510b8b561b7c327902ea1af01ac86b51098c9a0a7a883c3270d9118963248624a20b0c7c2df51039eee0fb40bc51018c1a39b287fc02b003205ec1098178a1fb01ac1708e5ea1f71e2440686aaa1f31d8c71b81cf03960e0400780e8a1ef205c3c88334a1eb11dc8774d35877634d4799501b8e5a003403c4ea9807a406c7548fe69c5b01bc716815ca1e713941e88356a1e309ac10150ef8c9e1892876c06b05ea119c08250e18c2643a2072d0e101c943ae18d83449ca30a2c12543e7815e11a41f38e50a1d30a2c32150e78206115433a50e58516184c12450e3873e0e340f58598a1c30de403c50df8c3e02bc74650dd873e0e3486dc68f0b313bd60ed856b03f63bd286cc80d0eb1435e18f8e5aa1ab01ac08050d38d321662868c1e100dd433e1a7835120ed43363088a8aa15f42bc24147358e6a1f2a865c4ad078943260238239036e05ca860d0c11b851a5e34b85fca18f11c423683a10d2e1a141ef8ef69e0317f47808353203d431626083c4848f0a2412350c381b204d276fc0471dbd43061b68db6a17f04b416450bd873200d285dc32104dd044e026811300f142e63098ec89b3735c460981dd1b353c467c783e30165005e00b8f10a16f1ccc3ed85b2a16b00942848360a16716c43eec76d0fb942c626d851ca15f1f2c39a8078a15b0ddc6ec50a9886a0434073437f83b235c21bec37d00220dfc85482990e9242ae38d81d0a1530a6407450a7821a04dc3a7874d0e861cb403e807706f2002407250a5847e05ca851c1a9028a05ca850c08301b602d284fc4ff09ee17f284ed03f1da5426e253909987560f12809c3892025425e1d685c507893bf60358451054a3bf284ac17702ea051c12085fca127019c2b381df05320e0c39f87470e3603a400790389fbb10bc3d2872d09563edc08c804b1fb9424627d8594a11f1174846cf4b0f85422e22683f301160f3a844cead00d9421e3478594a10b41240384f9180b23e427dec0571f79420e3068560a10300bc00e80b4a0ff0aac07a507d86e206f283dccab06e2327a222c34f088941e61468344a0ef03141fe507586e2366a839c15102a60b4277ecefd01e941c600b8fa0a0df383c1b88de09f6b03d47da80f0a0db078c037506b8d321a5c280506988c6185c34d506789260ca43645065828a0e5c1ce804700a600d2831c9c1137e0ad44e14d2d83ce34b2830c1eb2045417e040803917da03a278fc6891e3d34b60ee81e31a5929c65c883671705030e0568a70817f030c05f8034a0bb00f4037505b875e01ea82cc4ef09d630423fbce370e5a0ee43fb4fd3846230ea71ac0c900692fb63a3872700dd29c630f824c94df2fb42778c32866f0c240c0833694db0ebc03e499b8236266a405c6031fa51c7638e880a90031e044004a2f8a6615242a68a2e94d70e6c1c889ad8c5a18ac2dc49a5809202c24cdc9ad134a0af44d347c99c6a1f2231ac99b0c6a29ac207840914dd29ae536841b14e118d62108635082a29aa82bd05720b2153429f8a2aa0b3415c51885471509415e2a4854f0a8628a282acf2700c1414e1ec904aa0a315941d68718a09f1fac0384fe19fc21c9a826c43501c9412e76990499c96116a823c43508b91df602a835e88eb10bc1d5877c88df11bc1c48474a0771c8c396903b00d941163a881349ddb3bb41c150438d521212820c3d9094940fe76083c48477037411d80b0a07b1ca4399806f2077000403c50398ace074281bc03d00d90cde13d8336a06b1b2436182570b3b178c32045958b2a0e2c2ce50338326147a72bc651091a395a818c44d01e539d62468e570be6386a0c6c0351daa06341374337834a39d419b502f862a1aaa816c0550f4540ae32886f90d3540a61738344a04f0bd476450258c323b22811c5710b31408632886c6895310bc254501f88820f041d0501d8076406e0f2806ea03300040364e278d6e389a80bc3cf1f1940563af87769f9f3f3c6f850138736165a808c1f31c75403e2668f40a01b111c07a4f4187823d02805c7650e46018c2b381e10efa01bc21680051fb203d2804c72303c201c222cc3831c9211627c5c6290ab5194e2ce85970ca63e2a803c1e51ac53d7603181d9027e3d727e4c7170e493b76252842f1f91026676e80989e7f043479f87aca00b1cd43da5003821a01e2800c7c501ed056e09f815a9fff3b040364ffd9d8201ba7fdc34f09ba136c01a836306c20ef47574edf81ba3b7a7fcc4cd08e13fde28b826e9feb0a2406f4ff38e5a3f8a7f8c44d02513fbe21680f49fdb15c42df4feb8e6a1eaa7efc61d1fbd3fa67bd84829fcf010c27783569fcb10d47864fe3809e0ed403c4fe19c923c327efc16f04913f7624183ef06bd3f6e2b381cc9fb30a5c0e84fd781ea3e740784fd58cca130c2304fd384f2188a7e8c0810fd90c8e32d83230d893f3e19080f49f9b1ea43394fcb821204d27d1c11909563e8a7e4ce4907053f1e6658fb70e6a1f0a7a7c10900f935866b0807c9e1b0f547864f23831e137c0a54c5981be01820dec1bd18b1369e1db87189b4b0a241254da386aa24626d0c02f00fe05e411680929b270f7c7c64cff881204d2665c4ab1e9d324607d808501e930161d080f50cba0aaa5a3c087168b0fcc1e7480580fe003c05b822d02b9))) (q (q (ReplayFast.packedGroup 6 0x2152179c131117a04ac1cf838d05e60f9c2cb864517fe07946c7464583b2076c61c43e785e604c400c802b033205dc45e812b073e0e342cb82e285e704c41cf838d0b2e257413e896102561bc437186ef0dae245c4b2894712d2395c328893920d2101c494427d826222f4095839f071a00ac00c8f7702f625742cb827d12ca44643068e41122e0a4445088af05c61b7c37a8969128e1de4328902b0d3a119c17c42e39ab634bc0f08bf084fb0e341cf81310b2e257445e812b072a160c13e82e31142085c1068555122e23544ac85bd0dd6169c70c42e384fa149c09888bd12ba160c0958f7711da181c163838d073e165c015801902f609d445782351ab61ddc375875f122e067c107818111a909f609888bd12ba160c1c6839f0b2e00ac00c812b1eee05ec1f685e71142245c45786eb1ab504c60958215122e04c44b290fd120a09f415982b5222e23b442a81eb1eee186481383e72226258213ec215122e082446a83090426228413d895d025609f417989610a961bc419a82e30f1a15f43ae912a85e709f40988965042a245c10988a104f6257410488d5025600ac00c860d1eee18f40bc852703e215f417186df0dea25a44a38e6d08ce2152171c309066a359462e878f03f61f8c2ea427d8262259417b88548263085448b820911aa0c2410988a104f62574095839f071a198c375859302620cd43c687890f161dd43fa880d0f5244c4765896112d23ddc3bc88ed21fe181c0f88237011e2f02098c39f071a198c2c98215122e084c450827b12ba082446a812b05660ae4161890511da1de47bb896912c23b2c86c912a82571b34893812b120a1de44b4813121fa259410982150412228448b88d512ba1c3413d8181061a3b2c40988170eba1e4489682b303e244840a68527033d04c60958905026239fc48b88bd21ae23540358e5f12ca0b14763888d0ef225a4366827d11da09cc19a895d0f122034765427d825624140358131055e178c72d82571cfe22f4015801904fa05dc1244131826204ac48282db10a909f6095890505ba25943bc8969224e0e7c1ca820d12ba16fc38688d50b06184c87485ab1b1a30dc0da81d91ab104c609589050ef225a41a08917061a0acc36688ed04e60cd43c4880d026208344ae88d51d96259417188548263245c3bc8969061a1b344768273066a1e343ba806b114222bc11a860712ca1954158831f043104ae09589170682449c09589170262085445e802b0032085c107817712ba235488e81c521cd04c60958917042a04ac48b91270682349410788d48257449c179812b026209f441288ed04e622f415b83070d9a1914096888321ee38a213ec02b00320bcc095817b11da22f489386cd04fa1914441899d151222bc02f88a0951301ac5d6499d80d6267454481e1198204346274a8980d631240868cba933b01ac0f281d918aa04346634131928e04ac47682f3117a449c3668645025e04c4441827d1049191645e9115200d09f613982b7060e01ac7678ebb08ee3c4c06088d500be037c09088a1011e0ca428781810c8a25a2095c2f3117a0adc18391270d9a01ac13e8a89114209ec19a87890f1620343d48d05128e2f3c4418ecf08ee43bc4b4812b065224e4090840f133a20925e7c947025e0adc5e78855128e0adc19686cd05ea25943268e2b1252187c057824d05161c4a682c2b70d9a01ac42a90ed12ca19344ae85831a0a1154339810307ae02bc4944e299d2e3b3c87a8968951309f4179832d052e2a244a3805f104a10a420f841312c224a449c86130e0643941e38e6305fe03fc1f14a89850e105c21289290186209213ec2f3003200ac0bb827d117a0adc18386cd12ba0cd43c48781101a38a44a381b5151138a610688d5221638a44b4864d0df2259213ec27f04fa25844128613036a2a2a179c95d224e449481291290f1a1d7417981f1029a43fc10982091142235413d81812256067c4b0852721c10bce8939125204a44a43c687750fea1d7417989650c9a1e2c3d4832d052e1b3403582130412228446a827b030244c44b086fd128e38ac49486112266149c87488ed05fa181c11b8675011e115408151338eba0692898c5ff0a96188a179c6cd0dee258413f912b05e623b4405854b04262282895c1f1029a084c10488a111aa152c891c181033d409615982b9056a259447688550df21bdc812894722462582894c3070d9a44b2892c9692252205c3c88855060e1b348958947224a259415c912ca25f181c11b512d84260cd413d88a0a24b0bdc2339124a2570cb489384a30e1e0bdc0f8912521fe11a4812892908362092894d10b04122352893c39f071a164c347868d224b01ac0828854a247109c412512180d6396c15782570bc6190a88fc60304694476142911b8c32092288cc705051e390288bc2b511da18648728961056a23b442a824f204a02bc889c825084224a2803c02b003205ec5e5802b003222f40bd91129a4b23b40158019117a05ec0e282bb1a4a401c5f950e792ca160c15f8d629a0b160c375867699e3029c06f4bcf979e34140f08cf09783241415988ed00d6259417e86070c9a439a322c78d0f121dd43ae880d046e069487786030a4e1b343228960975b2eb40868bc0a22b44540f28cfb83b233ea88acbcd17bb076c5ee4f1380d63c4a889ccef19cf07846734a898846) (ReplayFast.packedGroup 6 0x1a3c8104b498c5a3e2a5a0c9a104312ce630a85048397072c1b88ace9667030406f4b2f89ca198c2ca45ad847e05d21bdc37b0b592c9e0648c548bdb17b47fd4b2580763d7258fc0671ca9135e74c84d690070ebc4014b1b83f634d2039c43b00e52c560208fbe9623018c718402583d60092093c279024d0df637191308027004c1be423b808a08ea583c1e71dfd2bee142902895f30c940944aeb80ae3d3226cc1eb1e910d361a684d895cf010476844e189c215ea571c31b20f106162948184952701148504a91808e428a51bc1ed21b9259617390de8f470ba488e47958e063af2061c28901850b3e30c9026844718bc75742218c1e3a7210dc3930b31072e10d821f0442088c0e585630ae225945798c5d059d072e0e587338d320e8c0f6859884471e8c10d8b9f06e62e1a10ec56b03a1086e0e58065043607b457583930ae21ccc34c80250b2a1394583804b009e28dc10e8af915222c44111879515c528de0328aeb0e66072c583804f009615c41c9821b15262bec592822315ce1e561b0879501fa2ffa10ec03d0442087451b4b07869230e2579c71b0e5240da575c1cb03da0b2c399c7a3007a088410e8b2f0e66139427d8b1b146f076471647338f46072c0f681c10b2a1a543478b8706ce2dec02a87950ac2070c32042cb8746434a111c223043e34ba164cf2902e9072e1658733007a072c0ea81eb05922c7c13e87331a4a1d5c38d8a3712ca2bac5998c4f160d2bae2b58aea946f0e8c2b88af3189e2b8c51b8b1095e72bcc5c08a3780d6111c22242c98f462e7c58d8d01189d072e16483a305961ccc692821b043e2c7c51b81cb162a25942b883bf20c239144d686930d0213dc1d98f4500d62b9c15781dd11652c5601e821f04420b3c0ee8aef8ad601bc71e81d0859f2ccc1b98b26839700f410f8221043a2c940ee806f0e521c6c3c281cb03f625948308663059d28de1648b1f07460b2c3998d25007a087c1108a3716222b8c583806b088e07747a2806f12ca1ca42b590aa946f00f40f18b49146e01bc2728b330e5239145f842c985961ccc3d18b9f0f4600f410f8221043a28dc58d81b3165e077403787290e361e140e581f304320cb41644a3789da2d22165cb1f1a4a070451b81d503d62d041658aee95e307ec08c8d3495df2bc45b98b15164e40b43ca896501f602141dd8f811cc21c6c084903c85970d2401e80650446088403787210e2a012c3998b391692139439187af0f4a1ca43c2871b1a4a157431682cb069e40b43ca85110a2e2594022814b1f022b9c0358ecc85970ebc1d1821b043e088410e8aef164a072c0e88f3300ea0e042b189650b263ecc331868d16fe0b2c5c284b3090a1b7c1e24a37963e1ccc692821d1682009451b8af116e62c5422380550f2a078c07d81c31f5609244df40258382011c27d81770b2a1a340128d6595c2018251bcb1f03822d043998a3716712fc638d8f8112c92ce601e8b0716220774816806f12ca1ca42b5871b15d528de1d18733007a08740f18b4900de13943948e450b2a158438d89650d1a43946b28b390b9628da5a4c03d17e12d063d18371170d2c7e1a48065009e30e2575c21f044207740e84733963e1e8c5a48d2515d6111c03583a3043e08841b48b411e8a25941dd856b03f6074c38d87330f2a03ec7a78df09acb087c11085971c8a158c62e89649ab70c846acc0c102513496111821f1a4a34be08690371d5a038a692c34900ca088c10f8221187240dc39487210e3638dc07180e900ea0e040e98afa979f07b45e74ae19d7a15823cacae107b600f4111821d0f2a40da570c37115c1341634c89609a0300f47a94cc7885e120a660c10901ed15ee32e857a99773f8481b4cb38e421e942424aff8b5612122d6c42f094e168c2d6909b1d4e12123d1c7a312ca087c110837115fe40dc39487270e3639247868381164e31760fd81d298ab03141fa8f10989f00f4110821d09da078c0ae4c498c3a14023d1c3710692019461c804b009e2dcc3d18375171530e61118221007a3f2481b4c379d3616e25cbc047221925964b28b9697ff0d7c022834f00d602142238e6101ea00d40658321216a063c0e1826e97e3078c7a98a88979f070410c4bc1809242925d6c03d1f2a3b4a5b6c4bf07892a26110821d007605723cac7950e492676260845a92d303ec772496586e22db24b0c44701fa11ca4aec0090e9e1ce404a495987b63f9a4a3c4fb02ed24e62858ef909311fd63fa8dac925314942ae491785261902482d0c51d8201c2476c4c721852356062835e917b0ef41d048af8eaa1d9a450c3d509492236050803491073ddc2b04855885e1172412c3511ded204e1dc8fdc8feb0dc46cf478f82320ee4255842f215d170607980f7010a041a170c2e11edd16ee2e083930b75049e88f812710151dde04280ee8ebf0d3c02c8ef08c8b031406f44d78d921dec18e82fe87cf32cc08d8d0085e7193433a42e38c3e02b46d242dd814e43520c2c1850b4e135a13ec72900dd04c671e8fda82570e7c1c6802b00320e540958131117a09f44b082f31142085c106891712ba165c46a86f107ce0714322890505c61de40bd89690b7e0b742d589650b0638621f3c27d12c20bcc4508217122e2574378838d073e04c42cb88bd025600ac00c8bff1b1e079c2c181e51aca2594171817b05ea)) (q (ReplayFast.packedGroup 6 0x1a342ca518b82223f4421d918a8fdb12d43f651bd852e03da8ddc4cb0b960f128dbc1d7236d46e60428fbea36f0a648cb51b58cce46028d9c00f03a546c63378460a35f369c3dc8854a35b1d940028fdaa35744ac6c851a7a34e3f4270cc36d1b892a7654e87268fdb10ec0888063076e1fb403680110e421c8c3d28e190f5e12142d08c5ca0db00ec83651a3a34637028d4c2fb05f21a6408151a789061d2c3e551a589960f12859cb1f0f7118862b590b30c41466e1c983851f0546568cd919517c5466e0f2919aa3470db46da51a19162054c45f519f807e467251aca351446054c520519d8462024a1ffc0c507fd466e0ed8bf4a3330db46045197827e08728cac1e11a4d464e2698a789d833b0484b5191898e425a8c7d18f03c60774693518f9a6207646ae518d84620572893c03b0072321a716c2311c591f4e3e99126a28b077c8a24e879d0e038a54ece49208122be02181db115d2a6e54e8a9b04dd2ce61a983870732166459c85969807011c8ab4bf797ee075c601518b8e861f1c24251899536075c54f51878f320d5a5ddc3d517752dfe1818b7f02052cde59b81d9163944361ea8ccaa1ff35f40ec8d4ea07f1a648864e71a1fe1c921fdc48f07f51a5e71e86208d0b1a1434b41ab81fa06aa67dccfb03ca078469449c38bd639c24dfc9bf1cb6418a4dfc9bf01ea270c3e282c3139d34b681f806e960f2c1c69649c79392268c23d89c69bd70dc46f540e781c6039c0079185870207428c1c333099204da8c0c333059941367f08eae9d373fc407a4d3785e202d2696cd2d1a6d1fbe08687ef2099064674d81bc831b06340c8826ea2ff0774629517d84b2095c101517b81d2003c0e84aef827e2bba254c66909512b361d18c9112d20c845665179822231028bbc11d04dd2b3671882ab0f8a15d42c94acb95962b342fe517583da421a8b9c39b08e544962b591249ac719a42304d379a6e07646b151718a0a39126a5c11d22e133ee6bc81d91a9533be67d8ceea2e3047c137516f89f644aa6c4c67b0bf9355e6ab81d91b1145b634c83a30b3545ae0ec8cf6a2d335340ec8d7a8bdf17bc1f15043877610ec08d9042a2cf04647f15165998204ca8b1c31d0b7d45861908128a2bf19f4387515383fe454a8aec2931665456e07c8df0a2b318b4314855ea24b00f48925157844a08a40b9515582123f8a8a9c20104dd4546247835e9d9f08fc767514f9c82190430884729f3b25a46488f9d1e2143d611290f4a29b012411f912b178200bc0a38e59016d452e0f480fd1d5e39828a4c1e91781451e1a08f76a28b0a6481c800f01c5450e3818f769ee70d0410c48af89de3dcc457815aa283198c17d4d9f83d2367a89fc4e5225544f61b883691bcd44ee0f48218a2730da46f751378f361cf404e4f878c3a36927a8c06308763d447c3513580aa0d8a898cfbd07ee0d924d2c23f134944b60f08c8c803b00bc00e80b6934b26945e0512b83d216b270ac6671c2944a61b8837506d237a2388c6290c561c42893c5650b8a161a892c3bb224307ec3f5c7eb00dd447e22780f6a23b0dc41b48c6ea22f444c30a8560a22b0f546bd45bb84021ae42dd51138ac2157c26d8506a1f30a6487c8f5aa21b111c07e84709de308fc7784f1181f63c426d6cdad1eb5442e6a8902d1a9143fe3cc895899ff100c67f4099801e04f404c485589562152844c29921f11fb684487ec8ad30d4c0a38034887315a421c8718a1fb111c07b50f78c2a141a873c3ad21cd16de2db8496a1eb0a141374a6b94d63b8a877c36919b143b60058fda9b5b0edc6d650e98b6e156a873c5650b61437e4cf82b088b70f7422d50dd87fa128286cc62f0c56126a86bc10912d1435630d83e2a127424c67b49a5805e2692869c3db1f7542be06c813aa14b0c743644f018cfa1a2478050a38cba0aba850c2991b192d165a285fca133051c2714da780d2369a834c29913b93fe62208ff8a0531af43304f9581ba3e52813ce491fc940963b28fdaa00f1fe43114ffb844a08a40bc4ff7800641327f4c04501b6020c0594fe1836e06a41374fc987c217f27dfc0f901e93ece060826e9f2b08f44d24f8b81b6020c0674f7f900e19d27b9c56703b63cea7aec1c31fee0d8277fc047036e3bfa7a9c02f02e537ae1b48dea9e9f0da460c4f4d886a116a7a4c36916e93ca611f82fa9e27003c04d41ab81820224730417d835605f2788c44708e53bfe11e81728907044421d84829def019c21d8f511fa13bc604280f913493b9621784ab1fd136b60338dac97e311345f84ed1847e037a767c29706013b361b88ec786ea307a648c44719213aee2618171866604da0b2c17102c93abe00d8f729d4f0894114817a9d3b06c411e81749d3707740f18d2a9d2f041c5f881049caf0e241cd85989cab0f1c1f14aef807a0a645774e3183da1a642ca4e2b8c5a0d92310c13f0c4138a61d18f7e84370e1410d4e19875636b621d87189b4f10bc2b58da69b3f06c45ff4d8f886a10bc66d4d8d887604440734d35844a089c1804d2f8456089c07a40c7818e03044d24d258c360fa2680c08501f2012411f80b6889f11442274c5d896a426262ac7af2135313e81f806c9873007c019817297ff08e40ba4bf1810a03da5cfc61d04912e1e2698470970b18bc065826e9703178c2f8850496ff0bec075830296f7) (ReplayFast.packedGroup 6 0xee4032872d0e3200347db4ad98b8a439a56bc0551eb92b161dd810d163e1c84036800100063e9a560c36d1b212afe08688ec93bb1ebc4ee87ac957b41f46cb4abb89e638a2271c1470a32138a55ccb151f2640da55ac1e12241015e02b808906be032c7304aaf955e30341ec8bb6955f0f6c5dd4a8f951a297c532ca8d151d29865328a5f151a2982532c6d70dbe1b445324a8f8dd62a3a546c6f10db62a32530c6d70d9e2982546c6e715192a9601e8aae94df2a945374aafa30e01ba3cfc03d0f3e0d5a552c4e909da2fba54fc4b121852a7639d8b1495372a7476949a39346354254ccccb1f8e1f0c0008f4a952f11447df4a95822223b47838fd094233a2c7694a0f9d2e40c245ec44d00d60d3c45e4a079702164a4eec7430e5a1fba3d5c74b0f55269e347902293470dc46a044df831e137c2904877821a3f8a2fdc0710e521c9c24f8e491db6162a2f7c28f0c1e1c2432045e9851a19120d1c235202a068a2f0c21b0b7d0f261f280851f2a01ac2f085e9133e011c79383c9015a036c1378fe1028a05e401a861b10490f261f28085133e3e3c77883e3079241fa2f0c5e10bdd17a62fd85e907c51b665038a030db227d2160d0630582274c15b89d485830b0415d89dc90eb276415d89de89c715cc271486fa04a1cba436c1e12249193e2208f411d561e4a1e6c0471f42018214ec64f053903261d1868d204502361e680c901191db630886408e971d2c3b6917a90d701d45ac4855863a0c5c330480387823bea3a6c1eb036a13ec0ba45f98f5e1eb4391872d10050f4e7818136844f0f4c3c341c9857a40e203acafd039221bc79c807503aa300c1138b1d03c22c22113c1e5166d01e63d7903b0f5901d679c807500e20ebc08687210e5a01e402580710e4e1d44263837106ee04d4068885516ca01147e2407586da3ce403a8721044e01ac0368071006e00ec0ea822918062c4a113caf7203a2b9460181d500e101d61d7872d0ec617e403a8079021221b203acf39001621ac084811900ea089c3a68ae903c23f6a435cf3910d621b655e8227844e08ac87e486b8002097c13182270242324403687270ea20dc442ac8ed15bd1d36113822b15ee479c5d445f99fe617e41b88b688bf33ce41d7837115da2d7c03591eb15be42742e785c516ca40b45b74383807e4632130c7ad212d072657e826104be09541318227044a2154070812110da2a5454d83af021a07241d1838303da1a6417d832d06822ae426581370e9a1cb42fc438381c2089c54f829910ea269c08091eb1fe507265b08a99021a0ebc12f825504c6098454d80e1044e2abc26081c907060a6454f81ed10d6268c08191eb06da2a921c1ca0f134e07b408241c9886a043412f825504c6098454d8067044e46240e490a910ee1d1c3988383038e01f20e4c1d5086a043411382250392071458f90a70f720cb48a0845c90db21b4437c371158921b654b825f04c6038409083af021a21b40ea81ed00e21c843968e3700fa3f8c03c800901c621bc0fd8299169a2d0c8168377169521b6436886f86e22c82436cc03021a0ebc0708227044a2ad439087270e5a38dc3a8807d00f207cc025800910de038c0e2886d13463b54022810123520cb409b83c314212ad6769806d00e200ec0ee8add16162ac607f8d34952f2a5c1d78ab10002000c01e8fa716bd2ac608683af1f6201b4390872d1c6e1fbc03e8b3116fa07ec5d2902d06ee2e8254bcac115ae130421a8a9707aa2b1254bd08503aa07646018abe90ab2bf455d91e31fe22a5c55e8ed30e4e3924084808f044e08ac69780f7020e11340f68ab115ae2b6455a8854956310b408c8b9d09822ad422e4a978212089c1158a95152e046407b844d15613fc67f88f38956b198c72b45f984be09541318261153617e42f4807d1fc607ec5528ab5180640b48b84ff1a3ee2aea697c25f04c6089c11580ef1fe234ba8f1cafd15762af48f180fd23e20dc48fa51f79da61c9c3a888eca3eb2b145508b2116de2cf41d7803903f615ac0ee87eaa3e7077489251f1888e01ac8f68ff386e20db45a84b6183d6300a55ec37115d92aee55d8abd06e22b7a55ec37115422bb45b0806b23d62af45a88acb9fe61c8255ec07100da075401d8c0306da2c4a55dcac50bf217d42f485fb15762af4022806b06ce08a45654b61844e08ac084810d02322bb48f38b60a3df043409a4afd86e22bf2601c1b3180534d634c8d34a3db0e8c7a25027a04e1c9a79cc371154108a6114822b069e3ce28f5c34f045208ac0228f38a3d309cc73bc2b51cee143a8f3c44d01ed27a64f482bd13b9479607e91e28f13181c326878d0f121dd43c08237053e023c0708102a3c7111c69751e183da06d427d909105ea05d2329c3a30ca61a4c2ca51df83d21a648484e2989f238a28eec1b503d613ec84881750ac21a4c72851db84b209941a251d987ee0fcc28885171e3d475e3909036a3ab1d3409a4fbf810a0a947df51d388561b9c09d51d18cfe47328e7c2991ad14736389870f0c761aec137515f867a190278fc9a1099a3c7c2fe86b322bd3ca60f48f28a397079c70a51c98c3a17f28e3c135198e1e943a64e719ce23b4a8e2c109056a04ca858ce4b08c1148e29190b10a1205da8e1c39108e545be0da916ea30f461c39251c18e363f6a84ec4c1213940fe1d1903ea37f)))) (q (q (ReplayFast.packedGroup 6 0x212420c884e85bb05140bb42c98142037a077c21501de0b7416482e31092122c42d8837073e0e3454085991d12218a245d119083a217a1e7c3bb0aca2ad20c4c38b22e503be077861d05c6062412380a70c2618641e782c9042e08542b089a30b2a11b44fe89cb120e3a24500446d8916273c4e289cd0afe11b2245c151137226cc2c0846d86aa37620d7c1af0ac1062607782451fe903be10a83cf0512092c16480ef19223b2412482e301422a0c23681890366089429185f3172e005c0a281471456083c89485090c5e26841d9848b216a16fc1c585791e1d122e796848b09a5142689a835f077e14222f9c2890492092c05085f288db0a2436c81b3014208948ac856109ea0ecc02d8165071e0e1c41290cf08da11cc38386510942134a36cc64122321c242374189859203bc1e782890492009476481eb0496324429183a30512092412580a1004a06242f9c05b141a05920c4c1eb172e3d5c7b590b5225103be144824b01423b2412483cf059203bc57190790eee0c7418c81891eee1b640f5805b09aa27e428f8523141a22342ca90131eae1a7c24e85f30aea386c2df89a91c2e30bc63e8ce31c26361c2b58ac4941b0d3c89449f989f6158236ccec920f20a241248f7703120c741e786d9141a27e46ee816f0ac128363508a0c8db31a8476490791eee0c7451784d50db128be35087f5042a0dc47078dfd1be230924fcc6a113f228365068a2d945a3c6c5724a2d8cd2199c6e64a0d940a282436b8a0c93f31a843fa8dd11bc237c460b46d98db2178437486d113f5178650486ef13f115160ee81e71ae1147e65c8cf917b6340c14c851e83130a240d9824881df0a2412481b306760a2412580a11d920f3c16480d1031218bc316915917462c1489a80ef15b62acc5c184bd15ea3ec40018f0883130a241248225134205141258ec905c6016c0c490cf0a77212c202884c8a4736646b78c1117e6147e0ee89c0879f149c8708289042e0f3c125861d20ad0f3e2a28245079e085c29383ff1d02415a1e7c21505120f3c12587e50c3a16521e7c217014e415c29183cf07ff14ec51785370a9e28b21e7c54509ee02ac12280a1041e149c1718225079e0ffc3af851e8a47217c2a7883287ff146c2b883bf145616fa1e7c62d09ee083c10a85231cf215c4132907910060ffc83283cf0bfa19ec35885e0950b166472b901695070c6c5134a819d86218a518c3cf0cc217f2515c62b063a43d229dca2f150e14ec5184a2781de04824f8c0a7020d278608390fd02011a9660081df17e917960f38f248a8b15143528289173e04ac87289f08a8b1a941238289173e04ac1cf8395049217948728527044a15141058e2522c638722a2c0a710be151441946a5851243945cf86a520ae0a2412485e5048e43945cf852713c214ce4f885331502152454145338a6e14cc54249f18a5a14fc2a18a8693c30174290834f1e460622352c24701560a245cf90e501420b243d186a5030e06542f540ef9d3603ba483ca0113c20afc4e54195831e0652352c21707320e1c2c982150d4a27c448388bf12ce0afc58349f18a8a14f445346a5915225d42a0896285930a2418b82c91b4209222f5ca271c3e2a145158a82832b06540c442c9862e0a2411282ab0bd63c9c1078e7f05120c5c15589c31c5227c472d80ed0bc6092c055875f044a17ac7f0865d0be21ff43e286a50312065c144838f044a41e417185bf0a3a0b24094870b091e39da164cfe10aa208541644e898b062b9273bc84d1096101c4304e299b423b226f8c1e70cde273a5c9c1e70cde17ea4f8ce29062e27c46f88e5a93e30e441cb8b92935326a44f889ef08fe27ea4f8c47d08f627c24d4c9ab135211e44d74e2985120c5c1258da18bc60aaa6cbc9c9139e115c4e246a5828a1a92446c165173d0626055888c830f06240c34aff821a1fdc8ea47c7823210bc1d784c10e5e1ebc3e3807d15fe43124aec1191f82257454f4b9387122e4a6c4c63d1c9e18342c94187830e00d26a8c4dd0069195e32b86c29a830d246d34d3587ba412a62ec6bb064a1272301c603101630167e687f282bf057c7c6868709f216520afc5970b3213e42798d8882b3057c0028158980713bc2758dca97e735bc14c8cd297df13740a54be18bc617c42834bbb8bee17941f14a2b8a6a28aa514c119021a338a513ca27177628a42958a2c9777151429c8a80944f152c298853d144d0f9e1f38c429753169440a4ba58b3e38825d0c27f0c0639da5cec5ab102b1aac2ec87e310292e4e72d82ab010a11445894adf87722b7a02bc969192203ec02b916084c341441304b818fee475a3e9c7d3212d20060ed8f328f9f046454f46798f9e1f8214fc64d0ce6200414f46778be217cc200826b0a49177633b85dd0cf1059e0b390e496fb180c74f880a951b0cd4749880a94bf298452f8a8d14c52c1e5728b0717c2076c5f94b6f9f6e401462e4b5f80aa01825a6c4ef134529863538a6089c713dc2714b4b810a3f3a14ec31105392d1e2248b46968700f48934a6b878229aa59bc0511f152cc60f5909086fb0a0c1be4af981822be2580c07516012c7e03a8b92963b03fc8634b1380d63012585c0691e6d2c267fd9094900b000c4024afd8036368257bc4bd21092bb60428fcf07912ba6744903695cb41d40de4adf9fba1e3c390901895bb) (q (ReplayFast.packedGroup 6 0x92e12c824b1521361e5f48e790b710ffe316862907fd355e3828a809aa3112c84f4ca587b6329205ac3531aa102ce05a80b321c934de28281eb0a0134b6328860d0dee1a72690c55121c134767498308995744b46554d0399ee078468e4cf99dfe00bc7ca4cefa00e069a673c1e11e864342671c0c50182128265cc28d063229bc13780c5094132de303814f046a40548914cb585ce3a32641c6eb06690fee06583fa830b14a40c246799ef61212184c309066906162d381850cf2176263ec2210b2930ce1d590ca985b3ef41b24c2984ee44ba601cc8306e23202304c60902a6068a0c9c62d032609ba5f4c5b9032616fa26fc4df0a420d4c01a47c786e2307a2d1c42f075e019426087c708ea168c2d0873580fa1cd424249dd875e27741e24bdd8612060413d871e97b715c42dc4bcd8986358a5e5cdcd180634f25a6c67b0b25056e021815a89d313a45a64ba78c9a180a4dec69905962acc4de43cb87960d7a5d1c3af1a592e7e53a8a770dce295a5ccc51921312e4612d825702512e3634c89bc816734dc0594b8388821334327846a96fb2c842cc4b6d8ace076c2c34b47858623ca59ac27916f92ca648b80608d0f19ec343882496431a0c34a8824963f18641254b17896e410a584c31b0251116621783b708b12c1e22680f0859315941d781e103f61fac002800105923f6a582c4e5172d2b8e13d833488af0bac1a2414988ae05245e64087810e2b8a57ac3f306c92b8e02480ff047e0f7c05b4ab599ee0dc46794ab387363eac6c9405980b2146c1b040bf817e037a3bbc777196916262b381df0b112aa61a0870c954315c43994a8f89ca38c2542c571099e200c26a4a838dee4082540c28f0c7d29ce14787090ed929be1928fb294d3181c16182349463184448b42a98c263942075c0eb055128ae309828b049903360668e349413195c74c859894070eb42e58b6c940302cc05a823f020927f62c981eb0a0927ce23283e293df06d40ba452380ea27bc5b08b1f10d6148c5688aa910da2ca24f7c52310d601d45688aa9162e2ca44f6c1d9224926ee03a8aa8937307ec4d4c03b03b21faa291c86b00ea2e6429189a893670f5475449a986ea2e32291d02d1e91137621784a7211d136e5308a8f14d1122e55081e116411226002806e85a712ac66342c99c66416a0c7c53712c5062625f84c31a11061e4f589ef080e27da077c0ef1376153450140ef8a9e15244dc405d81de0a24768805c81870d441c3847107d502ae05589f7091627d2055c0ab14121ba450140ab8dde148a050c66110490176144805d1cde028405580c300be0b2430e80ef05ca0ba411283390312157c8ac90f509123c9c0c78035030e0e342cc89ec831303bc16982e70512017473780a10592062402f8a83067218744d48053041e141426d84dd032d26a61738a2b21ea18bc31690d913520ffc5d3418980be0a2406f80ef05ce26cc17482e500ba18741648ab3047e13540c482cb13db444c28149cf870e166428349bd83120b2a4d9c34101dd1226867848891072f0c1b88bc48db3187428346c7863a1b1a244c353070e2a14283424380822b9c1ee913680bb2acc02e41a9808e06a20b0c72d0e6d017602e80ef02c22a0417382e900be090c4f683411eee1b6424490571865122602f9057186a199450042439fea03bc11f805f00ba058454082e505ce0ba42448be31826416436c824289132a040778ff5047e05842448a6e8db327f444142439b2e0544121448980be0b242b0405d82c201745408c290912058402e80ef068230b426a8bd71836132c2e88a7289133fd4077823f02c20174540846d985230342778be882c30a2406f805f01de08fc24482c915020b9417382e90512089419c816120ae268c23689ca89130b2454080ef05ce0a247fa80ab047e085c4e786d903ca078424446d985ce273c112833902c2355a2f4c03913e512261728225067205844d182dd166a43d222bccef03ca339a164d14701dd090e4de89b508ae26ca0cac10d00f1061e1cf90bc82c31584712855880bb0a245598ff501de0b9c12186d900ba017c2b0414997ba2f2a02ec28905920a2407782e905ce2ad4559816100ba18bc86785e90156061c169824321c239d40c4822506820ce426990f5029212240ca86610bfa2d1c2f585f680bb03bc17482e7156a2acc43182d300ba18ac571838914622a0c2504ae381de0ba455a8ab305ce11cc2208a3095b72e441b88b6694630d04269405d81de2ad402e831d05ce0a243808f77044a06b479382e91566218c1af90570bef44a48d1405d81de0a2402e824301bd017607782e905ce2acc0b0818905ca0b4c14482251462017412680ab067205261a9822521ea3c9c0a48034830f061c19c90f482c30e3456d405d8be20d4c2fb80471612058402e8adb873a11ca518c3b3146106a60d482dc956b03bc17382e9156611ba0b0c387071a0176023805d02c12ace14480ad01bd2a1e1dc8f50950303bc17282e90b2927ce7698f93013927b650089ed08ae27ca517c9eb0c0227da502c5ab205d27f63848560936f26dc2a689fc93ff14fc2a389b8939f273c2a38f7c939f27fc2a789b6939b0dc46cc490799a60dc466e4863870a470a424c4ad1a411dde1b88cb68be70e141c4849c8bc3077487c42e385c6217a291c6e51409122e37185e085c7) (ReplayFast.packedGroup 6 0x147413e8397006239fc29c8e771676082c4be890f0a6236646ed82bb17e6169c43388f901ee23841928afa84171b5c4fe890b0416148446e4b3b92de1b5c4b949fd8dae169445485351bb514e65a080bb014a143473f8399070e166432a834f06a614744ba896d12f2242436d891d0a42083c46d4521838a16bc6b9450d86a634dc2c8860f1da10b466ed8d6f03f6319a102c8db11ba1b8c46f40a584fa02ec5a08399070e0e3c1a789ad0a7214345b280a51b0e12fc5a340a5840a02ec29c850d16ca0d3c6da827d1b320e3c1cc89ad072e0e1c1a9802d0062165c7b88f6b0b26075488d89a30cc630443d1906d0e521c843c2872d05a208c464e80a50a4209943e28e9f059a2fcc07b915518cd02960ea8b4107320e3c61b85bd0b721f1410380a51d3e1bbc48f4205817614e42868b6504fa36641c78399135a2d041c38353005a0d3c12c85210b7a16e44fe8b3d097e3c7430c85971ed6081c10289a3052a1e8c59d823101ba327259ec399070e16641038e6e93fb0e641c38353104a19444fe85988a730e641c38d888a1b0e3c1cc89ad04fa0e1c286850b0b7a16e43fe85390a6a14c429489631152242c102820b2046231459e891e8a730e3c286850b04fa0e642dc87fd0b7a26b41c38975121214ac29c895f114e081410590231186247459ec4bf056e2cf2286c34f017609f4435850d071e0e644d68d951c3a12fc6c34e1d870e0d4c1cc834f0b2e387475190569b2b2d041cc8387168f3b442cc450d86a60d3c4ba896d1d46153c45344bf87320e1c1a9802d071e3c743288e9084fb02ec5a08399071e09f45b384bf135a2dc225fc34f16aa18b4170c50d0b8e25b2108c1d9174502ee5a08399070e136405d821104fb148c6e8421183da18a43158b0f042239fa12ece7712f225d436d891c84232c8c0ec8aa281772d041cc838f0176097413486290c562d744d68b710b9625e44ba86db068a247205dc0bb181602ec1cc838709b22d0413e8c010422164c170821512ee39bc48e90e5168d0b861cc838f0b96305410a8e6f0aa208242de421181762d0413e8c0107320e1c26c8be310d60d4c016838f1e3a164460684bf0f46172c60a82e1040e08447f690831cd90b866008be303aa0e641c78d95167608c45db80a50b7e0b841028e9f1132054c48c40a5872e007c01886510ffa3d1c74f80b7014a24526cacb411d0a439459fc6511ced2cee5a08e9b11c91e8e0ea8b4112be1e8c48e8b3b12ea1b6c4bc86510ffa3a1474f88f29677439430688f3104a195474f47a384221e8c38ac8a702a623ca13ec86b07320e1c26c83510b2e16647508655180209f44618909056e0aec48e87a311e509f61cc83870b320d442cb8ea10ca20e3c2e58c150b7e2f6c2a8820f1ced02ee4358399070e13645a08351071e09f40de80bb0b2e1664750918f0ca2230c77d85cb0aa216e46ce40bb837a0d3c6c883a907320e1c26c8d31007621ac1cb8353005a0e3c01881d51aba04fc05d86631e3a365403784bf0e521c9c38d8e4908ba411c1c08cc903a20a5c62b80f7009e04247d740bb9aba07541cc838709b234c4293859309ca04fc01d834f1b222cfc59d8063068e315c027806f1c5e1ca439087570e5a1c540ae8e3b1fc602ec13a81f503f21c7a13ec86b07320e1c26c8b4104fa34ec76a8399070e13641a9802d071e198c78e8d3d231e312c25f8399070e13641a78d39072e0e3c01880710e421c9c391872d1c921ebc71d8fe3208e280c0f98109197a35147d485be84fb00ec0f1827d16820e3c1c3886b06a60e640168edb1e3a06240f184d90f0a3c0c872860d104a19541688e9f09aa446448a4f0383822d041c7838710d60d4c1cc802d1db63c740c4866303c63bec2c884d512a625444a4889f0de241ca77dc399070e0d442cb8e7f0ca23a820c4c1891b7a132c6854edb87320e1c76ac5990b2613e45a0801f004e070410a8b291cdd21561cc8397051e21541a24ed1842a39be737897712ea1b9c48e4eab9d56254c4aa86e312a13b0e432885d0dc62182755ceab12ee1bbc4bd4eab8dd21b944ba4e9f96820ad445a89090dbe1bc4487910112150b463318b4111620b444798e9b8dbe1bc447c910111e93a4e3288e7712f21b6c4ba4e8991d61b8447c4e7f9192230c36b88c49cef39dc36f86f112f939e673c86df0dd625fa73cc9790daa25da052c0a51d2d39de49186d7123d39be73789210dc6247a737c6f10dd625ea728c6f112a538d608c8fae9c670a640734e29872e007c01891b901f20b6405b4e25803e009c7e2454d8a9a38ba70fc397071e433c2504e1b90b20d6c42648a58a4e0d4c70f88a50a82152c4ad8e1b12dd387e1a985310a6a14a44548e1b114538761cc838f0b7a25bc102854b1149386e3078d368317062c2924e1791ca0af447e4da39b462442709c46501520f92707ce0f056e0ae44634e0f916e0afc4904df19be222d4163890c9be30aec15e88c693bb13044ee4dd187320e1c0f68b7c99df0a0c6774b41869e2d0489c8dc696830d3c1b8836d1b752bae49088f7056a2432213c927126210361a8834f084e103440f907712490396007800b1c6e1cb407249e981b62baa0d6c1ad168127964f482b5058627926d0c06b088e47b26b1c4bf1ac5365e1158fb48f8f1f1c60846bf8d7e3fb2072c10d01c908ae115808b213d))) (q (q (ReplayFast.packedGroup 6 0x6240528b410066007c05981770d420bd417b87d502f61854749869a8fab029435082f716820dfc46286f1118505de0598b4102ab062473740b3853a05540bb846301660a4617890e48167118c05982910c82184449987d50c2224cc1a8834f167502ce47b80a50ee2259c1a8834f1156054c0598a3112662cee83b8b29880a250a059c351016609f630883e2816720b400f8031126602cc13e477186a61dc2231c01f004e118c534c2210c1e2ca2231c033003e3ddc0bc82910eda24cc23187d5883e20b2231c1b51ca505de019801f08c61f540bd8177103706d473d47d58066007c11087819eee05ca3b8c60f0a0d118e0aa88c7014a0dfa0aac29d014a2d0435081550dbe0bd417b8033003e183422e817b05f30dfc4614155853a029435082f505ee00cc00f860d08ba05ec34d8651119223e417c896b0b02055222ec3530a02141c2ab8c3885f31834052869b0ca225e214ec189014a2d04423846314d2218414e86ed0dc22194433860d0ca21a6a14eca6910c20a747bb883e853b214c534886108c6062442380a516820e641c3801f06a20e3c018822d04e62cf440d80b116762194350860d05660fac34d902b10963bf432a88670c16024475282f910861b7c64f8c9919021dc40ea84350f02117414e87c10ace1f5259dc189108e2cec5a04b3d94d221840c4884716821e544328b3b8dd62172534c189108e29a45a044638312211c5a0846310c229a6378885c88c706244238b4108c6214c37a885c88c7062442386c50f2a206c231884b072e0e1c1a8834f229e096c1fe840910991b165a08397070e007c1a8803110ca11cc373886114623ddc30889468a43102449f43a992ea25e43678976840f0e5c30880c2837f1ba44294189875202940c481bf042a230c1038d9506fd081e173885c837f06241d480a506a60d3c10a88c3041e236c10b88a7037e0a141a28265063a0c5c6c3897912121494290896c837f230c6ca88f3029e350c69881df1a4d062636280a516820e641c7886b17e626b40c4860d104a194410785be83131b145a080a517e60e3c1cc89ad10d60d4c1a881bf05de1a140c48b64837f2d040528bf31b0e0e3c1cc89ad10d61b141d4834504b606fc10385bf0ca21a7430a81ae837f0ea45a080a517e6361c1a281bf0d8a234c6ca911691a70ba472646c5814a2d04362828517e6361c1a282e71d863ddc362437fa32a0dfa362c6c5167a0ea45a088d30ba229a41758b3b1ad2076c69d8d95836a30e2534cb4111a6174436281bd0cce23dc4bd86d712fe08543fe8df091a708545a080a50d8a0ea459d8d7114d2234a6c3c399071e34de18c916294d300cc00f81bf067a05cc57281d71a85234e0528b4117e635c43628b3b071e0e6459e820f040a16fc0e2831d068a0b5c48586e312191b1659e832d014a2d0414786c517e634dc4698dc31a22132c53481f304020d1463480fd214e3352534c3a9014a0e641c7834f0b7a155473e8a6891a72d040528bf30ba2234a69bc399071e115c103916291a70e64019801f071e0d3c6b4820f042e16f40b98e7d1a7625bc0ed88908d8b234c59e459d851e0c742ce86c491a70a3c5a0818909aa234a5f9cbf30ba2170c6e24bf39b86172c6ef48d3814a2d044aa86d112ae0c741a2845705ae22ec48185831ae2071410788d282ab05546a14b478afe22fa59ecb4716820e5c1c38b3d1462219423986e916cb13544294b47814a2d041cb8387003e00c40588b3d10ca20fc40d86e910a629cc239884b012232643328c9e967b3b0c5a04b3b918e2ce646286e311852bee45d889f11a623ac65b895490b3124c3bd437f98260dfc6a143a9842a0ea40528b4110b2173657d85cd0ba2370257dcdd90ba6370a42cc8c30d4b366c35281e10a8a35721d4c0a516820ea442c82eb05de0b5c1738217041e090461c8afb1ae2350c4b78891112e07144494afb8b9a230c2c2c95f0b0a25da534cc39182635c46a1896f03b22242120c3530066007c2818501048205ca42cc3a9014a085c42e88350a6a15042a5885910ae21843078e80928f02c41f443a99a1e2d0426480a51bb22d046e08d6f069e36d41d485d1078a1ebc8048c1084a300cc00f8946834f06f48e78cce8343069c12881a092df46840a7815111dd256e4908b4106a20d3c737891d1cfa1ba4368891b122a248c1ad850d122522963fe890a8f471ff4471453d880e24da0b3c1670a791a5e20889128b2f0e641c385570b25151e1488e408a7b0e641c385570b2d14c620389108a5f0d4c1a7891b1d462262296c5470a9e258a295c353069e256c75188a28a1b12341fc44bf8c56194441242e184e629a20c7c52d031d09f60488c868417183c28240bb8a8625ba052c0bb04fa0294291834f06a614745a08399070e00b41c782e10416165c7b8859303d612fc286853112be14ac29789751ce6229a298c529114a14c473989628a1b07545a082e10a4636646ed8d6f134630443d185a70d2e41b225fc399070e02ec05285230416165c2c98b4106a60d3c28e896d12b612fc6ed85cb1b8112fe452853d1ce625ba105c399070e2d0405d80a50a1a166459c82e104fa0d4484f84bf04150b861a783530a3a2d545b382e116e1082e05d8b410a1a2ce410589fd8066007c73d8539844205ca105c399070e2d0405d80a50a1a166432a834f06a6) (ReplayFast.packedGroup 6 0x150429080a51eee06fc1aa88d7114622fc0a488ee837f226c46888b911ce052613a8cb681870be410b82f9037e1844540852714620a3c5a083a90aaa18a418e83450a4637441598353069e030c20a8149040e115c2fa845d0aba388c26186e91052229c46d8277196d05265a082f907521554147831d068a18a42918dd1037e28c43088a81018610542938353071e0e1c1598399072e007c0168031069e2c7405884570bea14a422e81490aba11b471184c3904609dc57d40c38c220e1c1cb82e705ca11c406185f5047e05243b8885308db1ba426184cb12be45a423641bf96820be414783a90aaa18a418e83450a463744019850d0ee207a41108bc10a52183c65a81bf10b914360528b4108c61ba42868926882b23ac37488f2830706040c188d885f302e45a08627082a02e41d4892305f2244c29084051221105605c8351069e105429a83f9122514d605c8411123d14c608d8776882b02e45a0891f0dca24541d48923091a244c2988415103914c605c83a912462d0448f86e5122a123448985351c2614c2313c9150dd224722fac8bb0dd2230a2aac9790dd2255a29ac0b9108d119622a83ea875311945a086a70a6a0ea2050c399072e09a418b80a08a8f10744bd45358dae1b444bd4465814a2d0429a85470a4215542fa85ef08c917d65a085470a421b4429a80a50bde118a2aac9330da224ba2a3c5470da21b4c4a8454792ee1b744aa453581722d0449086d1123902e65a080b90d4e39e2297c93308cb0d544b3421f891a062205cc0b90a5d06262088942817311944bf8b4106a60d441a785470442183c73e88ab1cd225c40c4897704f6060c48686270a6a0be448b821f060e250c41680b90e3d151e23280a51682259c0c4852106aa24ca290c01f06a200c451886110eda09f4145894688cb2d040c4852f08ca14845a086eb08c60292290cb410dd6183c48b8e79125e20a417c85208a8339f42de453992d60d5449a446586a2184413e86c507c509f61a8846504f914be5a0832d1cdd14361aa894888c7257c1aa892e85ef0a44297429d872e0e1c1a884730c220fa20c4c5410dd61bb44a84155872e00c407a885901e102ce30b835107c502960c48b41053a02cc0aa80a51cde119c17b8b4103120a740598155014a39bc37886f308ce254217bc55512a5068e1a98c48814b0bdc0aa80b3053a02945a081a308ce34b4148c5f50dea1b7c4ab41a38a1a0a440a68155014a2d041a98033003e0d3c7bb817908c6183c73e86eb0a0225b447988a70a4e060c13982c30c0e068a286cb4102aa06642a38e79052202cc14e84630dd61bb428642f782aa2d0417b8e7902aa2d0414e82f70522118c37686eb0a1a02ca294c033003e14e40bd429181660a74148852921ca03fc515452985220554059829d031202945a08e6f1682119c17a86191d1e14a2148c18916820a44737829102aa02cc14e8b4108ce155472889508aab1bd437989748a5314a44ab86db12a514a637986e112f90a4629482910a8f0a74059846702aa2d042a385548beb25e437089508aab229c37a889e85ef18a4059835306a21a1412a8e40852314a4306829d0166119c14884e502aa02945a085550bea2c3434e82f712dd1556306862906a60d4434288251a5a195474481531a620ad448186e1121d14a6294815501660a745a0855508ca24cc73c82f9165115565a0854192aa1bd44bb452982aa2d0437686eb01660a7473c850d92a20be4232848b927e1014497429182aa02cc14e8189014a2d041488e6f0ee2259c375895e85230d4c233829121ee2524379896285231dc44a486f512bd05de20e893282ab0624052835302aa05dc28387710c3614320bbc18912320554059829d031202945a0834f123a05dc4908e6f0afe36dc6a1848b1132054c0a888e5052222da245c189168215541f6417786a60d4423389150dba1bbc491891f0c5634b434282f716d2122c45b41558a5206240aa8919124202945a0834f123a39bc37486d10afe24544918db705f2244c2a08f7702ed1506019801f220514a6059829d0312119c2348915082e24420aac0b3053a06240528b4102aa14a423386150d3a2454328852f92461b7448e452983122d0400f802714d239ba0aac1e902a9143648882f1883a247a0aac29d01660624052834f116e0554490891d12b6160c6db415586a641ac17a8d9481670a740c480a5168200cc00f80b302aa248435082f505ee0bc40b9817b0c2a088434d8b3f12390bc60c481551242029435082f706fe22da0aac189014a2d043c081550a0624645e586651bb2247429485410a5d05565a080a50f02206c2868a2d031205543b889190aaa22640a9815105e115562aa891d12361ba4368835b122a248c17c891285e322dc17888e48f032d0433181891cde2d04052850d145a198c0c4891d0dd21b4448a892305f2244c7bb81890066007c0bb81e913fa05ea0bbc033003e256c1ad81790aaa246a059c29d014a2d040598a2d02ee0bc40aa81e91682029440d850d0dda1bac3318353069e1dc473c895112be23cc17c893f02a6229c3ea8ea30f01206e6a186651a791f562aa878186b625b2286c34f1b6e19946d842f986a20d3c286417796821bac05282f91682198c0c481771cde00cc00f878082ef00cc00f81550442206c0bd41559682198c0aa40b3853a)) (q (ReplayFast.packedGroup 6 0x248448e89110a92186c4058127166a1fcc0a6808f0f52141c2328504846f05dc120821f05e205dc120821f0bde151c737841d04e6182c159841f10560c2c3c6878b0eea1ea411b83dd10c20bcc2ee890b05be108a185c309066a2374185888909262be2311c41f105517be0bb8241043e17bc490907d056a1ff448645ef843e17ba2ffc35121a917be11686db20f9108e4ba858311890bae751896c843f1c04061897b0e02030c1168399070e08542cc82eb043e1b1a175c3530bc62f846ca850084831a9c7558b410e2605dc120895312a21524175821512a20e641c385991176160c1638ae485d70acc42982eb05ae22ec4818583174d0906120842312e909060bb83c3084609040de82bd114909067558b4106821c4a0bbc1770186090438087d502ee030c120862b0dc21ac41a082850c3a0d4c00f8027069e0924369816b0a02081c1bec26b058b0174030424182ee030c3158241058a2394370865b0d6223f42f7881b1c1e0df22f7c61d06a60d3c2ff42c5848205dc16288f502ee090416288f30a9217ba162c0c30c560d4c1a786e10c3a1ac416285ff82de3f7c2ff8504858b18ac370865b10360df416282b9116917fe12c8287040d17be0bb82410bde23cc1cc83870b3222c42c182c515c917be06186cd04fe17fc31185ef042622522f7c8f30ff61e442f787a2848305dc06186cd0566193c47988e511ea152433b869704821fe410488ca8d2f23cc2a4835306a21a5a33bc8f311ea1524159835306a219dc34bc6970c9a238c734861b083a239a34bc2b301861b3428e8583042622c233bc8f501861b341a9834f0abe388c3fc88ca8c9f0acc0618399070e0df440e451d8bfe09fc602862286fb030c31586e10d621b341a9834f1c461474293837d123a25d43fc88da86fb030c31586e10d62062c1a783531c46196c33b88cf11ba2334449864f06f919de1a78353018618ac37086b10a3a149c292817f03161acc33b865b10421a5c48f482181861b343fc890b115209ec2f791330f191fe62ff827f1a3a188a0bbc62b069e25ec47b86e102ee02e435986b10ff2207c33b8188903f0e641c3881d903614a437647f98c3a0d4c3fc881b02de3f7c28282870abd206e30e8399070e0d4c2cc89cf0a0205ac2af47f98c561b8405c86b106a60d3c7118525031609647ef821882ef25ec432896502ed10a6214881e8fab23ac21188f48f13212c1aa88568f03185425f476d86a2186c4f946018c4618044cf892e8e3f19443068f588b5f24244878a0511990c1e18388f28813127405984088a7b213416788e8860f23e41a9834f140a1aac465859f0b4a388447842f7861a0c1c487429185ee0a4448a4419881a109c86784190a7911a648984791245100620088ac87d702a430b835108d20faa016c353069e00b428e45a78b5e169c4bc45af8b5616bc4b64401880211f4434440188ee11e4200889c8deb0d4430f83e28de724cc2bf892e8ddb05bc36c46d387320e1c2c98fdf0b31119606186cd07320e1c1a8857d0b2613e423285dc85ab0e641cb838706a60d441c7803101ea3bf416a86d30bf909061cc83870b320902372c97711e60b0c48e459d8b3a22aa313c62715d5054e26f815311e615fc47b44df915615fc453402d8732007c0168027071e00c41a78be909be16e211ac0c30d9a229c4798979123a09d43038649061a0cd43c6878b0eea1ea411a867302a615f43b8895e8db30d4c36c46e186a60d4411291c8853f0c1c14f46db8ffa189e3138e168da718a4315870c8417155c105418b86a60d3c0c5441b90fa3564410440f8852104c4a0440d884e1034210841b12a51036411840d1055102620788210812207a207c6d30812103c49346d3926e106c492449d872e0d441c7834f07f20ff4065849c88030d441a780cb08011026204840310451b161a785f68177063c05d852a8d4f25ec2118954817302e406189208753030c1d4897e8b0b0dbc6d7420b87320e1c1a9820b0c1e05a42cc85008b0316044638b47118516062c285830b02259a350c0c116111a7623d89448beb0a0c2fa45a78b4e25ca34dc5a511b1193e3fd87910bdd189e16182b911c517d60d287f906f917be13d83070572320a2f3c30d1751167644a82c31131082e1a9820a8aab0d4c1a7830d102a2ea42cf8e2112e10c5618a8b9c85f3477c8ee4277807e0be2131c1e704ed097e131825e81430c7405042f789460bda22ec60f08b9103620c840c8a83020c4f445358aea2d32294c1ed21b5142602a85088a1b1b7c532414981b20522261c60d1aad01661df80588187198c06144ab856626fa236c2bd0f11115e38891cc888712ac8e34439807236b220ac443170d0be60f18e2c84ef00e470a425f84b644c2103d1591e410816266864e838b0eb48dd41bf83ba2bba0aac3b70871052602090d281872d040618eab018606fc4ba8b410752052417c80a507320e1c1a7820f040a085459c85990b06081c0aa890b038a35e41b38d8082ab0c7432d82b105ae0552103c7fd15ca0afc48541bf85f22d041d480c302921b8c0df8e75082224fa0dfcb410dc610a4414414992fa1b8c4bc40c38186148417c828f0c520ea4052814910aa0d1412f831d104a183c29c41498186148417c83a9014a05242f7853882930be4061821705660e641c7834f041e08542f385270b3a) (ReplayFast.packedGroup 6 0x2d04093825d05221484128425da232049a10fc12702ce183425f8169015a0e641a9838f069e087c14784c3041e085c10a83450b7e11741328928843f059c093860d097e087c5a042519b46118c36f853882d3148c5a0812702ce183405684bf02d2087e42e88470dbe219a0b4c6290c1a0d4c1a885fd0caa0e641c38b210986083c10b821509b220e441f88351076210c0a782bb1d29059e093862902ce05a41d480b9063a0a3c2918dd1068905a60b38399072e0e1c1a785990b260754272816908e60f4455281a386e23d3a0b4c34f2252049c0b3801f004e165c03090cf0c6e0d441f1853a82cf0d3c89480ad02ce049c314835306a218ec31b81690a4638942fe81a31cd2081c1288371043d09461cb801f071e00c42668ce3133e3afa10fc34f223a049c267913d053a036c8b0839700620d3c07890ef023620c2103d0cf072e0e3c1a7849706161c3a0d1c34f223a02b41cc8397006203d433086b3227a048c1b881bd133643ba0c7c497227a048c17941698566049c0568167069e447411b86370a4e18a41a98351071e07041a085231c4a0c0c17e85fd219e08240f482d51cd20a8c3e687710aba1494135817f0242387c89e82f109de137c1758309023221ca0b3c12706a60d4406183a901720c741478345042a1174180852f0c2239a2056c1270c5208941a98351015a059c33f8f7682cf059c093861305160d4432182371c4a1ab43c486ed034502b60b381270c260a2c013824905523e6c05681690dda1e220b4c1270552009c0b38613051609247cd81690c822a2c29386cd219e08dc06d805d015a06cc314822506a60d442fe864700662e5c10c8d21031e1bf410f82071186232446088b706e2179a10fc97f12ee24841b88554840f160c24541a390ca20e42c1885c831f049c154802702ce184c14582491f3600cc5cb8d2102d21904867823701b60174314822506a60d442fe839700620d3c3878e690d6603d4091913d08ca20c44e3884710a6079c09783e682d3433c09386130c5208941a983510bfa08b41cb838f069e19448a1849710ce14f40c7885282cf049c314822506a60d4430985fd05160e641c3816903460924103816702d639ec33d859a840f007c013806104a22a2a0d1c1270c5208941cc838716f905a60938629044a0d4c1a886130bfa0e641cb8387003e009c1c7834f02d22c8477e82e505b207bc05c866114561bf435986b50b26082c03090cf227a036c092884d10a611ec41841698c5208941a983510c2617f414583871fbe14d4320412782d2081c10f8399070e0d4c29181270b321a1c30a81a304ba06cc282425d840e148c1c381690732049c2cc86870382068e1a783ff22b229c2093c52302d2081c366821f024e0d4c1a8834f058a097413d861d03461b6429391590abe05342fe864704fe1c3410c867d0caa38842cf82c705060bb43b081a085db1fec3f3860106e21762163c97d123e231448582f7056e1aac75b8ae284ff087c12e827b06a6049c10382c50346157c1cc801f004e0e3c1a7820f0b7e0df4292425d824e087c10382c50a4605a4366839906a60d441c7825d112222a445688a70c3a068c8ac855f0bfa09fc38688ab041e160c2df88930b56108a13fc647041a229c3668655112e09fc383820f113e224c1e1831484ff0c444488353069e086444c8e2104fe0adc2cf90fb06690b161a982170e1a185428381b50a010976019801f112205cc45488950a06083488b88ab058e097213dc34f06a6066410f81690066007c0b985030abe049c1c78399040e445c386820f0b7e149413585070c3608dc16282ec82d3081c10f835306a211e430a85910a0e14040b491590a4617f433e899f040e087c23c861506a616442808127042a0d3c28381690abe0e3c1cc82090b7e149412c817f04d645641a885230bfa19543238527029a1bb4366801f004e0ff403080df011e09ec0cf8911080a244a13dc8a9112e22645d08894833f0bdc13d819f0eb21d74406878d0b5e143c183447d872e0d441c7834f21b911e61038127042a1c32211c34f06d237ca176c42312f50b161a8834f083a10441fe892484bb22ac4568891112a229c32485830c05081e0938b4104ba085c0938b4104ba148c10f83a90c2a0d4c00f8027040e141428085911872234c13382c4840f2d0412e83a907320e3c1a7915905da083c2df91db040d0bb630a83530066007c17682e9164239aa232c34f06e2386c60c418f88f244f205dc353069e149c296818f017614ac751854311510c2e35082f322790c2613a860885e70bcc4ab869d111d0bce179888108f221f2179c47d08fe24da178c96b127611fc44242eb86d233aa13cc97f128611fc445424186e235520c5c5610316156211bc34f1bd506260c4897a824f049c10fc34f225205de0e08560824f049c2918780824f0d4c1a88177045a090410f85ef046e049c498861b1cd21db417e4127846e17bc15981770482087c7378351041a2cd4093808f1a4a24ca106c353069e149c2a785370a920bac453412782ee090410f8e6f0bde0acc11b82f104f2202c0938b350fe61fec0a687a90f220bcc184820c85e70acc27285030afa17745d687c6841b202c3f987a9166a023c093814d06a60d3c17985070c362344711820d0abd0bce1a983510afa13e4232851d1cd2193447f42f186a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1044492401f814200c405680a507320e1c1a787090dfa1c0c00f848b004e24cc4888935124a0c3432480b3005a1544293859312561bcc6db836d015a02943668353069e0c5440a8ba511a102ce49a80ad07320e3c1a785b902ee24b2013c40512860e641c380bb0d8a009c2a88593127615fc0b44027928a0e641c785b9127a1694059401f803e0d44013834f20ee02ec03081c10d89028601880ad014a028406080b90dee1272050c031018202ec36280ad014a18dc05040bb815a0d3c1bb8584814318a40188127015a02941a8834f104a028435983f9017302e420b840b124902e649b8405124d02861c781270c52209405680a50e1e030c05080b3041e1f32050c0ad014a1c3c147864302d202842a882150b01028610780a0816702b41a78e191b7102862d388db0b4e1a6c47040338232168a018c0ad069e049c0188b5506da2d72018c03301421db4018885c814302b405280b30176209433e803306a20fa41cb8387003e009c23880a900c2082c0b34031816602ec41280ad014a19f4019835107d20d4c00f80310eda0284105805f01620a1c0b582490a0a154c056881f01490286019876d016602ec41280eb015a029433e864706a20fa40478455003e009c03080dd0d5a036c0c180b901421c04137817f0312062c43080ad014a1b34106880b0fe22034107883b1d96219a0c5c8f5112a08342fa40b9815a02941a983510e1a39a40c580b911ea1044474418b815a0294366897b11ee24845d0890c830702b40528399071e0d3c53986fd219a15442dc81830172250c4bf817712e102e630380b8830702b41a788f111d223e40bbc35b0b4a36e205cc0ad014a1b3405c81530586211a0a9c6750e3a44ba05cc27304ea2262019c0bb016602b4052815300660db45ac8b5d104a03ac49f840b07e225442668dbe806702b4019801f06a20d3c5aa8b51104a03ac49f84131052017c3568179017234e20a9c0b3015a02941cc8f6302d202ec1c7834f024e054c5aa8daf104a171433e8db9030616020a9c0b3024e02b405283991ec605a405d836f06da1b145ae8825017602b405280b30cfa009c1a883e90b0205dc0758397070e0d4c019801f071e0d3c109820900c215743e686ad0152036c292817908e23fe41328d3b0dfa36fc094815305e1060e10487cc81d702b40528351071e0d3c1fc83fd01961acc77540bb816602b4052839906a20d3c30b861b0c223d8c05d86c503161584102805f07f205a420780eb105905a6056834f2181049e056886a81670d441f18611070e0e6405985ff0b261bd40568033003e009c1a7812700c205e482b856120ee268c6ec815312c6104449d4167842e1c4a093c5ff06a20f8c30881270ab214cc362412786a60d3c0e08ea2824b152c67740f58d663a82075c8290afe209a061c399070e08542cc40c186a20d3c20c8427081a254c2019077128102e638a895e815b007c01380c1018602b405c821700c102b612e80c101d603d40608b41015a049c128827d052103d606080c3024e007c013822100c1030e06080c3024e0a4c5188641024e1834307852e81d7049c05c860d0a4612fa060c0ad024e18a41cb838706a6007c1a88027071e0d3c0b48a0d0c7618dc2fe80c102be08dc0758061219e049407a87050e0619fc32a867d0432125c57c8e96824b18a41a983510bfa1bfc25f86b10d6a08642c0820308ba09ac67840f5824e28341a7801f004e05a406083510c520e1c0af823701d601841a986370bfa02b41cc83970cc2160422e82db217103ae1a881270c520d4c31b85fd0aae017c2c086f70e0619f420440c1941a38940938a0d069e18a40b4835306a218dc2fe80ad01ea059c1cc839701d60b7c33086b3227a1ad431d83870062030407b8371223a14a487782370ee2046c44588870afe2212060cb33018202a4714812481d7082409380f521ca18a41a7816902ce085483e8627024e03d48728629069e05a41a98351141a18dc2fe80ad02ce08540c1859720fa167488e801f004e018486780d1070e14d42a884e50afa0e3c3e681d50c8e149c3668e6901d6081c70f84a31c26133c89e818f04f2067c0cb82a706e243bc08d8aff10f20cdc438419f8dca08d20cbc455069e44f488e819717a62a9457986050ce220243f185db0baa0d9c7998cf4832f433c068811910f6101420d418f869e090417585a7023221c20c1c0f503e1059e1a983510d0e19fc0f840f5815a049c314834f02d20d4c1a88a0d0c6e17f432385270d9a0e5c1c38033003e009c1c7814d0376018486780f5042a08240f490b902f215440b38d2d0e06195433e83eb092e041c74b8a93227a04a4182818f080211a40c1819e831f25444a5895706e22ea20b3ca0d069e049c0dd80ad070e18a40b4835306a218dc2fe80f50412009c019801f00c207a485c81790aa2065c1c787cd042a447411b80d1029a18ec29386cd07320e5c1a3816701b609bc35a8661040e03ac15384a308fa0dc489e83b121de06f421d8aff2125059e1a9835100622ccc4f08e6906e206f4372859d03421d6c3b087730fce17642d388df119e0b8446540f589f614d2056c1270c520e5c1a9835100620d3c0b3860d015a1bdc38181690bfa195407a8397071e0d3c24e818e82d301d47a440ad8a4605a409381670c1a02b425f821f04f61dc40f4845c84f7) (q (ReplayFast.packedGroup 6 0xf740b88bac87431ca4390871b1c6e0a421cec1d906e2359a136c26d17ca34cc0ee8d2885a733fc1694399a25236d2136c26d17ed0e5e1b88c94871f2b9c3df845a870f0dd44d1438383e60b121b5cc1f06ea302a1aec66909b90d661bb8c6686a70ddc6e540cd9b96366464e8ddd00da0f640668726864f40b4189c37718210bce72d82f285fb0dc460442eb80060a7614e8de906ea36ba156c3711a710a761bb83711b6909b60ec81e31abd093e09e8f2706f9089e1bb89a281730f6405c4213a0da392c25241c987ae089a05cc23120da09dc05c872482d313b40b4417783de2ffa0b4c13f04ed02b62ca90132001005614c918520bd000e1b683a9000600541c181b50e9a13ec8ba8f7713f100561b6835902ee0e0c0b483c106da06f400181eb0ae213ec26c9091036a0e8c0e48d091b7a0e640568721199e1cb400a41c9a06e1c842b0872d0e3e0c9a0b4c36d037a0db40b48071206e0e5a001c003076105c659784608007000c1b6835902e20724390872d0f4205dc2b88733076a013c7f18e3b021207cc54283eb0782113417541c9839240dc69d41c9807601b20b8c57100061ccc0f6836d06b205dc1c1852306da15c41da804f039200ec03687210e5a1e847f18e3b02e204240f983c114d62a142de850b06ba0fbc24c839d0712112413641719fc60fe41b6838f1a31000e1b68003075100567f18e3b0212084a001c36d07c600541b681bd0006013c1da81c90076078c8368faf02e21c84084872d1c76084e0f9803e83930da469d417186da019c0b4c7210e5a0faa01fc3c1089a3fb43fe85c0802b00541d84021896e05c200ac3e7009e000c03585710746111c0c783a703920db40de801503c6353c69d8ced007a38d200ac04f0746000c2b8806b03920db403387210e5a0fa2001c00306da1002001c36d037a00540018bf918362f5414c8bb1076a013c0b4400380060f0400a836d020a0e0c293803f032206f42be859f189a314c038803b0bc21ca439081f30e363fb41568020807f0db40c8836d005a0ffa001c01506da06f41c3836d037a06441f8836d000637d40568d18804338dc14c908901ce278c4e083130bae084c3ef89b10ede06040fe401586da06f400a803f06da06441b680670e420d4c396836d10ee346c1b58d08802b00541d0836d037a008401fcbe717f22ec414c81d717aa043414e8876804315c41d181c900420db41ac819100ce1c8401f817680cf4174037803b1a7500fe2b883c1135a148c17e40158ae20e8c1d081c908820f041b681bd002a0644080824f106e20f410482151fda21143bc82b510810056033834b17ce2ee45fc8bb1007e020414c813f03ae00521f8cc47189a31cc629803b17da42821d0c36d037a0e841c3cc1d17622fe45ea838721410e861b681bd03220e846238c7318a60fc463043a186da000c6a783a11a3105de88e8c60800705dc3fb80031eb51006667835921dd0ffe1b48d0884db09b47508e44849f0e8c127861f0d2611ca1fec751153d0fe608c853087e340dc75690a085fb1cb47f181091c7607cc02783b50f4215c41e085bd1fda142c28a86c106ba070c1f782fc87d7013c1b683e986d234247db8dbe87cf0db41f1c36918c10f0e1b683691b7908d6136823487630db41d4c36918150e8601d8fb0873301c41cbc1dd1ad10e3e027836d1f6e21dc66d4169821a05a21c3c7470e6221da1c1c36d06b20dbc8948dc086fb01ac042803486cf1be4810435b8c7a18cc522435398ea0dac63043518d0a17f413782a306010d3e084872f1fc50d1e0f4914c803b07a400e4337821204344b48cd4864f40442df4315852e19a48c0430d83ba3672185c3a31a090c261f08d92860f021c6808a971f9100765e080ff047e0072182c6cd09a50bf659b826e84f70e8c13d42f786e23052179c29911650bb609f8567164a0bb40e842f18276034482a42ed852e3eb2175c9390b790b9606d806083ff07fc31d8b8485bf11d462a42db8cf61c3216ac4c1189d0b1e2e891a4858b15c44014015809e0b1400a838121550b160408067027e0a6438b87451c0905de0278176853b09f43974291821a38ca136c3c104d90a2e272822d13dd0a1e0f785ac85070ca47f6427f827a00d2136c44b0af2063a04cc005013109a6136826902423b8a13ec7430eca039a13dc5711ec109e6161813a84bb003c1c14251885e3fac8b341a1810a2d2c0d0424984620f6411b42418462025a11bc0d9012d08d61e089ad1c8e063a10fc5d1098a2e8a106c1e91ee5082e0f68683204503367248d62803f007c06640bf803e02fa103c01f1119081600f8fa48407007c55d4165803e05920e4c01f203d068600f8b12833f007c7cc4197803e390a0b6c01f02d9063e00f83a0813f007c04f4035803e00d20c6c6b7099d062e0f79090831307ac27d8b311d5e060e8098fd682ff075c79941778f923da20b5c36d06e2341a0b4cf3d1dd1059e3de81278e76025a075c441201d030e2c581c902b9017606d805c818307ec53640bb9942322c7c08c3a81731cec78940b38c363c6204ec4350fd1025e04e8003012d02b602783b51f4e000c7d840a587463e7434c8f1081433ffc0e24031803e0c9c0c6402d9ebe21da013c1e700e1007e0188351069e007c0139077005a10a4498402d883a188a013c027083a10144a040279262) (ReplayFast.packedGroup 6 0x3aba0c1c1830b290b4e0548107077e15c44d68523009a07ac271804703662a440b98175005e13fc22780f117220a0a054c3bf0ae226b4291804d03d6138c05482d3058902a61df804d03d606cc1668055045e01ac02480850ebe15c44d6852301520e02166c201059902a602681b309c6148c1df8571135a07ac0ba84ff089e0d6c02a80a91f350e068408a931de50d6e042804915da02da1a9c28301590c7608383e5099e27ac4fb842113050b4e0268055048a3b247cd42cd9fda0c7410c4283877e15c44d682cd04020a0a166cb851f7a203a162c08500d6091411e844f16963f5c7de81650b290ab60b28b1f0b2902ae08380aa853f197c15541998ffa44141554191889e3d12070c6691d760ccc08491bd0599033608c8020817300ec162404d81c20ab402680b91b42033481683871d8e2a840de819103320dd463a4199a0da1c8471b87290e360dd466e82911afd038607080cd18c1038605c8aa1009a02e41568da1019a06f46678c0b1ad2463c1d08066817302e4066804d205a0a7c0cc80b9055a0334026902d01c2268c60f8cdd0086409c036419981720334026902d03320a7e1ba8df6833302e415680cd009a40b41df80550afa03844d18b8b171e307c021806d0e4a1c9c3cc87a70ea239241ea84bd1e1a0d5c2308433086213c427387871db2203c40383ef03320e746544199897a0e0c06c91d30ce503861ba80b9819a01348168dc1055a033405c8c0b18c2333c69d8dbd021a00ec03687270ea2392425e8f671e9902e60668d3b019a01346de82ad181612f481680b903da35a40ec80e109ca45d42ca8dc709aa1a541ad40e1819a15c402683bf1ad2076409f82b3055a00ec03687290eae038402a857d02ba066411780f90ed62fbc4e5419983b204fc6de84bd007601b43938e490ea21ca438d83e5192e414c1ec80d904660e042308a3d02760744375829e817303342b8804d077e36f41568c0b18c200ec03682d31b7e12f439387510e521d5c5ae8b5900aa06f40f180b90706325c117876b06a604f4272822d21ca055c0cc8f230bd50e0e11883d901b217a205cc0cd0ae201341df8c0b037a078c6de82ad18c200ec03682d31b7e12f439387510e521d5c5ae8b5900aa02e464b822f027a1dac0ae822d06a70d4c5dd814a86a7420454980d101ba04d48a98109007d02e601d80b885a71c9c72487510e421e9408c83b905a6332a18ac3751a110ab602680cd1a1240b41ba8d1a819b0dc4066427b875612d424183ef101d03361568371075e01340668da1205a09ec1c1837719a6268c6b7810d0076076481e806f0e361c8471b829115423662066c371019a0ab6026902d06b103361b880cc845f01141be40cd809a40b41a9804d055a033418a82b3075e40b41df805509820e0c40783ef06ee268c01d806d189e1c8439287270e5a38dc3d387511c920ea43f78cd3089a456c64e88ed01b20f6408b85e9027610ac230822f0dd62a3218ad02d06a640b41df831506250d7603688130e410c561bb8dd31532101456f40cd809a40b41a9804d072e0ab4816805507060d741bb83af077e268c6cc803b03c641b439487210f0a1cb471b880f0fde334c10283a90be61adc0668ddd062a2fc21d4c109092a29b40f98fec86bb01341df84d5150a1adc5ed81f3075e40b402a83771346366401d906d0e421c943968e370e76416c0048dab193a01141ae87ef19a50e76022835c872f0e5c026902d06a50e5e026902d044e0ab4026902d077e0e0c01d806d0e42204c1bb8dd287070c9c026437989461c3a1aecf2306f90b1609f81d9174614fc2a642ad86e209ee026902d032f0ddc687404d800601340cb8d4884db2e448754197800635dc0018daf183231bc68a80430ae2076403787290e421c6c71b826d1bce09ec1d1819719b20a4439981bc84f7000c6378d151b5e010c60c81d916ee2dcc6f2827b0566010c0ec806f0e4e3924394871b027e12f41ea8f0d154a3d342308379070210cc21884f109ce1fac0e885df03f21e0c884427b8006306468a8de504da379c6d781bd00de1c9c724800307aa3c345e68379070237bc1c187ea84db000c6d7806f0e4e39243a887250f3204648868de5154206f40108def04f613947cf41c982322842026c003055a000c17585710b3e01340e087330392082688e8c5e839307241ce82fc83930ebc0f6816b0afa0ea426082fd007601b4390872d1c6e1fbc0e484d513920dc41d484c1199a03e41cb83e507b228ea0e4c5270d9a07247b9404d80060bac773800304da05ac2938f0b041201341b884c71ace30246dd803b00da0ccc39487210e4e1c6c71b8751052242bc09b8ccd21ae0e5a026c3a304f61a342728b8306e20ebc6b38c0916a62d3c6d9813f098e00ec03681191c5e1c843938faf0e5a1d440268a6d17ba04da104c00304da05ac78581c10a4e15c41d484c104120b1426a835d14462724082819706e230246dd80710cd20ccc3948a470f0a163c8398a40858b15f42cf86cd058a07260f9837109820ebc6b38c0916a62d3c01d89050fd617541c0856f0ada1f840e49084841307040b580031e160ea41048215150a0b141ae83c11fda1af41b884c11b7619a41998a5b1d22420c34f42c5858a0dc41d78c091b662a6408c8405083e110a1d4c3711b610d761b88c091b6636ec01d835c82e3))) (q (q (ReplayFast.packedGroup 6 0x34340868cd082070fe46228111187d02a6026803f03de007c4d3804722ae12ec27f8023150213441df805502f605342b8833d0416418436382ef17d202a41f289b513ea28bc4fd89f70dae0492011c04d0366008a056c68305460bea011c04d007e07bc00f83bf059a013427184ff008e064401181ef22ae0efc02a817b0ae202b43418b7b213e2fa4102826e815b4184026402380aa011c0f783bf04ae432411c802b00463d1434183cb08a502ae0f7857122ae0e84222802b02e62f041f2859905ea0b8a011c1ef02e60bec01582b10cbe3d1200fc04d09fe0efc02a817b008e15c41c683890b1e3b5c01180ab150a135435b8be9015a190c0c68d371972007a056c0ab009a00fc1c6858f008e015476b84d504ae0cfc0c68293003d02ae2b883bf007e008c02680ad015634dc02380551dae05ec10785bd0a3608d413740ab809a011c02a8ed7071207bc1df805502f601340d982190156454c1fb85b704bd02b6026803f0046011c02a8ed70b1e13fc1df817b03de138c12c8257036e432411c828305f60c0c056838101f2437a056c30305f60f945bf81030be6422c7344023899e06642b883bf015a34dc026804700aa3b5c27f817b007e07bc0d98163047e008c5e08a9104de0e0406d831d1de2048a0b1c04d007e06640568341097613fc321804700aa3b5c1c683bf02f6138c1f282170d4202fc06f802f018a058c0c34199833202b2141c28d00c1096e53a838714ed02b6267804d0366013427f80ad007e190c2c78713008e015476b838d077e05ec0f785710582096c11f80db15220bec137877b2209096e02380df050602fa056c4cf009a163c0db825904b6011c02a8ed7077e05ec16d804d007e163c11c81b709ca12ec727826b052a037405642db85b60182056c0ad01df0ddc07743a98bfa0fcc1af43a1889235421cbce7b07da05d216bce7b1d6605d2114d0e10e19058e08182d7223d007e1df805502f6011c030880f02c6007c7f0418d8e2606343864191877e01540bd806b04520642067c3f5019d028e051801b80363d4a1c3c6cf14f10646035819086a727fc4db432581de382a16dc70f0e261ae478242c5807a423a160c04d00aa011c03042b78ffa441472d426b973e09ac53d86f114b509ae37586e90dc62962125c6d10dd22972122c9e513a6276c15c89d4840f06f41bb89cc8307112c814417b8c5e38aa0b6c2db1eca1c32077c3711bb903b638986b11ec902be19483250b7d02b66128dfd195e2eb46e3403f877e15c44d68523009a07ac27180ab007e0414083806b010a01243af80ed015e029c122823d089e3ef41038595015a0ea45c28f750bfa19ec73d84d10c6903b6026803f020a01ac0838049010a1d7c05583bf0ae226b429181eb01da13fc0b681730702395428440ed809a00fc082806b020e0124042875f0156148c0f58e9d06a500fe05580ed007d02ae1df80aa81db05ec026805504d603b201fc17b007e06f41df8571135a148c02681eb030613fc02381b3049605cc077819904de085c141c0c50a11085e1cb804c8333013402a828d1f3503be02681b303d6011c0b9802f02f600fc0de818309fe092c1df85710a460b043fe81990f8a396c22880f1050601547cd829301de0e843868e0a8307148c02681eb077e16540c181751cbe085c160417b877e02ac0268049007e06f41df8571135a148c0f584e3004605ec1c382c5047a396c7de816521c6210441b82b7108a234c37d8be901510e1e02681eb0a460efc2b889ad004601240588cf915223db218ece55019d0b4e0158172846b0fdc1af420587ea0d7a100c2011fda1ae4741417b809a0efc0bd409193ee1b5c4fd408393be272415b89e6807f00fc291804d03d6138c1df80ab1cb6020c10284ff0122011c02a81b307ca08d40b9826b9f0e3e6a11ac3bf0ae226b4017802b046a0e242c7902916890246026820509fe020c01f83bf015607ac13581b3012109ae1548f8710920c72096c81910be216c4178833108a152c096851e8123048c72d8105012221242678a8b01de272443a89ab0a3e28a462d409190920f9426789eb130627244ec88750122323c1ea8c92840b020c076c04d036601340f58595002e05d430c8da51f35020e01f804d077e02ac72d81050ae226b429181eb0092008c102808300aa06cc67c854101da02a48a9802b1e61020e02681eb0a460efc2b889ad0156008c75c8a2704d60a0a011c049004600bc0418fe102e608f413791531e6108162918cf901da2124267884e82f715c44d6852303d63dac74e838d01da020c82640ed80921d7c05440ab809a07ac0d982cc815309bc7de8b2706bd00fe169844d040a0efc2b889ad0a4601340548107030613fc2c78d970d7a198401f817b01da0aa474685f30e1a135201fc04d077e148c0548107030601ac01f805502c900fe02682d3007e0efc2b889ad0152041c22685230306365c35e80f100d605b42df82050b1e13fc0f58107041e01547cd880f1516123c055870d01de1fd461a8d8b03ba12aa0c1c1eb03060e1c0bd43a9810a07ac74e83a8807f080408f803e875345dc05643a194c2136c52f850d0dc6299a0b6c1b11f7a05b20bdc571135a07ac00d802f0112022c0b9817b213e06c47f091530d7d0b4e02680a9020e0b4c1c38f87072f01547cd438783d616540c18b1f0362) (ReplayFast.packedGroup 6 0x31e42178b811a6a338407c8cac83331b341008a79065a3a64883826b18fa08620c5c073003e00840018199040a171c0c541b19a82475a0c5c4b7031635ec6298bf9085e06c20c5c3b7069201a42b5818b18362ec421781190cf1062e1a4803d0316085c6388c4d1a8207647ad4217876e04640fd807d0e5e1c8c81b418b842e31c463a818b0cc646ba10bc3b7023207ec71c807c840b000c0cc84b71bf6308c2178c7903630ee408c8cb3206d066625b86a90da237ec611842f058901ce00f8021000636f46b4842f1b8a1aa425b83b718c204640fd8734803f008468486cd0006347c354801f00e606641db8bd50006347c10281eb19da33dc0d88c46840b06f41d18003040a082a0ccc3a30692000c5818b010d3207b43998e3119ee00fc10585630aea2f540ec8c8519da427c20a80fd0eee2a1c62340738d9a007c0018d1f0b8e346c03986a909a612bc0018d1f0b8e1b340cc420583ba33da0ccc1bd0332346a0e3ca09149106666238bd50006347c0cc81d5224a33da0cccbd50746000c5048a4903c60094676407386922c0c58080031a3e1a640f68733031633dc01f821b073e158c5ea8ced190a01cc0ec84390eed007e36684d10976000c68f86a90332080453c832d0d963a6452a8a7704d60ae400f81bd166207b46768a4322d62f520cccd17085e1b3425d8bd5007a066468b842f17aa000c68f85c71a36345c36684bb188e000c68f8d35190a45bc67689ed19ed00de559818e8043092c11281c7006e1b3400180210d52134c25986cd040900861d584b317be2ed41e28b6f02321ebc3da80010f2e1d4c10b8021180d085e55b834903da1ccc10b803f0ac603f411a424b800600dc0e38c15044a1aa41d584b30d9a2ebc5e88119049630041998201049a42948338a18849b287c1368a6284971ccc5fa856303f642dc0604235977e3bdc5e441c7806e1b3400184d1044a12cc36681c70d5208120e3cbdf075612cc1e287ad0e5a1ebc777894f129a30ac5da823505be046453681ed1486071c5fe4225806e000c1124235985612a460342258b960bda107c1ed007d01ce1d186991c6203f420a8202806f00dc039820f046a1aa41d183ab09661b3400183c50f5e1c8c82e81d5044908e601e8c4e846b00dc039820f0d520e8c1d584b30d9a000c11a8239078a1ebc3d687b50e461e943a98ed30496315c61d8021021225a4088424b8d521b3482180cd1992323c6488323232508e61d5800319fa0f143d7872320da33a40f5820b03ba33ca11ac6a9074612cc366800303da08965049192841f12cc0018371041d085e71890f31719083e1d58d1318d6083c1e2410389a640fa039c37100e502b657480cc80e7172c2e9803700ea1b340018d1318d6376c0398d9d019a1d3c391906d004a3512039c00316e20e8c34c81ed03161ccc7188d73007e35142ba8ea103b2328420a807301fa335a01bc4b30d9a000c26880370d52172c53c82010d921b2c85286c31d32441c135801f0966172c52a8a7705721aa453c8329143619643158075166202b408183f9007a02845e78c42815b17c42f1825701e6447c74b808503da09340564037800600dc1b883ab1a2631ac6e7909b041f046403c40378006174c01b83711a2631ac6ce8dcf019a1eec254403780060dc46898c6b1b9e376c1b681ed1b7207041078001006e3e8c0688b5e841f13741ae8663043506660cc81bc841728245264205840229e41968e99206a09aa100ca79214a295a0dcc3db20da3e4c12041b7837e314a0dac6570d863a6450341b18ad607ec7c087dd0b650666334908e83230dc46eb418783f62fd20c1c60d00560b5a0becbf506e22fe2048c0910dde1b7450541779b82171c6e2404d853e396c035818e803f1b2436182570bc618fa001c0030ae2007c02683a309b1058e8f28306825b1b9c28e403f956200fa076ce4f072d033e375824a81930e8c7c140b38c5e02ca055c579030502a60248a00807f03fc4de40298ace339a00cc2810349000e001804d003e13ec0f58b310e9a3d5c174820111a6007c02684fb036a2cc438285608007013400f8003003200a427d81bb16922cc40f5803f0d1e005c02382190e9a158431d82a905ca454a01fc04d003e13ec0dd81eb16621584015cf771c8206e40ba402980ea2dd2011c16b1a29007e1758019809a006400f8023044a1d32011c3bf0a262f6c3288571186e26b427d84e30046097c35b817d0ab63ddc306907115ea17f2011c3bf0ae2144c61b8bdb135a13ec4cb84e320420d9c54186fb21d203b40dc817d07ea30b200fc0191662013200cc523077e006402a817b003e008c3408693009a138c1d44023803e01341d1906080330efc02a817b009a011c00f8da10746138c2b881eb154206cc5b08f6b20c2006415b80c90432048c27f86811e3a36242fe80290056008c8a98f8501b6033a011c047005605cc77f8289020204b200cc3a3077e15c40f58aa11ed626b469b80c909fe0d140d884e304aa0a141d991ed00320b4a00fc0a9007e008c00f804d008e0a1c12b826702c5008e01180a983660132011c04d007e07bc00f81a9077e01540bd80471d4e05dc13788d50581007e1df805502f60134023803f03de007c4d380231c9e13540d980aa804701340d9803f00460ce4054416380aa3162092c3f922f2311a088c10318ca)) (q (ReplayFast.packedGroup 6 0x742090c441078209a426680eb0f261adc1fb83f302423c041414285853204341424287953a1d9a142c56b03f60304071c72f0e861d948d980e285070c6c38740378746111c07d80371e2107fe3c980eb1c4e16ec0ff40318c5600c2140d0e5146909b65b7800117450986136906c8237046c21d84ad0b8a0ebc0328c3304c2406c3d6427790de01ea136ce3d236d09ae693918f0ad6448212fc4cd1342115a0b4c62f02d1097636584d70d1e0bfa12dcb491e5e157212cc47310c605ec1d94013886a018c00942398e5a08e212ac7230e863fdc03640138ad6077414c80130f550936004807a8473046411c8220842300ec108424b8ad626e2114c1ed0d1e08a4181423986f629b2026c2ab0cba0132093c1270ecd08d61d584a7198d0896253894f05bd059e0b391b080d310d42b58069236e075c38d80130e7d08862178adc843b2c1c818808b00363abc15291c883df08fc0f78d0101f2085c1e48bbb089e0a8434a8300811303cc07882a10112413210bc23f06b5082e11f8cf922b62d2c54880c704dd08161de8ed900aa0e72100c31706362fc20fbc44d141d078e21a9049206d072e272879e8317062c65241c786ee35ba0dbc371036b0ddc6ed41998e2247420c5c3d907aa325a0bbc047024905c6565807082d318b41b1415586da0c9c6044151810a15a40b1414f86da0bf2092c1bb16bd008e1b480228207290c212840b082e263451f8e5d1479033e1b6829c819b059c2304091885e2bda033cb911665007e12e919e803300640338c1d003e2af46df80031c0631cc8f98d7c80430774719401f8032019c68c8c1d1b7e2e2401086cd03da007c01f8cdb194e01ce0408ab880cf00640338003004201cc3668103157a0dc419984cb181e375c0e280a10f6a00e43a98c9b21ae04da033c01900cd007e29181ed003d01ce00c80030122132c0668abd0666033c0928abd066601cc5e38bb3099604341e981c4824b30c467290370e4e1d4409b810d18fd033e19984cb1bae07143da8753022204da066c0030032008404881ed019a033c2e583ad0996071411c87ad178e2fec5d9872d021a0302067ce3109ca07b46188bab007e1e7c1ed8cb0819b303c5b18dd7007e326c01c80a081232f646918d0d075a172c262823880431b3426884bb0032008404880cd1b7e37d460e803d206e1ca439387850ea239240678abd0cd22f3484783dd085a329c04280e103ba35f2067c0031c0607b40828ca701f2033c4fa85c71bfd041681b8e4b02e1033e0f680f922de43fc4e440cd81221b3426884bb0032000c0c883ad0b96033455e833314ae033c6138c0f038a1ebc77783d51ac5033e6278215007a290c0ee8d6c819b000c00c86cd0976134401080910322172c1d680cd019e309c4fa85cb03da290c07c8bbd06e630bc0e091e1144a2fac0a881c51d8a2b9a067c0190d9a12ec26880210122000c0c883ad0b9601cc066cc0f1b92427464d80f913e9024600c8d1900cf0dc468640218d9a134425d8019000600840338abd020a0ccc4fa89e7214a02444fd828f068a0c644e885ab015b064470140678006006401086cd09a212ec0f680671b7e380c6fa8c1d0692363c031803d019a429409285c7015a37fc4fd80cf149104963668003214a07b452189f505de0b9c2ca825b149e183c1108a81144a47840a78d4e819b000c70181ed019a06642e38dff024a1bac847412583da279c51c80cfa3c243fa066c063015a295c36a908e815b1b442d085a91dd9019e0c885cb00ce01cc6138bc713ba2eca039c03d0141019e2e58dc919a2277463240218d9a12ec5ec8d231a32343401e85cb075a313a00fc3a30d320c2c07e82cb0b2a105430d8f8c8033000c010801f00e6019c06681bd019e1aa419983a3096e1b3400c85270b8e0804056812503d606d41268109023225a45d88c4d18a605a461e4125837a0e8c0018a090416093408c917f176100661828018815b000c06681bd019e1aa43668125024605540ea81eb015a2ec45e28bf908760a6458b856b0e961f2a056c0ad188206dc62641558746282450989af08ce166451090a3057e285200cc003019a06f406786a9066612dc366818b03aa07ac0bb801917622f9c5788bf880330edc1a48063039600f4056806f15a6313462987290e421c9409f856b0eae1c6c0aa873b039a087438c81f7052e10dc6488c3d04ee08c427884e706aa055c04b85df0ec200620bbc125024605dc8528a168317000c06681bd019e1aa419983a3096e1b3450481c714ba05dc0f1818b1761078e25b80ad03c627ec63a8c4d01f60be20bbc12502462872067cc23015a31e2066c6cd000612dc06686a909a60e8c36681ed14121a6472b8e31033211ac53f861b0dc6033c8af8a7c819b38c427281ed0d32395c0018b9b184600fc01e8cad09a61a641d18003207e11ac67083d11fa21d041ab40678d9a134c010801f0d9a12dc03980031b8a1aa410281bd066608040bb8c0b18c203343a78723004a34ec0f18066840b000c6e283b716ba07b401f8c972316040c667418b823209b450e407380e6007c010818b037a081460d80ad18e1081610283b70d5212dc21784a90f721f0c3d2872b090a046481b8bb0840b12dc0018dfb184610bc33482c483171b34268801f096e008400181ed031606643548dfb1b8a308c35484b713ea) (ReplayFast.packedGroup 6 0x22c026902d019601540b481b30a46015c02c80271ae6375c08c90090e9e044a013c4c7008e0b2484b8d6d0f5e1eb411c811b0e4635ac661802700d605446ae40598052022c023804d024a053c291805701b640b406584c701a201540b483af077a1df41b08ad707e6145c28880591ae6159c0f080ab0ba2378c78f83a51b9e01c439087270e5a38dc3a887ef026a335c08488bd0af62fc2055c1b3075e0f1415287af09ca1c8c89580271b39016628581b30592425c3d787b30e461f6c0138ad91aba07cc0774057a05a032c2638047024a034402b8059059232840e48dd680b3322c0e48d6c80af40b406584c700aa05a40238125077a1df41b083f307ee145c28880df04ae0afc14985e5035e13943e98ca11b3a00e4769821f0e4e378c7248f1f0542373a026c0ab032e00a40458055029e131c0da83bf038e013402c83771f36203c6e980d107de2bfc669900900ae1d3c56f82c080b3131c1bb8f9b193a374c06881c8809b053c0148197015606d40e3808b00aa0efc0bd81b30a4601341bb8f9b00b23b7c06d915304de1b04067820701df07a419c8218819f07842b383af004e09a43948cd30e3608bc100811f027a3f64195404d829e00a40cb80ab036a071c0f0856701160efc26381b300aa0ebc1bb8f9b101e327406883f70072284406f87eb043e0424086825703e603bc3c98cd3041a0e9402681f68157065c8c8814f059217140cb80290f5e1c8c76980270366322c6ae8187068e35ac07c89dd198500a61b8808b029e00a41bf80ab019e040c80e87230f5e1c9c3a8902d0382131c84b81910232044e263902d153e04d465080d1008a2d7a081c36d1a7e0b2c25a85c504d9033e674901d0e461ebc81680cf212e344a067c4ad1a1902ae1bf80290116053c0cb80ab0076407439387510e421e9402a84c706ee040c6e983bf04f6046411a8cd3153e372c02b8c9c81570ebc69f89a3023212d42e78079078900a60458523029e0dfc06780ab00aa0ef41b085110a2e1df41fb83f3205a05ec1b684c702260554037821f17461ca42e2871b059635cc6f18029027e0d040cc867f03e640e424683fb15520a5c1958f1482ab0db41d7800100762d0c1658205212e3cfc65e4113898e0db4089803b1a620b2c76080268227131c02a83bd06c2145c3be83f7205a07040bd836d00de087c5d187290e4a1c9c2e287570e761d441658d9d1bc6044c08ecca1008a08145af8cd701a247ba089c4c70382092400f80d91422373c272810904be158437b8eea8157053c045837f019e148c2638113015600ec11340ab823a01541de817b075e01bc10f872901de0ddc38d83410d6e0d7c1b08059134635bc1f983f70a32159c09f89a9207219fc0f9829715521c3c05583fb0bfa0cac31c826e823b040c01d8d2705923512089c0cf098e053c045837f00aa0ef40bd8523075e07c4113803b203a087c08187290e4203bc1bb8207101e016435b871b1c6e35bc14883f70ace04fc4d4903919a626840f98297035a047c1954103974617140db40cf8116053c0cb902d019733cc1648d128117022c0658371029e033c1d7836d1b6605ac08c903d0e36359c01481f30366044c0f4820d1b76134c2e88102805300a415b8720822705ac25a81191582009c39087270e5a1d447db8135009603447cd40cf829e0db473340cb8116148c1b8814f06da359c0f085670366032c2e8821f054a0a8c732803909ca199c8d58c948197053c1b680cf1ace05ac26382c91b720f040f0856716a62d3c5aa852708ee06cc02383af1b761adc0658db100e21ca43908727093e1cb415b87511c92044c0f981f503f20a3c3e6820d0d462b0433791b10b16107c272813b0ac20cc45ee87030efe28cc40b86ae819705ac1b68d67059236e40f0856716aa0ebc3c980eb0212032c81e849f023a198c348858b09ca05542ae8561023e3c5a08ec79301d6032c26686b70e16097c28a81fe8117022c1b8814f06da33ec69c8db31ace40742b3813f0e521c84393871b0ea240e40b582970232088456e8db10876333464888ed1929022e067852306e2053c1b68cfb02d607041d78d3916aa359c01d901d0592159c09f87eb0e521c843918db903e61c6c3968e370f5e40e416382971b76200c35b8e2707160e6c2bb8515098e0a046d887ef199a022c88b870d1552268408e81f6811718dc31d819f0116352c07b4281899a2e0c3488689222e07c42838280859734e48168d44841703e4105414f86e20b2c0a78c0f17a212d45d79199023240b460a90970f5a1cb40608bf485970dc418942c581fa03fc5e18a95176d0b066318dc91f86342a00fc0d9003d0a861ec91b0842f03e410b415586da364462f8d67054233320a7c14f06e2055215fc1b3067a45f489d418781fe0d1a0a7c2f7029e0ef41b88ed90a161a2c5d790970f661f6c0c38ad8856f1cb43b190ed20b50ac66258fd318ad0aae13390f0849b09346d542358e4e1d4439087a502322a6467f8234854b161c151c7d70e5601c20b3c3d9046203640b342a1875e09a214fc1e9052b0a541ca83bd1cba142486480be852b01541af90b521921912147c32d06760d0c178428d885604ec230843302590a2625c84c717ad0a0e34c821b06bd057e0af83c7061509f61018e308343111c07d81a084d30a64086827d0e5e400c00580091d0e)))) (q (q (q (ReplayFast.packedGroup 6 0x1eb4391872d0ffe01b2019c02b004e001c0f5801907460ddc5b38d6f0ad601e401981c51bba00fc8cd8d9903420a146694033804e000c01582d11ade001c0d980330bf244ac0ee8d9880f3009c00182d11ade131c1b68db500aa001c02383af193a00e406c87eb142207747cd810d1b32334c14f830a806700ac013800703d600641d787af0f5a1d943968033032a01e42b581fb018217e403d810903ba002c4b48cc903a61a6407f8ece80f3015401384f709fe011c03a8b230766330c0358969010a03ec0b1875f02ca33e46cb8b4b018e270a019c01906da359c0608109021a25a4666402b86e2009c00381eb0366006402391990626009427d8b310e9a049460682cf13f213043ca91191d7a08648ba8f6f0106300200cc37102d6021c0038047075e009c0d981eb032e009427d8b310e9a04946858cf31d5e158480982cf005645d467e8fd700261dda003c01900660dc408d84c1000e0db41d780270afa000c6dc8d4500aa00ec03687210e4a1c9c11a83770e5a38dc3d387511c92375c3f783bd19ae0d7c10283ef1942036482983d907060a32019c3710032001c08d836d004e000c6e78db91a8a131c01d80331bae04646b981d9017201bc6ed872703821d4408940338032009c00180071a8a00ec08d84c706da36e46b981d9017201bc6ed872703821d4408e80270006001c03a811b06da36e402a8d450032131c6b980b91bb62dc401d81d900b2378c1de877d07e601bc393875101b22afc09d8cd7066601ac13e8d9c8033009c003800d80060bda003c3710116003408d83af000e092c01d801900da1c8411c8d6c803300340038079075e092c6b540078116003403c8019023634f469f80330472001c390806c81170dc4006808b075e092c00c85cb1aea046c00c85c900f200340458027075e092c6b7803b06da01d40018d6b019e359c591806d00aa0ef439487210e4a1df41b0871b0e5a38dc3d383ef07ee0fcc28885170fde268407a8cc30d7608140b680bb0c6203641ec842a8117003403c80270032172c2e4811b06da0ebc03a8d3d134634e46a38b0f00aa0ef43be83611a4e0fdc1f985110a2e15ac4d080f5158a1aec65e816d040a15445a1917504d500361b8811b00f20a2400c85cb075e30345f18c170156466402a808b099e303c08c80330472001c006801110fe1cdc3c78dab02460fbc5db8f9106c608bc288814a811701540e08027154601d41de8bf50efa0d841fb83f30a22145c4d080f50d7605b42a8863722ea096c7c68c010cf6112c3308069054e2f0a03cc37100f2032401383a30032172c08d836d075e01d426380ef049600ec0818d6d1ace2c8c6ba87ed00aa330c04581ed02be0a0a045c11b023200641d7918f00de1c84393872d0f4a1d44045807c81df01e406480190b92046c1b68d3f134634e4693811903820154060872f0e621c8c3a88ed3190e011403080d1026903261b880790032172c2e483af00ea032402a83bd02f603bc125810300b235d2077c055077a05ec03a89a300b2351a064c07906da0ebc69c824b1acd01e603c80190b96172408d83711822032460b407986e22f8a00cc371004e046c00180191a8a009c0018c15098e03ba00cc01900f2046c263803b075e313a03cc11b06da0ebc69c84c7078a1ebc3d687231da6321c03c8d3d13ba08e465e82051a7d01e63d6872d0236349c0608109021a25a465e4019804e046c5f183132332015455183af00ea053c0648c1700320ef43be836117ea0fcc28581fb00f207540eb8653180213e47c68732829f046c345852717c646641d780270afa30341e289dd0f5e1eb43d887b517863bbc39c82390f4e1d4c60783bd040a1df45578bb707de1184124899d01b210cc09d812d825a10aa064c02723320154551807507461a3402c8c0f17ea046458d81d503ae03248df919b180215cc27c877d058a00fc7318258823f015403a804503863db45af40f5838201540138075077a1df41b083f707e614444d0826f0c76158407a816c82370dc404383af004e000c6898ce9049633ca081c3af0b92092c6b740ef842235ca067c3af019e092c25c8d6a819f12e469e40cb86e2344a055c027000630542e48c10810f0dc45e84079804e000c5f18bf50c42305202bc23f010e03fc1a8402981f20d1a013c371004e34446098c6906da36dc5b580750156011c0d980cb1b9a01e402b8de100522b9410683771bb240b40928ddf22fa0aac6b8856b01be2b1489580cf15f2335427e84f5089e456a067c34100aa0ef43be836107e614440c9867f063e3ca2014c027182631a41b68db7075e00a48168ddf1ae215140fd856b209d01e60138c131a22032c6e684c718d20ebc16a8905213a0f144ee8001193e01e466a8b6f010a04246ea8b0701f21a92065c0270156011c68884c718d20db46db8055075e2dac03a80cb078a0ddc02b8dd91bc240b409280591bbe35c40688dd503f604646d48a6c8197009c6888c1318d20ebc3d787231da6327c19b80788157009c6a18027182631a41b68db7075e02ac8168ddf049635c2055c02718d234442638c131bb202e46b8408b826a16ac209848680b30ef41b091d906bd015e2e6902d17e500a6856802786e200a4013814f188a131c1bb8c67205a31ac628909720121eba026c06b02a100a6013836d18bd009e1b8814f0052) (ReplayFast.packedGroup 6 0xa7413d83690222015411881ed02fa07ec0088211077a0d842858247027e15ac0218357071e090c3ce879b086610c411987db0e360d3472487b70b6216d40e9846110220c443688624848f13948ba85610b2a135475e8998846306f408382311302091c4eb429d87aa0a1e15b8fe684a30d2c0328250850704348598f4c84f339248d84269a11a129212ec1ed0505092e1dd824a802b077400a422583f60552008d0410f721ef46d3873b0022025210dc21b0ef9080e1ba81f683cf09040de41db8aca0eec06582a52241033e067825f0776092c55a41d7807646720bfc1e700dd05860cb826902a9054e4c7898b0572262204cc0c7013205b20a4c36f0539049e1ba81fe824b089412f800d004e0eec4dd80a10382049c012804704f615940a483b10222049402a8edf01b605f40a281fb01c607a411f912b152213f427a805682930034012827b0aca02ac02381c1004e0eec2cf81af06d20444092817d03f601040de8099110606ac15f80de813304340a4816100f901061ed804101b20ac40ef835709ca0264397807b001600241438fda81331ce43b280990399049e12f800d004e0284060812702a605fc0be8b1b03aa075c01f81bc82ff0424086825c82a7030409380ab00860d2404783bb04f61594277817d03f604fc4578ef503b62004585864b0ece1da43b187550f321d443e8815d1fce2db413a8607083e105c2e1827902a5049e06083bb137602840d780d905760e8c05583db02fa049c0de869903da1ccc718821b1cae0e7c101836902221df41f783c707e6258423582111106128c8d341278462049c0bf42bb835e030413d80ab12b20ade3ce871b100205f212ec9691105038e0de8883021a0a64071807c84531a641d183411ff209741144145845e25a4648814521750ac61ed879d0f361c6c39e8b15012e003c0e682bb03a5062e1e18102800f001c0c542ad800e340a153c0071955069e00381a6830b001c0c242a5800e4442151c00722150a7e0039114851f001c706428d800e3822144c007172906f600381bc850b001c5534281800e308a13ec007155509ee0038c2084db001c68f426b800e2b4a12fc00717a9096e0038ca884b3001c5cd4257800e2b52124c0071c0d08e60038d52846b001c6c04227800e3802112c007183508860038df8843f001c6fb4211800e3072103c00716ad08060038b5a83ff001c6e141f9800e36ba0fbc0071b7907d60038dbe83e3001c6e341c9800e37020e3c0071a1107160038c608387001c64b41bb800e2d720dbc007191906d60038cac835f001c5dc41ad800e37120d4c0071bf5067e0038e108333001c5964197800e333a0cac0071989064e0038c408323001c66f417b800e33820b6c007197d05ae0038cd882cb001c6ff4163800e346a0afc0071af5055e0038d7682ab001c6b44151800e35f20a7c0071afd052e0038d848247001c629411f800e360a08ec0071655046e0038dec822b001c6514113800e3522088c0071831040e0038de481eb001c5bc40f3800e34ea077c0071a9d033e0038cec8197001c69540c9800e3532063c007191103060038be68177001c6aa40b9800e2c62055c007181502860038aac8123001c61e408b800e31e2043c007188d01e60038c7280eb001c63a4063800e313202ec00718e100ce0038ad08057001c5674027800e2ec200cc00718ed005e0038c7a8027001c18a400d86d6001e1b8800d000e009c0018c6a801b0dc40068007002e004c23b80270032318c628856b188a0db462f84a70382018c2678a9b044a30ec0228b5f0056312c598874d0cc60b3c42891ae8057005c21784a70ad60eb401d81d900da02443948721080a1c6c3d284810b563cea00cc371001a009c0128013002e001c6288c4b0ad600ec09f81d9188a1fb40378c3f0e521c9c3ab871b0ea23cec8cb8297000e324461d8447096a312c5618ac7001a149c06c88ed0276042408a80f317ba03f4158815680270dc400b83ad001a001c0138c5118ca31141b68c5f0032318c0098c6d0b96028484e8905007630ec0ee8c4b22de315a009c00d004e01541de83610a2e14441af83f307ee001c6288ac9002e0eb403a80f513421aec0b686370aa23e342fe91750cf6112c62b866100260a9c61f4019801a001c00b836d18be01546288ac9004e01d402c8025189631b401d81d91ffa071200bc371000e2eba006c37106b2001e0158371000e00640dd802709f600341b68017008e000c6dc8d7303d62cc43a68055024a131c4fc8d65059e1e54347830d139100ae00b80270006032a006c017001a009a00cc027000606dc00bc371000e0064013803303d613ec80981b31692005c0d48f570e9a2cc40238075005645bc74e8079024a047c2b08d65059e01743ca8189043229bc62e84c7022226aa03cc007004e00cc0f584fb172e051c0d481b3000624a2015c0070032009c0158033036607ac27d8eaf221e005c3a68b3106da011c1d780030fca08640f982ab22fa01e406f82ad038a04948ba8dba80670dc40158027000e07ac0d9801906da0ebc03a800300660ddc6da8b671b9601546b782d10ad601e45628a0319a637747cd80d1010e327411781ef1dbe036c0a290b504de26841c883bd1696086457c831f1d2d021e1b68db5008e009c0018a9b07b2374c2f483bd045a42d40b940798f5e)) (q (ReplayFast.packedGroup 6 0x199433581bd03e201041a08197031a021407c90e10162433405b40419c6e00ec08690a901ca04dc8f4815c806307fc00081ad205a07e40aa834b076a07840168197010a00c40fb80fb12d2402c1a7403182aa07840168197010a159c02783b5000206b425e8071209e09440b887290e421c9c0fa8109093e1e143d08751078211348ad8bf1037a1ff42c480e1172612840c28ef880230b0c096400d81b22572004ca8f0f3d0016769811907fa1c9a000c0430366011c0068011006212f4000800500822d7c026800909f61d3459882cf13f2060c3ca8705210e08640de8f6f010500260068011077607fc11a83d5206e07ec8f9879f0e4206f4272872d225601ec004907a809b07540f581ff224a08d2020c001000a06cc023859f00da07ac27d8b9705ba051c4944005801a004401884bd08aa06cc023859f0afa159403483a5158a00140ca815502ae0a7c81b8b5f15321e7c01f872701a205442728b970ea2113445e8eaf026a1384660403f83aa07a403881bd04f21c9a000c00d0062167c000803f029e09240e485f7036207ac1ea81650f3e0ef485a8b04807f00c400084550a46003400883bb06ea049c0aa81bb044a15ac8278ac503ba065c0de81ef038600e476987210e4a1cb439d824c800300340348001029d00de1ea879e806306cc023800d006200dc0fb815f06d247cc4368103037a08845af84fb166245d45704037801a004401881b3008e0eec2cf8025006e07fc0368235051201545af81fb224a47cc06881d5037a00fc83784c900de064402681ab20f6037c1ed81cb1b3d00fe0d9804716be015401282890a4601647b9822722fa0aac5c080df009a064201bc00d002200c429181b3008e0eec2cf8565000a01a40ab815516be00f40688037029613242e191cb037a07a41a480550332011c03290370e421c9c38c8751085a47bc09a81950212046403580fd011205442f6821c806f06cc0238b5f01a200f402a81990a4601640a884b102322e040ca8037037a07a47b9804d035645f406f40379d1605fa002c00d06d205540fd80048063011c00680110776167c01b821f15b6053c0e485f703f644948f9886d00aa07540de824900623e6c19280d1099201bc483830b009a0a5201bc20306ea0104000812700220eec2cf81bb044a00dc0de803103e218cc0f884c903d603b40dd803f008e070c06c806f032e0c2c07e8295130d01be0868d6123dd00c634c805503d6148c0d98047146e466c8ba8f73045200fc27f84f722fa0aac81980fd0c860d94554808d006100de0aa856b001a00040938225008201540f58011077607740b0803701da07c42e38633149500de03581bb074607ac29180470d1a466c8df8599006e15d40e1822b007200d4037813d1ea9000600683bb06ea00040aa40059c760f3c0f091ad0e5d00060fd83cf03c20014000827680db37ac0ff406983f60f3c0f08005026201c2021c043001a00441dd807d013200ec03484bd00da092c39087250e4e08d43968e370e7639243f78155032a0da414f88a102ae1e7c2308151040a139433181b70b2a03640f681e681330034008807d0192032c11c84bd0ad62b14079816d06d244940d8811303aa03bc1028105018d01f600682a500d201c4394871b00fa092c4d9815480fb0a942b280cb03b607ec7a140698192092c0af400980122ae2021c0a1001a0334006801103820264021806913da01f411a80b3036e01145af80b902a22e040ca89691ab6324205cc1c1008a2d7c068805502d2148c1028059032a052c81b84c90e4e1d448f740b381b20f6c0dc879f151e06f203ec00d002227b480e81e509de1c9c5528751083e0f6c20b81b723de01f40ca820502a1010e04c800d00d20da402140998a46003400883bb0172032c0fd80cf02260154071823900d247cc89281bd03aa38c4399825d007e13cc2ba80b306160262071c0cb10da01a2067c00d06d201a2066c9a30496053a03ec011023200341dd8565203a079427787290e422a9424f872d0f4a101403e85870b56121a053c24904b613a40f280a681830924483901d09d207943938aa50ea2107c20b91ee814f0f6c55240a1801a0dd4034c0f304960552021c9ed02ad01062938148802719bc85890d08023004c020800d019e071c0b18011156a45bc8f981bc80830044067801303d6058c0d984fb0e9a2cc42b082a90d1e060a008c00d038e0ab48928ab4801b004405583bb024a097c1ea84bd0366010402181af001a1d34598916f02fa198c2b581fb01c611840c487b9014e1cb40bb8e3b0221010e0088041024a097c25e80ab07aa0364766874d166208b433180cc808300440d98047024a097c25e80ab07aa11540508523077609ec2b28283110601ac0068041010a0ec40888055045e15a40be813d03f6010c0de8217225613f42274043a362077c8e087c08083003413d8565002206cc02380ab024a0f5412f8349077601942cf81af1dba08441b4811102ee0ef43be817d018a07ec02080df057e06f2008c00d01560d241dd8065019e049406084bd07aa0044143827b00d206f40f6817d0ad60a0c4418043042204641b484591dca044433183ef043501a600880c1024a0f541a483bb00ca05f42b580691dba220c1088043840a068a008c1c10182010c09283d508aa033c25e828504fa0eec0d783e501b2) (ReplayFast.packedGroup 6 0x2e040564007805a00140008281003e06b2002c00707260e1401680110009001e0038011806200b40058001050206b40d4803d206e12f41ea836906ea09a4393811b051a02b4724820508c2198c5984007805a00c4005857d00020a040d681b50352001c1b48375206e036425e8cbb0bd2046c392872708661df43d387511c920fbc09d801108c100c6016800b00020e8c0188041074e0e4c0218969021203ec2238b4b008a02141598281035a00f47d7804b009e046c45e8b911ab23e6c7c4404387260012020c0310566002c1d1802d0342002c0008281035a06d41ed8ed301b21c941ba873b051a090417c80ba806300b400580010062010407d8d2f088e3eac5a5804512d23244042839300d609640de903f06162a5c11d849107be3c9c6ac85fd016202d416c916c80830e4c1d1800580020a040d681b506d2001408d88bd015900c6223800b074600b40358001031e00c407d80a51a5e09641844031801600b40008281035a06f40da903f01fa0da455c8005023601fc056805522a23982016c003001500a61ea81e2803b0a640de401b9fb6003c6d5400d81fe007411f81e9134a0f8467c8a9101b6015a005c00b001a0004140400d801600341b48375022240b43e3400d8156002e000800b051e049c036902d0491002e00d800d0016000400f837506d200a4816802d00e605aa014c90700e6096a00fc1b500e605ea005c00d0016006c1b481b3005205ac0ab810d206e078439487210e4e1c6c71b8751003d00a61ba802903660da402a902d1f36241c0a780d1206e078439487210e4e1c6c71b8751052247bc0de84bd030e010a014c1b3000205ec08690370e521c84393811f0e3638dc3a881e1003f0a447bc81bd227e1e7a006c01b0016007c0a6837506d206cc00681150732055c06c83db1da62ae4018818b0f3e1c9403f800f088e139439d8f970ac2025c14b822d01ee45741e6400d801a0da40a68055205a3e6c407825b029e034406283db1da62ae401880df0f3e1c94393807f001e010c272873b0ea23e5c2238d9f012e0a5c0de91c501ed00361b4814d007a148c00081b504b20a3408d80d907b63b4c55c803100aa0034393807f001e06a408f80ad0ea23e5c2238059052e067c07b84c91f95007e005801b0a4600040428049007a0dd41b480410052055c07a81e10ace4344394871b003e010c07d8c9112d23e5414b8321049e074200fc03d21a2007c39340298366012401e805502d240b476f80610052053c06d81bd028a087c25e83d50025010601e8259051a046c0bb8055023e036c06e90d1028a1c9c0d4801f9c9212f41ea80131e1a00fc0de842d0415002e00d801f00160dd41b480410546407475480c10e4e105c20f902d0ea247bc0b54041800202ec0bd901d1d5204343938417083e411200fc001003e0dd41b482a31d52029c1ed902d0229007e0da8e710175002e00d801f000201040228085003e00f41ba83690546079480e8ea909de1ca4390872707a2105c20f84050eae1cb43a88a89008603ec4b480b7100a0424116813902b20574005813f017a01dc08e8bdc8087087c8168102808302ec0d483691d5203ec4b4844702360f445a58fe9040a04a200fc00106ea0f541b48ea9054602ea00dc1ff0036148c00f814d038606cc06c8ed30062055439487210e4e07dc0f085670e3638dc3a88041032e043407380e50266069c0e6832d03e644ea020ced30e4e1d443e781f50e421cb406c81b3000206b402081f91fc638ec08481f30f2607c4264813b065a0ccc89d81bc808301ac76987270ea21ca424f81550ace078406c81b3037640b40208109026a04cc25184c9065a07c407586b707e61c3c331867d1e021a242c585fd071613945cc404182aa159c3c981f10b9a3cac13184e5229606f2016cc03022a0a9c0164031897a036476983d90bd21c9c3a88e49027604d41508fd508c209cc17081171d69007e00d8001035a070c07980d91da61c94393873b0ea21f3c0fa801f032e043404091ef013a04cc0eb84a3099207dc19681bd03e21a44758401f8036070c76987270ea21f3c0fa87250e761ca438d875701e6079406c8b43089a00c40fb80410a060724275801f037a03f44c2805f06a501060f28001035a40b40fc834b009e05c408482ed02a900c676987270ea21f3c0fa844d1c921c9439d87290e36079406c8455097a0f640b38dab027604d47ea8461012e01fc007815504e6042408b833501e211b481c401b83fe00c402081b302aa0784021819700e21ca4390871b1c6e0a440de818703d208fc8958bc103ee006c0a384bd1cb2013406880a8808700c4020815503c206cc0e481bb008a148c0428029037a01c4394871b008607dc07d8c91088e3e545a582971e4e40e409e837c808705542b384bd00862c42026c10d04aa1d3c8f740438a7e2e4a020c031008a023c2918001035a06ec0798503039200ec0f2901d09d604ac39487210e4e127c3ab871b0e5a1d4402081f70086065c086887701ca1fdc0fc8e2f02ba07d41df819d033601340f8812101d61e4c35b838b07ee3ae40578be904dd01361008207099217348c18135026e163406a8c29065e38fa021c045192225a414b81091fc607e402a837d027a40e40aa4041a03a1c9c3a887290eae1c840e484eb03ca00040d6808f08aa12f42fd8b930cc6))) (q (q (ReplayFast.packedGroup 5 0x4f40a082970c9a05cc17f822d01fa024c04d819301a6035c302829b04a63dfa006c001003e127c2c5866f037a048c000801300c606cc10681f30022009c00580911dc21c9439d80390e36006a005c001004e003400580010009003600080088017000438d802103261e140098063003e06cc013801104ae00cc00e826704ca048c0068023229201e40de82990016073c8da80e703e6005c08489a1099a1aec775832b09360ef479a82ae8047000401081930026018c00f81b3004e00440069149004606f200ec01f0039008e850829900150076000871b0042064c0098063003a0034091401d8002007407f81bd0e3600840c98785093e004c03181b3004e004412b826b005600cc01181231cb60a640058d8d03a246d40738079001e05040a180170216043c26680e9087a10fc014802d1e4e09c411e877f20e2177c272866d0b1500b6000801300c6027c7cd4029920204bc10a88fa804700040de8193008e095c01980a31dfe3c9c01a82f302450076000871b0042064c3c2801300c606cc01380110246159c0069149037a396c14c800b138236348da80e700f2005c26689df025e0854834400d800206cc12b8033027a051c0e8800d00390086000801300c6011c0138257006601ac22380fb192202145a58123052e3e54793856703c209fc0e8401380421c6c00940218002009c394901c8027004c000802713660712009c0010eae127c01381c509de00ec0f280130002071400380010a4e009c0f2803b038a048c0008757093e13bc2b3813f02b63f6c5b690390b16057413a830f0302193430381a50eb21d6c3b787a91f7207f200fc0010ace048a009c1230ace04fc06140118002021a005c7490e8e1c6c3938489207100260f08122800b009c02e81c507aa00140488087097a0364004801906ea3aa403a8063006e17a401f828a801300140488027010e036402e81c507ca0f5400481ed00ba021c25e81050121002601381bd020e00240f589c503ba048a004c0910462018a002c005004e071401e805d07aa002400c8087097a3aa40318cbb085a048c10b801303790026002805d038a0f54013803304ae021c25e800903da03e40f7812300c6076455289c909ca421c26a400980ba009c02281bd001206cc1ba911d00ea2d7c3a689f1031100261ea8063042601e41b48205041100160028026800f0dd403a40058326071402e8087097a00a2000c005000209b400281c706ea058c8168022800b00440058005000e00b4000817b035a0a0408690370e521c84393871b1c6e39247f281a90746110408f8021037a03fc34c847307a20022008c005005a0004140817b035a) (ReplayFast.packedGroup 4 0x9a006c0010016024424f801f004e004477087d90b161c9c3a8800d002e1bac37490ae801b0004091800100160244013801f093e162c006801b037a01740088ee10e4e1d4438d800f005e04f400a81d103260a5c15c900d13c204240108132801f000400580910026018c00f849f0b16003400d805d0cc600740118215004200040de8011004e002c0488ee10e4e1d44392873b0cc600e438d801f005200ac0e8800f01260b0c4c9813b0ffa0de2015c2b9057a2642014c001004e002c0488ee10e4a1cec0098063008e00a4015807f0102064c035805b006900ae0008293037a0044013800b01223b8439387510e4a1cec33180390026018c0238093012a0b0c1e8813b094611bc080806b017d00a600081bd0cc6009c04880390e1a1c4c3fe84cd048a019c4f0807f0446024c04a82bd058629442038a5280470004009806300160244013801f093e162c331800d003600740de8ee10e4a1cec01c871b008e06cc12b8033045a05bc095802101262bf4007803503a2014c02882b91342016c4ca402181b2004200ec001037a024402381b300222e5c0b9861d05523694746870d0ffa03640a9401b800201743668011004e002c0488ee10e4a1cec33180390e36004c031801f008e06cc135802b056607a4106834103e6048c7ed81cf001e)) (q (ReplayFast.packedGroup 3 0x4c03181b3004e0044005809100123b84006872509ca1cec00a800f20e208b411b400f8002005400980630016002400684e50246004401380911dc21c9c72487510e4a1cec01c871b003e06cc007802f027a074414b80211f76025c0c9822d02ea07a40de82bd056a005c02e844722c9005e22a845f020e3fba00ac001001200341aa81c4801f000400980630016002400684e50246004401380911dc21c9439d87211c6e00e43c2871b008e06cc5cb817903d208b40de800f006a01ac0c980810532451485f8092801f00040088027001602440048ee10e4a1cec00684e50072004c03181b301b22bf2004c0010012) (ReplayFast.packedGroup 2 0x2002400c80030116009c0088257038a001c03180050166024410781bd20da1c9c3a8800b09ca1e7c7bc810912d2064c0df81228017000412b820f037a000c0458acd024609840c9400780020714003800100120064012800480130024000800b0e5201c4013400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27020 : (runProg 6 (evenMask 217) (s27020,get4 s27020 0) p27020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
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
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h36 h38 h44 h68 h72 h85 h88 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u80 := (R u88 (R u72 (R u68 Z396 68) 72) 88)
  have u104 := (R u88 (R u72 (R u68 Z398 68) 72) 88)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1183 88),(R Z5181 u14 14),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2222,(R (R Z6982 u70 70) u98 98),Z2222,Z2222⟩,⟨(R u57 Z2949 57),(R Z7809 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4228,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1402 27),(R Z5853 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,(R Z7178 u98 98),Z2403,Z2403⟩,Z3192⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4486,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1551,(R (R Z6318 u80 80) u104 104),Z1551,Z1551⟩,⟨(R Z2588 u98 98),(R Z7439 u80 80),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3300⟩,⟨⟨(R u27 Z941 27),(R Z4912 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z6585,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2766,(R (R Z7609 u85 85) u104 104),Z2766,Z2766⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5312,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2239 44),(R (R Z7013 u70 70) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z2998⟩,⟨⟨Z488,Z4290,Z488,Z488⟩,⟨Z1476,(R (R Z6062 u70 70) u98 98),Z1476,Z1476⟩,⟨Z2434,(R Z7255 u98 98),Z2434,Z2434⟩,Z3208⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4548,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1591 91),(R (R Z6410 u85 85) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,(R Z7474 u80 80),Z2644,Z2644⟩,Z3372⟩,⟨⟨(R (R Z1012 u4 4) u24 24),Z5039,(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,⟨(R u101 Z1904 101),Z6658,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2808,(R Z7697 u104 104),Z2808,Z2808⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4142 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1351,Z5488,Z1351,Z1351⟩,⟨(R u101 Z2304 101),(R (R Z7060 u71 71) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z544 91),Z4352,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1511,(R (R Z6118 u71 71) u85 85),Z1511,Z1511⟩,⟨Z2450,Z7317,Z2450,Z2450⟩,Z3257⟩,⟨⟨(R u1 Z842 1),Z4640,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u88 Z1647 88),Z6497,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2660,(R Z7527 u98 98),Z2660,Z2660⟩,Z3441⟩,⟨⟨(R u88 (R u68 Z1034 68) 88),(R Z5090 u14 14),(R u88 (R u68 Z1034 68) 88),(R u88 (R u68 Z1034 68) 88)⟩,⟨(R u101 Z1998 101),(R Z6918 u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2857 u120 120),(R (R Z7744 u98 98) u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3747⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),(R Z4180 u14 14),(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u91 Z1384 91),(R Z5748 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R (R Z7129 u71 71) u98 98) u104 104),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3155⟩,⟨⟨Z618,Z4420,Z618,Z618⟩,⟨Z1535,(R Z6201 u104 104),Z1535,Z1535⟩,⟨(R u121 Z2532 121),(R Z7375 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3274⟩,⟨⟨Z911,Z4682,Z911,Z911⟩,⟨(R Z1814 u100 100),(R Z6550 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7580 u85 85) u104 104),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3515⟩,⟨⟨Z1105,(R Z5132 u14 14),Z1105,Z1105⟩,⟨Z2162,(R Z6948 u70 70),Z2162,Z2162⟩,⟨(R u121 Z2930 121),(R Z7767 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5190 u14 14),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u44 Z2227 44),(R (R Z6992 u70 70) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2955 57),(R Z7813 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4244,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1423 91),(R Z5869 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,(R Z7207 u104 104),Z2409,Z2409⟩,Z3196⟩,⟨⟨Z724,(R Z4500 u120 120),Z724,Z724⟩,⟨(R u27 Z1558 27),(R Z6350 u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2593 u98 98),(R (R (R Z7445 u80 80) u98 98) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3309⟩,⟨⟨(R u91 Z970 91),Z4954,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),(R Z6612 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2777 u38 38),(R Z7627 u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5404 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z7024 u70 70),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z498,Z4304,Z498,Z498⟩,⟨(R Z1494 u85 85),(R (R Z6070 u70 70) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2438,(R Z7268 u104 104),Z2438,Z2438⟩,Z3219⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4598,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1598 91),(R (R Z6418 u85 85) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,(R Z7492 u85 85),Z2648,Z2648⟩,Z3378⟩,⟨⟨(R u68 Z1018 68),(R Z5065 u14 14),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1959 37),Z6678,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2814,(R Z7709 u104 104),Z2814,Z2814⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4154 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,Z5493,Z1355,Z1355⟩,⟨(R u101 Z2313 101),(R (R Z7082 u71 71) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z554 91),Z4368,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1521 u14 14),(R (R Z6132 u71 71) u98 98),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u44 Z2454 44),(R Z7343 u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3262⟩,⟨⟨(R u65 Z872 65),Z4652,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6509,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u36 Z2664 36),(R Z7531 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3447⟩,⟨⟨Z1051,(R Z5095 u14 14),Z1051,Z1051⟩,⟨(R u121 Z2096 121),(R Z6930 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2865,(R Z7754 u98 98),Z2865,Z2865⟩,Z3756⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4192,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1389 91),Z5752,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,(R (R Z7134 u71 71) u98 98),Z2374,Z2374⟩,Z3174⟩,⟨⟨(R Z643 u14 14),Z4440,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1539,(R Z6242 u85 85),Z1539,Z1539⟩,⟨Z2553,(R (R Z7401 u80 80) u98 98),Z2553,Z2553⟩,Z3278⟩,⟨⟨Z922,Z4690,Z922,Z922⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6558 u98 98),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u37 Z2714 37),(R (R (R Z7589 u85 85) u98 98) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3522⟩,⟨⟨(R u88 Z1132 88),(R Z5146 u14 14),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6953 u70 70),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2934 121),(R Z7772 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1238 88),(R Z5218 u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6997 u70 70) u98 98),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2975 121),(R Z7817 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z475,Z4256,Z475,Z475⟩,⟨(R u91 Z1429 91),Z5898,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2417,(R Z7240 u104 104),Z2417,Z2417⟩,Z3200⟩,⟨⟨Z728,Z4520,Z728,Z728⟩,⟨(R u27 Z1566 27),Z6365,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,(R (R Z7450 u80 80) u98 98),Z2623,Z2623⟩,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z979 91),Z4980,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R Z6616 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,(R Z7688 u98 98),Z2797,Z2797⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4124 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1324,(R Z5412 u120 120),Z1324,Z1324⟩,⟨(R u37 Z2281 37),(R Z7029 u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3052⟩,⟨⟨Z506,Z4320,Z506,Z506⟩,⟨(R Z1499 u85 85),(R Z6082 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2442 44),Z7285,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3239⟩,⟨⟨Z796,Z4612,Z796,Z796⟩,⟨Z1618,(R Z6426 u85 85),Z1618,Z1618⟩,⟨Z2652,(R Z7512 u98 98),Z2652,Z2652⟩,Z3386⟩,⟨⟨(R u88 Z1026 88),(R Z5076 u14 14),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1969 37),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2829,(R Z7735 u98 98),Z2829,Z2829⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4163 u14 14),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1364 27),Z5655,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2322 101),(R (R (R Z7097 u71 71) u85 85) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z565,Z4388,Z565,Z565⟩,⟨(R Z1526 u14 14),(R (R Z6138 u71 71) u104 104),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7357 u98 98),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3266⟩,⟨⟨Z896,(R Z4660 u120 120),Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6534 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2675,(R Z7542 u104 104),Z2675,Z2675⟩,Z3472⟩,⟨⟨Z1067,(R Z5108 u14 14),Z1067,Z1067⟩,⟨Z2117,(R (R (R Z6936 u70 70) u80 80) u98 98),Z2117,Z2117⟩,⟨Z2873,(R Z7758 u98 98),Z2873,Z2873⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z4200,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1394,Z5820,Z1394,Z1394⟩,⟨Z2379,(R (R Z7146 u71 71) u104 104),Z2379,Z2379⟩,Z3179⟩,⟨⟨Z666,Z4452,Z666,Z666⟩,⟨Z1543,(R Z6261 u104 104),Z1543,Z1543⟩,⟨Z2561,(R (R Z7412 u80 80) u85 85),Z2561,Z2561⟩,Z3282⟩,⟨⟨Z929,Z4704,Z929,Z929⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6564 u98 98),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u101 Z2729 101),(R (R Z7594 u85 85) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3563⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z5171 u14 14),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u44 Z2175 44),(R Z6958 u70 70),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2939 121),Z7789,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4050 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z5264 u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u44 Z2235 44),(R (R Z7001 u70 70) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2979 121),Z7852,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z483,Z4272,Z483,Z483⟩,⟨Z1455,(R Z6046 u70 70),Z1455,Z1455⟩,⟨Z2430,(R Z7251 u98 98),Z2430,Z2430⟩,Z3204⟩,⟨⟨Z733,Z4532,Z733,Z733⟩,⟨(R u91 Z1584 91),(R Z6372 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,(R (R Z7463 u80 80) u104 104),Z2632,Z2632⟩,Z3325⟩,⟨⟨Z989,Z5022,Z989,Z989⟩,⟨(R u101 Z1899 101),(R Z6622 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2803 u120 120),(R Z7693 u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4132 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1344,Z5457,Z1344,Z1344⟩,⟨(R u37 Z2290 37),(R Z7035 u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3091⟩,⟨⟨(R u27 Z522 27),Z4336,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1504,(R Z6098 u70 70),Z1504,Z1504⟩,⟨(R u44 Z2446 44),(R Z7303 u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3246⟩,⟨⟨(R Z802 u8 8),Z4626,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u88 Z1634 88),(R Z6445 u85 85),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2656,(R Z7522 u98 98),Z2656,Z2656⟩,Z3413⟩,⟨⟨Z1030,(R (R Z5084 u14 14) u120 120),Z1030,Z1030⟩,⟨(R u37 Z1973 37),(R (R Z6909 u70 70) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2853 u120 120),(R Z7739 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4172 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1380 91),Z5735,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),(R (R Z7120 u71 71) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u44 Z578 44),Z4404,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1531,(R Z6150 u71 71),Z1531,Z1531⟩,⟨Z2511,(R Z7362 u104 104),Z2511,Z2511⟩,Z3270⟩,⟨⟨Z905,Z4674,Z905,Z905⟩,⟨Z1765,(R (R Z6538 u98 98) u104 104),Z1765,Z1765⟩,⟨(R (R Z2694 u100 100) u120 120),Z7564,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3508⟩,⟨⟨Z1101,(R Z5120 u14 14),Z1101,Z1101⟩,⟨(R u44 Z2130 44),(R (R Z6941 u70 70) u80 80),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2884 u24 24),(R Z7763 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3823⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4212,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1398 27),(R Z5849 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,(R (R Z7150 u71 71) u104 104),Z2388,Z2388⟩,Z3184⟩,⟨⟨Z703,Z4468,Z703,Z703⟩,⟨Z1547,(R Z6293 u80 80),Z1547,Z1547⟩,⟨Z2578,(R (R Z7419 u80 80) u85 85),Z2578,Z2578⟩,Z3293⟩,⟨⟨Z933,(R Z4720 u120 120),Z933,Z933⟩,⟨(R u37 Z1879 37),(R Z6572 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R Z7602 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3570⟩,⟨⟨Z1162,(R Z5176 u14 14),Z1162,Z1162⟩,⟨(R Z2217 u108 108),(R (R (R Z6963 u70 70) u85 85) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7805 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z5187 u14 14) u120 120),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2224 44),(R Z6983 u70 70),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2950 57),(R Z7810 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4230,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1403 27),Z5854,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,(R Z7180 u104 104),Z2404,Z2404⟩,Z3193⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4488,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1552,(R (R Z6320 u80 80) u104 104),Z1552,Z1552⟩,⟨(R Z2590 u98 98),(R Z7440 u80 80),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3302⟩,⟨⟨(R u27 Z945 27),(R Z4914 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6588,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2768,(R (R Z7610 u85 85) u104 104),Z2768,Z2768⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5320,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z7014 u70 70) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z491,Z4292,Z491,Z491⟩,⟨Z1477,(R (R Z6064 u70 70) u98 98),Z1477,Z1477⟩,⟨Z2435,(R Z7257 u104 104),Z2435,Z2435⟩,Z3209⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4552,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1592 91),(R (R Z6412 u85 85) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,(R Z7481 u80 80),Z2645,Z2645⟩,Z3373⟩,⟨⟨(R Z1013 u4 4),(R Z5058 u14 14),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1939 101),Z6660,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2810,(R Z7706 u104 104),Z2810,Z2810⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4144 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1352,(R Z5490 u120 120),Z1352,Z1352⟩,⟨(R u101 Z2307 101),(R (R Z7071 u71 71) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z546 91),(R Z4356 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1513,(R (R Z6129 u71 71) u98 98),Z1513,Z1513⟩,⟨Z2451,(R (R Z7322 u85 85) u98 98),Z2451,Z2451⟩,Z3258⟩,⟨⟨(R u1 Z849 1),Z4644,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u88 Z1650 88),Z6498,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u36 Z2661 36),(R Z7528 u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3443⟩,⟨⟨(R u68 Z1035 68),(R Z5091 u14 14),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u36 Z2028 36),(R (R Z6922 u70 70) u98 98),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2861,(R (R Z7745 u98 98) u104 104),Z2861,Z2861⟩,Z3749⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4182 u14 14),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1385 91),(R Z5749 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,(R (R Z7131 u71 71) u98 98),Z2367,Z2367⟩,Z3158⟩,⟨⟨(R Z639 u14 14),Z4424,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1536,Z6237,Z1536,Z1536⟩,⟨Z2537,Z7388,Z2537,Z2537⟩,Z3275⟩,⟨⟨Z913,Z4684,Z913,Z913⟩,⟨(R Z1815 u100 100),(R Z6552 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R Z7585 u85 85),Z2700,Z2700⟩,Z3517⟩,⟨⟨Z1112,(R (R Z5134 u14 14) u120 120),Z1112,Z1112⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6949 u70 70) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R Z7768 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1232 88),(R Z5191 u14 14),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R (R Z6993 u70 70) u98 98) u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2956 57),(R Z7814 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4248,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),(R Z5870 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2413,(R (R Z7217 u85 85) u98 98),Z2413,Z2413⟩,Z3197⟩,⟨⟨Z725,Z4504,Z725,Z725⟩,⟨(R u27 Z1559 27),Z6358,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R (R Z7447 u80 80) u98 98),Z2594,Z2594⟩,(R Z3311 u120 120)⟩,⟨⟨(R u91 Z971 91),Z4955,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),(R Z6613 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2778 u38 38),(R Z7629 u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5405,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2246 44),(R Z7025 u70 70),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z499,Z4308,Z499,Z499⟩,⟨(R Z1495 u85 85),(R (R Z6071 u70 70) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2439,(R Z7269 u104 104),Z2439,Z2439⟩,Z3233⟩,⟨⟨(R Z776 u71 71),Z4600,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1603,(R (R Z6419 u85 85) u104 104),Z1603,Z1603⟩,⟨Z2649,(R (R Z7493 u85 85) u104 104),Z2649,Z2649⟩,Z3380⟩,⟨⟨Z1019,(R Z5066 u14 14),Z1019,Z1019⟩,⟨(R u37 Z1960 37),Z6684,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2815,(R Z7710 u104 104),Z2815,Z2815⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R Z4156 u14 14),Z88,Z88⟩,⟨Z1356,(R Z5503 u120 120),Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R (R Z7085 u71 71) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z557 91),Z4372,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1522,(R Z6134 u71 71),Z1522,Z1522⟩,⟨Z2455,(R Z7345 u104 104),Z2455,Z2455⟩,Z3263⟩,⟨⟨(R Z878 u85 85),Z4656,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6518,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2665,Z7536,Z2665,Z2665⟩,Z3449⟩,⟨⟨Z1063,(R Z5096 u14 14),Z1063,Z1063⟩,⟨(R u121 Z2102 121),(R (R Z6932 u70 70) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2867,(R Z7755 u98 98),Z2867,Z2867⟩,Z3757⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4194,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1390 91),Z5789,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,(R (R Z7135 u71 71) u98 98),Z2376,Z2376⟩,Z3175⟩,⟨⟨Z647,Z4444,Z647,Z647⟩,⟨Z1540,Z6249,Z1540,Z1540⟩,⟨Z2554,(R Z7402 u80 80),Z2554,Z2554⟩,Z3279⟩,⟨⟨Z924,Z4692,Z924,Z924⟩,⟨(R u36 Z1821 36),(R Z6560 u98 98),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u37 Z2716 37),(R (R Z7591 u85 85) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3524⟩,⟨⟨(R u88 Z1134 88),(R Z5158 u14 14),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2168 u98 98),(R Z6954 u70 70),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2935 121),(R Z7773 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5221,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6998 u70 70) u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2976 121),Z7833,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z480 u14 14),Z4260,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1430 91),(R Z5902 u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,Z7242,Z2418,Z2418⟩,Z3201⟩,⟨⟨Z729,Z4524,Z729,Z729⟩,⟨(R u27 Z1570 27),Z6366,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2626,(R (R Z7451 u80 80) u98 98),Z2626,Z2626⟩,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z980 91),Z4991,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R Z6618 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2800 u120 120),(R (R Z7689 u98 98) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4126 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1327,Z5417,Z1327,Z1327⟩,⟨(R u37 Z2284 37),(R Z7031 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u44 Z3069 44)⟩,⟨⟨Z507,Z4322,Z507,Z507⟩,⟨Z1500,(R Z6088 u70 70),Z1500,Z1500⟩,⟨Z2443,(R Z7296 u80 80),Z2443,Z2443⟩,Z3240⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4616,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1622,(R Z6433 u85 85),Z1622,Z1622⟩,⟨(R u36 Z2653 36),Z7513,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3388⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),(R Z5079 u14 14),(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨(R u37 Z1970 37),(R (R Z6896 u70 70) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2830,(R Z7736 u98 98),Z2830,Z2830⟩,Z3694⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4164 u14 14),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1377 27),Z5660,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,(R (R (R Z7099 u71 71) u85 85) u104 104),Z2325,Z2325⟩,(R u121 Z3136 121)⟩,⟨⟨Z566,Z4396,Z566,Z566⟩,⟨Z1527,(R (R Z6139 u71 71) u104 104),Z1527,Z1527⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7358 u98 98),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3267⟩,⟨⟨Z898,Z4664,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6535 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2677,(R Z7543 u104 104),Z2677,Z2677⟩,Z3475⟩,⟨⟨Z1068,(R Z5115 u14 14),Z1068,Z1068⟩,⟨(R u44 Z2118 44),(R (R Z6937 u70 70) u80 80),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2876,(R Z7759 u98 98),Z2876,Z2876⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z4204,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u27 Z1395 27),(R Z5839 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,(R (R Z7147 u71 71) u104 104),Z2380,Z2380⟩,Z3180⟩,⟨⟨Z668,(R Z4456 u120 120),Z668,Z668⟩,⟨Z1544,Z6277,Z1544,Z1544⟩,⟨Z2568,(R (R (R Z7413 u80 80) u85 85) u98 98),Z2568,Z2568⟩,Z3283⟩,⟨⟨Z930,Z4708,Z930,Z930⟩,⟨(R u36 Z1830 36),(R Z6569 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u101 Z2732 101),(R (R Z7595 u85 85) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩,⟨⟨Z1148,(R Z5172 u14 14),Z1148,Z1148⟩,⟨Z2207,(R (R Z6960 u70 70) u85 85),Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7794,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,(R Z5294 u120 120),Z1254,Z1254⟩,⟨(R u44 Z2236 44),(R (R Z7010 u70 70) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z484 u14 14),Z4280,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1461,(R (R Z6050 u70 70) u85 85),Z1461,Z1461⟩,⟨Z2431,(R Z7252 u98 98),Z2431,Z2431⟩,Z3205⟩,⟨⟨Z739,Z4536,Z739,Z739⟩,⟨(R u91 Z1585 91),Z6377,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,(R (R Z7464 u80 80) u104 104),Z2639,Z2639⟩,Z3326⟩,⟨⟨Z993,Z5026,Z993,Z993⟩,⟨(R u101 Z1901 101),(R Z6624 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,(R Z7694 u98 98),Z2804,Z2804⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4136 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1345,Z5474,Z1345,Z1345⟩,⟨(R u37 Z2291 37),(R (R Z7043 u71 71) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3096⟩,⟨⟨(R u27 Z524 27),Z4344,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1505,(R Z6102 u71 71),Z1505,Z1505⟩,⟨(R u44 Z2447 44),(R Z7307 u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3247⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4628,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u88 Z1641 88),(R Z6493 u98 98),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u36 Z2657 36),(R (R Z7523 u98 98) u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3415⟩,⟨⟨(R u68 Z1031 68),(R Z5085 u14 14),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1974 37),(R Z6911 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2854 u120 120),(R Z7740 u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R (R Z4174 u14 14) u120 120),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u91 Z1381 91),Z5736,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z7124 u71 71),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u68 Z593 68),(R Z4408 u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1532,(R Z6156 u71 71),Z1532,Z1532⟩,⟨(R u121 Z2516 121),(R Z7372 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3271⟩,⟨⟨Z906,Z4676,Z906,Z906⟩,⟨(R u36 Z1773 36),(R (R Z6539 u98 98) u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2695 u120 120),Z7565,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3509⟩,⟨⟨Z1102,(R Z5125 u14 14),Z1102,Z1102⟩,⟨(R u44 Z2132 44),(R (R Z6942 u70 70) u80 80),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R Z2885 u24 24),(R Z7764 u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3824⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4220,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1399 27),Z5850,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,(R (R Z7151 u71 71) u104 104),Z2389,Z2389⟩,Z3186⟩,⟨⟨Z704,Z4470,Z704,Z704⟩,⟨Z1548,(R (R Z6297 u80 80) u85 85),Z1548,Z1548⟩,⟨Z2580,(R (R Z7420 u80 80) u85 85),Z2580,Z2580⟩,Z3294⟩,⟨⟨Z934,Z4724,Z934,Z934⟩,⟨(R u37 Z1880 37),Z6577,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2748 u85 85),(R (R Z7606 u85 85) u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3572⟩,⟨⟨Z1164,(R Z5177 u14 14),Z1164,Z1164⟩,⟨(R Z2219 u108 108),(R (R Z6966 u70 70) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7806 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1228 88),(R (R Z5188 u14 14) u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6984 u70 70) u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 Z2952 57),(R Z7811 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4232,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1421 91),(R Z5857 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R (R Z7194 u80 80) u104 104),Z2406,Z2406⟩,Z3194⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4490,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1553,(R Z6336 u80 80),Z1553,Z1553⟩,⟨(R Z2591 u98 98),(R Z7441 u80 80),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3303⟩,⟨⟨(R u27 Z954 27),(R Z4915 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z6597,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2771,(R (R Z7611 u85 85) u104 104),Z2771,Z2771⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5399 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7015 u70 70) u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z496,Z4296,Z496,Z496⟩,⟨Z1483,(R Z6066 u70 70),Z1483,Z1483⟩,⟨(R u44 Z2436 44),(R Z7266 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3210⟩,⟨⟨(R Z773 u80 80),Z4592,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1596 91),(R Z6413 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R Z7490 u85 85),Z2646,Z2646⟩,Z3375⟩,⟨⟨(R (R Z1014 u4 4) u24 24),(R Z5060 u14 14),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z6666,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2811,(R Z7707 u104 104),Z2811,Z2811⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4146 u14 14),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1353,Z5491,Z1353,Z1353⟩,⟨(R u101 Z2310 101),(R (R (R Z7072 u71 71) u80 80) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z548 91),Z4360,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1515,(R (R Z6130 u71 71) u98 98),Z1515,Z1515⟩,⟨(R u44 Z2452 44),(R (R Z7324 u85 85) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3259⟩,⟨⟨(R u65 Z859 65),Z4648,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1655 u80 80),(R Z6502 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2662,(R Z7529 u98 98),Z2662,Z2662⟩,Z3445⟩,⟨⟨Z1044,(R Z5093 u14 14),Z1044,Z1044⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6924 u70 70) u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2862,(R (R Z7746 u98 98) u104 104),Z2862,Z2862⟩,Z3750⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4184 u14 14),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1387 91),Z5750,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,(R (R Z7132 u71 71) u98 98),Z2368,Z2368⟩,Z3172⟩,⟨⟨(R Z640 u14 14),Z4428,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1537,Z6238,Z1537,Z1537⟩,⟨Z2541,Z7390,Z2541,Z2541⟩,Z3276⟩,⟨⟨Z918,Z4686,Z918,Z918⟩,⟨Z1817,(R Z6554 u98 98),Z1817,Z1817⟩,⟨(R u37 Z2703 37),(R Z7587 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3519⟩,⟨⟨Z1114,(R Z5136 u14 14),Z1114,Z1114⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6950 u70 70),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),(R Z7770 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z5192 u14 14),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u44 Z2229 44),(R (R Z6995 u70 70) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),(R Z7815 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z455,Z4250,Z455,Z455⟩,⟨(R u91 Z1426 91),(R Z5871 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R (R Z7219 u85 85) u104 104),Z2414,Z2414⟩,Z3198⟩,⟨⟨Z726,Z4508,Z726,Z726⟩,⟨(R u27 Z1560 27),(R Z6362 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,(R (R Z7448 u80 80) u98 98),Z2600,Z2600⟩,(R Z3312 u120 120)⟩,⟨⟨(R u91 Z973 91),(R Z4962 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1893 101),(R Z6614 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2779 u38 38),(R Z7630 u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R Z5408 u120 120),Z1307,Z1307⟩,⟨Z2276,(R Z7026 u70 70),Z2276,Z2276⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z501,Z4312,Z501,Z501⟩,⟨Z1496,(R (R Z6072 u70 70) u104 104),Z1496,Z1496⟩,⟨(R u44 Z2440 44),(R Z7270 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3234⟩,⟨⟨Z783,Z4604,Z783,Z783⟩,⟨Z1606,(R (R Z6420 u85 85) u104 104),Z1606,Z1606⟩,⟨(R u36 Z2650 36),(R Z7498 u85 85),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3382⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),(R Z5071 u14 14),(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨(R u37 Z1961 37),(R (R Z6887 u70 70) u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2821,(R Z7711 u104 104),Z2821,Z2821⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4160 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1357,(R Z5505 u120 120),Z1357,Z1357⟩,⟨(R u101 Z2317 101),(R (R Z7087 u71 71) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z558 91),Z4376,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1524 u14 14),(R Z6136 u71 71),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2464,(R Z7353 u98 98),Z2464,Z2464⟩,Z3264⟩,⟨⟨Z883,(R Z4657 u120 120),Z883,Z883⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6526,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u36 Z2666 36),(R Z7540 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3469⟩,⟨⟨Z1065,(R (R Z5098 u14 14) u120 120),Z1065,Z1065⟩,⟨(R u121 Z2106 121),(R (R (R Z6933 u70 70) u80 80) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2870,(R Z7756 u98 98),Z2870,Z2870⟩,Z3773⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4196,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1392 91),Z5793,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,(R (R Z7136 u71 71) u98 98),Z2377,Z2377⟩,Z3176⟩,⟨⟨Z656,Z4446,Z656,Z656⟩,⟨Z1541,(R Z6254 u98 98),Z1541,Z1541⟩,⟨Z2557,(R (R Z7403 u80 80) u104 104),Z2557,Z2557⟩,Z3280⟩,⟨⟨Z925,(R Z4696 u120 120),Z925,Z925⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6561 u98 98),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u37 Z2719 37),(R (R Z7592 u85 85) u98 98),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3525⟩,⟨⟨(R u88 Z1136 88),(R Z5159 u14 14),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6955 u70 70),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),(R Z7774 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5257,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u44 Z2233 44),(R (R Z6999 u70 70) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),Z7836,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z481 u14 14),Z4264,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1446,(R (R Z6030 u70 70) u71 71),Z1446,Z1446⟩,⟨Z2427,(R Z7248 u98 98),Z2427,Z2427⟩,Z3202⟩,⟨⟨Z731,Z4528,Z731,Z731⟩,⟨(R u27 Z1571 27),(R Z6369 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2627,(R (R Z7453 u80 80) u104 104),Z2627,Z2627⟩,Z3317⟩,⟨⟨(R u91 Z982 91),Z5006,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),(R Z6620 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2801 u120 120),(R Z7691 u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4128 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1329,Z5436,Z1329,Z1329⟩,⟨(R u37 Z2285 37),(R Z7033 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3074⟩,⟨⟨Z509,Z4324,Z509,Z509⟩,⟨Z1501,(R Z6094 u70 70),Z1501,Z1501⟩,⟨Z2444,(R (R Z7297 u80 80) u98 98),Z2444,Z2444⟩,Z3241⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4620,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1628 u24 24),(R Z6436 u85 85),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2654,(R Z7514 u104 104),Z2654,Z2654⟩,Z3390⟩,⟨⟨(R u88 Z1028 88),(R Z5081 u14 14),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1971 37),(R (R Z6899 u70 70) u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2832,(R Z7737 u98 98),Z2832,Z2832⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4166 u14 14),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1378 91),(R Z5689 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,(R (R Z7104 u71 71) u85 85),Z2329,Z2329⟩,(R u121 Z3138 121)⟩,⟨⟨(R u44 Z572 44),Z4398,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1528,(R (R Z6140 u71 71) u104 104),Z1528,Z1528⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z7359 u98 98),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3268⟩,⟨⟨Z901,Z4668,Z901,Z901⟩,⟨(R u36 Z1726 36),(R Z6536 u98 98),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2682,(R Z7544 u104 104),Z2682,Z2682⟩,Z3491⟩,⟨⟨Z1095,(R Z5116 u14 14),Z1095,Z1095⟩,⟨(R u44 Z2128 44),(R (R (R Z6938 u70 70) u80 80) u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2881 u24 24),(R Z7760 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3816⟩⟩,⟨⟨⟨Z317,Z4206,Z317,Z317⟩,⟨(R u27 Z1396 27),(R Z5847 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,(R (R Z7148 u71 71) u104 104),Z2381,Z2381⟩,Z3181⟩,⟨⟨Z669,Z4460,Z669,Z669⟩,⟨Z1545,Z6280,Z1545,Z1545⟩,⟨Z2571,(R (R Z7414 u80 80) u85 85),Z2571,Z2571⟩,Z3284⟩,⟨⟨Z931,(R Z4712 u120 120),Z931,Z931⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6570 u104 104),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u101 Z2734 101),(R (R Z7596 u85 85) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3566⟩,⟨⟨Z1160,(R (R Z5174 u14 14) u120 120),Z1160,Z1160⟩,⟨Z2211,(R (R (R Z6961 u70 70) u85 85) u98 98),Z2211,Z2211⟩,⟨(R u121 Z2941 121),(R Z7803 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5297,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z7011 u70 70) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z485 u14 14),Z4284,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1469,(R (R Z6052 u70 70) u85 85),Z1469,Z1469⟩,⟨Z2432,(R Z7253 u98 98),Z2432,Z2432⟩,Z3206⟩,⟨⟨Z763,(R Z4540 u120 120),Z763,Z763⟩,⟨(R u91 Z1586 91),Z6390,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,(R (R Z7465 u80 80) u104 104),Z2641,Z2641⟩,Z3339⟩,⟨⟨Z1004,Z5029,Z1004,Z1004⟩,⟨(R u101 Z1902 101),Z6654,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2805 u120 120),(R Z7695 u98 98),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4138 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,(R Z5477 u120 120),Z1347,Z1347⟩,⟨(R u37 Z2294 37),(R (R Z7045 u71 71) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3099 u108 108)⟩,⟨⟨Z534,Z4346,Z534,Z534⟩,⟨Z1507,(R Z6106 u71 71),Z1507,Z1507⟩,⟨(R u44 Z2448 44),(R Z7310 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3251⟩,⟨⟨Z830,Z4632,Z830,Z830⟩,⟨(R u88 Z1643 88),(R Z6494 u98 98),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2658,(R Z7525 u98 98),Z2658,Z2658⟩,Z3417⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),(R Z5086 u14 14),(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R u101 Z1995 101),(R Z6912 u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2855 u120 120),(R (R Z7742 u98 98) u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R Z4176 u14 14) u120 120),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u91 Z1382 91),Z5737,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z7127 u71 71),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u68 Z605 68),Z4412,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1533,Z6178,Z1533,Z1533⟩,⟨(R u121 Z2523 121),(R Z7373 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3272⟩,⟨⟨Z908,(R Z4678 u120 120),Z908,Z908⟩,⟨Z1791,(R (R Z6540 u98 98) u104 104),Z1791,Z1791⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z7578 u85 85) u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3510⟩,⟨⟨Z1103,(R Z5127 u14 14),Z1103,Z1103⟩,⟨Z2135,(R (R Z6943 u70 70) u80 80),Z2135,Z2135⟩,⟨(R u57 Z2915 57),(R Z7765 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3825⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4224,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1400 27),Z5851,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,(R Z7163 u71 71),Z2392,Z2392⟩,Z3187⟩,⟨⟨Z707,Z4472,Z707,Z707⟩,⟨Z1549,(R (R Z6310 u80 80) u98 98),Z1549,Z1549⟩,⟨Z2582,(R (R Z7434 u80 80) u98 98),Z2582,Z2582⟩,Z3296⟩,⟨⟨Z935,Z4728,Z935,Z935⟩,⟨(R u37 Z1882 37),Z6578,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2753,(R (R Z7607 u85 85) u104 104),Z2753,Z2753⟩,Z3575⟩,⟨⟨(R Z1173 u24 24),(R (R Z5179 u14 14) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2220 u108 108),(R (R Z6969 u70 70) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7807 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1229 88),(R (R Z5189 u14 14) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u44 Z2226 44),(R Z6990 u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2953 57),(R Z7812 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4240 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1422 91),(R Z5863 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,(R Z7205 u98 98),Z2407,Z2407⟩,Z3195⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4492,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u27 Z1554 27),(R Z6349 u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2592 u98 98),(R (R Z7444 u80 80) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3306⟩,⟨⟨(R u91 Z964 91),(R Z4918 u14 14),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),(R Z6605 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2776 u38 38),(R Z7623 u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5403,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2242 44),(R Z7022 u70 70),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z497,(R Z4300 u120 120),Z497,Z497⟩,⟨Z1489,(R (R Z6069 u70 70) u104 104),Z1489,Z1489⟩,⟨Z2437,(R Z7267 u104 104),Z2437,Z2437⟩,Z3211⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4596,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),(R (R Z6417 u85 85) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R (R Z7491 u85 85) u98 98),Z2647,Z2647⟩,Z3376⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R Z5061 u14 14),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨Z1958,Z6676,Z1958,Z1958⟩,⟨Z2813,(R Z7708 u104 104),Z2813,Z2813⟩,Z3666⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4148 u14 14),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1354,Z5492,Z1354,Z1354⟩,⟨(R u101 Z2311 101),(R (R (R Z7074 u71 71) u80 80) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3105⟩,⟨⟨(R u91 Z550 91),Z4364,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1518,(R (R Z6131 u71 71) u98 98),Z1518,Z1518⟩,⟨(R u44 Z2453 44),(R Z7329 u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3260⟩,⟨⟨(R u65 Z866 65),Z4650,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1659,(R Z6504 u104 104),Z1659,Z1659⟩,⟨(R u36 Z2663 36),(R Z7530 u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3446⟩,⟨⟨Z1046,(R Z5094 u14 14),Z1046,Z1046⟩,⟨(R u121 Z2093 121),(R Z6927 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2864,(R (R Z7747 u98 98) u104 104),Z2864,Z2864⟩,Z3752⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4188 u14 14),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1388 91),Z5751,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,(R (R Z7133 u71 71) u98 98),Z2371,Z2371⟩,Z3173⟩,⟨⟨(R Z642 u14 14),Z4436,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1538,(R Z6241 u85 85),Z1538,Z1538⟩,⟨Z2551,(R (R Z7398 u80 80) u85 85),Z2551,Z2551⟩,Z3277⟩,⟨⟨Z920,Z4688,Z920,Z920⟩,⟨(R u36 Z1819 36),(R Z6556 u98 98),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u37 Z2710 37),(R (R Z7588 u85 85) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3521⟩,⟨⟨Z1115,(R Z5141 u14 14),Z1115,Z1115⟩,⟨(R Z2166 u108 108),(R (R Z6951 u70 70) u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2933 121),(R Z7771 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5210,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u44 Z2230 44),(R (R Z6996 u70 70) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2974 121),(R Z7816 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z459,Z4252,Z459,Z459⟩,⟨(R u91 Z1427 91),Z5872,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R Z7238 u98 98),Z2415,Z2415⟩,Z3199⟩,⟨⟨Z727,Z4512,Z727,Z727⟩,⟨(R u27 Z1564 27),(R Z6364 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2616,(R (R Z7449 u80 80) u98 98),Z2616,Z2616⟩,(R Z3314 u120 120)⟩,⟨⟨(R u91 Z977 91),Z4964,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z6615 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2796,(R Z7631 u85 85),Z2796,Z2796⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4122 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1321,Z5409,Z1321,Z1321⟩,⟨(R u37 Z2278 37),(R Z7027 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨(R Z1498 u85 85),(R Z6078 u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2441 44),(R Z7271 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3236⟩,⟨⟨Z787,(R Z4608 u120 120),Z787,Z787⟩,⟨Z1616,(R Z6425 u85 85),Z1616,Z1616⟩,⟨Z2651,(R Z7500 u85 85),Z2651,Z2651⟩,Z3384⟩,⟨⟨(R u88 Z1022 88),(R Z5072 u14 14),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1962 37),(R (R (R Z6891 u70 70) u71 71) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,(R (R Z7733 u98 98) u104 104),Z2824,Z2824⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4162 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1358,(R Z5634 u120 120),Z1358,Z1358⟩,⟨(R u101 Z2320 101),(R Z7092 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z560,Z4380,Z560,Z560⟩,⟨(R Z1525 u14 14),(R (R Z6137 u71 71) u104 104),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z7354 u98 98) u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3265⟩,⟨⟨Z894,(R Z4659 u120 120),Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6533 u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u36 Z2667 36),(R Z7541 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3470⟩,⟨⟨Z1066,(R Z5100 u14 14),Z1066,Z1066⟩,⟨Z2112,(R (R Z6935 u70 70) u80 80),Z2112,Z2112⟩,⟨Z2871,(R Z7757 u98 98),Z2871,Z2871⟩,Z3787⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4198,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1393 91),Z5799,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,(R (R Z7137 u71 71) u104 104),Z2378,Z2378⟩,Z3178⟩,⟨⟨Z665,Z4448,Z665,Z665⟩,⟨Z1542,Z6257,Z1542,Z1542⟩,⟨Z2560,(R Z7408 u80 80),Z2560,Z2560⟩,Z3281⟩,⟨⟨Z927,Z4700,Z927,Z927⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6562 u98 98),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u37 Z2720 37),(R (R Z7593 u85 85) u98 98),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3536⟩,⟨⟨Z1139,(R Z5165 u14 14),Z1139,Z1139⟩,⟨Z2170,(R Z6956 u70 70),Z2170,Z2170⟩,⟨(R u121 Z2937 121),(R Z7775 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5261,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z7000 u70 70) u98 98),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2978 121),Z7844,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z482 u14 14),Z4268,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1447,(R Z6038 u70 70),Z1447,Z1447⟩,⟨Z2429,(R (R Z7249 u98 98) u104 104),Z2429,Z2429⟩,Z3203⟩,⟨⟨Z732,Z4530,Z732,Z732⟩,⟨(R u91 Z1580 91),(R Z6370 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,(R (R Z7462 u80 80) u104 104),Z2630,Z2630⟩,Z3321⟩,⟨⟨Z985,Z5021,Z985,Z985⟩,⟨(R u101 Z1898 101),(R Z6621 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2802 u120 120),(R Z7692 u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3633⟩⟩,⟨⟨⟨Z35,(R Z4130 u14 14),Z35,Z35⟩,⟨Z1330,(R Z5439 u120 120),Z1330,Z1330⟩,⟨(R u37 Z2287 37),(R Z7034 u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3089⟩,⟨⟨Z510,Z4328,Z510,Z510⟩,⟨Z1502,(R Z6096 u70 70),Z1502,Z1502⟩,⟨Z2445,(R (R Z7299 u80 80) u104 104),Z2445,Z2445⟩,Z3245⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4624,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R Z1631 u24 24),(R Z6438 u85 85),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2655 36),Z7519,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3412⟩,⟨⟨(R u68 Z1029 68),(R Z5082 u14 14),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1972 37),(R (R Z6907 u70 70) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,(R Z7738 u98 98),Z2850,Z2850⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4168 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1379 91),(R Z5734 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,(R (R Z7118 u71 71) u98 98),Z2341,Z2341⟩,(R u121 Z3142 121)⟩,⟨⟨Z577,Z4400,Z577,Z577⟩,⟨Z1529,(R Z6146 u71 71),Z1529,Z1529⟩,⟨(R u57 Z2490 57),(R Z7360 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3269⟩,⟨⟨Z904,Z4672,Z904,Z904⟩,⟨(R Z1737 u38 38),(R (R Z6537 u98 98) u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2688,Z7561,Z2688,Z2688⟩,Z3495⟩,⟨⟨Z1100,(R Z5118 u14 14),Z1100,Z1100⟩,⟨(R u44 Z2129 44),(R (R Z6940 u70 70) u80 80),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2882 u24 24),(R Z7761 u98 98),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3817⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4207,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1397 27),(R Z5848 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,(R (R Z7149 u71 71) u104 104),Z2382,Z2382⟩,Z3182⟩,⟨⟨Z670,Z4464,Z670,Z670⟩,⟨Z1546,Z6282,Z1546,Z1546⟩,⟨Z2574,(R (R (R Z7415 u80 80) u85 85) u104 104),Z2574,Z2574⟩,Z3291⟩,⟨⟨Z932,(R Z4716 u120 120),Z932,Z932⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6571 u104 104),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u101 Z2738 101),(R (R Z7597 u85 85) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3568⟩,⟨⟨Z1161,(R Z5175 u14 14),Z1161,Z1161⟩,⟨Z2214,(R (R Z6962 u70 70) u85 85),Z2214,Z2214⟩,⟨(R u121 Z2942 121),(R Z7804 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5309 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z7012 u70 70) u104 104),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z486,Z4288,Z486,Z486⟩,⟨Z1470,(R Z6058 u70 70),Z1470,Z1470⟩,⟨Z2433,(R Z7254 u98 98),Z2433,Z2433⟩,Z3207⟩,⟨⟨Z766,Z4544,Z766,Z766⟩,⟨(R u91 Z1590 91),(R Z6405 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,(R (R Z7466 u80 80) u104 104),Z2642,Z2642⟩,Z3341⟩,⟨⟨(R Z1011 u24 24),Z5033,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1903 101),Z6657,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2806,(R Z7696 u98 98),Z2806,Z2806⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4140 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1350,(R Z5484 u120 120),Z1350,Z1350⟩,⟨(R u37 Z2296 37),(R (R Z7058 u71 71) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3100⟩,⟨⟨(R u91 Z541 91),Z4348,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1509,(R Z6114 u71 71),Z1509,Z1509⟩,⟨Z2449,(R Z7312 u104 104),Z2449,Z2449⟩,Z3252⟩,⟨⟨(R u1 Z836 1),(R Z4636 u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1645,(R Z6495 u98 98),Z1645,Z1645⟩,⟨(R u36 Z2659 36),(R Z7526 u98 98),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3427⟩,⟨⟨(R u88 Z1033 88),(R Z5089 u14 14),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1996 101),(R Z6915 u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2856 u120 120),(R (R Z7743 u98 98) u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),(R Z4178 u14 14),(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u91 Z1383 91),(R Z5747 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z7128 u71 71) u98 98),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4416,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1534,(R Z6194 u98 98),Z1534,Z1534⟩,⟨(R u121 Z2529 121),(R Z7374 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3273⟩,⟨⟨Z909,(R Z4680 u120 120),Z909,Z909⟩,⟨(R Z1813 u100 100),(R Z6546 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z7579 u85 85),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3512⟩,⟨⟨Z1104,(R Z5131 u14 14),Z1104,Z1104⟩,⟨Z2150,(R (R Z6944 u70 70) u80 80),Z2150,Z2150⟩,⟨(R u57 Z2929 57),(R Z7766 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3826⟩⟩,⟨⟨⟨Z406,Z4227,Z406,Z406⟩,⟨(R u27 Z1401 27),Z5852,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z7165 u71 71),Z2401,Z2401⟩,Z3188⟩,⟨⟨Z716,Z4480,Z716,Z716⟩,⟨Z1550,(R (R Z6317 u80 80) u104 104),Z1550,Z1550⟩,⟨Z2585,(R (R Z7436 u80 80) u104 104),Z2585,Z2585⟩,Z3297⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R u37 Z1883 37),Z6581,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2764,(R (R Z7608 u85 85) u104 104),Z2764,Z2764⟩,Z3579⟩,⟨⟨(R u88 Z1181 88),(R Z5180 u14 14),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2221 u108 108),(R (R Z6970 u70 70) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2947 57),(R Z7808 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27020 ok27020)
