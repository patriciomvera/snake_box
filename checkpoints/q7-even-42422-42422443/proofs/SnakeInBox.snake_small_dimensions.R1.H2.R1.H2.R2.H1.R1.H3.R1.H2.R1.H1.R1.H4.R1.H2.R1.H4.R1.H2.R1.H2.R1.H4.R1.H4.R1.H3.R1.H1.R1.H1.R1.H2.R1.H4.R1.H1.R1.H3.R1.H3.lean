import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s17469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371846803936382615596) (lf 57349) (lf 57349)) (node (lf 103915728511141) (lf 1071965570347876364) (lf 103915728511141) (lf 103915728511141)) (lf 16711852185) (lf 3293455)) (node (node (lf 1171471) (lf 9371972920119112007752) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 11811913776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8121016421) (lf 3309933)) (node (node (lf 12416393365) (lf 12013699092) (lf 12416393365) (lf 12416393365)) (node (lf 68723570745373) (lf 1071965570348056646) (lf 68723570745373) (lf 68723570745373)) (lf 2007219) (lf 1144013271063314484)) (node (node (lf 125905692598437) (lf 9127690248) (lf 125905692598437) (lf 125905692598437)) (lf 11953868501719538221060) (lf 140754468946108) (lf 8412724189696705167388))) (node (node (node (lf 1409359877) (lf 900815590502498350) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 9530212366) (lf 131403384938639) (lf 131403384938639)) (lf 12839366271999406669852) (lf 3309867)) (node (node (lf 11879456911) (lf 9298185957018279116896) (lf 11879456911) (lf 11879456911)) (node (lf 2023615) (lf 17180917828) (lf 2023615) (lf 2023615)) (lf 8121098281) (lf 3506553)) (node (node (lf 102265051635858) (lf 974956) (lf 102265051635858) (lf 102265051635858)) (lf 139100905971869) (lf 8389566549) (lf 1008923973939626070)) (node (node (lf 11745419427) (lf 74774039199752) (lf 11745419427) (lf 11745419427)) (lf 4899512329) (lf 2105473) (lf 1134993975838375966))) (node (node (node (lf 2617319431) (lf 9371846811632964010042) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161333678124) (lf 140747421515796) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1144037465621446814) (lf 3440961)) (node (node (lf 99516339626131) (lf 1144052852273938544) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 792723698934480932) (lf 12953526425) (lf 12953526425)) (lf 13429788193594314358828) (lf 1143997877900525592)) (node (node (lf 12617752724) (lf 1153057307581481030) (lf 12617752724) (lf 12617752724)) (lf 17114341567) (lf 974935) (lf 8412471985918548705304)) (node (node (lf 97318121808009) (lf 12616957964) (lf 97318121808009) (lf 97318121808009)) (lf 1646737) (lf 70926889394241) (lf 8486403086197690269736))) (node (node (node (lf 9740205143286557491204) (lf 1116998268758130752) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1532083) (lf 108861986488346) (lf 1532083) (lf 1532083)) (lf 59930162274341) (lf 3260747)) (node (node (lf 10671562903) (lf 12013043724) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026805) (lf 999895881548021808) (lf 35738222026805) (lf 35738222026805)) (lf 70926084202605) (lf 900812294115098664)) (node (node (lf 1335331) (lf 1152996279987568648) (lf 1335331) (lf 1335331)) (lf 141300197744829) (lf 17114816699) (lf 8486258964412544385052)) (node (node (lf 3288702989) (lf 96764271394828) (lf 3288702989) (lf 3288702989)) (lf 14967038151) (lf 3514795) (lf 1116985074618597416)))) (node (node (node (node (lf 286739) (lf 9371954890327439704108) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 130849266434060) (lf 1433647) (lf 1433647)) (lf 1008923978503880856) (lf 3424537)) (node (node (lf 1216014783430770703) (lf 1117002666804641864) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 516119) (lf 140749300564016) (lf 516119) (lf 516119)) (lf 7584145481) (lf 3244399)) (node (node (lf 32437673631771) (lf 12013830180) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665309) (lf 1153052355081388140) (lf 103916399665309) (lf 103916399665309)) (lf 2056419) (lf 1116998270368809024)) (node (node (lf 125905692565637) (lf 738665111853760520) (lf 125905692565637) (lf 125905692565637)) (lf 98531217821735768226848834) (lf 70927023726687) (lf 1035913683719208988))) (node (node (node (lf 2483134469) (lf 1008901981559586862) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 891790797719519246) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3244337)) (node (node (lf 1812111379) (lf 1144037459111051360) (lf 1812111379) (lf 1812111379)) (node (lf 4362543157) (lf 130855172161606) (lf 4362543157) (lf 4362543157)) (lf 7449976939) (lf 3375485)) (node (node (lf 51129237069845) (lf 999897534573559844) (lf 51129237069845) (lf 51129237069845)) (lf 9298023808194401632412) (lf 16712114405) (lf 1135030261064368224)) (node (node (lf 15503515783) (lf 738671705165299724) (lf 15503515783) (lf 15503515783)) (lf 1646729) (lf 70927023841345) (lf 8412490009113151242280))) (node (node (node (lf 10134560903) (lf 8265042170506912530496) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 891794094777991188) (lf 106114751783081) (lf 106114751783081)) (lf 1843423) (lf 3195205)) (node (node (lf 99516071190661) (lf 9127223304) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622809) (lf 90166128050212) (lf 16711622809) (lf 16711622809)) (lf 69826572574767) (lf 900805697045331996)) (node (node (lf 87421577519247) (lf 135804585082974) (lf 87421577519247) (lf 87421577519247)) (lf 12819226783) (lf 2023639) (lf 864774698855563288)) (node (node (lf 828759099802173604) (lf 14898937868) (lf 828759099802173604) (lf 828759099802173604)) (lf 117661972979858) (lf 70926084087873) (lf 9371846801737359360040))) (node (node (node (lf 110512261111941) (lf 9372062987713613070400) (lf 110512261111941) (lf 110512261111941)) (node (lf 93091568025198314593337380) (lf 891797395863027738) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134155788370084) (lf 3178845)) (node (node (lf 14429708439) (lf 122057803939852) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 108857825738820) (lf 68723570860085) (lf 68723570860085)) (lf 70926084202545) (lf 1134999474738790440)) (node (node (lf 15235063971) (lf 666607516205088776) (lf 15235063971) (lf 15235063971)) (lf 141300197728433) (lf 70926889492573) (lf 7084324429206577840156)) (node (node (lf 7315234853) (lf 891816085010481164) (lf 7315234853) (lf 7315234853)) (lf 15101255893) (lf 3211529) (lf 9372062974519473537064)))) (node (node (node (node (lf 1204357) (lf 1135001672419770412) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 140746079174668) (lf 61026184060943) (lf 61026184060943)) (lf 6376104027) (lf 3277083)) (node (node (lf 96217938927759) (lf 9372062992111659581512) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515687) (lf 122058407919676) (lf 1515687) (lf 1515687)) (lf 6912811049) (lf 3342703)) (node (node (lf 10404369013426366930962) (lf 16577429564) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021021) (lf 1859763) (lf 963880281084444744)) (node (node (lf 8412526040113556504708) (lf 792708307382304776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 126458200129735) (lf 140204578824415) (lf 1116978477548830748))) (node (node (node (lf 4630814725) (lf 9297996781644673400884) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688745) (lf 96766955749396) (lf 62125695688745) (lf 62125695688745)) (lf 69825364451359) (lf 3506485)) (node (node (lf 14161240211) (lf 1035953266137808996) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 15972810844) (lf 8120705081) (lf 8120705081)) (lf 68726792478765) (lf 3383707)) (node (node (lf 33537050976269) (lf 122057803939908) (lf 33537050976269) (lf 33537050976269)) (lf 4362592303) (lf 16980549813) (lf 126453501788262)) (node (node (lf 3288670245) (lf 81371108376588) (lf 3288670245) (lf 3288670245)) (lf 1486246157188972610) (lf 70927023743073) (lf 7379535391378320605224))) (node (node (node (lf 11208351879) (lf 9150485886046581620800) (lf 11208351879) (lf 11208351879)) (node (lf 864788446912544912) (lf 891794097328144404) (lf 864788446912544912) (lf 864788446912544912)) (lf 15504023779) (lf 3342661)) (node (node (lf 6641530511650192507012) (lf 891811141637423112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558541550665754) (lf 8781541981979301953572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 110621361578709332567638062) (lf 1116978479159509020)) (node (node (lf 122608365592731) (lf 666607512983797768) (lf 122608365592731) (lf 122608365592731)) (lf 1581121) (lf 16712114361) (lf 8486529178191163850776)) (node (node (lf 828759099802157192) (lf 846766893925957644) (lf 828759099802157192) (lf 828759099802157192)) (lf 51132995510293) (lf 1157564759124410560) (lf 9150593959243499175976))) (node (node (node (lf 7379454313395251101828) (lf 9371909869724328706120) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103916265447573) (lf 11006607396) (lf 103916265447573) (lf 103916265447573)) (lf 7449927751) (lf 3277151)) (node (node (lf 1261038683667218452) (lf 12013649934) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738221977629) (lf 122052099670084) (lf 35738221977629) (lf 35738221977629)) (lf 8657969201) (lf 1008900884195442732)) (node (node (lf 88255274378863047984037892) (lf 8191047997842755108872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1153027620231151792) (lf 68726792364093) (lf 810733702350274588)) (node (node (lf 33538393350181) (lf 6174572556) (lf 33538393350181) (lf 33538393350181)) (lf 16711950551) (lf 3195149) (lf 7084360466799689891884)))) (node (node (node (node (lf 1335443) (lf 7379562416274619760686) (lf 1335443) (lf 1335443)) (node (lf 131403519221927) (lf 96766553096206) (lf 131403519221927) (lf 131403519221927)) (lf 53332555767837) (lf 3326245)) (node (node (lf 95668115996815) (lf 9298167936022699835476) (lf 95668115996815) (lf 95668115996815)) (node (lf 1466535) (lf 753732) (lf 1466535) (lf 1466535)) (lf 8121000009) (lf 3375481)) (node (node (lf 102815008776339) (lf 1466460) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 8121131109) (lf 1135017066924834888)) (node (node (lf 11342766243) (lf 74774039003144) (lf 11342766243) (lf 11342766243)) (lf 1646665) (lf 9445881521099734106302) (lf 7379562407478526738462))) (node (node (node (lf 90169886703749) (lf 9371846808334429126708) (lf 90169886703749) (lf 90169886703749)) (node (lf 62126769446957) (lf 9932865556) (lf 62126769446957) (lf 62126769446957)) (lf 140202699579551) (lf 3522875)) (node (node (lf 46732801155093) (lf 1117019159479058534) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 140752387571806) (lf 12416622761) (lf 12416622761)) (lf 13429788193594314408036) (lf 774702708455473176)) (node (node (lf 10478164998020038557708) (lf 135802974339142) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4228243487) (lf 9298276040562678857908) (lf 139647641436272)) (node (node (lf 97318121824421) (lf 891797393312530444) (lf 97318121824421) (lf 97318121824421)) (lf 7449862223) (lf 70926889590881) (lf 9150449844055423057960))) (node (node (node (lf 1122313) (lf 1008911877164236864) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 90170288537626) (lf 483379) (lf 483379)) (lf 7315693637) (lf 3293511)) (node (node (lf 7822230220957683957892) (lf 1071955126732570632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004373065261234) (lf 96764271558704) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 17047609518) (lf 1008893187614048286)) (node (node (lf 999886538786652302) (lf 74771354189832) (lf 999886538786652302) (lf 999886538786652302)) (lf 11806492703664705601584) (lf 8389615723) (lf 7379409283991684235292)) (node (node (lf 1342130966965354530) (lf 999889283538255884) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 134154714497172) (lf 1157563659344150720) (lf 1026913081534218280))) (node (node (node (lf 147336437276676) (lf 8486529204579442917448) (lf 147336437276676) (lf 147336437276676)) (node (lf 134702322458773) (lf 140748495257636) (lf 134702322458773) (lf 134702322458773)) (lf 1108016365720846502) (lf 3178861)) (node (node (lf 10268893333) (lf 98415820898318) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311901) (lf 130849266565188) (lf 68723839311901) (lf 68723839311901)) (lf 2023669) (lf 1135001673762045996)) (node (node (lf 99517413499043) (lf 9127362568) (lf 99517413499043) (lf 99517413499043)) (lf 581699) (lf 114852675792886373586534460) (lf 900805694897848348)) (node (node (lf 59926672416781) (lf 140746078846988) (lf 59926672416781) (lf 59926672416781)) (lf 16711950549) (lf 3326221) (lf 7379562415175108132908))))) (node (node (node (node (node (lf 286725) (lf 1008900882047959084) (lf 286725) (lf 286725)) (node (lf 11812577444) (lf 1153030364848504844) (lf 11812577444) (lf 11812577444)) (lf 16711950537) (lf 3326223)) (node (node (lf 1215997190170861574) (lf 1035937872975020104) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857884217955877012) (lf 122057602613296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6913040457) (lf 3342701)) (node (node (lf 12416393353) (lf 9933086740) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187757) (lf 1071965570348187718) (lf 106115557187757) (lf 106115557187757)) (lf 2056439) (lf 900825488254632000)) (node (node (lf 125906229469349) (lf 130851011411976) (lf 125906229469349) (lf 125906229469349)) (lf 11953940559313576148996) (lf 139105000128700) (lf 1008892085954936860))) (node (node (node (lf 2483101701) (lf 9150485876150976970798) (lf 2483101701) (lf 2483101701)) (node (lf 131404458745999) (lf 9530343438) (lf 131404458745999) (lf 131404458745999)) (lf 12839492374438441861148) (lf 3326251)) (node (node (lf 11879456905) (lf 1035951067114553440) (lf 11879456905) (lf 11879456905)) (node (lf 1368215) (lf 13288308806) (lf 1368215) (lf 1368215)) (lf 7583899689) (lf 3539321)) (node (node (lf 102265185853586) (lf 2023532) (lf 102265185853586) (lf 102265185853586)) (lf 139100905906333) (lf 8389566517) (lf 1144031962760986710)) (node (node (lf 15503515811) (lf 9529573388) (lf 15503515811) (lf 15503515811)) (lf 1646791) (lf 70927023841401) (lf 1144001175227334686))) (node (node (node (lf 4764803079) (lf 1135009369001164858) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333661736) (lf 738671707312914452) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 139652943757470) (lf 3522881)) (node (node (lf 117108525670547) (lf 9372081032898448162936) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 7305757420083579682852) (lf 16711688377) (lf 16711688377)) (lf 1957999) (lf 756690508969213980)) (node (node (lf 1302559) (lf 12013371484) (lf 1302559) (lf 1302559)) (lf 12819325103) (lf 2040055) (lf 8486258962213521129496)) (node (node (lf 101716168319113) (lf 557068) (lf 101716168319113) (lf 101716168319113)) (lf 1843345) (lf 70926621089889) (lf 900812291967615016))) (node (node (node (lf 9740205152082650513412) (lf 1135012667536048192) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466531) (lf 10335518746) (lf 1466531) (lf 1466531)) (lf 16376439010) (lf 3293515)) (node (node (lf 10671546515) (lf 108863664209932) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 103360267583548) (lf 35738222026797) (lf 35738222026797)) (lf 62129856946225) (lf 1026913083681701928)) (node (node (lf 303139) (lf 78074452492296) (lf 303139) (lf 303139)) (lf 141300197744817) (lf 139654890217658) (lf 756690506821730332)) (node (node (lf 7315267629) (lf 1071953475719790604) (lf 7315267629) (lf 7315267629)) (lf 14967038103) (lf 3547567) (lf 1134999473396514856)))) (node (node (node (node (lf 548899) (lf 1026915280557473836) (lf 548899) (lf 548899)) (node (lf 3288719375) (lf 140746079043596) (lf 3288719375) (lf 3288719375)) (lf 1117015867253227672) (lf 3490073)) (node (node (lf 9961593105864873598982) (lf 1135017065582559304) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93696104730989123072213014) (lf 12617023548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 7584145449) (lf 3260783)) (node (node (lf 10404224882845128286226) (lf 16577232932) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021045) (lf 2056403) (lf 1135012668878323776)) (node (node (lf 6641602578041397330052) (lf 738665112927502344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98530627489893313900199942) (lf 115457138711704186634747966) (lf 9150620974244193681436))) (node (node (node (lf 4630618117) (lf 9371954891426951331886) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 999877188910809102) (lf 35737416622125) (lf 35737416622125)) (lf 69825498701911) (lf 3309873)) (node (node (lf 10134659219) (lf 9298276029010826690656) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 140750776959046) (lf 3825639465) (lf 3825639465)) (lf 893035) (lf 3391869)) (node (node (lf 33537051025421) (lf 108863664209988) (lf 33537051025421) (lf 33537051025421)) (lf 9298023808193998979228) (lf 16712114357) (lf 1144037460319125600)) (node (node (lf 1384489) (lf 792714901499052044) (lf 1384489) (lf 1384489)) (lf 745551) (lf 70927023808625) (lf 774711502401011752))) (node (node (node (lf 11208302727) (lf 8412616123096857378880) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783057) (lf 81370035027988) (lf 106114751783057) (lf 106114751783057)) (lf 17248821471) (lf 3227973)) (node (node (lf 117110136316053) (lf 12013600776) (lf 117110136316053) (lf 117110136316053)) (node (lf 9150449853405299277976) (lf 1153011673150816292) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 69826438291503) (lf 1008892088102420508)) (node (node (lf 122606218076311) (lf 1071978769118249054) (lf 122606218076311) (lf 122606218076311)) (lf 17114325167) (lf 2039929) (lf 9298023787849274884120)) (node (node (lf 792726454291169416) (lf 884748) (lf 792726454291169416) (lf 792726454291169416)) (lf 1744981) (lf 141304359002361) (lf 963862686750916648))) (node (node (node (lf 92919001391241) (lf 9372081002112122585152) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593337364) (lf 96768029491236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 134155788370084) (lf 3277149)) (node (node (lf 14429642887) (lf 12013371404) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 108858899480644) (lf 68723570860077) (lf 68723570860077)) (lf 8657969261) (lf 1144006673993547816)) (node (node (lf 1017911383462019235) (lf 666607518889443336) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 141300197695665) (lf 70926889492541) (lf 7379472334386467536924)) (node (node (lf 4094009357) (lf 103360267517964) (lf 4094009357) (lf 4094009357)) (lf 16711868629) (lf 3227913) (lf 9372080988917983051816)))) (node (node (node (node (lf 1335429) (lf 1144008871808729132) (lf 1335429) (lf 1335429)) (node (lf 4228243471) (lf 1153052355081388044) (lf 4228243471) (lf 4228243471)) (lf 6241869851) (lf 3391773)) (node (node (lf 96217938911367) (lf 9372081006510169096264) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515671) (lf 12617351228) (lf 1515671) (lf 1515671)) (lf 8121098341) (lf 3391859)) (node (node (lf 87421711769747) (lf 1466436) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 1728691) (lf 1035937875122503752)) (node (node (lf 8412526040113757855876) (lf 792708308456046600) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 117661167575174) (lf 140204578824383) (lf 1134992876326748188))) (node (node (node (lf 10000343173) (lf 7379562419573154644020) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446959) (lf 103364025614356) (lf 62126769446959) (lf 62126769446959)) (lf 69825364418591) (lf 3522869)) (node (node (lf 1220629) (lf 9150621013826612281444) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 17180917852) (lf 3825541145) (lf 3825541145)) (lf 68727060930661) (lf 3408255)) (node (node (lf 51129237020685) (lf 12013371460) (lf 51129237020685) (lf 51129237020685)) (lf 4362592287) (lf 16443547861) (lf 1135033559599251558)) (node (node (lf 2751766537) (lf 1071938082556772364) (lf 2751766537) (lf 2751766537)) (lf 6375989319) (lf 70927023743041) (lf 7379562412976084877352))) (node (node (node (lf 13355835527) (lf 9298059838636526469184) (lf 13355835527) (lf 13355835527)) (node (lf 864788446912512144) (lf 8781541973183208931348) (lf 864788446912512144) (lf 864788446912512144)) (lf 15504007331) (lf 3162439)) (node (node (lf 7822122132367603810436) (lf 98415418245128) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105016045559963) (lf 90167201988644) (lf 105016045559963) (lf 105016045559963)) (lf 140203773452463) (lf 1134992877669023772)) (node (node (lf 122606218043535) (lf 9126903816) (lf 122606218043535) (lf 122606218043535)) (lf 70922862567473) (lf 17249018041) (lf 1026904285441196056)) (node (node (lf 1342104577880981538) (lf 90164517175308) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 12544308438262509879316) (lf 9482770506747171569856) (lf 9298167911833444024360))) (node (node (node (lf 7379454317793297612932) (lf 1008916275210747976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702859493557) (lf 122056797306916) (lf 134702859493557) (lf 134702859493557)) (lf 131407143526599) (lf 3318163)) (node (node (lf 1261038683667218440) (lf 16577052686) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311925) (lf 7248511044) (lf 68723839311925) (lf 68723839311925)) (lf 1007733) (lf 1026915282704957484)) (node (node (lf 88255274414894044227608580) (lf 90169080578056) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1153027620231119024) (lf 114852675792889672658419772) (lf 837755300114546716)) (node (node (lf 26941055082509) (lf 122052099473420) (lf 26941055082509) (lf 26941055082509)) (lf 15101255833) (lf 3244301) (lf 9297969755648862617644)))) (node (node (node (node (lf 89070240841860) (lf 8265042160611307880494) (lf 89070240841860) (lf 89070240841860)) (node (lf 105015240155279) (lf 103363622961166) (lf 105015240155279) (lf 105015240155279)) (lf 68725987057693) (lf 3162411)) (node (node (lf 95668115988614) (lf 9298185950421209350228) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466519) (lf 14898937924) (lf 1466519) (lf 1466519)) (lf 8120999977) (lf 3408249)) (node (node (lf 837756402579759250) (lf 2023516) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472861) (lf 8121131093) (lf 1144024266179592264)) (node (node (lf 11745435815) (lf 891787499184635912) (lf 11745435815) (lf 11745435815)) (lf 4899528773) (lf 9445881521099733975230) (lf 900806794409476126))) (node (node (node (lf 1105927) (lf 7379562422871689527354) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 122055723565076) (lf 62126769446953) (lf 62126769446953)) (lf 139653010940118) (lf 3350935)) (node (node (lf 46732801187861) (lf 1144040757645934694) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 15972810860) (lf 12416622745) (lf 12416622745)) (lf 13429734148749317144620) (lf 864774701003046936)) (node (node (lf 103914386186389) (lf 999907980940656710) (lf 103914386186389) (lf 103914386186389)) (lf 12953575611) (lf 991351) (lf 1135043455203901560)) (node (node (lf 92919941079177) (lf 1071941381091704844) (lf 92919941079177) (lf 92919941079177)) (lf 6375989263) (lf 70926889590849) (lf 9298023796645367906344))) (node (node (node (lf 22541666164743) (lf 9150593972437638709312) (lf 22541666164743) (lf 22541666164743)) (node (lf 417827) (lf 96767358402586) (lf 417827) (lf 417827)) (lf 7315693605) (lf 3162443)) (node (node (lf 7822230220957885309060) (lf 1466380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150620029082) (lf 1153018270220582960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139654017630382) (lf 1144001176435408926)) (node (node (lf 999903581552459926) (lf 74772964802568) (lf 999903581552459926) (lf 999903581552459926)) (lf 11806492703664705568816) (lf 8389615675) (lf 8412426952121298173980)) (node (node (lf 1417261) (lf 90167201529868) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 3227907) (lf 9150611973642008690728))) (node (node (node (lf 147337511018500) (lf 1026930673720262728) (lf 147337511018500) (lf 147337511018500)) (node (lf 6936804533563976614036) (lf 103365904662576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108012517094375590) (lf 3195245)) (node (node (lf 10268893321) (lf 98415821029390) (lf 10268893321) (lf 10268893321)) (node (lf 33538661785629) (lf 140746079174724) (lf 33538661785629) (lf 33538661785629)) (lf 2056437) (lf 1144008873016803372)) (node (node (lf 125905692565667) (lf 108860778528776) (lf 125905692565667) (lf 125905692565667)) (lf 680003) (lf 141304224768189) (lf 9371846795140289593372)) (node (node (lf 59927477723173) (lf 108857825738764) (lf 59927477723173) (lf 59927477723173)) (lf 15101239449) (lf 3162383) (lf 9298023798844391161900))))) (node (node (node (node (node (lf 155655) (lf 9150593961442522431532) (lf 155655) (lf 155655)) (node (lf 12617908397) (lf 122052099670028) (lf 12617908397) (lf 12617908397)) (lf 16711950489) (lf 3227925)) (node (node (lf 1216014782356905990) (lf 9150620998433449492552) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 516153) (lf 11812044848) (lf 516153) (lf 516153)) (lf 6913040425) (lf 3162479)) (node (node (lf 828746454143238280) (lf 1153057304226037780) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472891) (lf 122053039210588) (lf 139101174472891) (lf 139101174472891)) (lf 2023651) (lf 1008911879311720512)) (node (node (lf 99517413499013) (lf 140746616209416) (lf 99517413499013) (lf 99517413499013)) (lf 11953940565910645915652) (lf 140754468896956) (lf 9298167905236374257692))) (node (node (node (lf 4630585349) (lf 9371846805035894243374) (lf 4630585349) (lf 4630585349)) (node (lf 855780697969049742) (lf 140747018862606) (lf 855780697969049742) (lf 855780697969049742)) (lf 12839492372788973043740) (lf 3178801)) (node (node (lf 96766755192968) (lf 1117015860944175200) (lf 96766755192968) (lf 96766755192968)) (node (lf 2023591) (lf 122059079008326) (lf 2023591) (lf 2023591)) (lf 8120770601) (lf 3187075)) (node (node (lf 1286173) (lf 15973376110) (lf 1286173) (lf 1286173)) (lf 9298023808194401697964) (lf 7852433461) (lf 123154966904928)) (node (node (lf 11745419399) (lf 78071499702284) (lf 11745419399) (lf 11745419399)) (lf 13490512009) (lf 70927023841393) (lf 7379472340983537303592))) (node (node (node (lf 4764852231) (lf 1144016568390123578) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526761) (lf 7305649324896429572116) (lf 97318524526761) (lf 97318524526761)) (lf 1843297) (lf 3547567)) (node (node (lf 117110136283283) (lf 98415417589768) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416524441) (lf 846766897147379748) (lf 12416524441) (lf 12416524441)) (lf 69826572574823) (lf 774704907478728732)) (node (node (lf 52228882915343) (lf 16576774236) (lf 52228882915343) (lf 52228882915343)) (lf 12819325087) (lf 2089207) (lf 756688307798474776)) (node (node (lf 101716705222793) (lf 13288128524) (lf 101716705222793) (lf 101716705222793)) (lf 15034024080) (lf 70926621089857) (lf 9150485872852442087464))) (node (node (node (lf 9740205152083657170950) (lf 1144019866925006912) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466515) (lf 10335649818) (lf 1466515) (lf 1466515)) (lf 134155788370084) (lf 3342667)) (node (node (lf 14429642899) (lf 12013240332) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 103361341325372) (lf 68723839311931) (lf 68723839311931)) (lf 8657969263) (lf 92368641327144)) (node (node (lf 6644080675) (lf 81372987424776) (lf 6644080675) (lf 6644080675)) (lf 106115557171377) (lf 2072701) (lf 9150341751067296202780)) (node (node (lf 4094009381) (lf 1153018270220419084) (lf 4094009381) (lf 4094009381)) (lf 14430036119) (lf 3383707) (lf 1144006672785473576)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298185928430976794668) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449485359) (lf 1071978764487606284) (lf 7449485359) (lf 7449485359)) (lf 1117015867253129368) (lf 3162395)) (node (node (lf 87420906365063) (lf 1144024264971518024) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515699) (lf 108864268189756) (lf 1515699) (lf 1515699)) (lf 8121016393) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 12013928496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399599773) (lf 2056371) (lf 1144019868133081152)) (node (node (lf 8412526040113757855906) (lf 792708305771692040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 98531217785703672605851654) (lf 141304358887647) (lf 9298194926834138529820))) (node (node (node (lf 2483200005) (lf 9372080992216517935150) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688749) (lf 84672327663636) (lf 62125695688749) (lf 62125695688749)) (lf 53332690001951) (lf 3375413)) (node (node (lf 10403094675) (lf 9372063005305799114848) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 14898937948) (lf 8120639541) (lf 8120639541)) (lf 909419) (lf 3416479)) (node (node (lf 51129237069837) (lf 12013240388) (lf 51129237069837) (lf 51129237069837)) (lf 1564735) (lf 16980549861) (lf 1035953268285292644)) (node (node (lf 2751782921) (lf 891794094777597964) (lf 2751782921) (lf 2751782921)) (lf 876623) (lf 70927023808609) (lf 9297933724652820332584))) (node (node (node (lf 13355786375) (lf 8486403099391829803072) (lf 13355786375) (lf 13355786375)) (node (lf 97318390276241) (lf 999880487445495828) (lf 97318390276241) (lf 97318390276241)) (lf 17248821471) (lf 3260741)) (node (node (lf 117110136348821) (lf 9127780360) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 891802892347424804) (lf 1531963) (lf 1531963)) (lf 110621361578709332567834702) (lf 1026906486611935260)) (node (node (lf 105014032031887) (lf 135805658841196) (lf 105014032031887) (lf 105014032031887)) (lf 17114325151) (lf 13872528070710259515448) (lf 9371846792941266337816)) (node (node (lf 828755251310133384) (lf 15972810764) (lf 828755251310133384) (lf 828755251310133384)) (lf 51132995625029) (lf 141304358969537) (lf 8486511172588747358248))) (node (node (node (lf 6198790635083801870468) (lf 8412670170690432434248) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 93091568007182266614972436) (lf 11006410788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16376438948) (lf 3342685)) (node (node (lf 1253401) (lf 16576774156) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 1071965570347876420) (lf 68723570860061) (lf 68723570860061)) (lf 7584194609) (lf 864785696119324716)) (node (node (lf 1351717) (lf 84671522357256) (lf 1351717) (lf 1351717)) (lf 869299194305118384) (lf 70926889361469) (lf 8412490002516081475612)) (node (node (lf 7315365933) (lf 1071960072789655564) (lf 7315365933) (lf 7315365933)) (lf 14430150809) (lf 3326217) (lf 7379481350381815316524)))) (node (node (node (node (lf 1204359) (lf 9372062976718496792620) (lf 1204359) (lf 1204359)) (node (lf 7449468943) (lf 81373390077966) (lf 7449468943) (lf 7449468943)) (lf 6376087579) (lf 3227941)) (node (node (lf 86871083442310) (lf 8412724220483030745172) (lf 86871083442310) (lf 86871083442310)) (node (lf 2023609) (lf 140750105870396) (lf 2023609) (lf 2023609)) (lf 7584129097) (lf 3539315)) (node (node (lf 102815008792731) (lf 2023492) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 9224480056518695862450) (lf 109960827371592)) (node (node (lf 3154452519) (lf 7305757404690416893960) (lf 3154452519) (lf 3154452519)) (lf 126457260597382) (lf 140203773386943) (lf 1144000075715706908))) (node (node (node (lf 11074084997) (lf 9298023803242437673012) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 9932668948) (lf 35737416605737) (lf 35737416605737)) (lf 105785658228184424664186958) (lf 3359031)) (node (node (lf 29139004497941) (lf 1117018059967430756) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 14899052638) (lf 8120639513) (lf 8120639513)) (lf 68727060930605) (lf 702645114417414168)) (node (node (lf 51131384569877) (lf 130853897093188) (lf 51131384569877) (lf 51131384569877)) (lf 8523358271) (lf 16443547829) (lf 136349106503792)) (node (node (lf 31339370061833) (lf 10334978060) (lf 31339370061833) (lf 31339370061833)) (lf 7449731143) (lf 70927023611969) (lf 8265006128515753967656))) (node (node (node (lf 13355901063) (lf 9371846814931498893376) (lf 13355901063) (lf 13355901063)) (node (lf 864788446778294416) (lf 81371108966420) (lf 864788446778294416) (lf 864788446778294416)) (lf 126459139874978) (lf 3211591)) (node (node (lf 7822230220957885309074) (lf 999897532694511624) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 138001394393243) (lf 1153011673151143972) (lf 138001394393243) (lf 138001394393243)) (lf 17047609574) (lf 1144000076923781148)) (node (node (lf 122608365592719) (lf 792708304429219848) (lf 122608365592719) (lf 122608365592719)) (lf 96718788228421268288241712) (lf 1153058410315284664) (lf 1035911484695953432)) (node (node (lf 1342130966160048162) (lf 891802890870751244) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14295916693) (lf 1157564759124213952) (lf 9371954888128416448552))) (node (node (node (lf 7379454317793767399558) (lf 9298167929425630068808) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716973625493) (lf 11006738468) (lf 101716973625493) (lf 101716973625493)) (lf 131407143297191) (lf 3514795)) (node (node (lf 1261038683667202056) (lf 98415820701710) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 35738221912093) (lf 130849266434116) (lf 35738221912093) (lf 35738221912093)) (lf 1007699) (lf 94567664582700)) (node (node (lf 95119098552483) (lf 96766150443016) (lf 95119098552483) (lf 95119098552483)) (lf 1153027620096901296) (lf 114852675792889672658288700) (lf 7379562406379015110684)) (node (node (lf 59926672416805) (lf 7248314380) (lf 59926672416805) (lf 59926672416805)) (lf 16711868617) (lf 3260685) (lf 7084387488397454164012)))) (node (node (node (node (lf 1089541) (lf 8412616113201252728878) (lf 1089541) (lf 1089541)) (node (lf 131404458762415) (lf 9530015758) (lf 131404458762415) (lf 131404458762415)) (lf 68725718556701) (lf 3195179)) (node (node (lf 97316511015049) (lf 1135023662652325972) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564839) (lf 884804) (lf 1564839) (lf 1564839)) (lf 6778593321) (lf 3424633)) (node (node (lf 86871888846994) (lf 14899634270) (lf 86871888846994) (lf 86871888846994)) (lf 103915996946589) (lf 8121131061) (lf 1135023663994601556)) (node (node (lf 11342766215) (lf 891787500258377736) (lf 11342766215) (lf 11342766215)) (lf 40136939708425) (lf 9445881518900173848766) (lf 9371846796239801221150))) (node (node (node (lf 1006706695) (lf 9298023806540972556346) (lf 1006706695) (lf 1006706695)) (node (lf 11215908654132681343016) (lf 9932996628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 123160269340830) (lf 3375425)) (node (node (lf 83418980840616371454885892) (lf 1135043453861691504) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622837) (lf 17180917868) (lf 16711622837) (lf 16711622837)) (lf 13429788193594314407980) (lf 900803498022076440)) (node (node (lf 10537353364) (lf 108863664521286) (lf 10537353364) (lf 10537353364)) (lf 12953575599) (lf 1040503) (lf 1144050654458658936)) (node (node (lf 97318121824393) (lf 11006148620) (lf 97318121824393) (lf 97318121824393)) (lf 7449731087) (lf 70926889525345) (lf 8265042157312772997160))) (node (node (node (lf 40134925950981) (lf 9298167925027583557696) (lf 40134925950981) (lf 40134925950981)) (node (lf 417811) (lf 103364428267546) (lf 417811) (lf 417811)) (lf 7852564549) (lf 3195211)) (node (node (lf 2080579607) (lf 974860) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078618) (lf 891809490490933296) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 139654017630382) (lf 774711504548495400)) (node (node (lf 999903581552459918) (lf 999873890375270408) (lf 999903581552459918) (lf 999903581552459918)) (lf 11806492703664571351088) (lf 17114833147) (lf 711654510547943452)) (node (node (lf 3288703013) (lf 1071946878649925644) (lf 3288703013) (lf 3288703013)) (lf 14967038163) (lf 3252619) (lf 1035920280788975656))) (node (node (node (lf 147337511141389) (lf 9150611991234194735176) (lf 147337511141389) (lf 147337511141389)) (node (lf 9002857885867424759972) (lf 11811717168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108016365720617126) (lf 3244397)) (node (node (lf 101715094446217) (lf 1153019920428040206) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570810925) (lf 1153052355081388100) (lf 68723570810925) (lf 68723570810925)) (lf 2007267) (lf 900818891184865332)) (node (node (lf 99517413531813) (lf 9127559176) (lf 99517413531813) (lf 99517413531813)) (lf 811075) (lf 141304224719037) (lf 8412670146501176623132)) (node (node (lf 59926403915789) (lf 999907975236206604) (lf 59926403915789) (lf 59926403915789)) (lf 16711852233) (lf 3211535) (lf 900814490990870572))))) (node (node (node (node (node (lf 286727) (lf 9298167914032467279916) (lf 286727) (lf 286727)) (node (lf 12617883812) (lf 7248510988) (lf 12617883812) (lf 12617883812)) (lf 16711753881) (lf 3375385)) (node (node (lf 1216014783430647814) (lf 9371981927318366765128) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 466967) (lf 130853695766576) (lf 466967) (lf 466967)) (lf 8121098343) (lf 3211631)) (node (node (lf 1269787) (lf 12013748250) (lf 1269787) (lf 1269787)) (node (lf 103916399665325) (lf 140746079174748) (lf 103916399665325) (lf 103916399665325)) (lf 2023603) (lf 105562780860480)) (node (node (lf 125906229502117) (lf 7305649318299359805448) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 2089087) (lf 9298185919634883772444))) (node (node (node (lf 1409392645) (lf 8486511175887282241582) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176731410598) (lf 738668410388643854) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12839492374438441811996) (lf 3211569)) (node (node (lf 1204243) (lf 1135030259722092640) (lf 1204243) (lf 1204243)) (node (lf 9076653869361316282518) (lf 13288439878) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 13282196226605658701864) (lf 3219847)) (node (node (lf 15944730714125) (lf 17181335680) (lf 15944730714125) (lf 15944730714125)) (lf 9298023808194401697948) (lf 16980582645) (lf 1117015862554853472)) (node (node (lf 15503581351) (lf 9932275724) (lf 15503581351) (lf 15503581351)) (lf 13490512009) (lf 70927023841377) (lf 8264916056523206393896))) (node (node (node (lf 9597689991) (lf 7822320312737077985344) (lf 9597689991) (lf 9597689991)) (node (lf 97318524526737) (lf 738671708923527188) (lf 97318524526737) (lf 97318524526737)) (lf 70925010329693) (lf 3178821)) (node (node (lf 99516339658901) (lf 806222407751811080) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 8781496945983028166692) (lf 16711622825) (lf 16711622825)) (lf 62129856897071) (lf 864776900026302492)) (node (node (lf 52231030431759) (lf 140754065293404) (lf 52231030431759) (lf 52231030431759)) (lf 17114325179) (lf 2023655) (lf 8265006119719660945432)) (node (node (lf 6789194545579406164104) (lf 753676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14430134419) (lf 70926620958785) (lf 9298059825442386935848))) (node (node (node (lf 9740205152083657170948) (lf 9298276011418640646208) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 33538661720085) (lf 8191147086930162090010) (lf 33538661720085) (lf 33538661720085)) (lf 15369781412) (lf 3490133)) (node (node (lf 10671546503) (lf 16576643084) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504365) (lf 1153024867290349628) (lf 33539064504365) (lf 33539064504365)) (lf 7584210993) (lf 1116985076229275688)) (node (node (lf 11208532131) (lf 6493920521460625080328) (lf 11208532131) (lf 11208532131)) (lf 141300197728441) (lf 68727732019293) (lf 6641602571436743295004)) (node (node (lf 3020201997) (lf 103358656905228) (lf 3020201997) (lf 3020201997)) (lf 9076798001593970114710) (lf 3178761) (lf 9298275998224501112872)))) (node (node (node (node (lf 1106053) (lf 1116987273641852972) (lf 1106053) (lf 1106053)) (node (lf 34637904994319) (lf 130849266565132) (lf 34637904994319) (lf 34637904994319)) (lf 1117015867118911640) (lf 3195163)) (node (node (lf 96216999387271) (lf 9298276015816687157320) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564857) (lf 12617220156) (lf 1564857) (lf 1564857)) (lf 8121016361) (lf 3309935)) (node (node (lf 10404369013426501156891) (lf 16577331248) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100906021037) (lf 1859795) (lf 954873081829687368)) (node (node (lf 8412526037914533249156) (lf 7305703361494888349704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 98531217821735768159698950) (lf 141304358887615) (lf 9371981903129110954012))) (node (node (node (lf 4630683653) (lf 7084387492795500675124) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622121) (lf 90169885884436) (lf 35737416622121) (lf 35737416622121)) (lf 69825498701855) (lf 3391797)) (node (node (lf 14161191059) (lf 9372081019704308629600) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 884828) (lf 4362543129) (lf 4362543129)) (lf 68726792478821) (lf 3539325)) (node (node (lf 51131384569883) (lf 16576643140) (lf 51131384569883) (lf 51131384569883)) (lf 4362592315) (lf 16980549845) (lf 1135032460087623780)) (node (node (lf 26940786647049) (lf 999880487445102604) (lf 26940786647049) (lf 26940786647049)) (lf 876635) (lf 70927023808577) (lf 7379481348182792060968))) (node (node (node (lf 10134610055) (lf 900825486107148352) (lf 10134610055) (lf 10134610055)) (node (lf 797232803100295312) (lf 891794096254402580) (lf 797232803100295312) (lf 797232803100295312)) (lf 2105569) (lf 3293509)) (node (node (lf 117110136283269) (lf 98415418048520) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124059) (lf 891802893421166628) (lf 4094124059) (lf 4094124059)) (lf 110620845065368920025317422) (lf 85771571560476)) (node (node (lf 122606218076303) (lf 1153057310265835630) (lf 122606218076303) (lf 122606218076303)) (lf 9371810785588751483038) (lf 17249018101) (lf 1008889886931681304)) (node (node (lf 828759099802173576) (lf 17180917772) (lf 828759099802173576) (lf 828759099802173576)) (lf 64327672045637) (lf 1157564759124410592) (lf 1008898683024703528))) (node (node (node (lf 7379382255801213173892) (lf 9371900862525073948744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103916265447589) (lf 108862657576996) (lf 103916265447589) (lf 103916265447589)) (lf 1892455) (lf 3162463)) (node (node (lf 1261021641035644936) (lf 130853897093132) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738221977645) (lf 1153030364848504900) (lf 35738221977645) (lf 35738221977645)) (lf 70926084186161) (lf 900814493138354220)) (node (node (lf 88255274414894044227608610) (lf 6493947543058389352456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1153027620231151800) (lf 68727329366109) (lf 9297933718055750565916)) (node (node (lf 7315234829) (lf 108856349327372) (lf 7315234829) (lf 7315234829)) (lf 15101255881) (lf 3178765) (lf 6862999537914772619308)))) (node (node (node (node (lf 1335431) (lf 9372080991117006307372) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 90169483231246) (lf 97318524477583) (lf 97318524477583)) (lf 68725987057749) (lf 3309861)) (node (node (lf 95667176464518) (lf 1008922872280514644) (lf 95667176464518) (lf 95667176464518)) (node (lf 1564851) (lf 13288128580) (lf 1564851) (lf 1564851)) (lf 7584129065) (lf 3252619)) (node (node (lf 102814874558611) (lf 13289021510) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 8389599349) (lf 1117002668415320136)) (node (node (lf 6912598055) (lf 891787497708224520) (lf 6912598055) (lf 6912598055)) (lf 126458200121478) (lf 9445881521099734106334) (lf 7379454321087469649950))) (node (node (node (lf 11074183301) (lf 900818889037381684) (lf 11074183301) (lf 11074183301)) (node (lf 62125695672361) (lf 108861583835156) (lf 62125695672361) (lf 62125695672361)) (lf 105785658228184424664121374) (lf 3359035)) (node (node (lf 46731190542357) (lf 1135032458745348196) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 130856782774366) (lf 12953526453) (lf 12953526453)) (lf 68726792429613) (lf 756688309945958424)) (node (node (lf 51131384569869) (lf 108863664390214) (lf 51131384569869) (lf 51131384569869)) (lf 4228341791) (lf 16443416757) (lf 138548129792112)) (node (node (lf 3288670217) (lf 84666958954508) (lf 3288670217) (lf 3288670217)) (lf 5302181903) (lf 70926889590897) (lf 864783494948585512))) (node (node (node (lf 13356032135) (lf 954868681635692608) (lf 13356032135) (lf 13356032135)) (node (lf 434227) (lf 1153002877057990676) (lf 434227) (lf 434227)) (lf 1876069) (lf 3227975)) (node (node (lf 7822230218758660702340) (lf 98415418376200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855787295844221082) (lf 846773494217146416) (lf 855787295844221082) (lf 855787295844221082)) (lf 16040902830) (lf 963857191340261406)) (node (node (lf 855771350710796430) (lf 846751500762972168) (lf 855771350710796430) (lf 855771350710796430)) (lf 11806492703664705601592) (lf 2056315) (lf 1134990677303492632)) (node (node (lf 1342130966965370924) (lf 90166127788044) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 16443416725) (lf 1157564758855778496) (lf 8486529186987256873000))) (node (node (node (lf 7379454317793767399556) (lf 9371954905720602493000) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915996881045) (lf 130852890460196) (lf 103915996881045) (lf 103915996881045)) (lf 1108016365720846534) (lf 3309929)) (node (node (lf 84122774184073) (lf 891811142040076302) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311917) (lf 140746079043652) (lf 68723839311917) (lf 68723839311917)) (lf 111830139851395718072385586) (lf 1116987275252531244)) (node (node (lf 99517145063587) (lf 103363220307976) (lf 99517145063587) (lf 99517145063587)) (lf 565315) (lf 114852675792889672121417788) (lf 864776897878818844)) (node (node (lf 59927477755949) (lf 130849266237452) (lf 59927477755949) (lf 59927477755949)) (lf 16711868569) (lf 3293453) (lf 9297996777246626889772)))) (node (node (node (node (lf 872488965) (lf 8486403089496225153070) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 108861181181966) (lf 131403519221903) (lf 131403519221903)) (lf 12839492374438441861204) (lf 3244331)) (node (node (lf 9731956873) (lf 1008923971792142422) (lf 9731956873) (lf 9731956873)) (node (lf 1564823) (lf 15972810820) (lf 1564823) (lf 1564823)) (lf 8121098313) (lf 3449251)) (node (node (lf 102265185861787) (lf 1466476) (lf 102265185861787) (lf 102265185861787)) (lf 139100905971885) (lf 8389566565) (lf 1144030863249358932)) (node (node (lf 15503532199) (lf 9445624753240890982408) (lf 15503532199) (lf 15503532199)) (lf 4899528713) (lf 9408965512754617893054) (lf 1008893185466564638))) (node (node (node (lf 1543577607) (lf 900822187572265018) (lf 1543577607) (lf 1543577607)) (node (lf 11216124826914795126824) (lf 130851816718356) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 139653010940062) (lf 3408193)) (node (node (lf 99516071190675) (lf 1144050653250650224) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526441) (lf 140753461313646) (lf 12953526441) (lf 12953526441)) (lf 13429788191944845590572) (lf 1134990678645768216)) (node (node (lf 12617752730) (lf 1071965574978715718) (lf 12617752730) (lf 12617752730)) (lf 12953575583) (lf 974951) (lf 1144052853481914492)) (node (node (lf 101716705222821) (lf 11811553292) (lf 101716705222821) (lf 101716705222821)) (lf 1843401) (lf 70926889525313) (lf 8412616109902717845544))) (node (node (node (lf 40134926082057) (lf 9371954901322555981888) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482931) (lf 10335322138) (lf 1482931) (lf 1482931)) (lf 6778560549) (lf 3244363)) (node (node (lf 5838675991) (lf 2023436) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 96764271755312) (lf 1548349) (lf 1548349)) (lf 7584211053) (lf 864783497096069160)) (node (node (lf 999903581552427150) (lf 74774038544392) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115691421873) (lf 16980598971) (lf 7379454319987958022172)) (node (node (lf 4094042157) (lf 1153011673150554124) (lf 4094042157) (lf 4094042157)) (lf 14430134471) (lf 3318163) (lf 9150620980841263448104))) (node (node (node (lf 1206988891270258692) (lf 9298185943824139583560) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 9002857885867424759956) (lf 108863462883376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7584145509) (lf 3260781)) (node (node (lf 10268876937) (lf 9932529684) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810909) (lf 108858899660870) (lf 68723570810909) (lf 68723570810909)) (lf 2007251) (lf 1135006071808557108)) (node (node (lf 95119098552453) (lf 122054918258696) (lf 95119098552453) (lf 95119098552453)) (lf 55531042054213) (lf 140754468946164) (lf 8486457122796149047324)) (node (node (lf 59927477723149) (lf 108858899480588) (lf 59927477723149) (lf 59927477723149)) (lf 14295834777) (lf 3244303) (lf 9298059827641410191404))))))
set_option maxRecDepth 524288 in
private def p17469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19925fcc495092e018a5fbc21503a90e3e1ed838e97eb10443324bf38266009c03f4bf187a20e12232c45108c92fbe33984ce97db11c41c64beb899e19cc32c4be9806a07040364bb9803e01e25d5c4ab0bb52e5601e808496e707e45cc4b53807a08540434b4b807a021a5a2c05301352c2e2b0834705b11ab60a28b7b000a0212355c1bd038a0a9a353c05301291a9601e85ef0bf6021a34bc087000e075234ac20b010d1a4e0238b4a89bb140c26e45dd8056177233ac02716e5182e1bb8bb88b17049c305438186ee0e021c2c37707090e0e1bb83828a9b14ec2a6453d8a7a162a1c7c379071d0e261bc8388871b0de41c6464589022c2a134c25704d10e2e1bc838a8c7709845d546398c8a18e2311c63b0c45186631d86188c0718ec301465d8d4e1972333c6750ccd1a1635686928cdf1ab435546138d5a184a006c6970019195e34b86568bb71a942ed46638d4a1a12330c6a50cdd13de34a84f6876319841d8465f8cbe0ec232ec65d0761196e33183b08bb7196c1d8400d8bb60032590c377074211640128bda8d1b0edc590468b8a8e2d4a0e8c54703a119c61d08b448b2f15142cb42dd84c20b722cfc5450b3d16662a285988b3b15142ce427f84be09fa23dc54708f511de2a3847688f3151c23c447d8a8e11f20b5c26302d50f9e2a483e68a0f141c5ca443789a210dc345868d0ce12dce09380a916e601fa5f3c6490bd12f861bb8be08d1f085c15346738ce61a3a5f2c58909a12f8e10f84d697c307bc5dc404b8092012a5efc1ef00f5012e02582a697bb07bc03f4bdb870617b633e84ba80ef18ec2f6407580ea003c03b4bd98ae2108a0c9c0430c2106360c9801303192f5e0288221012d2f56296858297a705241534bd18032035a08ec14f023929764e08a8f025a29725e7c1e315252f362f485f18d4e17c25e5c3cb081d2b9e571856915cd2ef600f8bbc8cd719ac346864c823b04745dbc01501292d3600f81b700f62d3412147d38fce1f4c2d687ea8c372edc30d4bc9808e00cc0364bc78b1e088c26c42db84c20d1416d4bc5978a04dc09789b4978b271c0958a6289bb142423d84dc97871c3438285ad0e112f0613082da977f0a441134bbb801e2eea5dec1b716651a4e34984f69777005c0c54bb9805611642ee40678b221452032c067000201925cfc03d173d181634b8604976f1a9432342d984c20b625dac047013e02525cec58d17392ece0c78275054d2ec607680d2975f13f42848582975b163426c4bab8abe0b621b6c2c106d92ea62238422974f09d406b4ba5968e19e22fcc63b0bf12e8e31382409743186c3528624973f06dc0314b9d889610fa5cdc0ad02392e6600f807a972f15242a2843a972b0a6428884788c23007c031457d8d1a18422bdc57b0afa14525c9c1b116a12e2e5c5807a972315c40ff8137097a2c6c03e4b8f84ca098c00d4b8d80f22e2e58d84bc8c5719cc3154b7180562dc2340c6730d0109b62a2834704d9166e2a2859a9713097c06382bb04fd0b5e13082d6970f058c58c4b85937e04b45404b838bf212ac31d86658cca0ec216bc34505ad17ae34b85ea970308940d384d48cf717f4353867a96ff0a441b942d184b20b425bec293051e055a5bdc415028a04325bcc29f06e52dde5b7807a8c931a9c3244b758ca619e25b9c10d0c1a17ba5b8c07907022dbe2fc863b0ca12db632b86970bfd2dae1db804500fa2da658f80848d6303fc03746378d6218da5b3c34904492d9650e814514bd2d8e096896c96c30f8421e4b29867e0dca34fc34b09ad15562a182c70aa918ce2a185548bc7178c319426b84ae09aa2f2c5470bc91a76130856105b91906320869f0d390a0e2f086a082bb097c141415982b20a7c0ae4129825226d2321c5e30c852c9e22884628c6b02cc078462f8a8614ac15e85548bcb114423d42ab8d5a18ba136c5610b3506b61558257036606b4594826c8517179431a828a8c0f03c41458b270c0d1826304869f0c812d7e28682a696bb15742bf460b825a28e22f0c5e10c1509f612f827c8503097c140458581fe01ca2c0c1ef095612f213dc25f04f511b62c284fb0b01119e13082d688a7151c0d1845308f10dd623384fd08d90dc61ba828f06e12d6e42f88a90b8a22b25acc28f053a07325abc861117a16a445f4b558a66118a1b1c36b06c60a9a33bc3e10725177e2ef86768cfb19f4325c6970c9507460cf847c8397072c14881d096a7069c228847896a300a40f9807b169f08fc5a6c5f10d4e189a5a5c095012e01c403780e906920b145884b33873e2cca5a4c4ed16852d1e352861a968b0ddc22c80250705177603d85f30bba192c1c14b4388b212ea5a0c423167f17d459ec68d0cd52cee1bb8461070518862ef86209673193c30bc6730c2d1876353861c966f08440434b35810e2c7658e861c963300a458c807a9667010c0314b31895a08340ea4b2f806206c422f81708ca71a943294b2d89c612ea595c4ab09752ca6145862d164f1ac431a4b25838201c2591c61b0d4a17ba590c045010d2c7e2f785fb8d4a17ea306c6a50c19183e3078b1d8d4e17f258dc6810ce617da58cc171162f17cc30ac6970c292c56143828906ad2c4e20b85210ae92c462a3819f054d2c3e199835a961b2c3445c84970fbd2c3623f84850fc12c2e23f8483111105fe0ba817f0035) (ReplayFast.packedGroup 6 0xf9423a82a699970eec66546258d2a189411f4d01841608fa67fc4ad02c6079c267862303a933f60268070825f104c0974cfb843e325a67cc0ff00e92fae10f809695cb27d40f58ae48d23005c2298394871b0ed45f5838c8c47188c3484cf7874a11de026839488a3114423b4b2383ce2fdc5918bf299eb011c04b4b338bf62d4a2f3c043073e179c599407d969e01f2679c5fd0be23282097c2cf025e0442678c2b904f5062e13b818a99df2cfc03e4cdd895a337221bc095012e050c104843699db15c42548b8c99d7014c239839499d30edc6744c3d808a17ec3298c3d010d33a632985fb008a0e2c04283db19712f9e1d0803d17cd0e36021838c99cf07e403d441f870219ac20f4ce58d0212e2671c44f0789338627e83d8850f014c33b40f586ca06fc12a40ef81ea0a1c07742ad855a1532626c0551899313e06a80ad0a560af462780d280d701ac162810499bf053c0914cdd8b12133266dc3a901fe103a020c04105152f4601b8bd103213366029839299af0b041b74c53801e314a60bc031182d335601b80d719a700640c74ccb828a2e5228dc51b0a991fde1a6859c8feb332c3e284870f811fbe3f787fb0fe60b843fb47ef8fde1fd417487f08fdf0b9417987ee99a300ac03d4ccf83621f62356c60d0bf60eec3564cbf8362099c0b94c4580563112072c0e50035038e071801a997b32fc65e4ccd8bc61aba3c4c48f0f111aa631b86a89997128424588849993122424f84a30fbd331e0158b77070133162a3854509a9330e01e8062998300dc06845dd86ee177249ec8fb0d1a24f25f7c03701aa034c12f8bee997f32fc66084a3092a1f6a660ccbf0fc2127445a4cbf893e129424c87d8997b32f465f887b0936222265fc497094221f265ec7c30f8a124c3df4cbb98de19dc02980a496d300f45b44cb9828610f2086c12d0826043265bc13319422cfc2104cb58c92309a659c045071932c61a4822681cf039c070806e995f157c16d4cad80de01c40cd80fa884f2cf4213438b808a0e2a655c66b084932a63358420994f03f4652c27101a1328e25581d89943009c0998078993f00ac03c44af86ee00ac1e8813300f217bc2f985f50bb6192c59e84af0709327600d8b8f03420a9a64dc00f002e0642642c02908b6321264cc521083a15d264bc053012d325654c85691539324e026839307e601ba141c51b01e20a0c2a64b8986660d5a190c32117110b6e08a82da992332443e287c109021efa648cc910936123c43c4c91910a121443e46418b760ac42a6864106ad323e2ae859a975310445d44c8d805207f403d4b1988b62c62644c3791911319e6338b9a99172cf420f400d801a17ca30cc6190d0532265f684a918f12e1e0f38b86990f06cc0f38b18990b12ec58dcb1b00f5320e32a84130cb93206013807a8c4b17ec3124b3b8062186c59d4bdb86ee11642768bda98eb14d463a417182c605c25f7c0ab054d196e5f7865a964312ac2768b209783157c5e04c7f967205c25a4c1e3169131f603b806297fb078c5fe415382a60252359c03108c20e1229ec6b30a7931ee02283b7010931e632b865e98ef0f941c94bb1804a0e0403083cb176131d60c3827c8cd32eac3344c738956078c0ea4c7189560752349c04d072a1a4c1c94c6f809a0e9c33b4b37877a2cda636c2110d1a17fc32b8bec98d708543464c698546089a1a3c561068e1662633c3450241309e0178c268117085404545e78bce31963298bec98c719cc3004b2d808e027434786ab01fa2f22081c4a9165903ee08180fb054d318625584be969312ac5a4468f812a1a3c04b4c5f987e01fa5f4c0ff008e02745f44c5d82a60554153468f86921a3a62dc035008e02745924c598be618e6325867089ef18e427b4ba782022e9a62bc4ad03a931560278051054d2f4e0a68bd298a7005c0c740f9820203e41534c51895607bc0ec8b2300f9313e01b827c8b0b00cc2c24c4d80ae0a9a1eec34505b10f261ee83c898970e6c6234b1f810a2c7c03c4c49807a0182623c02b08b2311661f807898872dbc5f84675828a19d261ccc390d19310615f81c887130ed42388388987f2dbc1c14c398bfa17c403d4b7b8056082c61c868c824f0344069853704f902a6054812716f530f61c6820908de135a5fbc1e7095a058c5fb466583c212b45cc85f90cc930ce6198bbc982b0ed460a4c3b87762d2a06dc3b708e208541c68b6d0d19035606d801101a918465e68610987317f42f88c3783c201ea5f3c01f0366305c5f38610986717a42f88c32986b0d0c31d4c3198622ef2619c1e1173130c65e68b98985f04cc1e88b708d2f17dc2f786210bf61a5a616c007010d30ae5918b309853117c1c14c2787a20e02612c5ef00fd308e2ec85d70aba167a610c45108f12d4e1de8b5297db0ed45f64c1f9646075260ec6150be601fa60dc6510bf201e260ac45f0736305260cc6530c8d305e22f83a1070530561c184710c8e194c1c64c1388c2058c25f8ba503a92ffe0178bfe980b00bc6024c11809a01ba607c58d0875303615380e301ce006a045c08b163a0752605c56909de1302257c4af0849302600a806e980f058c0ea4c0588b22fc2600c1e31801300e1f083909803082c60085fd010d300630e84ab0416197400581d497f72fec0ea4bff897619f45f84bfd8bb619e45a44bfb8c46)) (q (ReplayFast.packedGroup 6 0x12b46bf460788922d8219cc0dd0672181a6d4c8730b7e2122562c1e71589369e557812d14c9369607f8d44959f079c5674da397c236860f38a749b3700ac6cd81ab19852d8e5b1897c9b3f07040518cf88b0b01342c2421d8682136210cc219043935c61328d70973704ec5cd435f86be012a6bfc02b1afd33f60a7809484b70ea412d4cf9875233e25d9c3a519f9087610e82a684c700dc1318017009e2eca6cec4490789366e0158cc904ee062c22b80190706330432880ed00ee3122032c20100c9112e2258c0e9b3300dc13b8cc9031600640b48b5501b11c9e2c38bc30b5e16d43934ba5980e2e946bc4d9788c2301c69381709b2b12a422c84df0bd9364e30d8c1c9b2314242cd4b2f84022cba6c7c4611ac52dbe5f98b6f17e135762b48d5c9b0336042604d5d9b0235726c6c3bb0bb512f62b484bc98e731cc2fb4d8b8a1615fa6c4c52d0afd361e25484df0971136e2a284da897b138425e4d8597322f346244cc9840233226c1c5430a8a175a6c0c02b1635340e2ec85d50aa6163c62683931a060e526bfc3bd18e3085434bc69700f530b603d85f70bde18842fd8c2d18e135f62558d62997f04dc65f4111859e04ac0888c24810708240a180829af704041eb840e9a8b09dc6a24939946624e26bcc4a909be2d0a676c02b08b233b231dc33b060a18ea6bbc1330ad22e320c9c39d03252e9e01b8ba68bcf06dc2f34d7583f211641cd85dc9ae705a400d4d7184be035a6b7c02b1a9b339c6a685f69adb069c23e4b4f969e339a63fc45f18fd32c60298395192e069c658427987ae09e406b4d6b84ea03526b4c4ab03c62f6a6b3c417070135960fb85710981197632e86869ac70e0c33e84be97fb12a41da865c8c9b0ddc2558bfc80c3018403180ed03563352057c3d5015d109e32386708793109c32640af815e0f2260bc5e90c92305a25ec4a9097935860c7801901b1354e06c80190321353e6a7864e96772cec6034c6989da354a14fc29f18d131ce34084c0968f2d1c6394c138956304a6afc61d18e1098e12f8263031d09ee0be82b9063a09ea6aec459098130a60188c289ab7097c13185010a22118c0c74d5988e2350a0ddc1c303760a9a6abc13b0241355607082a6980f12ac0f48c069aa7116425581e31aa6000c2f64d5396922e946394d43895a350a6a8c2231689353e0fa86810956353c5954bb7829e2edc0914b2b83c62caa6a7c6210c2e05c41188c069a9b1a045a446638cf2198c266432584ee0c926a5c681097d3516056813b198132c63538cb1192d350e10684ce9a5f011c01a8b8e9953086c04c833f04a1162e2c58ca90266298a654c58b1459315e0a08d43027d2cfe59f807e82a7013c0a94bc9882604b4211468f80a21a3a547c21b013128ce2a3854900a60e5a098c131026e04cc5194131951e04c451c4b2d87a232a46134b1180fe2dbc1c04ac783ce07ac563406980d201d24b8c413082225c2349cd2f184d114e22f816318fd03de034809d192e086c10b86a7008e00cc07b8bc9171e03f45968d3f01c7151c1cb4069813a325c10d86a71a32011c0e280e300d20e541c9850701d22c42071c1c5013a325c10d82170d4e34640238b8f0d2634fc1cb854708a6038a60ec16318ad2f4620a85da80cb09dc5e8818d01da06ac0324b2f837e35120f9c02b03e630745974d49889210fa6a3c0ad027600dc13b80d8871b11c41c64d4584de06326a1c0ad0245350627d850908d134fe2a480e9054d0cae19281150655093e1278251057e07325f2c3b917c933b61cd838299bb11c427285891175038e02386ab00d2038a07bc0f71791332613b818c98ff00c463f4cbf83fe33b2016c02d197d304e0f48c128ceb0ee466e42b5882a19d2141c2b50505324e1d38c92990b07f46424c15806230521c5c3b707152c860f18b208feb33243fa4ca78066329a617c377185d2fc60178bf099670edc65945ed8bda0e0a67ac09f19e90c8629883209a7b1cf438685bb0e7d34ee1cd8bec9a7301341d2825a9a6f03840af4d3589c6133a650c679097d2fee0f38bfa964b166c26c425d8202329212dc0351649003612e825b0056003464f469f8d3e13522c2c3a70b09062e01b818a988700ac6218ca09a670ddc5b846b1813e1ac2336c66d0bf23282592c0a3164931b60228c6c976b027c5da8cb119e90e3e237838f087934c60a086c49a5f2dbc5f94d2d81f601ca695c02b186d34a623887309a4f185430f40bf817e006a643c16308be321a692c3a10c1707e43054c59804a07bc62c807a98fb0e8463e4b9f87422e7a63ec1b718fa19c2691c01f177a2f346734d2186f210441d985da9a3f0e7c6444d1d8822109263fcc7f07050e2e1ce838a98fb31f43284d1b873e2fb268cc047013a2faa358c047176a1ac467a4c35861e30d268bc3e308792f162ad85748a3f147c2ad84b30ae529765e28a5c9a2b0ad428d4d1380b20732078c0df01e12c5e58b8170844b0d0c1124d118a6209f2687c5c7055b14741564d0d8382081a685c55b05a134261a5859c97730c7c2364b69868613620ebcb69177104465a3860d03ae074c1d780090221190628b86409a0f0d2c6474281857214d40c182809a0b0cfc1b7452b857a14ac13e4c3d876e30f2656c3a307891ac61a48cac8aab00cc35843178a521552020c31706e100fe01f80409a07) (ReplayFast.packedGroup 6 0x4dc48840bf819202fa0ccc19d03312d5e2b48ba8810b17ec65c808496ab06cc1d0845281b701141cd80da915f19c4549465989ca1962417c025187e2e622bbc17d0aed1fee28c854c8333066400d417387a232da0b7c173000605ba045c4ad01151fce0188d8e891f122c3ed44818fe6123c3ec84810fb9123e24d848f11611fce250848709261f5a3f8c7f114ea117c54e47f188b2116c53646a989161cda307c03d004a31f2054c0a90c1e332a257c411077612ba2bccc1719850c062b88c6085f715e4354830105f620d2354c5790ff60bfc3f8457985ea0be417887f28a6714cc1ec850f16a90b462ad85730d520b422bbc2b91a2113ce0cd8c1886bb15dc279857886b3097c15c82a6850b0d74142835885fb16cc45742eb85fa0bac417483185c60bdc177883093a330745ab8c1b10c904be549812f03d2274256bc1eb15ad30762c38c1c855f0abc5c449ff873627fa644c5511af509e601b827881eb080407a4c67815a319a07bc02b01ed10de1dc843698f30ed46444675895a31e434446598d1211c433a86589ae317ac3258bf90705357e6d488749aaf0e840064d53905234244544d358736003268fc3a70aa9346e25483b91a690a1e1d1828695af07bc0f08ad694a3139c5284b9389ce08445c94d1997c234361cc8ce2996732cc3234cc98142025a638c1ef18e132ce3298d3a9813004460449e5942227942718a12968304cc5a08bf295b72b6c57d84f115b12b6e27684eb15b5319626f847109520ed42674c5b86961662622cb3b044d30b660d8b571187306c4614c1d985a2d5c60d8c1c985b16ac2d985a510cd230e2df88c2983717142d78c1a983b16ac2d18862983716ec4604c19869234fa560c1fd03f22b025fdc02b18360e124edc45908be276a5f6c3e708152fa60fc820b18592ec662b811e8bb700ac1bb84130bb617bc5984ba5829e10fa5d0c39d198d22b65d08ba510b616cc4564ba58b6217244344ba18b8a170c2d5885e96eb168c3854b5f8e4e1caa5a5cd5f0bf92cee04b834901292cc60968078959f014c1ca4ac580062cc2534c6531965294e0f08b608c7b00fc31e4a51966208345d0823e8b070da42c146ff81721bfa522c03301fe35c250dc0ad05aa355a192c201064927fe6ca8d790002319433c48ed815a04fa3b7c76f0cb10dae1b585d88d13010c68d46758ce619d232bc0ad1aad186e02183b51a3d12ee0218d3b183219c212dc39b17c102760f4804309520e7c22d84df17da2dd425d406980d2011c12d4069813a01a448a409d813a34640348a9e813b02740348912849b12b40b18bfa813b02740348a9c81f712b42fb85ef0c42194c07d4217892a128c0b840fb83aa001c5f6409d813a07a403481ef13a502760348375013a33d41228a6d09be116c405409d813a33d410b821b07522d2a07bc029004e290a034c06917d2346412689cd00d2011c04e80fb01ee0e642aa40f780d203dc68c8cf5042e11f41ba8209049a2cec4ea847108b2137c45840fb80d203dc68c8cf5042e11f41ba824d013a276c07d89fe80d3011c12d806884eb1a1c34486490cae0e0c0008bec80d301a430d40fb88e2117c39640699a3209344e68cf50412085c10d8a1b00d203ec1cc809d00ea06ac01881e91b2d03ee67a821b042e346407d827519ed03ee67a8217043601a42548461049a0e6c26f81e9135a2ffc4fd4069849a23ac476839b13fe03ec0344a1b99ea08241268b3b13951de60f289e88c3709344de4069813a0e9c034424d808e096c67a8d19049a2f841048da114ea186c3bc4921923e248c153477994ea307455d461b8c3630a23b7c67309991dae070815a84eb151c13a43819b2630a2159c30f024109361cc8cf50436085c104809d18b6011c68c8555049a28cc034827519ed09361cd824d056629445298ba514890ace1268aa715462aa4256845909be2ffa13ac50701f509360f78ace83b3140c5af419585e61dba097c1ef1589043e22f8b6e8217286c51040658fea2224441848f0f85018636786c70b661b52006c38100ca018400640098216043c00483af03b101860518be1005601ec2f9864b07060ea43778b71049a05046868cf8801b36bc0328381188a2f84664898117c22dc401b80b3005601ec2f9864b0706115c2f585ef0ca618342fd8cc707960ddc01e8d851986018400682b304be09d4549812f0ed60ddc01e800d12462484553819502a20eec55a476b827e29a41d1824c825f04bc557424d8d921dac1268779092e1d7a0a8c3a30c0e19dc0a88c4c825f041c097813f014e00145d840658702354c100806501460ea437740659b5e354c10080651889366618e80d69aa70e04664cbe1005601ec2f9864b185229d2562c1eb15890e061c08c4597c228f46178aae837306fc0dc82a68703368c5f08d5303823664622845719920e026ccc1db024a36645b84d5383b636bc6d1806507012dc65498137155d0e065f081eb152501965f0802b06ee0e04622807916e2115c2f983cb0bd601944c0438184ee00dc5f0802b024a26046cd85e90c920e0c1c084570796354a6ccc1c11b3136be5f08a229b5b01341d28392993b0ea41e24b4b81f601d20d2cc9d034a0a9a19cc12d0d590ace0158cc3076e0e2c2a08195856600f45a58085032a0ce250dc137143536ae0158137167e35fe2b68ba896c3))) (q (q (ReplayFast.packedGroup 6 0x20e406586a30c86171c15885d7158a03ba079cc3514c2224c17c877a81df0d6c5448331104a091c38d40e1819e1f2443b8855112201ac41c80cb0d46190c2e382b106ae0a14198832f046a20944208801060e30d42e98a94819f21dc42a874d112201ac41c80cb0d46190c35085e104be171c15882b9019e05f440080e106ae0abc198879d104a13cc20640e185620b7c17b82e311261e7429880dd0c6a09fa067c06b10720ae443b88550e9a224406586a30c861a842f085c70562033c16f827d0a6e103a067c357050a2c54198822901e6209402c81c68197215443b85c70562146c43780cb0e9a153428b85191126220407087c905020ae40c180b3018a033c688819905be07340e48059045203bc3048284819721dc06582ef8f920386250888c8197215415885c70a3621bc06582810ff62202035c89110ee21542e382ad1122215443b8a650e9a0bbc28e85c705621a6c35182ab0c8609ac0598b89050a1e7438d80e100d61f24562c23b11192996177851d0b8e0ac4156869b0d421a8c15585e10c8609a41428b1502da08a40798059035e072c3e442ef8b8e0ac416f82ef05e20bcc17088010ef6224c4208c35195e20943ce82ad0d46190c5878a6384662232171c2f705c6224a27ac0b305010b8e17182f510821dec08a834509e915de18f857694c30c340754a5f82fa33c252dcc7509362202465cc550135042608488ca83ab07e41058be90956000c00081d5163a1a5252cccf503362ed20b8c03102e11bce0f686f2945b07bc2778d5c8aeb066c2ba49e18056339a4dac8a5114e16ec42c496d874e11cc23b494b8b120ee43b7c4710ede1a22494c39d00190e462a485470721057e149828f02bd245e6cc80d2856f0adc15f818e921313ec2314907873635a20b8c45f02e122ce19886408f1310446c64683895222ca081c1f9020619e434185fb0bf22cdc0008ce68bff2d4c30086730bfe007c01e84ad042a0ef41d087891ae2133a0e3c19b038d24060f089ca81cf039c0af48999132296c46581e314c9232e44c8a5b14be29944da88b980562c6c5a448b59676056a23ac20b18d10e5602b8475072919fe2088c0b0ad2111c645867e87c70f8c0ab489994be29944da889904b62982459c4df190922665328a5f113225b462c89b49133299444c8a5908c2028c1d2804d136a298c0fe8b6f0aaa28b244cca65136a226453289b504b6297a44dc15b069a136244cca611a7225b462c8a5e912b2d4c5b6868887a72e0c5ef42ff83c22b1461b428985fe02ec1e94283816e16ec32082890505199e16186328c6309dc01b8d608ba30d24606457586923552290c52305e609a216bc3510ba230b454a40eb822a0b5a072c0eb01c913d61888bc087a7148413586310bc6199c35783d309ea15d2442c0d301ae09dc09f487d8fea244a43cc4110c351fd63fa886b85320a5c146829b12411f6e3ed8cbc8feb09844658c5911b51f7e01481e70d2d1f6e280828d19c618ca229c1e708a509861d482610986141c28885010fea11a414687db121a1f760518ce284c309844868499814611ae1d48d9c84c3243428885010fba098449d894b0146013469c83a511d224a43ef8393078a11ac0f383f307e2126412280748feb24340e080351ab51f7e051850d052e1364671859a84c31f7414d890d00d20a5c0af826104ca23c448b80a3009a34e41d288db1212079c0918555120e0ad448047dd85362434034829702be247448988db00d223c41db837905320a5c146829b04c2099401581231242241c48c84ab03de04b45e88c248fb718cc24447d984c2099466f47d7983a30b443547c188f612023c4c02507422d4c2fe85ff0c9217ac3c483828ceb0de41da86748f2334d454e478f97ee2c745a946a58d4a2e622f3c01f0bcd1e361da8379082619d23c5c3a3159d064e00f819300f51e262428cc28c4b08441de862483272f340c9467b965619ec34a438580562ddc1c24787875201c23c0c5a30dd51dfe19e824b06e51df63bf84170f1917361a085cd06e51d9626489c28253162c09489c688870cfc1a084428ec70dfc44c47238e461a3e3478af28e472abc2308a70825304a44d3468f88b62b22264ca99026628d220cc41909910a96152868e8e4316e436844c98f0e1df420b878085db0bb45e244c78992131c3c746f3979e29ea36dc49b0f911b5e36886cf09261b320efca9303be278224cc6ef0dee126437945cf8e5e1cec24c87188913123c24444198b9e106420d889a8b9f225420e88a0885b173c21686db08561b5a216c42d085e1c8a088c1eb02211b6619f815a8c8b0ef42548c708b9f1cac39084330db112962a185450b9d12362468ae7152512362b6856b15e5019632280650fea123425287dc8ec31d943c48761090e1d8a3c4c4a10f111d963b2879109161e2a322c0650fea22e424887e0891f191424788850926220a3dfc9cb08b2270a251c1ed13cd127e2d187d48907324424f8483093a12643ef449f893e123424887da893f1f5c25288b28913128c24488b1093e22ca244c48d091222d2251c87d10f2121c43d448f892a126445c448189022c3445a848f116506760ce84a30f7e1f7424187c28f7f121424e8882894706743ec887b092222c20cec19d0f7e122c25188788f7f06743df84890fad067623f8497092a1f02064c8df1236) (ReplayFast.packedGroup 6 0x1a6e5b28a9a8cdf013407183a7072a34b22f0c5e10cde16fc2e2873a8cdf1c242db870a8b9b16f42e6466d827a1b5a335c3950cbb0e4430946438fa6169c2dc87e88c6b2f0c3938b5f0b8e1cf2319c6d30d96170436346258e421b4a30ec8a9114e16a442c4613989a31dc15344678e0e119c39b46098d8e1b442d786d48843108430485c50b661cf2304c7350b5e1ce22f0c7370e6a16ec3834393872a0e4a2e9c7770ee60b843b845cd8b8617244334579869235422bac9b50aea22ac2e2885c8aeb16fc2de85b710b515ce46085b510c5157e2d285bd10bd0cb669e832d16ea1c222abc6e90f021b9a24fc7d3093e1f422a6c02b1621152638b85a30e35038e2a480e288431c1c38485ab0e190d261a6834909b10bae4568b5b114a16bc42c42e788421fbc175883505ce20f2176cc1d0fae274417685b710d110861a888310fdd0e4e69f8c4d072500b622f802c87df117c21042d996162da416c439780a62b3c1f783968a6b0d34647453189e21b92294c5c10f6d148645a8094805b00b45f8451d809a347a28dc0330189146628c89d503d62b0a28cc1e70ef110865f8866b084104e61e88138896f04cc223841116590bce179888a833306640e4402d967200b21a9cb311131098e1cd8c2e82d3142c27d83d8818b02b400d40c189e20d4a05fc169006e098c6b9818f017e030406284b68a2f00dc06b88ed096d068e0d184d688470bfc21144f5988a025a26ec59109b913ce0088cd2888332d432a438f871e135a086c10d0286110226dc0b1024512de6b58bee894715c454a448d891a2bda250cc67054d119e2d48738825b04b444c42ff8be2187417f44658132013c1a6815a885730a463f8647091629a2210c3d108410d6e22d81b106b5108e3438d4287f7151c26d41b3804606ca1eecc5d11950d4e1a982428793007c01289c286bb04dc5ec435b898205bc179824286ab16e43e3433b895a083432e8be4865f067c2f2432d8b5216bc39d41a98a1224220d1c1a30352006a0d2c34b0349019665e85e500c90c865c2889886170e8c66c430785e60c1a184c4ed1699036606c83ff01a10c1e2918283199a15ca17cc211005630e217bc04518010bd60fb890083cb2b1c0f289dc85e300ac62f42ef80d22962175c2f705d50bb62d988c285cb0b0c2e642e39b06340a16dc0271aed098e028826283e30de45fe402d83e200b216bc121025105160a28898859f06041ba42bb861a2c2a158c52716b9087619e821c855f04ec1b78d050676315a156cae503de128a149c529164d0a2629783d8850b0a745bf428385521482140c9ef08e227da13ec28d0a0218ca13dcb3f084509ae1db81d480130b3c004408d857e0232124c209036e08f2123c52d08c506ce0d983a10af108d61498b78832b1d9c0ca8768838f27dc66e89ee830f282466e89fa83070f441e48bf082bb19b4212413999562fc2098c7e508561f2a079c0f3026220242d58804826316c42e1881481e7203c40985ad100503c602681a908f503be27181f90c4a08440008b4e81c30f141fa843a81bb0b142ba40cb8262032c4d38135138d033e0f189be819b240454240cb82622702063c33f067a0262046c33d04920dca035c89100d6031c046830d10820c8c4498855065e1902046c0c710aa224444680cb05ad01ae063806b112221540668893019e20e42dd8517056215342dd85170ef60ac434d86a30cde190c5c4879d011a1d341fd886f083a3264176855710820c1c1ee408d8b760ac4351864317121e7435085e105060d5c142886f065a0cc419782290a6e0fa4412884110e20c1c0788467016604640ae827f030a05e4148801b16ce023438d40cf912201ac063877b019a224c42a85bb0562033c437841d0511033e2dd8517055a0ac434d82ab04d602d41fd874c819b224444680cb8926032c29688808197128424984870f922204443818108c9031e42a8891018e224c065877b111a0bc441c857709421f22065c89110aa031c44982df01960c8441c82e11082157c5ea888109262232065c89110aa031c449874d0196210417088390aee0bba065c0c71126033c61a8825019a20e42bb80cb0f91033e2e2888c819b0ab419882b10d46190c531835a818f0b7c15885bb05f20bcc172877b10722104063874d01961f2415c8a5f02fa033413e886f09f6345416d86a10f3a178406740cb85be0ac424d88810a6a061c0ae80cd10de345435086a30bc2190c065882501e61e74067c0dd0c69032e198822f06b5031e15d80c718ea297c36d888080d7224442a806b1072033c15d80e11002032c16f8c75110203bc44982f90ef6031c13d86da81df0aec16f8c75110215dc36d40cb81c220040358839019e0aec44880cb0aee0c7c52d87c881970384400889100d620e4065869b0cde215443b85c71126174c28b8a95060e0c74420877b08362f12070c0cf112201ac41c80cb0d46190c34d866f0c26215443b85c70562038407788930ba6145c54a81390ef60c24420832f0ab60d540f185728273106c142835d046a07e425b87c9027213d444040ef81c20aec12f8b8906ae0a143ce8331065e08d441288410f9215d4185891081c30bdc17a889306421dea067c89100d620e406586a30c86215443b85c70562033c3e480e101de200411a82e3161e1e72077c0cf0f9221dc42a889100d6)) (q (ReplayFast.packedGroup 6 0x6c40b784ed077610441e683cf0bde15a42b3841716a205943308685086a083c29e41f598de116467b846f03ea07f45b78c8d0bee1a0431586170bbe2a041ad873b036213b45a88243094e0ad6107864083eb29c42578a7283a7013407183751b5a0e9411480a304c20f140e98c6f07ca338c64983f307e2004403a81c50d5608641a484d904da048c6d3866c83a70e9405183c50452098402680e306ea36b422c8c6f07ca338c64983f3002201d40e286ab04320d2426c826d0246162c09e86cc805b00140168952828f0f44384402d9386272c4d38cf708e636b402680e306ea0e940a38c6f07be26fc4e489bd03ea11641ca89c711b60f44016867f1382273c2bd844f05c631041b3414788b2013407183751b5a0e9411480a304c20f1463783e519c60fcc03a8c09038a1aac10c834909b209b4091813d02521b32002c5af0cf600144bc8981027335bc4ba408988220ddc22c813916de2fc425887890c8d001633d85af000a2a7453e8c6f03a9001e1dd8a9a800b19ec2d787d1147a2a14637802b0416078461b83ab0bee17bc2f985f50c4217ec3028b3d0d260eec15a869501122abc0038005028e2dbc09983d102e610940e980bd08ba111c1684693805630dc2fb862b03c22c14349873916dd1f466b78a810c2228c233dc5af0cf61f4c4bc895112be1f444aa47d38b5e256c33dc67b1386272c63789bf0956078c326845909da2ffc4d7467b9396270c63789bf0cf628123e8c4ab03c611642768bfe8b5f34e44bc87d10b5e34e44b28d390c2226023e8cd3912f9184622c8c428b5f16bc69c895112b2257c25587d112ba0f8422c844b17e22584308864e8fa30ddc3c48647180916be69c895a80d701ac2d785b30b5621423e5cc3d0bdd1f261d68b948f5f13fc6c54009828600223cfc4ab03de2e2a3cec4ab03de15a42758b8a83d307a43f947818a5a2c9a3b4c01f16e606dc5e68cc28e6b2a044be85ed9a5600f42f644b98ad213ac25c471783de270a308c56909d633922f6c1b70c21113600f85710e6a2e4216dc4eb05b510ae4bc89810c1625d20eac1d5153509ae53e8a9d04d62a5a174ca8517c229f2168c2e905a106661d28c1081cf16541e18349087d01ce09d803301ce2e6a025c04b033201ca112cb67044a048a041c44d0b1a2eb4041843e806312ac22c803103d2058c21585ec84cf2a6401582668dcf1b9c695466f946a270c01387768c8b254c4c0866f12c9021e5428003877a085432281ef0006000404346a1808a32ca30cc779004e25a22edc5db12dd133e6c18618867b28cc26741598e2e056217dc13b0ed1065617d8194820713b4081424b84960cf2268c3bd09a10026095800884eb0e6c13a42a3876a1a82011c02500450a4614882a2817f141405f410d89be04323bfc6831301099e557826715011dee6798b528ef3263413389988eef2a741338a7c8ee720843d7823b10311ace6318c6484eb116413a41fb8bfa29f209ac1fb07a204d43594771994e06623b7cc6f14550ace19182b28c270dec566435f86ca0d7a25fca2706f706c43094213991a17dc31086810bde07f425581630fbe328c5d584bf04260dea35ac05f0d69184e0b181dd14a1015e33b8057001e00541c8865702760b4c12e86128cab12ac5d58ca08b030c8464f41a58a8a06922bec4110ce915be0f38163183e33421d8c0370189021e5a580868047008c0108a428713105433a437b8ade0dea0f8c6790b0104361bc841309520ec42be81f10d0e19542388c790712133400283db0b0e0432344c0cb02821b4a27bcc830d11128e2b484a286bb07fc1ae437d80a60f941f0852086f7159c685837d06f613da3b4c71717351ace2b883af88c21acc3b4864f075e352a3b4ccab0d651d9e5d585ef17b919be373866e870b07e41c2426783f21b9c03d41f786fe3602081c1f704ce06c422d81028d2f117c62143ab87560ebc34b474d86b20c9a39ec46d143615fa144c2890a5e362a09cc45902711c26018870885e31164178473b89da116419446e781de17da2fec211077a12b40f082ff0d2e17f43734739892a127436d473597f212fa393cbab0c8d1c8626f8cbe8ce707bc1dd8b8300fd03be33980ee8cdf07e464041bb837619ba38bcc671a6e3512384c4611a9e1aca073cc6701cd0d6e276835a8cf70eec27684591692082c33d8679000e2d1a373c001166d11d61cd84748c9b0eec208864c86cf13b41b3435b83ee0d6a36dc1e11a0118662bd82e2899f336467583df0af50d7609b8cef06b90d9e22d8cce83ab0eec0ea40e5803203921b0c36706c219aa0b7c1f903622c62081cd650c3205ba077c4e3095208441de810301de12142674329805607e46398ce683cb079456389ec85fb0ca417e885c8c4708340f082ff174500260f58008867b1dfc19e8bbe867710441bb84e907720cea268c4ad042a2fdc31184d0886722a43cf8433113d0bae45682eb0db6171c2da88be8db70bac45688650b5a218236bc289081d16be42788890b5e22322d1c889111a168c44542f3909e0bcc41b46a3909e170444546a189ce35622afc3b50edd079616f81e481cb004407243298b7e157a151c29905450a9601b888481c3112407042a385460a92045c3bd01150c96194832502790f1e2f08aaa81cb0f1c07245498a921c62072c0e507cd199e317866705cd) (ReplayFast.packedGroup 6 0xf2c66d80d702ee14aa03cc04b121a0014016800d01020e9c23b846f0b0a06ac07f8c6f151201e402480d3064217dc2fa84eb08b2177c59e84a717f6152c1e5840f088a2a042b48ba91792299a03cca8903de29ec5408dab1505012e006800501461472006c02d001a012c03c89331256233c691887c80f3012c00687f5045201e2025c02d001a097c1328005006603fc52280d107960494489826117f6327c2f785fb08b203b2006c02d001a09ac006804b00f300b403c808301e226742f68adc810700b41cd8a85186610aa03cc25b14fe183c4bd404b800a00b4006804b154e012c040807908d6039c0418a7f154628b455540838b1a2e045d640798102020c02481ef19a217dc340845914fe2a8c03c8a8c8107034c2f78aa311320ce4552404b84b6012c5b88c9f0bde0e6c61e404b84b6012c04485ef019a3342025c25b008a0edc015808100922ad46d38145163d01261d480ff006602b417d813b194e02bc662804a806304ec6a28770801b00b4018800d009202142f785fb0112265c575802d003e00f4574879d01062bba042ca9d00e725e438b8b98805f0e7c4bc400d806200b40028081001a012401780f1023601cc0f78cd10bee1a041d0845906022652039c39908920f14073802b010207bc5ef85f70d02185c2558b97074211645a184b9042e267c4c380730109046e1d0899a80931264018c02d0062012454e802d152e25e438b8b99073e1f2a024c081001a0e6c07881ef009103c61d0899c809333442f9864b154e19c44bd4031800a00cc07f80310752028c6cf8ce319f2155460481c5009233140938219040e04fc15782508063001407f8033005a02041d480a300620f146718cf90aaa30240e281bd00923314153821906be1a7c26c825101e2164c0ed891709fa15fc1fc811b152e03dc040869b16d5046e1d480a319c6020469a83c681ef04b454c40ed8102082c49e40d38056339c2c040af85a60d2408d40778ae21952016c02d138501ce01b80ad0276048c12e8c67054e08640d140318752028c039402d806200b403b89ca8153112465640778c1e26fa016c9cb005a00c403b895318de26fc4e38899138a104c1db82f6810b112c1f18b9c80ef272c0028031005a236c4a988df137e271c0338077138a270422c84ed1aca022433c407989da3592018c02d010200c4042807900ab11241d18cad0cee039c02a81570c0d02160168449172e00c411487f5000a019c03cc9cb00f22712033c449015e0e8c03340798112109a033c3e102a2300c21d8c8908e6019a016c079139600b44e4407d86ee2fd203cc031137e272c4e4864d138d01de05680ff0066351409d89bd01a60f2c384403192a600141d4803301fe028c03a8199038227144de839b0062272a010c78900f9001603b8a9d01da0214002802100ee02a426480790bde17ec01e8089152e020c303814303ae0eb40f78a9905b62a82076c077146902a603b8a3500ee021454d8005004201dc01e805901020eec054889909922a6403c81d70bde17d40a185fb167a30ec5ab82091542113c07680a514fa32b46918a9681db2a6426484d700f217d459e8b571542113c2f985eb0bee1a042f784111226245438b84ab0ece1134690800b15162a5c628836907460b8c23982cd09b615ea042c9c300ef01dc51e8077000a272c02c8081074230bc006873480ef001462c8081000a03dc04283a1089200943078671036626ac3238651135233a403b89ad18920e8c1f080ed02ca14cc20441658cee00541f0844904521fd41e280e70c0e19ac21d8b7d165e16440a082d9024102160028c5901ee112400289c7010a0f84303844b028619c422c864f0c8e1a042fd89cf0f9212e2042c0851389048e0a58d16810b0e7461386470ca60e2c1ed83b7007a021207bc00518b227240028c59000a00b64e3841107760ddc3938670800b00b4002897880fb19e425c4005800a00b44c0400580fa00ac6a6807d005a00144bd802f12e901f64a9802d80fa0014016826b005a270a03ec02d153a0014016807d01460ea42358ce3078a2a6451a8aa11536111464a84110e2e2d02071c4ab03de0b6a03ec0a313de27c43b28379076e0ea42358ce313e627e4208866916ad00b6002802d00fa038c51b8b7b1461038e0408d35146d01f6016800500fa038c5538d6f14fd038e03e80e316f62a12071c07d1aea0e6c1744089889203da03ec0811a6a2a9c0518aa3026602242358aa4805f020469a402d800a038c03e89cb005e038c01641038aa6103a07bc045076e17ec3298c7b0d1a050c104838e81c7269c01780a3075211ac67183c5138e272c4e289c9139e11141e884110ad20e6c20f407d935626c423a89ac805b26fc48389c4800b01f44bc807d005a0014071896b13161a5c4d040e380fa259403e802d000a038c0fe846116de25f2071c611131101f6016800502ca2a7467b846f06ea03dc0718ac1099229f403f85f70d0218ac2ef8a3515321fc45368103036213b403e8243094e0ad426040e39b5a013407183a5010208a40518261078a31bc1f28ce319260fcc264801100ea071435582190692136413681230d3604f43ac875b092a1d720b2c005005a074c0b28a85147a2abc480816f8fe22dba0b2c005005a074c6d683db0986116463781f5146228bc47f8903147628e44f083850e76)))) (q (q (q (ReplayFast.packedGroup 6 0x2cdc4cc80ef0c01015e0038003009a01145298778800f01140038003009a0ef44c6890d1326264401584a900ce1c844c78a7b0746015c2ed40818fea24b2001c04d000602040228088809b001402640778fea24d2026c04d008a260a026c0db01022aec6ab860f150d011603b80a3000a009c022804d0a3a28fa026c045000a009c51f8077014633e40d58d9f008a00140418aed009a2b42041c077014633e40d58d9f008a001453b808701b5011601380770146011404283a9014e293c6cf8555159a00ec04140a78146147469c8a550d06291a042c045000a01dc013808b01460ea40428a4b14ae0e6c2728714810b11c41c3808b01460ea467c81d10e260e6c57b84e50e61011603b849900ee009c02280a3075228ec54d8d9f0aaa1474539803b182a2a92022c0770116028c0138045014e021451b8a351a720ddc51e87f10041021603b80a30752367c2aa851d00762a5c537802b0109029e555851d148101160228077004e029c0458a411542367c60a8a78814f029c03b8027010234d451a40a7814e0e1c03b80a3075200140688cf8814f16242728471070e01dc04583a9000a009c22880a71b3e35042cb88ba814f28d41cd8882810f0e6c2294077814e07bc542808714a601da053c07716c2021e03b8005150e35bc55d407794fa17f406d4007814e030405e8077010e2b8456c800715bd021e05e8081010d030603b803d017b2604053c00300ed019e04080671a6a0e6c6368992800f0ef4256800716a501de0028ab100ee001405380db06ee0eec00f841107a62aea053c005156d01de0028982809b117c5c34027800a009c0268077017a020406080a7011103060018a9c817b25d4057c5ff14f9029e62c8459188625f2044c981010f355c54e4077816600f4322404d810e009c044804d14da34e40fd404d810e31bc044804d14e229cc2578a74809b021c63780271a7201343738267095e2a0a026c0871a722a1452980278112021c0138a7707461a4406d8377015e34e4637804d006a2a1c55b81e11a5617dc2f785f30c56181400d80a7156204cc61783d1188612bc20881730f12127403b80bd092a111c2ac8307048502be06d8983074230bc558408981122a7c5918a988113034c0438089130631bc0574089804e0ef410a8bf71a4e0222057c0c101a602bc55b8abb095e2ac2057c77f010e33dc045846f01ce2ad455681fd015d039e1de80e7026612bc20883ef088e2af2073caaf156612a426f81fd1af2162433140c182da1fc406080e7150e1a0c54240e798862e4c55840c1804e0302069c78f17ce036a043c0d3000a020404380e7073e2aec3b48a871252036a073c0051551036e0028a9e81a7021c44a8aa30ef6021e04380051306000c4c040af97e617dc3408d79097a2a82010c4a90041021e002808715522a7c1318ab0810f021c05780d301b607ea069ca9714a629fa057c0af00062a9a057c0a30752001405780d183a211c4389872d092a1cc2057c0a3075201d465e80a9880a0f12043c0a9015e021a060c777153d021e05980c10cde021c0f082f8818300145438b7b153d02be0028457015e2a7c6218ab0815f02a404080030f2102a622b8a9718862a8a045c3a90fb902260f38381042e05c42488cfe810b08541bb83bd17ee079c12681630c3e0e0404584310c2a085c2684083877a085459a8bf6807b00f459b86010c5606dc27386da80f312a426f894a80ef04cc0ae40739a760e6c22040678d4233b202ac5f91a5501261868bb70279002e0f0801f077210443328c37001630aa018c6cf06461cda016c5690f3d003610081b90315001e301807c800b00340038077000a02041d1839100aa244c0334007805a01dc040808300621a6c07b800703ad00c603b8a9b010a003403b808307460014040891300922a74016800d00ee2a2c09b8411072a0e44018800500e617bc2fa85fb167a30ec10485711afe0d7468e8aa1088a01e2024c3a30091021603b8a98810700c44bc80778062003401680050102020c03b8085130200ac0448ae11a5617cc2f58b9e811326041dd8a8503c2082c3524085805a02140408d56810b00140068081010601dc018898081070e8c1c880a9197608a43fa806700a901de016803100ee3164015837712fa2d8c4bf89710ce501e61e5808309b101de0168031000a31644be897f08220eec22c837700f225dc0ff80768107163c33580f9020501e64bf841107762324466810701020b7c17d821312e50126056839102762e6c057815f072500c60248031153901260068005005a00c428e8c6f0146075453e4031805a00ac006803100922abc1a985ef18de369c44c86ad1569012e1b084ce80630034002851d005a01240518dad07ca16141d383950722013407f8033010202b428d8b8f02c2012c018807916e207cc53a81bb0b1e089426c4079805a0034002851d0092012c69585f70c5603fc2c280a3006206ac63781e100f22ae40608a9080f300b400680050b0a1474024804b01fe028c0188aaf1a5617d459e8b71152635fc55e4031815a00cc018404b8a3a028c5424049805a35bc025890d000a00b40068dad07be0e9c4b68079089e0124190845917f60f2c66d854f0aa6118c335821d099e04fc0f782050ed901264868081009a161407f803318de02b4024851b14f62a0409b845917f6) (ReplayFast.packedGroup 6 0x3ec0438ad481f7116422d8aca81b7015c10f8252805f2a7454c8a97005e036a00bc0570522087c5f580f104a6003c00b85e5056d03c65f1805681db2a7c5f08aba81cf2a5c5f08aa681a72b5c37981de819b0334067c1ef019d034614380568183015c1438aa681470164114820306ea072c0db87f10f51002602b81eb0011022e62c8aae80cf10543b3405781e2022c06880fb0146019c275845900ae15a4194408b8116034a051c0d101da03ec6ab805501461474060408b81e2040c04580fb01ce0152081c0fb01a207bc45c806681db034402b80ed01f6310c22c80f0818334d406040ef845e1f0a073cc5901a1024e04a809717a60884049402983de00a422d8b17024501fe0a78ba516162ec2004c02b00fe04442fb85ef0412188430680090131036e1da810c815f0afc1ac82e68113149c2bf408788b6117c57d4085976e0d1c5d2407d82aa2a3a02ac07d130625f402a895280fb254c03e89751302078c0428cd112f102164c0807d12ea17dc3408b4912f101f603e89810956036c050821f19f602644bd814f12fe25f4690864712a633b44bc407d913226044a981ef12fa2d8c4bc802b010a01fc2b485ef0be62614325898112a612ac227808712fe348403e8cad12f5021e06d895313020a1c676897a810b26040f784ab171a01fc2fa8b3d1792111404283c507320bc44bc40859302036c05084ed12e901f606d80a10271015602a898080ef16640aa814280ab01dc4bf808512ea0ee4254897900aa01f2042c4110952036c0508085130a13842b48589088e10dc029897b1a4207c2042c0db014234644bc407780ee2f844bc407781b60a1c4bc839b12f501163c9886300822042000c87d0002011405780fa808b0a6414680010452073c43580850a02144403b846308920a1c23d87d909da12040ce83f50732303c21d8587008a021c0ab404591de238447183b50089021e0fc812d05e2233c691892a810b1404288807708c6000414c828d04fa21f41148085039e039c08140858a0214342bf851100ee118c0008299051a08a40e78087010a0224472828702ad021e13e85010a2201dc2318299010e039e14387c0810b0a641468229039e09f427785690fc622dc24d88bc800301dc224846b18de052c07d80ef0112040c0008c4b01cd01de288850100ee04c423181590752244c042822905320a34081809f1a5e0542042c22909da07e422c880b010a34bc1014159826201dc0ac88cf1ade235a0acc13100ee244c1d0860b123d02be05780ef1a4a040a0abc943126e348c4694131810a01dc11485110a020a641468131013e34bc1d4846902a307243ed413180ee23144708b2111d5020620883790766007c3b3407780ee144414c890d0fea03bc050821f192e11ec48680770fea2f8c077407782a204c403b890d0fea09840778931119e02846568933125621e4040413182a202140a585070f1604c449f88d911de2ef42f485f11a5624d2098c29904520a5c11381308297027c64e41318a0e02141148151052e14342cf8299051a33d40e781310296055c118882b098a209a0a5c7cf0f9a13143ea4131810a141c3c58cf5026223a446a85e7127504c60428cf50a260a6c283878b07ce0a5c286859f07720a641468229039e139c09881b7118a052c4684157914622a4265882882a3113c48e892710fa2464492833b1225052e2388422828b255c54989ed13d212ec4f34093853e024c29084f50226068400d41438696026205ecaa1152e337454f40a78ce20ecc39340a58a1e3382006c13b01a90006068802b024a04cc076812d0002029c0428b9b0cae319c16681ef17be17dc3108ca302c2058c05e81591b4a052c00680a4824f154c1b5412380522f7208dc4ed0f3d042e277879e800300040854103800223ea07dc001134503c60008a2281df000447a40ed80022852073c00111ed036e000896281a7000451240d180022872060c001143d02f60008a16815f000446340a7800223ca044c00111f1021e00088fc810b00044784083843e2eb2033c001143101360268a81000225f40348a20809b25f403384e3009a021404180350986011c04f82ef0f0d0216000820d134a0bfc34382a3145233dc2378d1b0edd020e00084bf008e08a4261809f19ea2cec11381a719ee0dd430989ff08e21a3c396406792fa139c026806706f62b4a033c05719ea08244a28af3128600d43588399074a2bfc07d8cd1140d015e0008a20809b0004026805703c2269202bc1e109860bbc04f86e50986027c67a81b113ae00d45d989fb1ada34a2026c1e112b50116254847104ea1332002c3a3072100060028001138d009e25484df0abd00861bb8379152d00160008005008a015c013806706ee1164026808b139a27144e78c6f00422722026c067004e015c02280050002013450089e318de1934506404d80ce0ddc0138057008a0ea400083bd0952137c4df89c5042231bc23b89c908de104432d4027800a00044e6802700ad01160268647008a015c3388066809b0114599804c807b00f433e867080cf00044e140578002272a026c001000a2732022c00112a500f622c8d86804f08543598c6a800f02b409d825d0941000e31c865e80030134000803d0002000c057804c8003000c0268045004e00044b589670dce1862000c04d008a001c02b80010056)) (q (ReplayFast.packedGroup 6 0x40c01d83750b3a30841cb8013010215ac34480ad04f2118c28282a703722e9c1fc80648103015c034805515c631644f5400d80ae04340508101000e01fc2368103007600342ce801399ae1014196400d80ae004c09280a1021a04c40008101000e01fc00681030522020405d81b9125e24e462588e68177015c05f847909060fe43178cd48103015c08080070142043403f846d0076040c2ce8291010232f41f8830b08fa0672040c05700d2073416380ba8027015c080800701420434098807f08da00ec000800d02061674148801301920a9c0408cbd01770afc176408187f2313a01dc05700d2015457b8c591415004e02b846d00d2015436681150e4606e40df8543128e0dbc196400d88da05040658689091a1164366400780ae045c01d878b014233ec148847909fa14242bf8c970d160e8c348800706160fc41f983e9026200040868a33054e1a9c029810100d2015400983a1001a02ec3b28080801b003425185ce8027015c08b803b0f16028467d829108f213f4284857f000e0c2c1f983e9026200040868a33054e0e8c080806900aa004c0568ba7017a0036138800c817b128c10380bd0ffd004e02b811700761e2c0508cfb052211e427e85090afe325c34583a30d22001c18583f307d21a9c5198053020201a402a80bb01021d9422c8013083a21b205dc4a30d11020602b80a102620a44000810d054e01a402a8365165e00e400d811302321d3408a403b800e111408b807f0202043408881030b3a00ec20183f9080a0fc416182c7057a03ec00680bb024a015c0348055004615a409680df01ca02040718a4c825b015c034805518b2116401e81831365037e0118a4901c627ba05dc057014201a402a811501760e843b240bb80ae01a402a86bd0e221bf4370870f0e361c0c2a080df0176149419a81ac822b1b2435a86c281f7015c088803b057a1544003840507f2043408b807f02060a54222810101420a440348055094611b434480ad189e145c06b8125001e025408a82070cce0514548812f01f500ee02b80a10522043408b807f020611f42ce8111020204c401d802309020afc210403b80ae0284148847d052a00041ba80f50372128c236803a8223015c0508131021a0a4400082a709f2150c2828547000e118c1df848881cb27bc4f9807913ed016e02b806900aa0ab462c805a817b0ab401e81e48047015c0348055157210440118c59010f280c25d8a1280472bbc30d8afc80270e8422c887e800f015c03f810d022e048c2ce80a1020232b400384f90a0615fc02b854300d2015409684eb0ad222f445385ad1181001e02b80a102620a44000810d054e045c0918cad08fa0f141cc807f0b3a0404003850b09f60f9c009873d0512008c039c2c5058e102a011c05700d2015423680f500460d942b2825503b601cc62c80bc80e704444ed8d7c8027015c050800702620a44000810d022e048c656847d00fe1674080806900aa158c16a8012800f015c05081310522000408682a7022e048c656847d00fe1674080806900aa04e400380138946004c0dc803a80b707b40a2403b8e661aa43744013840e004c15681e509761462009c3751022201c40b880d0b62021a003c057014204c403f8117021a048c2ce8cad052211f400082a702720404034836501ea052c00384eb0ad215cc30e400786ea11f402a8087000e106409d803900260b1c164814900e6016c371401388fa1204162840b01ca0f9c287816b0025001e23e80070a1e02c41ea816b0072004e01d801a800f14541ec84550026001a0a5c057014203d41ba8365078a32b403f810d022e048c2ce813109fe09cc2a883e70a720bb41ff83d715720b2c216832b048a332401dc03b00e504e63d7857f01120f9c297852d08160b14240412380ae028467d8122822f015c03f8001014204c40868291089e052c08b8138829713e42818d830b06129203fc0570142053c5db8449174a02642b0821f00fe316a091c05701420434148821f09b203c404c847b029e3642080caaf020201fc091811780ae113c0508001026204341488beb043e331400a82a706c6049c12882b3029501fe02b844f00020284098814f176e33f408e8ba500fe026408b8311001e049c0d2412380ae04042278001014204c4086829102722534091894882730a9c1b185531845048e02b84110142040467183a30732272c03480550cea039a081c05701420a4467d821f09ae11ec2848b248203015c05081010206053c0ab410380ae01a402a80a1153a0e8455e8923139600040988291156a048c2088447096e2fac51e800f000e040a080c057157a0284098810d052224844e5806900aa11142248ab508222a741d084b7147a04040918beb02a2040e549813903d6040a091cabd0246015c55d8abd156a12b42c486590822111c21b8053154d021602b84490109055e04c821f010905460078015027632920a5c25304a206e41034149829605243a184970ea1052e3aa8745090a1d4a0a4c47f09161d0207dc41101f5050e1cf838c827315b42b48a928263015c02781490129048e27284eb1575044609189f2808727f4021811080e72acc5508a41157e01cc55540bd817a2a6a096cab91282253c2be89468247071c4fc411193fa27cc5068c1513b1043602b80a10436053404c4103826e03ee00f827a810f) (ReplayFast.packedGroup 6 0x1240a04117986601aa056cb4d00d50056056801481cf30c403540df8b960ac206dc901013d034e691806a819f2c8403540cd977a01aa037c04700dd01c6023807080db011c0364005800a250205dc06b00aa082406f40ab836e01aa04bc34100ff0afc045406b813a0e84007806b188e027a035c085013a003c08c83a100d6045c04c8c2f012e01fc643806880ff351c1f68d4480330064042805902320e8c0398375195a0fc465e406b801e043409b80988033021401d80f501b621f40558119025e0e8c335847309a6338c1e2810107e202ec066807f019e11b41238011003209bc0c882b700d5033e080807f08da033c090863b0841033e03f831b084102ae04283a301cd005600a80ab023903361d0809c810b0214007400982560022042c085013a0e7404f80cd019e1772066c09d08b2027a061c7f71a12019a00dc0c30035000e00180d28127000c066405780ae000c049407780ee015a022c003008904be3c580568093012402b412d80062ca2093c33d00ad048e2bc8056823b148402b41198616015a08bc0030641033e00180ce8227000c11a40c7818e015a088c00305c904360018a7a8207000c1b6410180062a2207dc00315b503de567805681eb2cec02b40f182a6015a076ccd900ad039e0018cb100ad03965e9805681c72d1402b40df99ea015a06dcc9700ad01060018040819333ac02b40bf97ae015a05ecbc700ad029e08e8056814b053402b409b8136015a050c003121d023e047805680a3014402b404f809e015a04fc003150902760018a7c8133000c5404097800628c204ac22300ad024600183708117000c1b9408780060812042c00314fd020e00181c88103000c0e7407d813e015a023c04700ad01ce00181ca80d3000c53540678132015a032c09500ad016e04b805680a7053c02b404382aa015a01ec09100ad00ee0298056805f1aec381805f0dbd00a60018a31147628e40058a3e804f015c001818f18a6059c27a402580ae01440cd80968047000c14240218006080a007c003137d001e4f2800380ae003c00380a1017601a402a808500420e641d0839f19c62bac02b806900aa000c00f80650f3a008a010c0570006001c05080bb01ce008444c800f00d2015404280ed076a00941c48ab4804b015c003889900d20154001801f17c22a6c07b8066802f2a741ce8aa680272c041ce8af4801f015c00180a108920a1c1e2839901ce015c224800f050e004c02b8003000e01a444c802f153d004e02b800f0006001c034805504b6226455d878d0115003e02b821f0006001c03480a1000211241438bad02a601f414883c5004e13741fd801707ba0e6416e824f087603c40ed820708f60d9427e80db16ba06ac1ac82c700e60c9c03c83cb024a153457d80291595000e4e5805701420a4403480550002003c2b280250006087c1fd8085049e01f4224808307ba076c103836501b60b1c03c89f916aa277a001c057004a003c2b28007014202ec0008003052201a402a809d13b60dd423e804302a601f42248b97054e049c00984eb0ad222c44fd84711411009602b80a1000e02ec00b84ab00d2009402a808100ae001c05080bb00d2005c007856500aa15a42b88013028a113c1b482010baa32a434e8324804b015c003806900aa27dc4f789b713e20de41da84f6801f015c00380a101760004001829100d201540078017095611f401d815300fa11241e28b9707320a9c0dc80f5027e29743b0802501c20ff42a982b1050227c43be8086804b015c0348055004a116402d8d62807727cc01e8a0c802f015c0508beb009e087c1fd800701760004148808500fa0f740dc8016801f015c00380a1017600041488069014e087c1fd8beb002a003c1278085004e076c103807d0892020c1ee84dd06ca03c406d847b058e01cc27e83cb014a15fc12e8079024a00ec4fc83af13bd009e02b80a1043e02640428439004d02ee02b837d0615029e02b806900aa027401e84ab140227741ce81e8813b27dc4f7809d13a5021e09f8a5d08da128c3c24027804e015a001c0570142001c214800300a61a9c29080e90615009e10f84d8800710a404280870b0e009c05382090005029e02b80a1000e1194664402780ae001c03480551372009c4dd408780ae10a4042800700d2015404389b9137612ec4db408780ae10a405080690522021423e800700aa105405380030412332404c804f02b61b64654834504a62d640be8201028a04fc52e84c70ba5000e02b841500d210a40428055014e12a41dc808713de0ddc001408780ae01a402a8429010a105404380a7940227dc1bc80a6810f12a426f8142810b015c0508007043e2fac04c804f113501fe2d1807f112616ac447407f8b4a16dc44840798aea173403c85c10b72218203cc5cd10c6171c45e400d85fa1872003c117021a01fc08180070202019402b8101000e028403c803b00fe043404281030b3a003400082910f160c2c32e847907e20d9427e85090afe0bb2042c05701420f1403cc07900ad019602b806900aa00ec0328c590103282425d89fa801b015c006807987460e6400381010142043409180850b3a015c050829108fa01a402a803b00f22f840324079830e2812032cae915e201e457a4013810e27e2006c05701420f1402b800d021a02840988101000e01fc23680010522))) (q (q (ReplayFast.packedGroup 6 0x5240a540a7857a1544163828f0b4201842a18049024e053c00080c30b3614240108463007e314c02d84d3025e029c1df819c814f16841e28031073203ec06080cc81131684193826d0255018616180da8093004409385a1089201240538129029a1b2c06d82c30c490046093814f06320c8c0088449014e04a436386cb0b6a171c36a80df0da100460a78127061e0c8c18c85a102820514008801900c2108409480890262047c052812102a302ac2984121804a0b1c0ec40118002011c06e80ff00ca03d4038801101920484304876b00de01d20a7c087024d053622486328297119c374823b0e15052623385bf0b4a1c32078c01909de032c54e4077863e0c8c07880010a8a157403b857f017e1654297852d054e008406a82c50c61051627c85030afd050e1a6809500cd0506683853500cd04e609c870d0e16169c382413982721cfc2e0872a827316a42da872882571b5436385a90da5032609282d680ab0324019805480df00940008543058e01bc01f8082824f049c37d812b0dda16cc37a412b824e1bec2d080db05861bdc2d586f4824f1bd409386ed0b8a16fc37b80df0df1049e2d08111012e036c16086f7024e170c1df86f0824f1ae436e86ef00be01d2016c4ef005900c638380310b821c9208ec2950542022a085c1f90611041e04e8a9d02162a8207ec07f01561ada077c11304961b6404d40e9819a270a06dc0c7011501fe063807e819f033c50340cb8196033606789ca81970344047c06b1a5617cc2f583a1011d030603581e1198e045c55183d1146d023e30580cd154d01be012807280db03f408e806c80c70d8409382e2807f011c03e80dd01fe00d40388064803702ac03e400787860f0403e800700d603bc01e80c100c6006c03787b30f3208dc3fc803f186a1dd441d811f021101be11d82390f4a1e5c01f8c350ebe047c08487b080c71ef411d884880370f04060807d00d601bc1e1812b000e03bc047803d019606d411d81af0ff2214c031801b0eea106c54c8aaf138e12cc417401b8f320aec41d8c570ab60cdc16f831d1066148c134862d0bc618dc3578d0b0a3e2c4c083884b108e008409e817b0312006a065c3c10f8e03a455789cb02862a72060c3c1000e01f405587c2816301ac03e40638f32212421f88550baa10bc55c403f986a0c8c62b400780fa00fc0cd80cb000e01f41e083c3007e00f403185d700d602c4276848f09ce134c55d40b180d613b406d89cb105e2a72003c007027202c401f81ab078601f455e80db13962a741758193069603046474007827202c403e83c1078600fc01e806301d6037c07b8d4909aa0214003813b89d22aea003cab9000e2c1c0058b08827301f41e083c3007e00f40748062825704ac6af40b180fa0f041e1803f007a018c10481ab00d601bc058813b10ea17242768138827f0ae40be8d12827306ac09c413b80fa0f040d5803f04120f0c01e8063016201ac03785bf01d204e655e89cb153a17640c980eb01ee2a9a074c07d09da01aa058c06b00de0f2411e88530c4e17c43248b991396270c259838280df08e406d84b510a5018e10481ab10e6213c3cd833300c6222c04983c900d608fc31385f10c922e644e18d67138d018e1e4806b041206ac07480930ffa08fc61a85770c4e18a441f88370be217ac12c82e105522e64031835711ba18f201fc3c3078201f40588873109e2084037803f045601aa01fc7fd0042060443d87fd0aee20dc154825710420cc40d583c90272222429d87bf173217cc2f58063007e1a646874139904206ac07580df09ae03dc441888d09962aa44e68193153d03a62e385b51112037c446406f909e2084198887300de222407580f71106021429f819704561ff4010888b0256213c0b6817d106e0bcc12b82a9050618b4155828b0c7e2c52037c821109e152c09d822b0ffa152c037817d027102c61e183c100fa02c44248819027e21442e1814102761764429822d0ff2051425980e8828b2bec5838a110287105c6634141878202c403e813f10a2121c42687810926212a09fc81901d603dc4268085045a1fe423f80e9859e212a058c3c100fa04fc05880f7103e021411c87ed004208e43f6818108fe2072058c3c1078604fc40d85c900fa03ac41180b100de040411c87ed030203a2058c13f078201f40758823078617642eb806b04721fb4058832f01d3124c40e40b180fa03ac0cf83c3078200ec07680e301d210e41a6815b00de01cc0ba817f058a0ec405886d6827f01f4119806a827701e42ec810082730bcc4278821111622cc44440ef8ee604e4077884e827308c411987b282571a8c2e485bd10a503ae0cf80cb858e01ca05bc74b00be1eea05ac7b70b821f8a059c0b30b7e1d8c45040b38e8e017c3da405983c202cc099804d00b21bec37586c1016e02d402f871f0e021c6c29b83fd04fe0c7c19640af8282032c3624003852a02fc023803301fa01940368003010e0ae405780eb0329041609880bf054d0376023807d00b50206023803300ca016c038c07101ba015202cc059020900e602c803880e70164040406f80b201ca02ac06f00a901c6038805480db01b402a407580ea015207ec0fd00a904760e1805481ff0ea402a40c981fe0152019c03300a901f603e8054806b00d402a4047808e0152025c0c9009502be14780ae8093) (ReplayFast.packedGroup 6 0x19c454c400380fa021c00e800f0022000c09b807d05ea34c2001c351001e004403e804701ea000417a804d12362a6455880870012226408280af0262011c05f8033018a000c0368baf02d500464e3801100fa00744d340119396270c46f8001026a00fc4de400f801e2a4c006807d152a34342558a8b138200ac0f08bda801f2a2c4e08d2b0be6192c457400d801a1684236801100fa003400785650b42001c07483c90742041a007c5a1001a003c008831b062a0c641828013002a006429683c30126047c21f80f3002e0c5c5dd80ee8033326c0c6808d013500560068319062a003c2d0855d012e0062009c00d06320c542d0800f025a006c15f8093031a14b42bf855d0029003e00780230146004a00bc5a1001a15fc2ae8021002b00441e180f2801b003400b82bf0b42022c00a8022802f004403e800d07860f04003807901d603dc00b8aa3073a2a6200bc01100fa0f0400683c300f203ac07b8085000e005c277856901d20f243cf4015853a0a3c039400d802201f400a800d0156007c01287e70b8a1f8a012c5bb0b7e1f8200fc00d0f721eec2db87b6802b008c00f8015019e27c200ac01f002a024c1a8802300d600945798cd10bee18ac0738aff01c608242788240804b0d44085401f803e03a4011401f802a024c1a8802300d6007c03d85f70c56009c01282490135009e00f802c804b00ec0478a9c804701f40084015802200f406e80250156003400a8023004e0f040084027801a1f141aa87bc8047168419f812d0582044c04883990046014c136859b0cae05a420740238732056c21c840c80370b0c096400d801a006c008807d004a02ac011402587860042011c0b50f9d003600685a100430874010401b89e2004e0588010801b004403e83c10786024c00680310026008c003801b013a021407680f707ee0a4c0594023802201f42d0824b058604b40718085003713bc09d4013801a004403e85a10b6216f4009824b05860444096882d0fd6038c1188084802716f42e48011078201f400380b707ee03b404284ef002d003600883c3001a1f3c01287e3022214a2006c01107820f0c049801b00fa168400988a710e6017c3a782c907ee10040768897010a00340888021025a010422184330f061074556400d8b42003442c8587045e00a46a9401380220f041e18093003601f400983510b82001c011805d07ee100407680271139004e04380930b42004c0228863024a0b0c0968303023e1e840848842802700440438093078201f42d085a7005e001c02f874907ee10040768857010a105c009402f85860444096804106061e8c08f87950212211200dc02f00360042018c01100fa0f2c1f580ed010a13bc2748af916062e84507402f8f4e1eac2de87ac804b1f943f185a70f9d004e0098025073a188c4fd4029802201f42d080e90792032c64a8106804f004403e80e90b42041c0fb8016804b188c4f840238eae222c02f87e280430b0c04540118126004200ccd890319003e00c800f03ce01a200cc1e103ba26f200ac643093d0046008801d0b42005403f81510031005601180210022049c2d08025005211b4191802f01b20054224863507fa101c06a40258022008401181270bc20ff42038025002a009a012c021002200742f0840307fa008c20380d5024a049c0a780f10061008e09385a10c5e008c5dc85e080470c4c0484021804602a400880230b42018401080e1002a049c1e283f9004a009e01780d6804b004400e8019024e16845dc80c1004a04fa010c5a10046004400e8127005200e4224814f00de012401083f7008610f2010c06f0a86000407c80bf0b3200840d48277006e009a024c0cb192a1c6435f805f0dd100e62a18001002a030c05f814301f2166c043802114360a941fc83c48047004409380010b42008c2a280291b3a005406180bf028603e4043802104ee330402085e08053050403b846c8047049c2d0802300521082017c037004100a618c80908047004400e80010b42152419680c70046047403f80f90052155a00ec0ff00a900460248011024e053c00085a1003a00bc2a280c304da050c010859b007e142c27d850902d21784020811301b601fc18982c100720e8c1df8bec80730454064846309e500be00e80110b420cb406d807f0582155c05580ff00e900a602f80fc803b01240088127029e16842a18061014e016402781390256101420183f9061a0c7409e801d014a03d41a78047012a01bc01780e90052016c2d4871d0dfe1afa00ec13d02620c7400085a1020a0a9c028802500ea00bc02b801d00720624074802900b616a4397871d0e320dfc083405b8e021b0405c871e809f016405385a100c2150c0248011024e053c00080c3017e050c0108105054e04f4027808900b601940c281790ba101660538543009200042d0812900b2030c0a1810480b3029c2d080610a8600440008139080a100c02c803f00ea00940414059824e053c0948131024a029c2d080610a8600440008059004a04fc07282a7064e0d0c03340598b420184008814f025204940538543009203a402c862f064d016600c813100020b4c082802902662ab4558858900b1029e2d08061009200440a782c705920af405381250eca0c9c1368139080601d41d080ab0dc1029e16482c70b42018400880a70272100c03a80190183)) (q (ReplayFast.packedGroup 4 0x344824005801a0012005c00d14f1001e0098117154e000c009806b000e2aec27380930159001e0068abd00262a741d08001089e0e8c656800b000e2dc4091800f1a66040c1618bca802703344fa401180fa0072007c0bd0cd5002e08c83df089e00040254003802203a4008800f0006004c00b8015001a2a6455080d11536113c000806300162a7a00bc01100260e8c00aca9701a62a72009c01100260e8c0474013801e004400983510742001a009c1e1001a33442f9864b0ce2338c55e4011801e00440f080dd041201f402380650002004c54c8915153a03fc0388081006a28d45368bf30bee1884603401381fe004400781e100fa011c03280dd0002004c4918aaf00e2020401a816f1479004e008800f03c201f4023806501ba00040098015006a01c42a384f90a0a150c2318488802b01f40008a71121602040b78a2e8027004406e8209095615ba008c07d008e019406e8001001e237c4e389c301fe01c404089cb006a269c0a389bc801f0034035807d0202002607f8ce28007000c050806b10fa002401f80688013027c08680990ae202ec609809c8007000c222800f089e11240068ab3157210444e7835d1579000e1a8800301d20f24007800900222a742b8811a802303a41d0808f000e32b2004c0e903c22e642f9864b155e) (ReplayFast.packedGroup 2 0xe000c004801b00060054008800b0002001400b8263001d002e0088015001a00640f080130015004600180108027043c009400780fa000e035800701d2000c0854001800200fa006c00d0201006e00689ce803300345594017801a251a00ac00d1541004e0068a40801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17469 : (runProg 6 (evenMask 217) (s17469,get4 s17469 0) p17469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h80 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s17469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1132,(R Z7007 u70 70),Z1132,Z1132⟩,(R u108 Z2265 108),Z3388⟩,⟨⟨Z300,Z5778,Z300,Z300⟩,⟨Z1357,(R (R (R Z7428 u16 16) u80 80) u110 110),Z1357,Z1357⟩,(R u52 Z2649 52),Z3816⟩,⟨⟨(R u108 Z607 108),(R (R Z6174 u16 16) u80 80),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1520,(R Z7785 u110 110),Z1520,Z1520⟩,(R u121 Z2934 121),(R Z4837 u8 8)⟩,⟨⟨Z922,(R (R (R Z6790 u16 16) u80 80) u118 118),Z922,Z922⟩,(R Z1734 u38 38),(R (R Z3208 u110 110) u118 118),Z5172⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5547 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R (R (R Z7076 u16 16) u80 80) u110 110),Z1193,Z1193⟩,(R Z2351 u38 38),Z3524⟩,⟨⟨(R u104 Z389 104),Z5841,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u91 Z1389 91),(R (R (R Z7452 u16 16) u80 80) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2665 52),Z3863⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z6339 u16 16) u80 80) u118 118),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1545,(R u57 Z2952 57),(R Z4876 u8 8)⟩,⟨⟨(R u91 Z973 91),(R (R Z6871 u110 110) u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u52 Z1834 52),Z3264,(R Z5308 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1225 u8 8),(R (R Z7201 u16 16) u80 80),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R Z2433 u103 103),Z3616⟩,⟨⟨Z491,(R Z5871 u120 120),Z491,Z491⟩,⟨(R u91 Z1426 91),(R Z7502 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2779 u38 38),(R Z4750 u8 8)⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z6600,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,(R u91 Z1586 91),(R u57 (R u27 Z3015 27) 57),Z4946⟩,⟨⟨Z1027,(R (R (R Z6935 u16 16) u70 70) u80 80),Z1027,Z1027⟩,(R u104 (R u102 Z2050 102) 104),Z3280,Z5377⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5747 u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7298 u16 16) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2560,Z3666⟩,⟨⟨(R u91 Z544 91),(R (R Z6062 u70 70) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1501,(R Z7679 u118 118),Z1501,Z1501⟩,Z2861,(R Z4789 u8 8)⟩,⟨⟨Z830,(R Z6730 u70 70),Z830,Z830⟩,Z1636,(R u121 Z3144 121),Z5083⟩,⟨⟨(R u21 Z1098 21),(R (R Z6979 u70 70) u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u108 Z2201 108),Z3337,(R Z5412 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5493,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1148,(R (R Z7025 u70 70) u110 110),Z1148,Z1148⟩,(R u108 Z2271 108),Z3434⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5783 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1372 27),(R (R Z7433 u16 16) u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u52 Z2653 52),Z3821⟩,⟨⟨Z621,(R (R Z6294 u16 16) u80 80),Z621,Z621⟩,⟨Z1532,(R Z7852 u118 118),Z1532,Z1532⟩,(R u121 Z2939 121),(R Z4856 u8 8)⟩,⟨⟨Z928,(R Z6800 u110 110),Z928,Z928⟩,Z1786,Z3219,(R Z5183 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5568 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z7139 u110 110),Z1201,Z1201⟩,Z2382,Z3547⟩,⟨⟨(R u1 Z411 1),(R Z5849 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1395 27),(R (R Z7459 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 Z2703 37),Z3873⟩,⟨⟨Z678,Z6382,Z678,Z678⟩,Z1550,(R u121 Z2974 121),(R Z4887 u8 8)⟩,⟨⟨(R u91 Z982 91),(R Z6903 u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 (R u104 Z1862 104) 108),Z3268,Z5321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,(R Z7248 u98 98),Z1232,Z1232⟩,(R u108 (R u104 Z2466 104) 108),Z3633⟩,⟨⟨Z499,(R (R Z5969 u16 16) u80 80),Z499,Z499⟩,⟨(R u91 Z1430 91),(R (R Z7525 u98 98) u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2815,(R Z4758 u8 8)⟩,⟨⟨Z761,(R Z6680 u118 118),Z761,Z761⟩,(R u91 Z1596 91),(R u121 (R u91 Z3041 91) 121),(R Z5008 u120 120)⟩,⟨⟨(R Z1037 u116 116),(R (R (R Z6941 u16 16) u70 70) u80 80),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R (R Z2112 u97 97) u109 109),Z3284,Z5381⟩⟩,⟨⟨⟨Z183,Z5751,Z183,Z183⟩,⟨Z1329,(R Z7367 u118 118),Z1329,Z1329⟩,(R (R Z2591 u98 98) u116 116),Z3742⟩,⟨⟨(R u91 Z557 91),(R Z6082 u70 70),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,(R (R Z7735 u98 98) u110 110),Z1507,Z1507⟩,Z2868,(R Z4797 u8 8)⟩,⟨⟨(R u65 Z866 65),(R Z6754 u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1647,Z3172,Z5091⟩,⟨⟨(R u21 Z1102 21),(R Z6983 u70 70),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u108 Z2250 108),Z3352,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5504 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R (R Z7035 u70 70) u118 118),Z1158,Z1158⟩,(R u37 Z2278 37),Z3446⟩,⟨⟨Z334,Z5787,Z334,Z334⟩,⟨(R u91 Z1380 91),(R (R Z7439 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2657 52),Z3825⟩,⟨⟨(R Z643 u5 5),(R (R Z6308 u16 16) u80 80),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1536,(R u121 Z2943 121),(R Z4860 u8 8)⟩,⟨⟨Z934,(R Z6823 u110 110),Z934,Z934⟩,(R (R Z1812 u97 97) u103 103),Z3251,(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1208,(R (R Z7190 u16 16) u80 80),Z1208,Z1208⟩,Z2398,Z3569⟩,⟨⟨(R u65 Z450 65),(R Z5853 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),(R (R (R Z7477 u16 16) u80 80) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2762,Z3881⟩,⟨⟨Z688,(R Z6550 u98 98),Z688,Z688⟩,(R u27 Z1558 27),(R u121 Z2979 121),(R (R Z4894 u8 8) u120 120)⟩,⟨⟨(R u52 Z1002 52),(R (R Z6914 u70 70) u118 118),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3272,Z5353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5714,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1251 u120 120),(R Z7262 u118 118),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u121 Z2516 121),Z3641⟩,⟨⟨Z506,Z5994,Z506,Z506⟩,⟨Z1470,Z7537,Z1470,Z1470⟩,Z2830,(R Z4765 u8 8)⟩,⟨⟨Z766,(R Z6714 u70 70),Z766,Z766⟩,Z1606,(R u108 Z3094 108),Z5042⟩,⟨⟨(R Z1041 u116 116),(R Z6948 u70 70),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2135,(R Z3312 u120 120),Z5400⟩⟩,⟨⟨⟨Z190,Z5767,Z190,Z190⟩,⟨Z1345,(R (R (R Z7405 u16 16) u80 80) u110 110),Z1345,Z1345⟩,(R u52 Z2600 52),Z3754⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z6110 u16 16) u80 80),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1512,(R (R Z7754 u98 98) u110 110),Z1512,Z1512⟩,(R u52 Z2877 52),(R Z4806 u8 8)⟩,⟨⟨Z906,Z6774,Z906,Z906⟩,(R Z1656 u80 80),Z3178,(R Z5123 u120 120)⟩,⟨⟨Z1106,(R (R (R Z6995 u70 70) u98 98) u110 110),Z1106,Z1106⟩,(R u108 Z2255 108),Z3373,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,(R (R Z7070 u16 16) u80 80),Z1181,Z1181⟩,Z2342,Z3496⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5800,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u91 Z1384 91),(R (R (R (R Z7447 u16 16) u80 80) u98 98) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2661 52),Z3858⟩,⟨⟨Z656,(R (R (R Z6326 u16 16) u80 80) u110 110),Z656,Z656⟩,Z1541,(R u57 Z2948 57),(R Z4866 u8 8)⟩,⟨⟨(R u91 Z964 91),(R (R Z6845 u98 98) u118 118),(R u91 Z964 91),(R u91 Z964 91)⟩,Z1818,Z3259,Z5258⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z5616,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1216,(R (R (R Z7196 u16 16) u80 80) u110 110),Z1216,Z1216⟩,Z2427,Z3596⟩,⟨⟨Z475,(R Z5863 u120 120),Z475,Z475⟩,⟨(R u91 Z1422 91),(R (R Z7482 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2774 u38 38),(R Z4736 u8 8)⟩,⟨⟨(R Z697 u16 16),(R Z6580 u110 110),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u27 Z1570 27),Z2998,(R (R Z4900 u8 8) u120 120)⟩,⟨⟨Z1016,(R Z6923 u70 70),Z1016,Z1016⟩,(R u37 Z1972 37),Z3276,Z5370⟩⟩,⟨⟨⟨Z141,(R Z5734 u120 120),Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7293 u16 16) u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u52 Z2553 52),Z3649⟩,⟨⟨Z510,Z6022,Z510,Z510⟩,⟨(R Z1495 u85 85),(R (R Z7649 u98 98) u118 118),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z4777 u8 8)⟩,⟨⟨(R Z772 u80 80),(R (R Z6721 u70 70) u98 98),(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1630 u16 16),(R u57 Z3110 57),Z5063⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z6954 u70 70),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R (R Z2168 u98 98) u110 110),(R Z3316 u120 120),(R Z5404 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5774,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1353,(R (R Z7410 u16 16) u80 80),Z1353,Z1353⟩,(R Z2642 u116 116),Z3810⟩,⟨⟨(R u108 Z595 108),(R Z6146 u110 110),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1516,(R (R Z7766 u98 98) u118 118),Z1516,Z1516⟩,(R u121 Z2930 121),(R Z4811 u8 8)⟩,⟨⟨Z914,(R (R (R Z6783 u16 16) u80 80) u98 98),Z914,Z914⟩,(R u37 (R u1 Z1672 1) 37),Z3184,(R Z5153 u120 120)⟩,⟨⟨Z1111,(R (R Z7000 u70 70) u98 98),Z1111,Z1111⟩,(R u108 Z2261 108),Z3380,Z5454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5490 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z7008 u70 70),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,(R u108 Z2266 108),Z3390⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z5779 u120 120),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1358,(R (R Z7429 u16 16) u80 80),Z1358,Z1358⟩,(R u52 Z2650 52),Z3817⟩,⟨⟨(R u108 Z611 108),(R (R Z6175 u16 16) u80 80),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1528,(R Z7794 u118 118),Z1528,Z1528⟩,(R u121 Z2935 121),(R Z4849 u8 8)⟩,⟨⟨Z924,(R (R Z6791 u16 16) u80 80),Z924,Z924⟩,(R Z1735 u38 38),(R (R Z3209 u110 110) u118 118),(R Z5174 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,(R (R (R Z7079 u16 16) u80 80) u118 118),Z1194,Z1194⟩,(R Z2353 u38 38),Z3525⟩,⟨⟨(R u104 Z398 104),(R Z5843 u120 120),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u91 Z1390 91),(R (R (R Z7455 u16 16) u80 80) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2666 52),Z3864⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z6340 u16 16) u80 80) u118 118),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1546,(R u57 Z2953 57),(R Z4882 u8 8)⟩,⟨⟨(R u91 Z977 91),(R (R (R Z6886 u16 16) u70 70) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 (R u104 Z1849 104) 108),Z3265,(R Z5309 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5703 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1227 u8 8),(R Z7205 u98 98),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R (R Z2434 u103 103) u109 109),Z3619⟩,⟨⟨Z492,Z5872,Z492,Z492⟩,⟨(R u91 Z1427 91),Z7513,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2806,(R Z4752 u8 8)⟩,⟨⟨Z724,(R (R Z6662 u110 110) u118 118),Z724,Z724⟩,(R u91 Z1590 91),(R u121 (R u91 Z3029 91) 121),Z4947⟩,⟨⟨Z1029,(R (R (R (R Z6936 u16 16) u70 70) u80 80) u98 98),Z1029,Z1029⟩,(R u104 (R u102 Z2052 102) 104),Z3281,(R Z5378 u120 120)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5748 u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7301 u16 16) u80 80) u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R (R Z2588 u98 98) u116 116) u118 118),Z3668⟩,⟨⟨(R u91 Z550 91),(R Z6066 u70 70),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,(R (R Z7691 u98 98) u110 110),Z1502,Z1502⟩,Z2863,(R Z4793 u8 8)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6733 u16 16) u80 80),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1641,(R (R Z3155 u109 109) u117 117),(R Z5084 u120 120)⟩,⟨⟨(R u21 Z1099 21),(R Z6980 u70 70),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u108 Z2203 108),Z3339,(R Z5413 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5495 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1151 21),(R (R Z7026 u70 70) u110 110),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2272 108),Z3437⟩,⟨⟨(R Z326 u5 5),(R Z5784 u120 120),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1377 27),(R (R (R Z7434 u16 16) u80 80) u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2654 52),Z3822⟩,⟨⟨(R Z639 u5 5),(R (R Z6296 u16 16) u80 80),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1533,(R u121 Z2940 121),(R Z4857 u8 8)⟩,⟨⟨Z930,(R Z6803 u118 118),Z930,Z930⟩,Z1787,Z3233,Z5184⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5571,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,(R Z7158 u110 110),Z1203,Z1203⟩,Z2388,Z3550⟩,⟨⟨(R u65 Z434 65),Z5850,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1396 27),(R (R Z7460 u16 16) u80 80),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨⟨Z679,(R Z6534 u98 98),Z679,Z679⟩,Z1552,(R u121 Z2976 121),(R Z4888 u8 8)⟩,⟨⟨Z989,(R Z6905 u70 70),Z989,Z989⟩,(R u37 Z1879 37),Z3269,(R Z5323 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5711,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R (R Z7251 u98 98) u110 110),Z1235,Z1235⟩,(R u108 Z2467 108),Z3635⟩,⟨⟨Z501,(R (R Z5970 u16 16) u80 80),Z501,Z501⟩,⟨Z1446,(R Z7530 u98 98),Z1446,Z1446⟩,Z2824,(R Z4761 u8 8)⟩,⟨⟨Z763,Z6682,Z763,Z763⟩,(R u91 Z1597 91),Z3052,Z5010⟩,⟨⟨(R Z1038 u116 116),(R (R (R (R Z6943 u16 16) u70 70) u80 80) u118 118),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2117,Z3291,(R Z5393 u120 120)⟩⟩,⟨⟨⟨Z184,Z5752,Z184,Z184⟩,⟨Z1330,(R (R Z7399 u16 16) u80 80),Z1330,Z1330⟩,(R (R Z2592 u98 98) u118 118),Z3746⟩,⟨⟨(R u91 Z558 91),(R (R Z6090 u70 70) u118 118),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,(R (R Z7738 u98 98) u118 118),Z1509,Z1509⟩,(R u52 Z2870 52),(R Z4798 u8 8)⟩,⟨⟨(R Z878 u85 85),(R Z6761 u118 118),(R Z878 u85 85),(R Z878 u85 85)⟩,Z1650,Z3173,Z5092⟩,⟨⟨(R u21 Z1103 21),(R (R Z6986 u70 70) u110 110),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u108 Z2252 108),Z3353,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5505 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1162 21),(R Z7036 u70 70),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u37 Z2285 37),Z3452⟩,⟨⟨Z343,Z5788,Z343,Z343⟩,⟨(R u91 Z1381 91),(R (R (R Z7441 u16 16) u80 80) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u52 Z2658 52),Z3835⟩,⟨⟨Z645,(R (R (R Z6310 u16 16) u80 80) u98 98),Z645,Z645⟩,Z1537,(R u121 Z2944 121),(R Z4863 u8 8)⟩,⟨⟨Z935,(R Z6826 u118 118),Z935,Z935⟩,(R (R Z1813 u97 97) u103 103),Z3252,(R Z5188 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1210,(R (R Z7191 u16 16) u80 80),Z1210,Z1210⟩,Z2401,Z3570⟩,⟨⟨Z459,Z5854,Z459,Z459⟩,⟨(R u27 Z1402 27),(R (R (R Z7478 u16 16) u80 80) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2764,Z3882⟩,⟨⟨Z689,(R (R Z6558 u98 98) u118 118),Z689,Z689⟩,(R u27 Z1559 27),(R u121 Z2980 121),(R Z4896 u8 8)⟩,⟨⟨(R u52 Z1005 52),(R Z6915 u70 70),(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u37 Z1969 37),Z3273,Z5363⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1252 u120 120),Z7263,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u121 Z2529 121),Z3642⟩,⟨⟨Z507,(R Z6006 u110 110),Z507,Z507⟩,⟨Z1476,(R (R Z7554 u110 110) u118 118),Z1476,Z1476⟩,Z2850,(R Z4766 u8 8)⟩,⟨⟨Z768,(R (R (R Z6716 u16 16) u70 70) u80 80),Z768,Z768⟩,Z1621,(R u108 Z3097 108),(R Z5043 u120 120)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6949 u70 70) u98 98),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R Z2140 u44 44),Z3313,Z5401⟩⟩,⟨⟨⟨Z191,(R Z5770 u120 120),Z191,Z191⟩,⟨Z1346,(R (R Z7406 u16 16) u80 80),Z1346,Z1346⟩,Z2632,Z3756⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z6112 u16 16) u80 80),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1513,(R (R (R Z7756 u98 98) u110 110) u118 118),Z1513,Z1513⟩,(R u57 Z2915 57),(R Z4807 u8 8)⟩,⟨⟨Z909,(R (R Z6779 u16 16) u80 80),Z909,Z909⟩,(R Z1657 u80 80),Z3180,(R Z5134 u120 120)⟩,⟨⟨Z1107,(R (R Z6996 u70 70) u98 98),Z1107,Z1107⟩,(R u108 Z2256 108),Z3375,Z5441⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5544,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1182,(R (R Z7071 u16 16) u80 80),Z1182,Z1182⟩,Z2345,Z3517⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5805,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1385 91),(R (R (R Z7448 u16 16) u80 80) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u52 Z2662 52),Z3859⟩,⟨⟨(R Z665 u69 69),(R (R (R Z6328 u16 16) u80 80) u110 110),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1542,(R u57 Z2949 57),(R Z4867 u8 8)⟩,⟨⟨(R u91 Z967 91),(R Z6850 u110 110),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u52 Z1821 52),Z3260,(R Z5273 u120 120)⟩⟩,⟨⟨⟨Z88,Z5653,Z88,Z88⟩,⟨Z1219,(R (R Z7197 u16 16) u80 80),Z1219,Z1219⟩,(R (R Z2429 u103 103) u109 109),Z3613⟩,⟨⟨Z478,(R Z5865 u120 120),Z478,Z478⟩,⟨(R u91 Z1423 91),(R (R (R Z7486 u16 16) u80 80) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2776 u38 38),(R Z4740 u8 8)⟩,⟨⟨Z703,Z6582,Z703,Z703⟩,(R u91 Z1580 91),(R u57 (R u27 Z3003 27) 57),(R Z4901 u8 8)⟩,⟨⟨Z1018,(R Z6930 u70 70),Z1018,Z1018⟩,(R u37 Z1973 37),Z3277,Z5371⟩⟩,⟨⟨⟨Z149,Z5735,Z149,Z149⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7295 u16 16) u80 80),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u52 Z2554 52),Z3661⟩,⟨⟨Z511,(R (R (R Z6042 u16 16) u70 70) u80 80),Z511,Z511⟩,⟨Z1496,(R Z7651 u98 98),Z1496,Z1496⟩,(R (R Z2857 u103 103) u120 120),(R Z4783 u8 8)⟩,⟨⟨(R Z773 u80 80),(R (R Z6725 u70 70) u110 110),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1631 u16 16),(R u57 Z3112 57),Z5067⟩,⟨⟨Z1095,(R (R Z6956 u70 70) u118 118),Z1095,Z1095⟩,Z2170,Z3321,Z5405⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5775 u120 120),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1354,(R (R Z7423 u16 16) u80 80),Z1354,Z1354⟩,(R Z2644 u116 116),Z3811⟩,⟨⟨(R u108 Z600 108),(R Z6158 u118 118),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1517,(R (R Z7767 u98 98) u118 118),Z1517,Z1517⟩,(R u121 Z2931 121),(R Z4812 u8 8)⟩,⟨⟨Z916,(R (R Z6784 u16 16) u80 80),Z916,Z916⟩,(R u37 (R u1 Z1677 1) 37),Z3188,Z5156⟩,⟨⟨Z1113,(R (R Z7003 u70 70) u110 110),Z1113,Z1113⟩,(R u108 Z2262 108),Z3382,Z5462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R Z7022 u70 70) u110 110),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,(R u108 Z2268 108),Z3415⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5780,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1363 27),(R (R (R Z7431 u16 16) u80 80) u118 118),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u52 Z2651 52),Z3818⟩,⟨⟨(R Z612 u80 80),Z6232,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1530,(R (R Z7834 u110 110) u118 118),Z1530,Z1530⟩,(R u121 Z2936 121),(R Z4852 u8 8)⟩,⟨⟨Z926,(R (R Z6792 u16 16) u80 80),Z926,Z926⟩,(R Z1737 u38 38),(R (R Z3210 u110 110) u118 118),Z5176⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1195 u85 85),(R (R Z7081 u16 16) u80 80),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2354 u38 38),Z3545⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z5847 u120 120),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u91 Z1391 91),(R (R Z7456 u16 16) u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2667 52),Z3866⟩,⟨⟨Z671,(R (R Z6342 u16 16) u80 80),Z671,Z671⟩,Z1548,(R u57 Z2956 57),(R (R Z4885 u8 8) u120 120)⟩,⟨⟨(R u91 Z979 91),(R (R Z6895 u70 70) u110 110),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u104 Z1851 104),Z3266,Z5317⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5704 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1228,Z7206,Z1228,Z1228⟩,Z2435,Z3620⟩,⟨⟨Z495,(R Z5954 u70 70),Z495,Z495⟩,⟨(R u91 Z1428 91),(R Z7519 u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2811,(R Z4753 u8 8)⟩,⟨⟨Z739,(R (R Z6664 u110 110) u118 118),Z739,Z739⟩,(R u91 Z1591 91),(R u121 (R u91 Z3038 91) 121),(R Z4948 u120 120)⟩,⟨⟨Z1032,(R (R (R Z6937 u16 16) u70 70) u80 80),Z1032,Z1032⟩,(R (R u104 (R Z2062 u103 103) 104) u120 120),Z3282,Z5379⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5749 u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z7304 u16 16) u80 80) u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2589 u116 116) u118 118),Z3670⟩,⟨⟨(R u91 Z554 91),(R (R Z6078 u70 70) u110 110),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,(R (R Z7694 u98 98) u118 118),Z1504,Z1504⟩,(R u52 Z2864 52),(R (R Z4795 u8 8) u120 120)⟩,⟨⟨(R u1 Z840 1),(R (R Z6749 u16 16) u80 80),(R u1 Z840 1),(R u1 Z840 1)⟩,Z1643,Z3158,Z5085⟩,⟨⟨(R u21 Z1100 21),(R Z6981 u70 70),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u108 Z2205 108),Z3341,(R Z5414 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5497,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1152 21),(R Z7029 u70 70),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2274 108),Z3441⟩,⟨⟨Z331,(R Z5785 u120 120),Z331,Z331⟩,⟨(R u91 Z1378 91),(R (R Z7435 u16 16) u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u52 Z2655 52),Z3823⟩,⟨⟨(R Z640 u5 5),(R (R Z6302 u16 16) u80 80),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1534,(R u121 Z2941 121),(R Z4858 u8 8)⟩,⟨⟨Z931,(R Z6819 u98 98),Z931,Z931⟩,Z1788,Z3245,Z5185⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5586,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1205,(R (R Z7173 u16 16) u80 80),Z1205,Z1205⟩,Z2389,Z3563⟩,⟨⟨(R u65 Z437 65),Z5851,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1398 27),(R (R (R Z7474 u16 16) u80 80) u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨⟨Z680,(R (R Z6546 u98 98) u110 110),Z680,Z680⟩,Z1553,(R u121 Z2977 121),(R Z4889 u8 8)⟩,⟨⟨(R u52 Z999 52),(R Z6908 u70 70),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u37 Z1880 37),Z3270,Z5325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1239,(R Z7252 u98 98),Z1239,Z1239⟩,(R u104 Z2469 104),Z3637⟩,⟨⟨Z504,(R (R Z5971 u16 16) u80 80),Z504,Z504⟩,⟨Z1447,(R Z7533 u110 110),Z1447,Z1447⟩,Z2827,(R Z4762 u8 8)⟩,⟨⟨Z764,(R Z6704 u118 118),Z764,Z764⟩,(R u91 Z1598 91),(R Z3075 u44 44),Z5020⟩,⟨⟨(R Z1039 u116 116),(R (R (R Z6944 u16 16) u70 70) u80 80),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2122,Z3297,Z5398⟩⟩,⟨⟨⟨Z188,Z5755,Z188,Z188⟩,⟨Z1331,(R (R (R Z7401 u16 16) u80 80) u98 98),Z1331,Z1331⟩,(R (R (R Z2593 u98 98) u116 116) u118 118),Z3749⟩,⟨⟨Z565,(R (R Z6092 u70 70) u118 118),Z565,Z565⟩,⟨Z1510,(R Z7739 u98 98),Z1510,Z1510⟩,(R u52 Z2872 52),(R Z4802 u8 8)⟩,⟨⟨Z883,(R (R Z6764 u16 16) u80 80),Z883,Z883⟩,(R Z1653 u80 80),Z3174,Z5096⟩,⟨⟨(R u21 Z1104 21),(R Z6990 u70 70),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u108 Z2253 108),Z3359,Z5421⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5507,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1164 21),(R (R Z7038 u16 16) u80 80),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u37 Z2291 37),Z3491⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5796,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u91 Z1382 91),(R (R Z7443 u16 16) u80 80),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u52 Z2659 52),Z3841⟩,⟨⟨Z647,(R (R (R Z6312 u16 16) u80 80) u98 98),Z647,Z647⟩,Z1539,(R u121 Z2945 121),(R (R Z4864 u8 8) u120 120)⟩,⟨⟨(R u27 Z941 27),Z6830,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z1814 u97 97) u103 103),Z3257,(R Z5189 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5606,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,(R (R (R Z7192 u16 16) u80 80) u98 98),Z1212,Z1212⟩,Z2403,Z3572⟩,⟨⟨Z471,(R Z5857 u120 120),Z471,Z471⟩,⟨(R u27 Z1404 27),(R (R (R Z7480 u16 16) u80 80) u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2768,(R Z4733 u8 8)⟩,⟨⟨Z690,(R Z6562 u98 98),Z690,Z690⟩,(R u27 Z1560 27),(R u121 Z2981 121),(R (R Z4898 u8 8) u120 120)⟩,⟨⟨Z1006,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1006,Z1006⟩,(R u37 Z1970 37),Z3274,Z5366⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5716,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1253 u120 120),(R (R Z7280 u110 110) u118 118),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R (R Z2537 u97 97) u117 117),Z3644⟩,⟨⟨Z508,Z6010,Z508,Z508⟩,⟨Z1483,(R Z7565 u118 118),Z1483,Z1483⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z4767 u8 8)⟩,⟨⟨Z770,(R Z6719 u70 70),Z770,Z770⟩,Z1628,(R Z3100 u116 116),(R Z5047 u120 120)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6950 u70 70),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u108 Z2147 108),(R Z3314 u120 120),Z5402⟩⟩,⟨⟨⟨Z192,Z5772,Z192,Z192⟩,⟨Z1347,(R (R (R Z7408 u16 16) u80 80) u118 118),Z1347,Z1347⟩,Z2639,Z3763⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z6130 u98 98),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1514,(R (R Z7757 u98 98) u110 110),Z1514,Z1514⟩,(R u57 Z2924 57),(R (R Z4809 u8 8) u120 120)⟩,⟨⟨Z910,(R (R Z6781 u16 16) u80 80),Z910,Z910⟩,(R Z1658 u80 80),Z3181,Z5138⟩,⟨⟨Z1108,(R (R (R Z6998 u70 70) u98 98) u118 118),Z1108,Z1108⟩,(R u108 Z2257 108),Z3376,Z5443⟩⟩⟩,⟨⟨⟨⟨Z35,Z5545,Z35,Z35⟩,⟨Z1183,(R (R (R Z7072 u16 16) u80 80) u98 98),Z1183,Z1183⟩,Z2348,Z3519⟩,⟨⟨Z385,(R Z5812 u120 120),Z385,Z385⟩,⟨(R u91 Z1387 91),(R (R (R (R Z7450 u16 16) u80 80) u98 98) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2663 52),Z3860⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6330 u16 16) u80 80),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1543,(R u57 Z2950 57),(R Z4874 u8 8)⟩,⟨⟨(R u91 Z970 91),(R Z6853 u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,Z1822,Z3262,Z5276⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5661,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1222 u8 8),(R (R (R Z7199 u16 16) u80 80) u118 118),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R (R Z2430 u103 103) u109 109),Z3614⟩,⟨⟨Z484,(R Z5869 u120 120),Z484,Z484⟩,⟨(R u91 Z1424 91),(R (R (R Z7487 u16 16) u80 80) u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2777 u38 38),(R Z4741 u8 8)⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z6590 u118 118),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,(R u91 Z1584 91),(R u57 (R u27 Z3012 27) 57),(R Z4902 u8 8)⟩,⟨⟨Z1021,(R (R (R Z6932 u16 16) u70 70) u80 80),Z1021,Z1021⟩,(R u37 Z1974 37),Z3278,Z5375⟩⟩,⟨⟨⟨Z157,Z5736,Z157,Z157⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7296 u16 16) u80 80),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u52 Z2555 52),Z3663⟩,⟨⟨(R u27 Z518 27),(R (R (R Z6043 u16 16) u70 70) u80 80),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1499 u85 85),(R Z7657 u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R Z2858 u103 103) u117 117),(R Z4784 u8 8)⟩,⟨⟨(R Z774 u80 80),(R Z6726 u70 70),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1632 u16 16),(R u121 Z3132 121),(R Z5069 u120 120)⟩,⟨⟨(R u21 Z1096 21),(R Z6957 u70 70),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u108 Z2197 108),Z3322,(R Z5408 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5776,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1355,(R (R (R Z7424 u16 16) u80 80) u98 98),Z1355,Z1355⟩,(R Z2645 u116 116),Z3813⟩,⟨⟨Z605,Z6166,Z605,Z605⟩,⟨Z1518,(R Z7768 u98 98),Z1518,Z1518⟩,(R u121 Z2932 121),(R Z4828 u8 8)⟩,⟨⟨Z920,(R (R (R Z6787 u16 16) u80 80) u110 110),Z920,Z920⟩,(R u37 (R u1 Z1678 1) 37),Z3197,Z5159⟩,⟨⟨Z1114,(R Z7004 u70 70),Z1114,Z1114⟩,(R u108 Z2263 108),Z3384,(R Z5469 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5492,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z7024 u70 70) u110 110) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,(R u108 Z2269 108),Z3432⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5782,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1365 27),(R (R Z7432 u16 16) u80 80),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u52 Z2652 52),Z3820⟩,⟨⟨Z618,(R (R Z6234 u16 16) u80 80),Z618,Z618⟩,⟨Z1531,(R (R Z7841 u110 110) u118 118),Z1531,Z1531⟩,(R u121 Z2938 121),(R (R Z4855 u8 8) u120 120)⟩,⟨⟨Z927,Z6797,Z927,Z927⟩,Z1765,Z3211,Z5181⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5567,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1196 u85 85),(R Z7089 u110 110),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2355 u38 38),Z3546⟩,⟨⟨Z406,(R Z5848 u120 120),Z406,Z406⟩,⟨(R u91 Z1393 91),(R (R (R Z7458 u16 16) u80 80) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2669 52),Z3868⟩,⟨⟨Z676,(R (R Z6346 u16 16) u80 80),Z676,Z676⟩,Z1549,(R u121 Z2973 121),(R Z4886 u8 8)⟩,⟨⟨(R u91 Z980 91),(R (R (R Z6902 u16 16) u70 70) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z1853 108),Z3267,Z5320⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1230,(R Z7209 u110 110),Z1230,Z1230⟩,Z2438,Z3632⟩,⟨⟨Z497,Z5958,Z497,Z497⟩,⟨(R u91 Z1429 91),Z7520,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2813,(R Z4757 u8 8)⟩,⟨⟨Z744,(R Z6672 u110 110),Z744,Z744⟩,(R u91 Z1592 91),(R u121 (R u91 Z3040 91) 121),Z5005⟩,⟨⟨Z1036,(R (R (R (R Z6940 u16 16) u70 70) u80 80) u110 110),Z1036,Z1036⟩,(R u121 Z2106 121),Z3283,Z5380⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5750,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1324,Z7338,Z1324,Z1324⟩,(R (R (R Z2590 u98 98) u116 116) u118 118),Z3713⟩,⟨⟨(R u91 Z555 91),(R (R Z6080 u70 70) u110 110),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1505,(R Z7696 u98 98),Z1505,Z1505⟩,(R u52 Z2866 52),(R Z4796 u8 8)⟩,⟨⟨(R u65 Z859 65),Z6752,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1645,Z3166,Z5089⟩,⟨⟨(R u21 Z1101 21),(R (R Z6982 u70 70) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2222,Z3351,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5503 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1156,(R (R Z7034 u70 70) u118 118),Z1156,Z1156⟩,(R u108 Z2275 108),Z3443⟩,⟨⟨Z332,Z5786,Z332,Z332⟩,⟨(R u91 Z1379 91),(R (R (R Z7438 u16 16) u80 80) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u52 Z2656 52),Z3824⟩,⟨⟨(R Z642 u5 5),(R (R Z6304 u16 16) u80 80),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1535,(R u121 Z2942 121),(R Z4859 u8 8)⟩,⟨⟨Z933,Z6820,Z933,Z933⟩,Z1791,Z3246,Z5186⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5587,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,(R (R Z7188 u16 16) u80 80),Z1206,Z1206⟩,Z2392,Z3564⟩,⟨⟨(R u65 Z441 65),Z5852,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1400 27),(R (R (R (R Z7476 u16 16) u80 80) u110 110) u118 118),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2758,Z3879⟩,⟨⟨Z681,(R (R Z6548 u98 98) u110 110),Z681,Z681⟩,(R u27 Z1554 27),(R u121 Z2978 121),(R Z4892 u8 8)⟩,⟨⟨Z1001,(R Z6912 u70 70),Z1001,Z1001⟩,(R u37 Z1885 37),Z3271,Z5330⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5713 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1250 u120 120),(R Z7259 u110 110),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 (R u104 Z2478 104) 108),Z3639⟩,⟨⟨Z505,(R Z5990 u98 98),Z505,Z505⟩,⟨(R u21 Z1455 21),(R Z7536 u118 118),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2829,(R (R Z4764 u8 8) u120 120)⟩,⟨⟨Z765,Z6712,Z765,Z765⟩,Z1603,(R u108 Z3090 108),(R Z5038 u120 120)⟩,⟨⟨(R Z1040 u116 116),(R (R (R Z6945 u16 16) u70 70) u80 80),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2134,(R Z3311 u120 120),(R Z5399 u120 120)⟩⟩,⟨⟨⟨Z189,Z5760,Z189,Z189⟩,⟨Z1344,(R (R Z7402 u16 16) u80 80),Z1344,Z1344⟩,Z2594,Z3750⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z6094 u70 70),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1511,(R Z7740 u98 98),Z1511,Z1511⟩,Z2874,(R Z4803 u8 8)⟩,⟨⟨Z905,Z6767,Z905,Z905⟩,(R Z1655 u80 80),Z3175,Z5100⟩,⟨⟨(R u21 Z1105 21),(R (R Z6992 u70 70) u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2254 108),Z3372,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R (R Z7068 u16 16) u80 80),Z1180,Z1180⟩,Z2341,Z3495⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z5798 u120 120),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u91 Z1383 91),(R (R (R Z7444 u16 16) u80 80) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u52 Z2660 52),Z3854⟩,⟨⟨Z650,(R (R Z6314 u16 16) u80 80),Z650,Z650⟩,Z1540,(R u57 Z2947 57),(R Z4865 u8 8)⟩,⟨⟨(R u27 Z954 27),(R Z6839 u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z1817 u97 97) u103 103),Z3258,Z5198⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5613 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1214,(R (R Z7193 u16 16) u80 80),Z1214,Z1214⟩,Z2406,Z3589⟩,⟨⟨Z472,(R Z5858 u120 120),Z472,Z472⟩,⟨(R u91 Z1421 91),(R (R Z7481 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2771,(R Z4735 u8 8)⟩,⟨⟨Z691,(R Z6578 u110 110),Z691,Z691⟩,(R u27 Z1565 27),(R u121 Z2982 121),(R (R Z4899 u8 8) u120 120)⟩,⟨⟨(R u52 Z1008 52),(R (R Z6922 u70 70) u98 98),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u37 Z1971 37),Z3275,(R Z5369 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5721 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7282 u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2541,Z3645⟩,⟨⟨Z509,(R Z6018 u118 118),Z509,Z509⟩,⟨(R Z1494 u85 85),(R Z7640 u118 118),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4776 u8 8)⟩,⟨⟨(R Z771 u80 80),(R Z6720 u70 70),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1629 u16 16),Z3105,(R Z5052 u120 120)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6953 u70 70) u110 110),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u108 Z2159 108),(R Z3315 u120 120),Z5403⟩⟩,⟨⟨⟨Z193,Z5773,Z193,Z193⟩,⟨Z1350,(R (R Z7409 u16 16) u80 80),Z1350,Z1350⟩,(R Z2641 u116 116),Z3799⟩,⟨⟨Z593,Z6134,Z593,Z593⟩,⟨Z1515,(R (R Z7758 u98 98) u110 110),Z1515,Z1515⟩,(R u57 Z2929 57),(R Z4810 u8 8)⟩,⟨⟨Z911,(R (R Z6782 u16 16) u80 80),Z911,Z911⟩,(R u37 (R u1 Z1666 1) 37),Z3182,(R Z5144 u120 120)⟩,⟨⟨Z1110,(R (R Z6999 u70 70) u98 98),Z1110,Z1110⟩,(R u108 Z2259 108),Z3378,Z5452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R (R Z7073 u16 16) u80 80),Z1184,Z1184⟩,(R Z2350 u38 38),Z3521⟩,⟨⟨(R u104 Z386 104),(R Z5819 u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1388 91),(R (R (R Z7451 u16 16) u80 80) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2664 52),Z3861⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z6338 u16 16) u80 80) u118 118),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1544,(R u57 Z2951 57),(R Z4875 u8 8)⟩,⟨⟨(R u91 Z971 91),Z6855,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u52 Z1828 52),Z3263,(R Z5294 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5668 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1224 u8 8),(R (R Z7200 u16 16) u80 80),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2432 u103 103) u109 109),Z3615⟩,⟨⟨Z488,(R Z5870 u120 120),Z488,Z488⟩,⟨(R u91 Z1425 91),(R (R Z7488 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2778 u38 38),(R Z4749 u8 8)⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z6594,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,(R u91 Z1585 91),(R u57 (R u27 Z3014 27) 57),(R Z4903 u8 8)⟩,⟨⟨Z1026,(R (R (R Z6934 u16 16) u70 70) u80 80),Z1026,Z1026⟩,(R u104 (R u102 Z2048 102) 104),Z3279,Z5376⟩⟩,⟨⟨⟨Z161,Z5737,Z161,Z161⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7297 u16 16) u80 80) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u52 Z2557 52),Z3665⟩,⟨⟨(R u27 Z522 27),(R (R (R Z6044 u16 16) u70 70) u80 80),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1500,(R (R Z7675 u110 110) u118 118),Z1500,Z1500⟩,(R u52 Z2860 52),(R Z4788 u8 8)⟩,⟨⟨(R Z775 u80 80),(R (R Z6728 u70 70) u118 118),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1634,(R u121 Z3138 121),Z5078⟩,⟨⟨(R u21 Z1097 21),(R Z6958 u70 70),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u108 Z2198 108),Z3326,Z5409⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5777,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1356,(R (R Z7425 u16 16) u80 80),Z1356,Z1356⟩,(R u52 Z2648 52),Z3814⟩,⟨⟨(R u108 Z606 108),(R (R Z6173 u16 16) u80 80),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1519,(R (R Z7784 u110 110) u118 118),Z1519,Z1519⟩,(R u121 Z2933 121),(R Z4836 u8 8)⟩,⟨⟨Z921,(R (R Z6788 u16 16) u80 80),Z921,Z921⟩,Z1726,(R (R Z3205 u110 110) u118 118),Z5160⟩,⟨⟨Z1115,(R (R Z7006 u70 70) u118 118),Z1115,Z1115⟩,(R u108 Z2264 108),Z3385,Z5471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17469 ok17469)
